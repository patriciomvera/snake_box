import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s40183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 1044926379995103270) (lf 57349)) (node (lf 57728185999369) (lf 1008922875703066708) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 9371954890327439704108) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9224444023324234301610) (lf 1130533264412213352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 40134926016521) (lf 810737552788455440) (lf 127550328864824) (lf 40134926016521)) (node (lf 7717953587) (lf 8264925050528321617936) (lf 7717953587) (lf 7717953587)) (node (lf 14027399313) (lf 7896071254737473241142) (lf 14027399313) (lf 14027399313)) (node (lf 7852433461) (lf 738667308461096972) (lf 7852433461) (lf 7852433461))) (node (node (lf 1224988445433233416) (lf 900827139132686376) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516157) (lf 963865983540641822) (lf 516157) (lf 516157)) (node (lf 12691792317210438565960) (lf 882790748511567884) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445872513900345131228) (lf 936826793187803150) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551960982613777367054) (lf 954862082686738484) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028280) (lf 7822239234749645635624) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 16846258284) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 91270471270436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3539291) (lf 108864805060676) (lf 1335435)) (node (lf 11611234443) (lf 1144031961552699459) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249731208) (lf 7822284274044454305838) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438291503) (lf 7231862342004387381256) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13490069641) (lf 1008913528579162128) (lf 9076689904751377694788) (lf 13490069641)) (node (lf 93091568025198314593337364) (lf 9297978747454954586128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 7822320312737077985344) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 127552744914956) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 819749701120606252) (lf 14161191059) (lf 14161191059)) (node (lf 2056383) (lf 1008906378532012062) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 85222083723284) (lf 2056403) (lf 2056403)) (node (lf 9445881521099733975230) (lf 9002758786880050085908) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29140078370853) (lf 963870386754863158) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 8265105207707556298792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 10402594872) (lf 16443580645) (lf 16443580645)) (node (lf 3457321) (lf 130852890460196) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 135253889826896) (lf 11074084997)) (node (lf 130303739125925) (lf 864770297587548176) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027415695) (lf 9371909855430677545006) (lf 14027415695) (lf 14027415695)) (node (lf 140203773452463) (lf 882780298319167496) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 139277) (lf 98966985670686) (lf 936857580050448454) (lf 139277)) (node (lf 31339772796951) (lf 8265105194513416765456) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098995421161226388) (lf 9298113886230101524552) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1112522164304265398) (lf 8560181039900245147660) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14295670933) (lf 1144008871808172067) (lf 14295670933) (lf 14295670933)) (node (lf 499757) (lf 1135023662652096542) (lf 499757) (lf 499757)) (node (lf 15101321431) (lf 11007123492) (lf 15101321431) (lf 15101321431)) (node (lf 3227907) (lf 1153055654958497812) (lf 3227907) (lf 3227907))) (node (node (lf 8412526040113757855906) (lf 954870336271843392) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503794375) (lf 7379508371979579588652) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 1098986071620747332) (lf 7449927719) (lf 7449927719)) (node (lf 3424567) (lf 891802892078989348) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 891820483057057848) (lf 4764852231)) (node (lf 11142112669538808283150) (lf 6420241635954756255760) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978771065159822) (lf 7822320306140008218676) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140753462198480) (lf 1153035862943596552) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 25840603750411) (lf 123158389325854) (lf 9076843033735778336848) (lf 25840603750411)) (node (lf 1107989974220161190) (lf 1144006672784883742) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568553951430) (lf 10402988040) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1024123) (lf 90169483231246) (lf 1024123) (lf 1024123))) (node (node (lf 963870385950048390) (lf 1008901984982138926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341879) (lf 6641611585233067819048) (lf 8523341879) (lf 8523341879)) (node (lf 17248821469) (lf 1130534359494672422) (lf 17248821469) (lf 17248821469)) (node (lf 3211535) (lf 936831191234314262) (lf 3211535) (lf 3211535))) (node (node (lf 127005875298439) (lf 954873077803057219) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745223) (lf 8265006130714777223212) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731139051561) (lf 114359611883600) (lf 57731139051561) (lf 57731139051561)) (node (lf 3195205) (lf 135251071254566) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 9003056034351061729318) (lf 548883)) (node (lf 128104447402149) (lf 1135023665269669972) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 7822230230848925761582) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693613) (lf 76974940848136) (lf 7315693613) (lf 7315693613))) (node (node (lf 9740205152082650513412) (lf 864780748316999696) (lf 1062977062656868408) (lf 9740205152082650513412)) (node (lf 12148170899) (lf 7084360451406527102992) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 7896107283534492270646) (lf 5839151123) (lf 5839151123)) (node (lf 139104664576181) (lf 8560027917512914272268) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 79724190736521) (lf 1008898686447255592) (lf 79724190736521) (lf 79724190736521)) (node (lf 1007679) (lf 819754091852234782) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 1130531059214909452) (lf 680011) (lf 680011)) (node (lf 9335178535360133824700) (lf 1044913185855569934) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15101075601) (lf 1008905283517022260) (lf 15101075601) (lf 15101075601)) (node (lf 140750441922748) (lf 7822284270745919422504) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 16846323828) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 8560036937906308562980) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3473761) (lf 129755526299716) (lf 1089541)) (node (lf 15771984011) (lf 1135030259721961539) (lf 15771984011) (lf 15771984011)) (node (lf 5436432397) (lf 9371810776238875213870) (lf 5436432397) (lf 5436432397)) (node (lf 17114718443) (lf 7674593206973476683784) (lf 17114718443) (lf 17114718443))) (node (node (lf 1138699) (lf 1135014318145765392) (lf 8707800059272789360708) (lf 1138699)) (node (lf 134702322573461) (lf 7896071233846752313360) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544182333624451366932) (lf 9371846814931498893376) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986667575) (lf 882782497342423052) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 900814488306475052) (lf 1220629) (lf 1220629)) (node (lf 1400987) (lf 954868679756480542) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 1130531059751780372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304359002337) (lf 936830091722686484) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88255274378863047984037892) (lf 1008906378532118582) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276696404162) (lf 9371954888128416448552) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676933) (lf 138005084799032) (lf 15906676933) (lf 15906676933)) (node (lf 3359023) (lf 882795691481956388) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 15972810840) (lf 13221601413)) (node (lf 130303739076749) (lf 1008885487810887696) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966988943) (lf 7084369478396991160372) (lf 14966988943) (lf 14966988943)) (node (lf 17248936173) (lf 140746615619592) (lf 17248936173) (lf 17248936173))) (node (node (lf 368653) (lf 107214597963806) (lf 1153035867104346182) (lf 368653)) (node (lf 30239992635415) (lf 9371954874934276915216) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 9298167929425630068808) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913369) (lf 9076734909961325903884) (lf 7986913369) (lf 7986913369))) (node (node (lf 30238650327059) (lf 810743593928343587) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953559213) (lf 1144031961552699422) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 1130537657895387172) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 7231862349700968775702) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 1008911876090232867) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 9297969755648862617644) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 140754334285892) (lf 16040927463) (lf 16040927463)) (node (lf 3473723) (lf 8707908128071660404772) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9597689991) (lf 3506559) (lf 1098986069003108408) (lf 9597689991)) (node (lf 131403384971407) (lf 7379472327789397770256) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223433) (lf 9371846808334429126708) (lf 6510223433) (lf 6510223433)) (node (lf 7986896947) (lf 6051171644292049518604) (lf 7986896947) (lf 7986896947))) (node (node (lf 96216999387275) (lf 139648916504606) (lf 1099005860212703320) (lf 96216999387275)) (node (lf 9076653868811560468630) (lf 864785690750451742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 1130512367248523272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056435) (lf 738668410120208398) (lf 2056435) (lf 2056435))) (node (node (lf 1220745) (lf 1135002771931029550) (lf 1220745) (lf 1220745)) (node (lf 12953575607) (lf 7895990182247599030312) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 2056248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 7305793441184017317910) (lf 3522833) (lf 3522833))) (node (node (lf 8486322021408760414342) (lf 1008916274136809507) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 7896107278036934131756) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257833) (lf 1130533262801600592) (lf 15638257833) (lf 15638257833)) (node (lf 3162439) (lf 91265371144230) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 13959299128) (lf 1204357)) (node (lf 127554691580068) (lf 1144030866671910996) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912455598217) (lf 9371756733043346669614) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 7674476113383164837896) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 110510650499207) (lf 900827137522073616) (lf 140753326932024) (lf 110510650499207)) (node (lf 16308920467) (lf 8264952072126085890064) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 8265096208204882935862) (lf 16309215443) (lf 16309215443)) (node (lf 139104664330421) (lf 91268860657676) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731940489) (lf 1135014319756378152) (lf 9731940489) (lf 9731940489)) (node (lf 1564861) (lf 963869282075574302) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 10403037198) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 1153055654555844622) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 319523) (lf 1135006070465912884) (lf 319523) (lf 319523)) (node (lf 680003) (lf 7896107275837910876200) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 2097307) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 1153012775078117412) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3228003) (lf 13288276038) (lf 4630585349)) (node (lf 59926403915789) (lf 1144052854756982908) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315529797) (lf 9298059828740921819182) (lf 7315529797) (lf 7315529797)) (node (lf 1958119) (lf 107761266884616) (lf 1958119) (lf 1958119))) (node (node (lf 13624254603) (lf 92369915805726) (lf 1062957271447437380) (lf 13624254603)) (node (lf 846776247694688404) (lf 7896107262643771342864) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 134704470319301) (lf 9371900858127027437632) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805995245751) (lf 140746884055052) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5704425477) (lf 1008900880973791267) (lf 5704425477) (lf 5704425477)) (node (lf 1548349) (lf 1144019866924613662) (lf 1548349) (lf 1548349)) (node (lf 138553499295956) (lf 10403102742) (lf 138553499295956) (lf 138553499295956)) (node (lf 17249050849) (lf 7674728321559367811092) (lf 17249050849) (lf 17249050849))) (node (node (lf 125905692598437) (lf 1144014371850010678) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276495052932) (lf 7084333445201925619756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 1130512371275055172) (lf 15369543845) (lf 15369543845)) (node (lf 3326259) (lf 1062939679261130788) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 134155988795496) (lf 7231862348606289805445)) (node (lf 1062952877763674252) (lf 6641584550441164013584) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040681615) (lf 8264961099116549947444) (lf 16040681615) (lf 16040681615)) (node (lf 17248936145) (lf 8560172030501967134728) (lf 17248936145) (lf 17248936145))) (node (node (lf 79174300680324) (lf 109955995164702) (lf 9003056051943247773766) (lf 79174300680324)) (node (lf 93696104730989123407855654) (lf 810740295393411102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 9371909876321398472788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986683961) (lf 1107962482066653196) (lf 7986683961) (lf 7986683961))) (node (node (lf 10256777031044682629126) (lf 864786790262095907) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16980091053) (lf 6715389554328785485864) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457315920) (lf 137999849816102) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3514795) (lf 1153011674626949142) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120685952352403462) (lf 1135012667535654947) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 7822239236948668891180) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 108859906261062) (lf 16577847527) (lf 16577847527)) (node (lf 3375425) (lf 1153055656032239652) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134610055) (lf 79169333739536) (lf 1098987168514752568) (lf 10134610055)) (node (lf 1071961176664260774) (lf 9297933711458680799248) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513262256791027728) (lf 8265105214304626065460) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577880275) (lf 81373255860236) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 878296496611885096) (lf 1108019656671527000) (lf 11745222795)) (node (lf 35737953558569) (lf 1008900880973791262) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401685) (lf 1044920334828765192) (lf 5973401685) (lf 5973401685)) (node (lf 14020088513050675347516) (lf 107761669537806) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 19059081228) (lf 819754099167117364) (lf 19059081228) (lf 19059081228)) (node (lf 17114325175) (lf 6715425583125804515368) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 16845946950) (lf 1876163) (lf 1876163)) (node (lf 3162391) (lf 7674737329858134196246) (lf 3162391) (lf 3162391))) (node (node (lf 22542605918217) (lf 1135017070347386952) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 7896161321232462676012) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638012073) (lf 127553751547992) (lf 15638012073) (lf 15638012073)) (node (lf 3293511) (lf 140748628885542) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 15972810808) (lf 1204359)) (node (lf 127554691563656) (lf 1135024764781297750) (lf 127554691563656) (lf 127554691563656)) (node (lf 936859236700815496) (lf 8264961095818015064110) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127590573) (lf 1152998479547695112) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 92918464454789) (lf 963849490866397200) (lf 7674737355146901635140) (lf 92918464454789)) (node (lf 64325255864357) (lf 7379517363785671557136) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 9298122883533751631926) (lf 1744981) (lf 1744981)) (node (lf 1135041812513849524) (lf 9395699724) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 936828446616682632) (lf 783720904101576748) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2056381) (lf 864791188308672542) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1130493676355878932) (lf 1827019) (lf 1827019)) (node (lf 141304358953151) (lf 738671706507608084) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1368227) (lf 864791194952532022) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 7896161319033439420456) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 108862053597240) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 114360215797796) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 127557308317776) (lf 4630683653)) (node (lf 11068532865973856059404) (lf 774698303697960976) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1495239061718728716) (lf 9298113871936450363438) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 1958063) (lf 127552476479496) (lf 1958063) (lf 1958063))) (node (node (lf 1155085) (lf 95668450738206) (lf 8707908145663846449220) (lf 1155085)) (node (lf 9002857884217955877012) (lf 7896161305839299887120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 9298167925027583557696) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805189939383) (lf 9002893890470824935436) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14295408787) (lf 1135001672419213347) (lf 14295408787) (lf 14295408787)) (node (lf 8389140541) (lf 1135017065582231582) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 1130512368188047382) (lf 6510338079) (lf 6510338079)) (node (lf 1157564759124213952) (lf 8707800032884510294036) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 125906229502117) (lf 900825483422752832) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 8264925065921484406828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 107760394633284) (lf 7047274567) (lf 7047274567)) (node (lf 3506485) (lf 140748494667812) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617319431) (lf 3441021) (lf 17181802604) (lf 2617319431)) (node (lf 25841409253391) (lf 7822176171160722800656) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040845455) (lf 7896071253637961613364) (lf 16040845455) (lf 16040845455)) (node (lf 17248886993) (lf 8560181037701221892104) (lf 17248886993) (lf 17248886993))) (node (node (lf 94567664820356) (lf 117653516083230) (lf 1098992666073038928) (lf 94567664820356)) (node (lf 105015642742935) (lf 954855485616750622) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 9298167937122211463254) (lf 118211661586583) (lf 118211661586583)) (node (lf 7047159865) (lf 81373390077966) (lf 7047159865) (lf 7047159865))) (node (node (lf 12282159239) (lf 900827139535339566) (lf 12282159239) (lf 12282159239)) (node (lf 4362592287) (lf 7895981175048344272936) (lf 4362592287) (lf 4362592287)) (node (lf 193520556769360) (lf 1130512369261789222) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211529) (lf 10066788374) (lf 3211529) (lf 3211529))) (node (node (lf 100616656707719) (lf 1144019869408149568) (lf 100616656707719) (lf 100616656707719)) (node (lf 40136939708425) (lf 9371765739143089799212) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1130538759688732742) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 11140792358) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 774708755769425936) (lf 1062963868517138488) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 7084333429808762830864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843409) (lf 9371954894725486215220) (lf 1843409) (lf 1843409)) (node (lf 2007157) (lf 7674521151578461880332) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 864783498371137576) (lf 1153056760107286632) (lf 9346855575561)) (node (lf 4362543157) (lf 819750793317302302) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332425) (lf 1130494775330652172) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224719069) (lf 127552879132686) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1288063580368977934) (lf 900818892459933748) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702584) (lf 8264952085320225423400) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 2056280) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 1044917583902081046) (lf 3375389) (lf 3375389))) (node (node (lf 57727112241161) (lf 963886879429279828) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745161) (lf 8265105209906579554348) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 138005219033176) (lf 15906726091) (lf 15906726091)) (node (lf 3391821) (lf 8560181054193896308774) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 1062940778773020710) (lf 548869)) (node (lf 10920724715757726105608) (lf 1008922871206674499) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912455614661) (lf 9372080991117006307372) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 1130537662458789992) (lf 1941613) (lf 1941613))) (node (node (lf 9740061023700435124228) (lf 878300893047848976) (lf 134148203937848) (lf 9740061023700435124228)) (node (lf 7717969971) (lf 9297942718657935556624) (lf 7717969971) (lf 7717969971)) (node (lf 15101206673) (lf 8265006136212335362102) (lf 15101206673) (lf 15101206673)) (node (lf 68727329300533) (lf 7231862344203410636812) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1225023080250851340) (lf 954870334661230632) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 499763) (lf 1008901980485435422) (lf 499763) (lf 499763)) (node (lf 778323) (lf 1130511268005314572) (lf 778323) (lf 778323)) (node (lf 9445872513900345131196) (lf 78071231610894) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1581201) (lf 963869287243235380) (lf 1581201) (lf 1581201)) (node (lf 175926223011896) (lf 8264961092519480180776) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990851) (lf 15973179502) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 747687701855387684) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3318163) (lf 114362363281476) (lf 1597579)) (node (lf 15772000427) (lf 1144031966183538774) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 7896071250339426730030) (lf 1925323) (lf 1925323)) (node (lf 1648386740300103782) (lf 8707601867903835865096) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 110512261177481) (lf 1134986279256350736) (lf 1153030369411907652) (lf 110512261177481)) (node (lf 93091568025198314593222676) (lf 9371765723749927010320) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610133) (lf 7896107289032050409536) (lf 64327403610133) (lf 64327403610133)) (node (lf 8523800691) (lf 134149814779916) (lf 8523800691) (lf 8523800691))) (node (node (lf 12013723795) (lf 864785690750451747) (lf 12013723795) (lf 12013723795)) (node (lf 1466539) (lf 1135007169977434142) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 137998641856532) (lf 1728667) (lf 1728667)) (node (lf 9445881521099197104318) (lf 9932570644) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 55528894308389) (lf 963870381587324982) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377215173) (lf 9298122875837170237480) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 8255111224) (lf 15638241477) (lf 15638241477)) (node (lf 3375405) (lf 134151425392676) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 17181573200) (lf 13221568645)) (node (lf 130303739125901) (lf 900799095143383056) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966988999) (lf 9298167915131978907694) (lf 14966988999) (lf 14966988999)) (node (lf 16040911023) (lf 936823494652919816) (lf 16040911023) (lf 16040911023))) (node (node (lf 3020038157) (lf 98960543219742) (lf 8560226107782356140102) (lf 3020038157)) (node (lf 31339772698647) (lf 9298122862643030704144) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 9371900862525073948744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050110474928310) (lf 1153030365653811212) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 117110136283269) (lf 1144008874291871788) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107757) (lf 1144030862041055262) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 16845668388) (lf 1843423) (lf 1843423)) (node (lf 3260675) (lf 6125057705276382412822) (lf 3260675) (lf 3260675))) (node (node (lf 8412490009117514285188) (lf 963875879145439267) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 7822230229749414133804) (lf 13490512007) (lf 13490512007)) (node (lf 7986798663) (lf 1130537660042870852) (lf 7986798663) (lf 7986798663)) (node (lf 3277113) (lf 8560181053094384680996) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 936856480001851448) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 6641602564839673528336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978771065127054) (lf 7896107282434980642868) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 140753462165712) (lf 1044909887320686600) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 25840603750407) (lf 138549404860446) (lf 1153049061915164752) (lf 25840603750407)) (node (lf 1107989974220161174) (lf 783720896249823262) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 999917328870719638) (lf 16845438984) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1040507) (lf 738668407972724750) (lf 1040507) (lf 1040507))) (node (node (lf 1237141) (lf 1008901980485607470) (lf 1237141) (lf 1237141)) (node (lf 4228243487) (lf 6715398561528040243240) (lf 4228243487) (lf 4228243487)) (node (lf 17248821457) (lf 1130538757541249062) (lf 17248821457) (lf 17248821457)) (node (lf 3244303) (lf 82469278122006) (lf 3244303) (lf 3244303))) (node (node (lf 6715398561535624495238) (lf 954873085252239432) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166964745) (lf 9298023798844391161900) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047028777) (lf 138002668650576) (lf 7047028777) (lf 7047028777)) (node (lf 3227973) (lf 17181229094) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 1153049059096592422) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 1135023662652096579) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 7896017207143898185774) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389500973) (lf 630578718380752904) (lf 8389500973) (lf 8389500973))) (node (node (lf 9740205152083120300038) (lf 864770297789153296) (lf 1099005860212703288) (lf 9740205152083120300038)) (node (lf 16308936883) (lf 7379508356586416799760) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 8265042165009354391606) (lf 14430150867) (lf 14430150867)) (node (lf 134706483601589) (lf 8707601870102859120652) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9731956877) (lf 1008898681950724136) (lf 9731956877) (lf 9731956877)) (node (lf 417835) (lf 864790088797028382) (lf 417835) (lf 417835)) (node (lf 1558312547588390986) (lf 1130537656284774412) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 2089087) (lf 1098956382189322254) (lf 2089087) (lf 2089087))) (node (node (lf 15033958544) (lf 1008905279020490804) (lf 15033958544) (lf 15033958544)) (node (lf 565315) (lf 8265006128515753967656) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 16510050422) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 8707610890496253411364) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3490145) (lf 134153572876356) (lf 872488965)) (node (lf 8633859947400709554314) (lf 1135030264486920288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7315480645) (lf 7822320302841473335342) (lf 7315480645) (lf 7315480645)) (node (lf 1958123) (lf 8707610875103090622472) (lf 1958123) (lf 1958123))) (node (node (lf 1006739467) (lf 1144003925214478352) (lf 9002947964452679057476) (lf 1006739467)) (node (lf 103915996881045) (lf 9298023783451228373008) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308436063486623764) (lf 7896161332227578953792) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826975031351) (lf 936825693676175372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3556941843) (lf 900827139401121836) (lf 3556941843) (lf 3556941843)) (node (lf 2056363) (lf 963875879145439262) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1130537656821645332) (lf 15101305045) (lf 15101305045)) (node (lf 141304359002305) (lf 81369766494228) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88255274414891845003001860) (lf 1008913531129298998) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 954873085387358340) (lf 9372080988917983051816) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676901) (lf 138005219033144) (lf 15906676901) (lf 15906676901)) (node (lf 3506479) (lf 891802890870915108) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 16375513176) (lf 11074183301)) (node (lf 846771849111306380) (lf 1134986279256309776) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040730767) (lf 7379517383576880857140) (lf 16040730767) (lf 16040730767)) (node (lf 16040960209) (lf 7305793433487435923464) (lf 16040960209) (lf 16040960209))) (node (node (lf 95117487743115) (lf 105564055535646) (lf 1044943972181147718) (lf 95117487743115)) (node (lf 65424633258007) (lf 9372080975723843518480) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106488855) (lf 9371954905720602493000) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913337) (lf 1153035863212032012) (lf 7986913337) (lf 7986913337))) (node (node (lf 47830836371475) (lf 810743601377476654) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980123837) (lf 1135030259721961502) (lf 16980123837) (lf 16980123837)) (node (lf 2089183) (lf 11141341222) (lf 2089183) (lf 2089183)) (node (lf 3416479) (lf 738672808166719510) (lf 3416479) (lf 3416479))) (node (node (lf 30239724216359) (lf 1008911880586788928) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430036103) (lf 9371756731943835041836) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 936857584546742342) (lf 16577798375) (lf 16577798375)) (node (lf 3506491) (lf 9003056033251550101540) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3539327) (lf 140750642249784) (lf 10134560903)) (node (lf 131404458746023) (lf 7822194185559232315408) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436416017) (lf 7896161325630509187124) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 78074720927756) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 139646432993310) (lf 1108013059601662040) (lf 9731956875)) (node (lf 35737953558581) (lf 900814488306286622) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 936833943771676680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 91268994875406) (lf 2056427) (lf 2056427))) (node (node (lf 10067542152) (lf 1135014320159031342) (lf 10067542152) (lf 10067542152)) (node (lf 12953575599) (lf 8264925063722461151272) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 13154607172) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 882787996242837526) (lf 3178773) (lf 3178773))) (node (node (lf 8486322024707295297670) (lf 1008916280780783688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 8265042159511796252716) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 1130537660848177232) (lf 15638241481) (lf 15638241481)) (node (lf 3211591) (lf 1044926379994841126) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 720952) (lf 1335429)) (node (lf 1044928033423917192) (lf 1008923970718318659) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 7084369475098456277038) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484325) (lf 630578720528236552) (lf 16980484325) (lf 16980484325))) (node (node (lf 11342520455) (lf 954842291477438480) (lf 1108019656671526968) (lf 11342520455)) (node (lf 8929043885775664726162) (lf 9297969740255699828752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 9298113876334496874550) (lf 14430134419) (lf 14430134419)) (node (lf 134705544077493) (lf 7231871351402665394188) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114908697043081) (lf 1144006675268616232) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548467) (lf 1008905279020367902) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 85221681070094) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 675621313871790100) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 352291) (lf 1144013272338382900) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 8265042157312772997160) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 2097403) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 11006312484) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 127556637229126) (lf 1409392645)) (node (lf 11068316684945203691532) (lf 1144052852273938499) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436383245) (lf 9371846805035894243374) (lf 5436383245) (lf 5436383245)) (node (lf 16040911023) (lf 108860778528776) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 107213658325022) (lf 1098986069003272260) (lf 11476787339)) (node (lf 1098981675319574692) (lf 8265042144118633463824) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 117112149942421) (lf 8265105220901695832128) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310323415) (lf 7674728317161321299980) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5704687637) (lf 1008900885470511148) (lf 5704687637) (lf 5704687637)) (node (lf 4362575925) (lf 954873077803057182) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 16845553686) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 1153029266679037972) (lf 17249050817) (lf 17249050817))) (node (node (lf 99517145063557) (lf 1144014369366499382) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 7379481350381815316524) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 936856485035114564) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375413) (lf 1071946878650089508) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3375485) (lf 135255500439656) (lf 1105927)) (node (lf 8707709974640019669132) (lf 6715371526736136437776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845511) (lf 9297978767246163886132) (lf 16040845511) (lf 16040845511)) (node (lf 17248919785) (lf 1153029265873731592) (lf 17248919785) (lf 17248919785))) (node (node (lf 774698310208405636) (lf 109964249595934) (lf 1153049061244076102) (lf 774698310208405636)) (node (lf 93696104730989123407855638) (lf 819747494782369822) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 9298167936022699835476) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852597337) (lf 140746884317196) (lf 7852597337) (lf 7852597337))) (node (node (lf 10256777044238822162438) (lf 864786796906020910) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564735) (lf 7084324435803647606824) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 882796796832153638) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 91269531746326) (lf 3547567) (lf 3547567))) (node (node (lf 100617059377319) (lf 1135012670153392192) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453701) (lf 7896026213243641315372) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 138001997561926) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 11140530214) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 107212047630352) (lf 140750776483896) (lf 11208351879)) (node (lf 1071952929991475342) (lf 9371720687753653223440) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206729) (lf 9298122882434240004148) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 7674512144379207122956) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 783718705078321192) (lf 140753863868504) (lf 11745222791)) (node (lf 4362543159) (lf 1135001672419213342) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348809) (lf 1130531058946473992) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436586065756220) (lf 108861181181966) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 19059408916) (lf 864790095440904244) (lf 19059408916) (lf 19059408916)) (node (lf 17114325167) (lf 7084360464600666636328) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 13959913552) (lf 1876131) (lf 1876131)) (node (lf 3211543) (lf 891795195497594902) (lf 3211543) (lf 3211543))) (node (node (lf 57727112241189) (lf 1144024264971190339) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333810761) (lf 8265096202707324796972) (lf 57730333810761) (lf 57730333810761)) (node (lf 1049465172316979368) (lf 138004279394392) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342663) (lf 7674728331454972461094) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 16375513144) (lf 1335431)) (node (lf 1400875) (lf 1135024762163740739) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 9297978763947629002798) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135037413930598572) (lf 78074452492296) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11342520453) (lf 963877532305375248) (lf 891820484265033796) (lf 11342520453)) (node (lf 64325255864341) (lf 7822239221555506102288) (lf 64325255864341) (lf 64325255864341)) (node (lf 46734814781461) (lf 9298167919530025418806) (lf 46734814781461) (lf 46734814781461)) (node (lf 1103514964915290292) (lf 108861046964236) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1543675923) (lf 878297596391964716) (lf 1543675923) (lf 1543675923)) (node (lf 1564851) (lf 900819985864507422) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 747682760227078164) (lf 2056415) (lf 2056415)) (node (lf 140204310388927) (lf 738671708655091732) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1400995) (lf 864791188510081078) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 8265096200508301541416) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 138001997414456) (lf 7852564517) (lf 7852564517)) (node (lf 3260711) (lf 11006574628) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 129756331606096) (lf 4630814725)) (node (lf 90673421238057828838834188) (lf 783705503086919696) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1495254454881517580) (lf 9371900848231422787630) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 17114718443) (lf 130851011411976) (lf 17114718443) (lf 17114718443))) (node (node (lf 3020005387) (lf 95662008287262) (lf 9003056050843736145988) (lf 3020005387)) (node (lf 1098981675319459988) (lf 8265096187314162008080) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1098999269653364932) (lf 9371954901322555981888) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144050111280365782) (lf 1153029266142167052) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 117110136283283) (lf 1135001675037114412) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074925) (lf 1144024264971190302) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 137998776336406) (lf 8523604055) (lf 8523604055)) (node (lf 3162371) (lf 1044916484390453268) (lf 3162371) (lf 3162371))) (node (node (lf 125905692565637) (lf 900827140743299136) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 9297942734051098345516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 138001863344196) (lf 7047274535) (lf 7047274535)) (node (lf 3522869) (lf 7305793448880598712356) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764803079) (lf 3473789) (lf 17181818990) (lf 4764803079)) (node (lf 61026049810471) (lf 7895963147455695224848) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978771065159878) (lf 8265006135112823734324) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1153052362330144976) (lf 1153030365385375752) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1171471) (lf 117660831105054) (lf 1107999865461997648) (lf 1171471)) (node (lf 135802505322663) (lf 963862685005709342) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 9371954913417183887446) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693418338862825528) (lf 6051207674188580175886) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14429642887) (lf 963865983540641827) (lf 14429642887) (lf 14429642887)) (node (lf 8523358271) (lf 8264916056523206393896) (lf 8523358271) (lf 8523358271)) (node (lf 15101321425) (lf 91269867700262) (lf 15101321425) (lf 15101321425)) (node (lf 3260681) (lf 10067050518) (lf 3260681) (lf 3260681))) (node (node (lf 127005875314855) (lf 1144019866924638272) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852103) (lf 7379562415175108132908) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 140750777180230) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 127554489745446) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 774698305241579536) (lf 1098992666072973368) (lf 13356032135)) (node (lf 1466419) (lf 7379481334988652527632) (lf 1466419) (lf 1466419)) (node (lf 1712273) (lf 9372080995515052818484) (lf 1712273) (lf 1712273)) (node (lf 68727329415221) (lf 675616915825278988) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 44531361898509) (lf 864783491928686632) (lf 1153056760912593012) (lf 44531361898509)) (node (lf 3825639465) (lf 864786790262095902) (lf 3825639465) (lf 3825639465)) (node (lf 6510288981) (lf 10403020812) (lf 6510288981) (lf 6510288981)) (node (lf 141304224719037) (lf 129751902421006) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1288081172555022350) (lf 900818886352986164) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1441187619047702584) (lf 9297969753449839362088) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 15570526312) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 1062931982679998486) (lf 3391773) (lf 3391773))) (node (node (lf 31338833158153) (lf 963886874261880899) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877828) (lf 9298122878036193493036) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726059) (lf 17181139032) (lf 15906726059) (lf 15906726059)) (node (lf 3440973) (lf 1153030367398641702) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548871) (lf 3391829) (lf 8707908129171172032550) (lf 548871)) (node (lf 10920940896786378440740) (lf 1008922877850550356) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128106595147973) (lf 6715425586424339398702) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501035) (lf 1130537662727225452) (lf 8389501035) (lf 8389501035))) (node (node (lf 9740205138888510980100) (lf 819744752043212816) (lf 135247849783352) (lf 9740205138888510980100)) (node (lf 92487031301390908245950482) (lf 9371729694952907980816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 9298023804341949300790) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 7305649320498383061004) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1225023080250851336) (lf 963862690173468712) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 499755) (lf 1135002771930857502) (lf 499755) (lf 499755)) (node (lf 778315) (lf 936833944040112140) (lf 778315) (lf 778315)) (node (lf 9445872513900345000124) (lf 1044913185855307790) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1843345) (lf 963869282075697204) (lf 1843345) (lf 1843345)) (node (lf 17248559295) (lf 9297978760649094119464) (lf 17248559295) (lf 17248559295)) (node (lf 1990819) (lf 16846274670) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 7231871364596804927524) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3375457) (lf 13154058308) (lf 1335443)) (node (lf 11745452171) (lf 1135030259721961507) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 8265006131814288850990) (lf 1663115) (lf 1663115)) (node (lf 1648378493627318318) (lf 91268592222216) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 13490266249) (lf 1134996725959720976) (lf 936856480538820676) (lf 13490266249)) (node (lf 99517816152213) (lf 7379562399781945344016) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 8265042170506912530496) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800663) (lf 135249326424076) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 14161207443) (lf 14161207443)) (node (lf 1466523) (lf 1144014369366392862) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 1130511268542185492) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 134150351650836) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 29140078338053) (lf 963877534855512118) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111478853765) (lf 9371909852132142661672) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 16845045816) (lf 15638241445) (lf 15638241445)) (node (lf 3391789) (lf 135250937036836) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 15570108504) (lf 10000375941)) (node (lf 103915460010125) (lf 954842291477135376) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730823) (lf 9371954891426951331886) (lf 16040730823) (lf 16040730823)) (node (lf 17114718383) (lf 74772696727560) (lf 17114718383) (lf 17114718383))) (node (node (lf 3020005381) (lf 100066497314846) (lf 9002947965552190685254) (lf 3020005381)) (node (lf 65424767508519) (lf 9371909838938003128336) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653250196) (lf 9298122893429356281928) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9372058511608756486326) (lf 936825694213242892) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 954862087049461892) (lf 1144008871808360492) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1024061) (lf 1008923970718318622) (lf 1024061) (lf 1024061)) (node (lf 17114603743) (lf 90168208326692) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 90170020102166) (lf 3293443) (lf 3293443))) (node (node (lf 8412526037914533249156) (lf 963875879145463872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 7896017206044386557996) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 1130538759554515012) (lf 7986798631) (lf 7986798631)) (node (lf 3359035) (lf 1044925280483475492) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 107758045659192) (lf 4764917767)) (node (lf 96218744414351) (lf 6715389541134645952528) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770662473870) (lf 8265042163909842763828) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140753327947984) (lf 140746615881736) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 9961376916589078724614) (lf 138546787147806) (lf 9076897076931306881104) (lf 9961376916589078724614)) (node (lf 1107986125593821334) (lf 810742494416699422) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568553951382) (lf 137997836550152) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072827) (lf 7231862345302922264590) (lf 2072827) (lf 2072827))) (node (node (lf 10134659209) (lf 1008913530592428078) (lf 10134659209) (lf 10134659209)) (node (lf 8523341871) (lf 7379481348182792060968) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942032) (lf 1269816) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408145) (lf 1044917583901818902) (lf 3408145) (lf 3408145))) (node (node (lf 8486322024707362447522) (lf 963880277192015939) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259986953) (lf 9371810775139363586092) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 1044949473161969744) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293509) (lf 891803990382542886) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 13153894456) (lf 1106053)) (node (lf 128104447385737) (lf 1135023667417153620) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 8264952088618760306734) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980484331) (lf 7231754255613330292744) (lf 16980484331) (lf 16980484331))) (node (node (lf 9740205152083120300036) (lf 878307490117713936) (lf 1108013059601662008) (lf 9740205152083120300036)) (node (lf 12282388627) (lf 7822230214356251344912) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 9298059833138968330294) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461525) (lf 9076536751577721241612) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731956873) (lf 1008913530189774888) (lf 9731956873) (lf 9731956873)) (node (lf 1007667) (lf 900818886352863262) (lf 1007667) (lf 1007667)) (node (lf 1827037) (lf 140747891376140) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 140747018534926) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1335331) (lf 1008913530995081268) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 9371810772940340330536) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 16509788278) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 9002758795676143108132) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 17181474884) (lf 1409359877)) (node (lf 1417261) (lf 1144037459110920259) (lf 1417261) (lf 1417261)) (node (lf 5033730061) (lf 7896107279136445759534) (lf 5033730061) (lf 5033730061)) (node (lf 16040943791) (lf 1153012773199069192) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 1143993478645571600) (lf 1153035866970128452) (lf 9597722763)) (node (lf 134702859460773) (lf 9371810759746200797200) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308434414017740820) (lf 8265096213702441074752) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140204310421719) (lf 1062926485121597452) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5704425491) (lf 954857684640227372) (lf 5704425491) (lf 5704425491)) (node (lf 2056347) (lf 1008911876090232862) (lf 2056347) (lf 2056347)) (node (lf 16980386013) (lf 1130538756333289492) (lf 16980386013) (lf 16980386013)) (node (lf 17249067233) (lf 1044916484390191124) (lf 17249067233) (lf 17249067233))) (node (node (lf 99517413531813) (lf 1135007172595253302) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 6641611587432091074604) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 891820488761327684) (lf 16443547845) (lf 16443547845)) (node (lf 3195187) (lf 90165859516452) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 16509747288) (lf 13221666949)) (node (lf 1062952877763674276) (lf 1143993478645268496) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040681671) (lf 7822239241346715402292) (lf 16040681671) (lf 16040681671)) (node (lf 17248936169) (lf 7674728314962298044424) (lf 17248936169) (lf 17248936169))) (node (node (lf 95117487743109) (lf 105557613084702) (lf 1098987168514900038) (lf 95117487743109)) (node (lf 65424633159703) (lf 774711497837576222) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 9372081006510169096264) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986815065) (lf 1044912086343942156) (lf 7986815065) (lf 7986815065))) (node (node (lf 47832447049751) (lf 819750793317302307) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 1144037459110920222) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 16845684774) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 8560027923010472411158) (lf 3449251) (lf 3449251))) (node (node (lf 88859811084653856798556166) (lf 1008911876090257472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503777927) (lf 7084369473998944649260) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 1130517868967493702) (lf 15638257863) (lf 15638257863)) (node (lf 3522875) (lf 9076843009546522525732) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 98966985793588) (lf 108857557303352) (lf 11208302727)) (node (lf 131403384938639) (lf 7895981161854204739600) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223377) (lf 8265096207105371308084) (lf 6510223377) (lf 6510223377)) (node (lf 16443662547) (lf 639588116658765836) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956871) (lf 139651063988254) (lf 140753058463832) (lf 9731956871)) (node (lf 31339772813353) (lf 954857684640038942) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 85221278679048) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 1153012773601722382) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 1144009973803499566) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 9297942731852075089960) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 16845930564) (lf 1925349) (lf 1925349)) (node (lf 3195157) (lf 9076680872263355498518) (lf 3195157) (lf 3195157))) (node (node (lf 1384489) (lf 1135017068199903304) (lf 1384489) (lf 1384489)) (node (lf 57730333745221) (lf 9298059827641410191404) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241449) (lf 1130538760359821392) (lf 15638241449) (lf 15638241449)) (node (lf 3227975) (lf 1062940778772758566) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 15570108472) (lf 1597573)) (node (lf 1044928033423917192) (lf 1008923977362178134) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 7822239238048180518958) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676909) (lf 8559919828922833928200) (lf 15906676909) (lf 15906676909))) (node (node (lf 13490004103) (lf 954870333050617872) (lf 140753863868472) (lf 13490004103)) (node (lf 1482805) (lf 9371756716550672252944) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 9371900852629469298742) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980628) (lf 7674593209172499939340) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14026940557) (lf 1144006672785104936) (lf 14026940557) (lf 14026940557)) (node (lf 1548459) (lf 1135006070465789982) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1130512367651176462) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 6125057704176870785044) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 417827) (lf 1144013269854871604) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 9298059825442386935848) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 107762541953080) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 107763145932836) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 129755660517446) (lf 2483134469)) (node (lf 11068532865973856059428) (lf 1144052856904466556) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7315529741) (lf 7896161322331974303790) (lf 7315529741) (lf 7315529741)) (node (lf 2089199) (lf 114358336749576) (lf 2089199) (lf 2089199))) (node (node (lf 13624270987) (lf 94568939094046) (lf 1107993268392230980) (lf 13624270987)) (node (lf 1098981675319574676) (lf 9298059812248247402512) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 134705007206597) (lf 9298122889031309770816) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310323383) (lf 882782498684698636) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10182981059645083369476) (lf 1008900880973979692) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362575917) (lf 963880277192015902) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 85222217941014) (lf 6510338135) (lf 6510338135)) (node (lf 141304224555201) (lf 891794095985967124) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 125906229469349) (lf 1144021519950659638) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736550504451858498) (lf 7822203208151649861676) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892455) (lf 1130517868833275972) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 1098968476816965668) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006706695) (lf 3391869) (lf 17181769832) (lf 1006706695)) (node (lf 1062952877763625100) (lf 7084306408210998558736) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966907023) (lf 7379562419573154644020) (lf 14966907023) (lf 14966907023)) (node (lf 15906709713) (lf 7674737322161552801800) (lf 15906709713) (lf 15906709713))) (node (node (lf 94567664820362) (lf 116559171977246) (lf 1044949469739286608) (lf 94567664820362)) (node (lf 100617327796375) (lf 864783491727163422) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 9371954912317672259668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597305) (lf 9003083041655174840332) (lf 7852597305) (lf 7852597305))) (node (node (lf 12282159251) (lf 864786790463569966) (lf 12282159251) (lf 12282159251)) (node (lf 4362592311) (lf 7379472340983537303592) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818520) (lf 1130511269750145062) (lf 193520556818520) (lf 193520556818520)) (node (lf 3383707) (lf 747680007421476886) (lf 3383707) (lf 3383707))) (node (node (lf 96218610196615) (lf 1135012667535679552) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964805) (lf 8264961094718503436332) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 1044943975603830854) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 108862791794726) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 756694357259911184) (lf 114355115524152) (lf 13355835527)) (node (lf 1071961176664260750) (lf 6641611572038928285712) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712329) (lf 9371909858729212428340) (lf 1712329) (lf 1712329)) (node (lf 16309182643) (lf 6051207673089068548108) (lf 16309182643) (lf 16309182643))) (node (node (lf 783705509597364358) (lf 819747502097350696) (lf 9076897090125446414440) (lf 783705509597364358)) (node (lf 3825655849) (lf 1144008871808172062) (lf 3825655849) (lf 3825655849)) (node (lf 6510288983) (lf 1130538755527983112) (lf 6510288983) (lf 6510288983)) (node (lf 1711436586065690684) (lf 114358739402766) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 19059408908) (lf 864790088998453300) (lf 19059408908) (lf 19059408908)) (node (lf 1144019871287656622) (lf 7379508369780556333096) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925351) (lf 16846028880) (lf 1925351) (lf 1925351)) (node (lf 3227927) (lf 936831191771381782) (lf 3227927) (lf 3227927))) (node (node (lf 31338833174537) (lf 1144024269602144328) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852041) (lf 9298113870836938735660) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 138004547862616) (lf 7449976939) (lf 7449976939)) (node (lf 3375433) (lf 1153029267886997542) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 16509747256) (lf 1597575)) (node (lf 3154485291) (lf 1135024766928781398) (lf 3154485291) (lf 3154485291)) (node (lf 1044945627757707400) (lf 9371765740242601426990) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 639585917635510280) (lf 1957999) (lf 1957999))) (node (node (lf 13490004101) (lf 1008885487810928656) (lf 8560181070686570725444) (lf 13490004101)) (node (lf 64324987297813) (lf 7896026197850478526480) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 9371954895824997842998) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298262528114529304756) (lf 114358605185036) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3422740499) (lf 810742494416699427) (lf 3422740499) (lf 3422740499)) (node (lf 1564843) (lf 954863182198259742) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1130494775867523092) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106334) (lf 747678907909849108) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1466531) (lf 900819985864613942) (lf 1466531) (lf 1466531)) (node (lf 5704851525) (lf 9298113868637915480104) (lf 5704851525) (lf 5704851525)) (node (lf 6778560549) (lf 114359611818040) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 127554355527716) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 130855843250256) (lf 9463472261)) (node (lf 11068532865973856010252) (lf 810727101253795856) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1495254455284170764) (lf 8265105211006091182126) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 16040943791) (lf 134149546344456) (lf 16040943791) (lf 16040943791))) (node (node (lf 106507) (lf 107214061027358) (lf 1153049061109858372) (lf 106507)) (node (lf 1499191) (lf 9298113855443775946768) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 9372081002112122585152) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1144050111280365750) (lf 7674737324360576057356) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12147925125) (lf 1135001672419401772) (lf 12147925125) (lf 12147925125)) (node (lf 499765) (lf 963886874261880862) (lf 499765) (lf 499765)) (node (lf 6376054815) (lf 1107970730551590934) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 1098959680724205588) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436549) (lf 954868685058244672) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504384708614) (lf 9371729710346070769708) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986864231) (lf 1044942876092203076) (lf 7986864231) (lf 7986864231)) (node (lf 3359031) (lf 882795692824231972) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543626759) (lf 3506557) (lf 17181868148) (lf 1543626759)) (node (lf 61026049810447) (lf 9297915697060171284496) (lf 61026049810447) (lf 61026049810447)) (node (lf 999913480043151502) (lf 9298023803242437673012) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 140753462198504) (lf 936823495189987336) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 17043571204107) (lf 123156241842206) (lf 140751447720016) (lf 17043571204107)) (node (lf 135801968320663) (lf 1008898681950502942) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068439) (lf 9372081014206750490710) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693418338057388088) (lf 82472901722126) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 14429905047) (lf 963877534318641198) (lf 14429905047) (lf 14429905047)) (node (lf 4228309039) (lf 9297933724652820332584) (lf 4228309039) (lf 4228309039)) (node (lf 17248821471) (lf 137999850078246) (lf 17248821471) (lf 17248821471)) (node (lf 3293449) (lf 130851950936086) (lf 3293449) (lf 3293449))) (node (node (lf 100617059360903) (lf 1144021520621748288) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 7822284272944942678060) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 140750776918086) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 130853024677926) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 878296495001272336) (lf 1107999865461932088) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 7822203192758487072784) (lf 3691421747) (lf 3691421747)) (node (lf 15101206729) (lf 7379562420672666271798) (lf 15101206729) (lf 15101206729)) (node (lf 8389566549) (lf 6125057699778824273932) (lf 8389566549) (lf 8389566549))) (node (node (lf 44531361898505) (lf 878307491728326696) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362543145) (lf 900815587817930782) (lf 4362543145) (lf 4362543145)) (node (lf 5973385289) (lf 16845471756) (lf 5973385289) (lf 5973385289)) (node (lf 141304224653533) (lf 135249460641806) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1288081174635470870) (lf 900827139937992756) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1441187619047702584) (lf 9371756729744811786280) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 16846225512) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 1098960780235833366) (lf 3440925) (lf 3440925))) (node (node (lf 57728185999397) (lf 963886881576763476) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135164195684672269221896) (lf 9371909854331165917228) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 17180876888) (lf 16040943819) (lf 16040943819)) (node (lf 3457357) (lf 8560226090190170095654) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548875) (lf 3424597) (lf 8781695105466144456742) (lf 548875)) (node (lf 92919941079177) (lf 1135023662652096547) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 7084360467899201519662) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389501029) (lf 1130538762775740532) (lf 8389501029) (lf 8389501029))) (node (node (lf 79791760605864921497911300) (lf 819734301515366416) (lf 17180590136) (lf 79791760605864921497911300)) (node (lf 12282405043) (lf 6715425569931664982032) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 9371810780636921724982) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 738667310608580620) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1225023080250834952) (lf 963877533915988008) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1007677) (lf 1144009971319816222) (lf 1007677) (lf 1007677)) (node (lf 1007711) (lf 1130517865075179532) (lf 1007711) (lf 1007711)) (node (lf 9445872513899808129212) (lf 140747018272782) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1843393) (lf 1008905279020367907) (lf 1843393) (lf 1843393)) (node (lf 17248559293) (lf 9371765736944066543656) (lf 17248559293) (lf 17248559293)) (node (lf 8929278100447367282850) (lf 16375832692) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 747687704002871332) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 127556503011396) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 1135030262339436640) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 9298023799943902789678) (lf 15772246155) (lf 15772246155)) (node (lf 1648386740300070958) (lf 7231871349203642138632) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 7379454313395251101828) (lf 1134986279256612880) (lf 8560226106682844512324) (lf 7379454313395251101828)) (node (lf 134702322573477) (lf 7822284257551779889168) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308436063486623812) (lf 9298059838636526469184) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800631) (lf 17181016076) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 900814488306286627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056371) (lf 900825483422728222) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 137998642118676) (lf 1663131) (lf 1663131)) (node (lf 17249067261) (lf 17181081620) (lf 17249067261) (lf 17249067261))) (node (node (lf 55528894341157) (lf 1008906378532012067) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 9298167911833444024360) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 138004279394360) (lf 16443613413) (lf 16443613413)) (node (lf 3457325) (lf 17181212708) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 15838576728) (lf 11074117765)) (node (lf 130304812884133) (lf 963849490866094096) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027382927) (lf 9372080992216517935150) (lf 14027382927) (lf 14027382927)) (node (lf 16040960233) (lf 1062924286098341896) (lf 16040960233) (lf 16040960233))) (node (node (lf 106501) (lf 100060054863902) (lf 9076734941847163109446) (lf 106501)) (node (lf 65424767508503) (lf 9298167898639304491024) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 9371909869724328706120) (lf 1761367) (lf 1761367)) (node (lf 7986913385) (lf 8560226075896518934540) (lf 7986913385) (lf 7986913385))) (node (node (lf 1237015) (lf 1144021519279570988) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 1135024762163740702) (lf 12953559221) (lf 12953559221)) (node (lf 1827031) (lf 137999715598372) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 738672806019235862) (lf 3326211) (lf 3326211))) (node (node (lf 8412526040113556504708) (lf 963877535526600768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 8264952087519248678956) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 140750642962500) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 1107975676206186532) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 1062957271447273528) (lf 4765048839)) (node (lf 131403384971431) (lf 7084324422609508073488) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 9298059832039456702516) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 1153049057083326472) (lf 7986913395) (lf 7986913395))) (node (node (lf 9961448974183116652550) (lf 138551552344094) (lf 1153055658985029712) (lf 9961448974183116652550)) (node (lf 1107989974220062870) (lf 819749693805658142) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1108003719927611542) (lf 1130511267736879112) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089211) (lf 7305649321597894688782) (lf 2089211) (lf 2089211))) (node (node (lf 1237129) (lf 1135002774548742190) (lf 1237129) (lf 1237129)) (node (lf 8523341855) (lf 7822203205952626606120) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 1007672) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 1098960780235571222) (lf 3457297) (lf 3457297))) (node (node (lf 8486285992611741450374) (lf 963880284506996808) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852101) (lf 7822320301741961707564) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257865) (lf 1130531063778312272) (lf 15638257865) (lf 15638257865)) (node (lf 3342661) (lf 936839987327336486) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 13288128568) (lf 1138821)) (node (lf 92919873962120) (lf 1144030862041055299) (lf 92919873962120) (lf 92919873962120)) (node (lf 128107132035269) (lf 9297969756748374245422) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726061) (lf 7305541231908302716936) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731907719) (lf 900799095143686160) (lf 140753058463800) (lf 9731907719)) (node (lf 16308953267) (lf 7896017190651223769104) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 9371846809433940754486) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461493) (lf 1153011673955860492) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14026940559) (lf 1134999476013858856) (lf 14026940559) (lf 14026940559)) (node (lf 11585104751533025017898) (lf 954862082686615582) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810643) (lf 747682759824424974) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529086) (lf 9003056021156922195982) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 303139) (lf 1135006073083625524) (lf 303139) (lf 303139)) (node (lf 614467) (lf 7822320299542938452008) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 16846340214) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 9076545771971115532324) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 114362497499206) (lf 2483101701)) (node (lf 24741897609229) (lf 1144037463741677664) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315480589) (lf 8265042160611307880494) (lf 7315480589) (lf 7315480589)) (node (lf 17114718439) (lf 9127264264) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476770955) (lf 1144021517400522768) (lf 1044942872669519940) (lf 11476770955)) (node (lf 134702322458773) (lf 7822320286348798918672) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308436063486509076) (lf 9298113881832055013440) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 140204310421687) (lf 1107962482066391052) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3556941829) (lf 963864889196724268) (lf 3556941829) (lf 3556941829)) (node (lf 9224227824150015983770) (lf 1135012667535654942) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 1130494776001740822) (lf 16980353237) (lf 16980353237)) (node (lf 17249067201) (lf 1098959680723943444) (lf 17249067201) (lf 17249067201))) (node (node (lf 95119098552453) (lf 1135007169977540662) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 6715398563727063498796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 891820486613844036) (lf 16443547813) (lf 16443547813)) (node (lf 3277107) (lf 1044925280483213348) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 2097240) (lf 13221798021)) (node (lf 1062944631225090188) (lf 6346436645261274316816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13624729743) (lf 7896026217641687826484) (lf 13624729743) (lf 13624729743)) (node (lf 16040927441) (lf 882780299661443080) (lf 16040927441) (lf 16040927441))) (node (node (lf 774698310208405636) (lf 107215269134366) (lf 140750776631366) (lf 774698310208405636)) (node (lf 93694038668630720082395158) (lf 783718697226534942) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 8265105231896812109908) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815033) (lf 1062926485121859596) (lf 7986815033) (lf 7986815033))) (node (node (lf 10256632915856606773254) (lf 819750800632234030) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16980091061) (lf 1144052852273938462) (lf 16980091061) (lf 16980091061)) (node (lf 53332690018385) (lf 91269867438118) (lf 53332690018385) (lf 53332690018385)) (node (lf 3482023) (lf 9076536757075279380502) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120682653817520134) (lf 1008913531800387648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 7379517379178834346028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 108862053744710) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 1153049058962374692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 89619861585936) (lf 1044943972181000248) (lf 13355786375)) (node (lf 855780147877691534) (lf 8264916043329066860560) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750363153) (lf 9298113875234985246772) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 6051198665889813790732) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 774711505823563816) (lf 1099008059235991640) (lf 11745239183)) (node (lf 3825655861) (lf 963864884028997662) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603593) (lf 137997836812296) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711436586065756268) (lf 9529917454) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269899) (lf 1144009971319988270) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 9371729708147047514152) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 13288824902) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 1153029266813255702) (lf 3277077) (lf 3277077))) (node (node (lf 31338833174565) (lf 1135017065582231619) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166948361) (lf 9371846803936382615596) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 140754334384208) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260743) (lf 1098969576328593446) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 15838576696) (lf 1138823)) (node (lf 127554691580040) (lf 1135024762163740707) (lf 127554691580040) (lf 127554691580040)) (node (lf 1044949476249747652) (lf 7896026214343152943150) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16980484269) (lf 8707493781512778776584) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731907717) (lf 963849490866135056) (lf 140753998102584) (lf 9731907717)) (node (lf 31339638464533) (lf 7084369458605781860368) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 8265105215404137693238) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980596) (lf 9002758782482003574796) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14026940553) (lf 1144021519011135528) (lf 14026940553) (lf 14026940553)) (node (lf 1548443) (lf 1144013269854748702) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 1130485979774369812) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 90169885884436) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1351843) (lf 864791188308672547) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 9371846801737359360040) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 138001863180344) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 108862657576996) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 13959364688) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 756683904920043536) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7315431437) (lf 8265096203806836424750) (lf 7315431437) (lf 7315431437)) (node (lf 17114718383) (lf 9127526408) (lf 17114718383) (lf 17114718383))) (node (node (lf 7453250302387237781643) (lf 107213926793246) (lf 140750642413636) (lf 7453250302387237781643)) (node (lf 1098977826827436180) (lf 9371846788543219826704) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510330671253) (lf 9371909865326282195008) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310192311) (lf 8560172032700990390284) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12147925139) (lf 1008913530458210348) (lf 12147925139) (lf 12147925139)) (node (lf 532541) (lf 1008916274136809502) (lf 532541) (lf 532541)) (node (lf 8523620447) (lf 137998776074262) (lf 8523620447) (lf 8523620447)) (node (lf 17248821441) (lf 1153030366190682132) (lf 17248821441) (lf 17248821441))) (node (node (lf 99517413499013) (lf 900825483422728227) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664485213765386246) (lf 7895990184446622285868) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449944167) (lf 107762542116932) (lf 7449944167) (lf 7449944167)) (node (lf 3424565) (lf 1107975676205924388) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 3416479) (lf 135255768875116) (lf 1543577607)) (node (lf 1433647) (lf 7379454313390888255504) (lf 1433647) (lf 1433647)) (node (lf 16040648847) (lf 7822284277342989189172) (lf 16040648847) (lf 16040648847)) (node (lf 17248919761) (lf 891787498916200456) (lf 17248919761) (lf 17248919761))) (node (node (lf 94567463469188) (lf 116553870237726) (lf 1062963868517204048) (lf 94567463469188)) (node (lf 135801968418983) (lf 900812289282998302) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 9372081013107238862932) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852466233) (lf 6051198666989325418510) (lf 7852466233) (lf 7852466233))) (node (node (lf 14429642899) (lf 878307492130979886) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 7822194198753371848744) (lf 4362592303) (lf 4362592303)) (node (lf 193520556818512) (lf 891803996086911014) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178761) (lf 8560036930209727168534) (lf 3178761) (lf 3178761))) (node (node (lf 127005338443943) (lf 1144019866924613667) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 9297978762848117375020) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1130531063107223622) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 114360350015526) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 774698303698001936) (lf 1044949469739221048) (lf 11208417415)) (node (lf 1071961176664227982) (lf 6715398548333900709904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027399313) (lf 9298167918430513791028) (lf 14027399313) (lf 14027399313)) (node (lf 9224480056519836713138) (lf 82472767504396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 864783491727163427) (lf 1153055660595642472) (lf 1187857)) (node (lf 35737953542185) (lf 810743593928343582) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973401673) (lf 738675560435449868) (lf 5973401673) (lf 5973401673)) (node (lf 141304224719085) (lf 9530179598) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 156134677839884) (lf 900818886352863267) (lf 156134677839884) (lf 156134677839884)) (node (lf 1581121) (lf 7822230227550390878248) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1269848) (lf 1990887) (lf 1990887)) (node (lf 3277079) (lf 9076734915458884042774) (lf 3277079) (lf 3277079))) (node (node (lf 57728185999399) (lf 963886874261880867) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 9371900847131911159852) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 138005084799064) (lf 16040960235) (lf 16040960235)) (node (lf 3457353) (lf 891803991590617126) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 2097208) (lf 1204363)) (node (lf 11745468587) (lf 1144031964036055126) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747592) (lf 7379562416274619760686) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826438324271) (lf 90169080578056) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11342585993) (lf 1008885487811190800) (lf 9002902928456405270596) (lf 11342585993)) (node (lf 93091568025198314593337380) (lf 8264961079325340647440) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 9372080996614564446262) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041811574325428) (lf 9395961868) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10134659219) (lf 810742501865848876) (lf 10134659219) (lf 10134659219)) (node (lf 1564827) (lf 963870381587218462) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 10403086356) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106302) (lf 8560036929110215540756) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351717) (lf 954863182198366262) (lf 1351717) (lf 1351717)) (node (lf 4899512325) (lf 9371900844932887904296) (lf 4899512325) (lf 4899512325)) (node (lf 15906709733) (lf 138002668585016) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 129753378816036) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 134154378182736) (lf 10000343173)) (node (lf 95119232770189) (lf 819734300642754576) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027415751) (lf 9298122879135705120814) (lf 14027415751) (lf 14027415751)) (node (lf 17114718439) (lf 17180983304) (lf 17114718439) (lf 17114718439))) (node (node (lf 3020038157) (lf 98959536447518) (lf 1153055658179723332) (lf 3020038157)) (node (lf 31339772796967) (lf 9371900831738748370960) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 7896161336625625464904) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1144050111280234678) (lf 891789697939456012) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14295408773) (lf 1135014320024813612) (lf 14295408773) (lf 14295408773)) (node (lf 8389107765) (lf 1008922871206674462) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 1130538756467507222) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 9003056024455457079316) (lf 3219847) (lf 3219847))) (node (node (lf 6641602578041397330052) (lf 954868679756505152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430052551) (lf 7084360466799689891884) (lf 14430052551) (lf 14430052551)) (node (lf 7449927751) (lf 1130531062973005892) (lf 7449927751) (lf 7449927751)) (node (lf 3408183) (lf 8560172045895129923620) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 17181884534) (lf 2617368583)) (node (lf 61026049777679) (lf 9371702673355143708688) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071971074081079438) (lf 9371810779537410097204) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 130857723298000) (lf 8560226073697495678984) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 25840603766799) (lf 123151745310750) (lf 9003056057440805912656) (lf 25840603766799)) (node (lf 855784546461073558) (lf 1134999473395925022) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804116066455) (lf 9372081019704308629600) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693417238545760312) (lf 6125057700878335901710) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118209782145171) (lf 1008901980485435427) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309023) (lf 9371720700947792756776) (lf 4228309023) (lf 4228309023)) (node (lf 15101305041) (lf 1130533259983028262) (lf 15101305041) (lf 15101305041)) (node (lf 3326217) (lf 135249997512726) (lf 3326217) (lf 3326217))) (node (node (lf 127005875364007) (lf 954873083104755784) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 7896071249239915102252) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 140754334302278) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 134151559610406) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 878297594512916496) (lf 140751447654456) (lf 1122313)) (node (lf 3557187603) (lf 7895990169053459496976) (lf 3557187603) (lf 3557187603)) (node (lf 123709085524113) (lf 7822284278442500816950) (lf 123709085524113) (lf 123709085524113)) (node (lf 8389566517) (lf 90169349013516) (lf 8389566517) (lf 8389566517))) (node (node (lf 44531361882121) (lf 900812295390167080) (lf 44531361882121) (lf 44531361882121)) (node (lf 11511056563710617616424) (lf 954858784151683102) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510288969) (lf 85221546852364) (lf 6510288969) (lf 6510288969)) (node (lf 141304224653501) (lf 17181032462) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1288081174635470862) (lf 954862087988478004) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 175926223028284) (lf 7379517376979811090472) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925315) (lf 15838961772) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 9003056025554968707094) (lf 3473693) (lf 3473693))) (node (node (lf 57727112224777) (lf 1008922871206674467) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527523827993837576) (lf 9298167914032467279916) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040943787) (lf 17181925464) (lf 16040943787) (lf 16040943787)) (node (lf 3539277) (lf 8707800042780114944038) (lf 3539277) (lf 3539277)))))))
set_option maxRecDepth 524288 in
private def p40183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe840a987df109e1dc292bc2c3039d495628f84e08b870e4c02483ac8117170c91c81910115494e08d8152a4a315e42bd8026a47348e43f8524f872a167c02484050759493626b8528a497151c2945249808a0342311c05b0b850b5e16b82db065d17163ae85c50c45159e2b391d883d306640f451ed8b9a1014421c5a30be517164118842811b064402c808b8b8a47b2000c08b00020232923c38b00620e82922c66b0dee1a52921c77b0f0d476e113832e8fc3476c3f052418062166291fc1910b8e073a2e1c38d0b8613241dd523d8b5a0eb291dc4e9011148e6411879c8ebf15f434a45998716166424f83a089d31d7c3e787f307710ede1c683b689cf139c28b84e8a46f122c27252358cd616b42c3523389420e82918d22b02a5449e1c99126a45f00c4044522d808a47ca912c2cd244905461c683bb02a248ae15d87eea453208c3ae42e78bae01bc1e742e585ca0c6c17352278d2a0a2c34c52258322488a3b1c8470ec5488e2dd8063039d48860c8811b0586073c0a987778f360aee4208776856f0aec18982b6a43f1b8c29b83670e22487688a817ca437151c1df84e0a2c701ec8b152198a9618d438e517186e645c290bc5130a1a0dc43905215832e011c0df469f86b214e48e146998d3e15bc34c52138dc2030c8e3860b0472484642d87a7908a1e9a907c46308b602d407a520d8b62071a905c4b30a513c3e33586969e1719ac2d686969e130dbc16f47e98fd21b6436a8f0a8fd33c2436b8f0e8353213c3f483b8806b063c01a82310351482633591f8a40f02b407a5205815a034a361c6e70dca1ce235fc6bf0aee1b0a901c19903d717640f5520186d645ca8ffd03f20721b4c81b43b1872614ac1d851fd90d61f3618787dd0f9947ee43387c190961f028fcc5d10e2e1af28fbc24d04aa088406851f58d7a1aec16e84e2a3e702b406851f182de0342829c48d0ced41368269052a3df066c1108026a3b3016c8ec51ed858a073a878c01b0b0d424e2e383b9871a0ee2842d0930daa1b4c8425093a1261b6487851eb871a019c1dd51e9850e0cba8f3c6cb0d9242028f2c1990baa161a8f1c7990ead47862a1845ca3bf01a48e751dda3ba2a4c33e8a8ca3bb19fc3408abca3b721443ac51d9871a0ee404391d78fd2213c3ab486190c2218c4014da99b520a5c69551d5894e2164403c84b100d21562c386e90ce214a2424c35706f51d2e37788550e96209c2aa474d8e9a21221dac38d0769474e42787e8a3a3063c0d446f18dc21bc2377c6e10ddd19b6374866d0a51473e10f80b301e90366348870481ab035400780d8a39b11b408151c3a38615528e5c6e70a921adc39050e186ae43828e4c68d0d0e161a8e3c3430c161bd28e2c55723870dfc8e0c82b105a1f628dfc36d0e4546f626a91bb90221e228dcc555094605ca8dbc4230dd6152c31d8723063a1802383c6e50e0a1c1c33585a70b0d1cfe02683aa8e7b002c39f873ca36b155c38991b3a22620928d8c4df0f2d414e82290150da2414a826d1b120261b3c82651b18db21b3480e51af86e61c928d6c591035146ae1b8871ea35312c425a8528a34f15340c551a58eaa05ea3cbc2dd0f2d468e059826501e94686147832ea33f0e5420485cd079d467614382e0a1c30ce41bf4f059e0a41d483b86cd20f93c1678290d50da24382782c6d90d9e436a781cf051e121b3c7814f058da21b3478247258dce1c923e1c8410f85466e1c983b0a3330e4c0cb804f004d465e15382ad065d46562d183a8a32716a41d451918b520ec23b6c8510ed920f6427883ca31f0d1c0c5518d89b214a28c5c5b1009e0eb23c9c8510f251e5e33586c08e931d243cb40b782de02da8c4c0f70315461e2458160902f210440b5185835e009a8bfc44722fd45de00f81608f0b45dc3c251838c3a09d23aac7850eaa46064128556a2ff111413a517d8dce07ac2ea85d90e4945ee2ec81e8a2f306640f5517790c620928bac139027e009a8b9c21f04e945c6373854b0c8a1c8a8b7c1990bb607aa8b6c72722d71cbc65c476f90821dba40ac66b0d291eee40a85008ea71d4c3dd51698a5a0d3c8b3c6e50e0d459642887e0a2c7176c0f45161904a2036431880ca2bf1dec41347a590ae1e928aed11f104d456e406886310a520463a688108fcb1f944118794a2b30d248a048158fc2214440a51578f6e212c3be471f8dce1c7a8aac35b06ca307a8a9c21f04e145462b586bca29f1d4442e514d8172180c8a0514b8ba21af28a4d11310a5451e88f913d867a44f28a2c2e9064609e28a1c19b033a0cba8a0c21f04a144fe18a82708de71b84379513d8dc219fc379512986aa44a23a7c74f0ece040a89dc7d30ef7215c3bd5139a2560dea89bc1ad069a092a3dac8570f6944d61cb83990a5144ce2788487095544c60948679097d44be143912d843e0d34197512ba23e1f4a894c27d05a5449e2d683ae8f33213c3cc512590d6448e1bd87db8ea61f6a3d4c8630f51448624584bea23f215c42a511d86b20dfc88dc17f22331f4488bc8630f094456434878d905a1e32889c86310c144461a6824ca21f0dfc886c86110c61f42885c35722130cdc1bf80bf220f1f640ba87518ea21e02882c0bf02ea1d9608183838ef6215c3b2438187060c041c05103866e05ca880c53906b205f287fc601065214a287ec42308b5) (ReplayFast.packedGroup 6 0xb0c2e3925324560eea772ce8d1cfa2dfc072803d02ce05a40888e6f1f2e3d147cd806109960edc3f782bb1f263e0478b82c324a53a367cd8e899f3a3a1e36c8f929d0b1fbc15d92529d030b0c91e4e7d80de43fc43180e5007a044410880a69ceb1184644c0b101a12dfe7cc8e7d16fe3222737c20b00da029a734c5cb24c532269508f9896ff039401e806f25491dc614681268e8346b47c944c58ec61d02072ce6f1f32039473484331dc903960728f991cde39f40b38c8925461dc402e84c509964a6c73a8b7f156139d62658169013e060c5c88ca305e21dda262cfbb08663a12072cf9902ce39bc262845f16fe0394644cfbd08663a1a5bfc0fb1cfd039673e877100ba05a47e184cb1562027c047818501ca17540f482bd0eed1dc673a84331e9113167cc8e6f1cfa059c03782e721fe05a41728e89098a3f147e386cf1f59131602e8771098a03ec74086cf1d191dc67e68f89059a3222262c4c51f523c647db8f830716163c1668770898b13147c28f151f1e0e2c2c782c70ee313343b844c5858607dc2628b7e9d133d347a386cf1e9d39f6894806f10c63efc7de83e91f8932262668c889cdf4a9c021816910ae479c1d683ab0b5a12fa3bbc4cb076e1fbc15d92531e2d03960b4877701f6039404f8e6f1e863e247c38f8322fa4a0a737c06121261fcc3cf8f451f26495c7ce47779cea3a2473e8e6f1d023a1c0fb82c309961dda072cab1156603947a184cb1f0d039603090930fe61e7c07284cb1f5a495c7e240e58fda1d8c0308e751e9602ac26480e51ea23d3c90f8717156d3f0e7e18fc10db23eaa956c0ab0e794aae7d68fc503ee3e1a954c4b9224d4a9e0378043254b0f3c2b583aca3eb47d47db86cd1f5d4a8e0378862a5433e5c1ed8f9aa53f168c1d6529d8576002a8a2c36f22890ba619182e8a5373ea42198e809f7f0fcc1f38fbea51f497c2c78039107245941d05281884a118292fc58f0bc948fe2e983cea47b424c91ad2392419484e2d483aca3eb1b4436c8fcca3cf145c28f845ca38f109401351ad9f3a45f60fb8f80a2db17540f35129a2523f041e98fbca2530f9c1ed8fba90af143442b51058ede002a87fc5db079d218e2e683ce90af144422e4851a26a4a02427c5d923e9212e203923c82a301940a8484786824412422c06724bd21061a19212906b06648be48338dd643fa418c393246920b636391e69057063c8d648238dc2471a06cc6e501b12086396916c8357063c0d5481f85d644a20e8c19103a10eee1c683ba839b06440e6470f8dc61c3a38ac6e30e291c4637187108e1b1b8c38643bd871a0ef237ac6e10de91c4e37187128fbb0fb4947478f8fba1e3a3c1c7dd0f051da63ee87688f9320b43e44809905a20aa3e7c82d10111ebe3e787ae8e8f1f3c3a3474590461d123f8c8230fe11ff642287fc8fef21143fb47a1908a1e823b3c8450ecd1ede42587b68f8f215c3e347ad90ae1eb23fcc8570ff11f2e43187ca8f7b218c3de474390821d0a400c84710010a1642882848e77213c39d4569906a15a240ec8330ad1206e41885688a1720842854819903a142a3e5c8190a151f2640f850a8f8f206c285430f8f960c3a3d8c7c9061d1eb63e3830e850b1eb414247af8f620a123a1c7af0509002e3a1800a8e831d04005473b8e76002a3a2c74500151d1e3a3800aa41b019c91f42e7872a0b9a311c3e30c45414e0cb920c8b2f1ba482940358b2e00d290cc6e72431424e03390928e7f0e4c39f51bf8dce46fa8c9c393232546461c99190a32b0e4c8ca51a380e6468a093c16d024d19de37486768457066c115471d8dce1c72390c6e70e411c8e373872283cf06640f341e5833207920e3c197038d07160cb81c48383065c0e041c3832e070a0f1c19903c50eae1c983aa8c031bac30047058dca1c12381c6e50e051c063728700879f0e541e74293833a0a4a24bc399092d06fe0cb81be8e131b943845299868a1bca1d6c39307590ea61c983a8a2f701dc8bd52978a9649b2934c5d724d1472e1b891caa2df01ec8b7518b8726462a94ac323063a0b82949c48b09c109563b68134849f093c18a8254a5231444230523d80860e5491e52238c72197a0a7c0e1029d1dde031819124a61ddc911523387da48ca947c03924654a362d485c2a25f0dbc89747818f020c3c41687ca8f3f1f3c3cf525783ee495a945c50f09c149e62e89278a2f7066416e917aa5131cf43f552878a3e13aa402c857100948ce1c5858f24654a1689d8378a507132c5c85271871a49c23aec82301821d7400052818cda14a40928496a4ff007c0a2520b824214a225bc4b724150e861c583a0a4fb113429441cf8322073a92bc1910b76495a93dc34f065d49e638b86baa4ef03e404341eb80ee066416e81eaa48b169c9225275805a0222939c0f1004d49c626583baa4df02c4294526d8c8a46ba926c7e10111136e26d924ca4d711542945269872a01e426f83cea443018c91051b58a6e46d2933c36905c5118e1c985a300860eb222fc45f0a32118a41fc847107d1f1643187c5061d49962a18564a4c719ac35d525f89960e340fa85c724be0b0c91f51638332458a262c09f15311306260850f0989022e033808aa4c30d2412543af87260eba92fd2390775497628f851909c1496e2d085f2a4b3173c105841310851dc601c84a10236)) (q (ReplayFast.packedGroup 6 0x187406d8464a50f151c9438464a727122c2a383bf2436138c9c8c6a1028e487a9c7c341017e05d29c6c5370a722cc29c5c1d304e54e2607683cb08bd4e1e2b585750c36197a9a0c33526814e162d781c684ef0764107427384ee0c74139538381de4e0631c8274a6ff01d41e7537d8e5a4dce31b9372a6b71adc9ad4c4b85f20bcc625537b8d3241729bcc1d326ef4a54138537586e21b029b9c3730e454dc688f92d0a6df0dec9b6d10d0e211cd62968734a6d718740e4836b04e14da62ec81e49083087442053678926049a9b2c34b22cd4d8e28784e4a6c301cc0f1535fa2c6117a9aed26921fe0b829adc15d05c54d661b3853f0e254d5e09b813d004d4d562a491bea6a70cec0d082fb05454d4621280b6a69f16ac0e152ed82524bb239ac73522cd4d3637186a704fa47f4388518381b6460a9a5c54b237d07062d581c0a6931e343d5534786160a7a9a2c4fb0aa14d0e0e085af0b561c22963c537258d4d0610e8238a67f182c378533d83aa009a99dc47b0c7203bc2305339884a03ac05b533783ba3c2299ac6af0d6a4cce30a860f0b0d4bf629d92fca66319e494c532f86b61c42996c85f25a14cae19f86850de5218624384f10d4a12ac4308710a58714f41b386a525864b4297fc35125fd4c8e0669322a653087c07793278c8a0dcc13a5325835a0ac2991c0cb004d4c860d6820ea63f0a1c15a531d8f922172405d1390de51d4e150875310154c6e350814705c94c6629f92c8a62f0dec89586f4a62b0724168418186be14f40a686a903020b4c989c7c10f114bfe29692fea62316b41d6530f83ca45bc31f845ea61b17540f2530b8c6e0dcc138807304e94c268898712a60f067c96a5305891e049a981c1f11fb54c063c1880a909b1f6c42652ff8e624b9a97ec6a50e214bee12892f984964bde2d581c4a5eb0d1430186f4a5e706b415952f18916138a8fdc6a704fa072c38891fb05a14bbe1e48586a5db19e415a52eb83960b42974c073004d4b9e30b9166a5cb4b2433e8865223e1bba908d21104694b8e1b2836715f94b8627a8558a5bf0d9c388911502fd451e8a38864a5bb140c25352db8646093296cc48b09754b5e18e824ca5ab02e412752d38cfa1bca968c67d25314b3e8a486f2a59b1f2443452cb8d561c42964c361258f1a9c38852c1a58210e2962c33b019205de0998176a587452438852c18ffa1dfa95fc4bf0976013490952bd809606fa95dc1470d420b8a745c1d304dd385e064860b1c2e3a2c0fd8eaca57316940e051cd8186037c0bf91cd0ece1e2a8ebc05907c6171c04491d707754a8e2d2804103851f9620692a2835700ec0d587e50b3149ee34d8695050e49ea7a4c0731e9149369268598a46700b493a87e12465465e00780b3232e07123bbc0730eed1e8e3e287a304713eee01683ef1f754ade02381c2a56b1f441bf52718b6249c2959c20903894ac6197866f05254abe2d8804f1f554aae9148082a553012c2d782af03894a9602483aaa54316c4027919aa3b300ac8ec529b84560cba2ffc5ff04554a260b182e28adb15f42b6869aa4ef00ac02a9276a507030400052798806462a938c04f075d06a60d48790a4d7013495448198ffa20627d6c2091f5945f62d1917ca35b113c93541ab853206aa2cdc5c1005603e48d641ab8b3606aa92bc5bf005603fc8ec524b82820ad2915c28705c547d6024929ea3c7170402c80fd235b097c04391e3039945f620283aca2db176c0f351298b7e016c01580ff07730ee48eb8084a12716bc0e24fcd850e0dbc1714fc78a1a13927e1c34d22813f060a091209f7f055c0934fbd8b4a070a3f3c48b24951d2601d859d1f760a5c3f3874903553eee25083a09f67132c1ed83ba9f5b173c2d28fab83d2079c0e2912f03853ea62d881c49f1f0c741284f898b62070a7c3c11b015600cc1c6928901c93e1602081be9f07151c2704f5180de10340534f4f8086104c0534f4d80b207e493a4f4984da3d1e2ea91788eef09b48b6414f892a19cc09340e580ca49c2030c8250aa900e677080391d1a082c03685cf03d20af407283d102d2059c0a780611f361ddc7a24f1b8f0605d23d8c369071108ee11d87a70f613c662aa87c7104d3a1e7438f9a96ff0a1c158483d8bb2079a41bc28f0b2d1fb611385868c4f09d41918225004e049c0e8c5170a3e11820a8c51d0a4e117206ec4b92335017e2ff80af045500e67708f8101ca0f440b381d11e8a0e340b4805f0826103405085c721263e543f587ed0fde1fcc40082bb0f3e00e42658f1701ba05420e8c0e502ce05a402f814f881a3e5a02fc3d10e82017c7a28b7f1f01017e7c083d100be20dc3138f9c8073017c0c8816702d23eb47a58f1b0586046c01c81d1029e1cf20a8cf9908e213d427d8ab910ae479c25e40dd8b8e0e3402f8191023600e439e80dd02a120de9558fad1f8a3d2c41b883c8c4f47d436c86d30b763eac78c8fb51f72101c2eb866b1dae3ea435d8fb30fba1c2c12f8626906f0b0c41b483d9f82101c7de46278fbe20f43134f4386e20cba774c85724c93b9e3bd91029dcb018c92b4ee38f961de276fc52b09793b6e0a5873c9daf19ac93c48378b76073c3cc883724bd39f609d812696ff3a047c944c5898a039a072ce7d16fe039401e81671d1a3b9476d8ee91dce132c032816902223b5c7378ee31dbe) (q (ReplayFast.packedGroup 6 0x1e46988d4b00b2064403f8063039a375467d8001005602ac2cd87591b06111408c83cb07862ac4521888f1db5073627483950772506403a8d4b00b200a46bf8063005e02243ab8799039a4aaa274c395077250646a580590052018c6bf816d02de1d74013802f249e065c6b58d410b3a4f7404487590f2616348e843b9801a1d740248d6b27ba00343ae80451a3e011c6a080491ad6018c6b287491aed00a66bf83b900520f449468d34805300a46bd41a9832e011c0134029877200a42c884e9009201140318d6b1a3e06a46888055246635da0d4c10b00c6115c6c185b724be20e43c981a901a913a60148395283216441dc806302de035c8f8822d01ee13a441587952452021c02c80550216343a274cd7f02de13a22c8c3b9005e35fa014c3b900c635fc0b78d6f00b616e4014802f010e1d649148793107606a406b85910bc906a60318d7f045a09244158d40805f05bc017402980b605bc07b81a9005203420d4c0f702de034407b85b900c6011c6a080d5045a06a4415458d845a035a017c029005e13a66a0824901ad0ee61dc8d6f0eba014c6ea80631af60f942dc91d90b720f94274941519fd0ee61dc875d00f6163403a800d00c635fc2228d4f19ee352a6a7c403242533de6c18cf70eba014c6ea81cd0f3a48a40438d359af60fc46b541cd8b82073412f8d108b1b1d7403a807b00a6018c1dc844524f2360c6b58d4b1a2235ec67d83f10b350ee63ae807500f601e400d80631afe352c6888d7b19f634c46b985bb00560fdc8f192771b061d5c91485f70ba61e6441d8433244a35ac6c588311b0e16342f240639afe0ee40318ce087730ee468dcd7b040235921dcc6471b06018c0f68d1b13f233843ae8d3500f635bc1dc865527ad0ee62df806303da346c4fc8ce119f600ac3ae80531baa0ee269acd4b03ea35924fcc04713f1346e0318ce127c23502689c5270a3a467c23049f98b5609240e1406382ce05a4a0f942103da147429180631a26104c20684e313f235bc69885230a2a12f46bb816f02da01b40cc8027099627f468f84a11ad527e628e852309c60c7c19282df1a6227e41618d771ade132c04a816d02de26844d2802693f3148c28a84bd02da05bc68d8d5b1aae27e46a94d1383da50840318d211cde029c034806f1a9634c428e852309c60c9418f82df06520b0c1378d771ade344426593fd1539018e68980631cde01b4088875c80c7353c0318d218222023c3ae4d139b42348469a816d0a3a1454291816f0826103425e8d9509c636644fcc4a1099627f44fc8095004d018e69a806303223684690851d0a46029c034806f1a26138c6cc84cb0b8e508c9ff928d1b3a33fc1ed8f86a847368469085150a4612f46ca84a107aa32faa0fd41f2843003401e875ca83f35eca0f8d4b03ee3592a0fc06d0eba04448f85401882e029a93ac16d02de50023f0c7e124e95076194831702de034406a80470499506e089803d014d50660b6816f033201ec0135417849a0352a0ac20100014fd60b6816f27e9504e29f817ea8230d1437a4d3d829a1aac69e540fa2320df28b6c07b22d950360479408a8170ddc0c5540981da0462a03c47b023150161ef9256a20b441409a484587c621128ebc4cb23ad500e2e392209bab1d74194851d063e148c67d8dd51a2203e4670806b00da01bc698826f1ade35dc27184cb27fb352c698831f064a359416f82c3163e037c60b4dd580d201d4039807119c235bc6a58d311aee0f8c4228d649b7b36f46ea83d707da373a6decdad1b7a0f846db4dd5a7fa3752a00c5710ae6009a9ffc5a9008610441d653fd87aa37c29fdc39508b54fe60648a4ea7ef18e413853f5832e010401353f386520c7c0b780f508ae09c29f8c0ef02314b7e29f92dea7df05740b553ed8b9a119267bc02f005633da9d8c04b2761020e3ac8082a7d715f430d53e980b60eea9f3c5f723c91d763ae8d7b1aee1b646b253e587260e5420e53e3a42635aa2c8c58f0b2235ac0278d40a7bf06dc12553cf83ea0222928c16d02de49428bfc5750c351d768bf875ca557191c6c1517f8ca636423aed3cf1afe33ec9ef8d6b008633840278d4100520ca418f8d770eba0f8c1fa83f91ade35cc6bd84470b9a45fc688805501f24aac0f681f103ce352a3aec04319c2013c6a093e10eba00d29f0c1fb1ac94f7e67d84371afd4f761f78d76a7b7015c04153d987a20002955c03525561e523aec75d0f294f5e9eb8dcb07ea373a9ebc3df07c637829eac53906094f4e2e781e6a7a30e5423253cf862e0ca41288d7f19f64f3c6a0823102da05bc21a84371ae635ac1c98027033215cc6a583ad0822103c670821303e223ba9e7ccfb1afe05b40b79199086e35aa9e6c571004d4f2e1ac837ca793101c202821281b314bc1a780d8a78f176c03d92aea78b03240ba53c383a6085a9e0c14102d54efe1cc839509c54ef62d485a709754eee37593b98bfa14a29dbc19b033209ba9dac5370dc61f1a9d9c48b09794ec61579384a75f089413a53ad8c2618342c353ab8d121a3c2c353a98a6e4b1c8d98554a74f15dc2b5869aa58f0d8496353a5a71e4e8e8af8554a7434e3c9cfd15f0aad4e762ac81030ed31da4417539b8102041a9ccc5e7078a105a9cbc51f0a321392182c17f047b1e142aa4237847a0c1411b5395a226445c1b3935902fe) (ReplayFast.packedGroup 6 0x2e467f54e7a23e1dec8f186f50172180c7e154e586360ac2a71c359169953861ad93e2a9bf1bac111832ea8cb445c3d494650f89537698c8af0a88314fca2054db81be2d32891cd9d2245536603480a6a9af524c0b954d5869a0cbc15881b723dd1e2e2a587228e9f1d3c3c554d3a71e2bc2a68d38f1771533e9c78bd4a99b053429e94cb86f2532688c817ca94b1ef43d481cb05e25292a63c1ad0421531656e941f1741530e42584bca9830c2c12d82d0a97f0d8c0bf527381e649caa5ec16d051244b2a5dc2b1297319e409494b7868a52d6a548172a9671eac3c68178a9630a2c3359232a95f06dc09e82b6a95b3bbc9b08fd2a83f037c1b1941ea61f4d8498754ab8f2a52a68a79298a6834d04a53c7a70efd4fce28c93f2a92b0bf4a4a54a5a5d60c2c13054a3836e47caa50c77b02e5527e903800d240952761bf8dcf0fa5526e6e78786a9331a5415a5497a23205e2a4ac2f31705524e89d837ea92344641bf54298be250a2a47c2b71f121302a46c0011baa522e301941ca913051c0b5548786ae0d645815485869a0c8c152824aa7c74f8c1bf5421a842520e1918dcea84350841285481850e373aa3fc21b065d51f61798b20a8f70c8c18a83290fd951e61918315056551de0da80a5043151d609b8026a7a30e5c9e85473851619daa38c2b3056a012c0e1546f926624dc2c3546d8dea51ae9ff885ea8d3108c30054678512009aa32c261059205e267dc34319f64e3aa31c3430c161bd4a30c85d0ea24f12a15c6b52855517e33886c0a8bb1dec8f1545b8a3e116aa2cc271289a09d2a2bc5d70d8151561b986e70d6a1abc3f65453809210823f6d1430fda0cbaa28c27b06460b440e48278a89f0d641aa8b20a88f0d5ca23544d80e607a299ac6350a960dc499a8724a89703047485449a39e481c89b544786aa3062a22c28b065d510e1c98395082d510606f817ea87f05340bc543d8ade15ac360543b85160ae2a1cd2e9057150de19791430446161a9fdc39727f550d60dc824ea86701248cd54318ce2161aa17c06d03c508ae059822aa85b06dc127542b8d5e161aa14c1d3014a085aa13d299025219e426054258c6e508e2f8865ea84302e48f1541f8a7a05faa0cc35902fd50569f1837ca7ff1f6c1bf53fd835a353c15853f384461802957c5f1255d4f8e3e993e18ef61e529eec14d27af14f40be53cf869a06b46a782b8a6b7180c37a885d0ea21e529a3c7d3267f1dec9c75317836a0862979d38f0f06217c41152eda71e3002974c32304a54b960948172a5b7067c11b52cb8c5618c42c352b388ea198a957c0a5255706b410c52a38a8e118293cc34d037249de10f824c8c5b18b43198586a32f05bc8cb51cd86c647328dac6e3236935de2a18d769ad70dac6b543a187ae0e822b3c2070acd497e19c9316a4af01649e7524f8a6e4b92920c37126b509de0498276a4670d349794f4d87f23d32894c3df225148b60228c889f6701947d947af832a1eba3a1c1950e850a160ca8284a44b0d049e24e8b8a7e3a2a6d6c3611b59478e1a28174881701bc20551d987de49028e8c343267d42162d292b2a107421436386cf0d9a420a2dbc5ab0b6d03762d680dca37b0e54a0c4f89809e3e2239ac34b0e69467e10692a288c7104c23150ff80f643fa829c04f20a544fe1b39117222614fc745817d0d42051c2725105a68e08ca878c37d22764f127c3d18b251a092a76dc85f0fb64382745c3670e21373e1a2877b223e05cc97692989b970d3c0a08691056936f60e98f089b5b14ec9654da1866a0de26cec53f222e444c0be82c70e21366629b85549b2336442c386e9051644b26cac2891a6936460eb863322a5361e39791be9b0714d42aa4d7fa37a05f26bdc31d062209326bbc4791ae7118428885649adf02ac01991049ad744fc1c44d5b8aaa355e8d987109aa70dbc7454d4f86460c4c0d6824c9a6b09c413a80ad25d134c61a692db056534861a681ad25b64bca67bc33925a520e61b68839194a1cb4690836d107232942a28cf69a430db441c8ca5154a14ac2968ca1194e03041a281750f06217c9694d1f8182343e1a28cff82ea33ee3c1885f0de933de23c856495631cb42b2488f80e6480a3c9c79308c120e61b691a690571d540bf4795818205d23c9d20700ea116a3a4c3730c6e1c7a2dbc0470492071a1d0c0310b1e16e404487590eae45948e983a109e24fa22cec10b2459102e205941a81bb013406e459b857a0b0c1638eeb1dfa16462ec81e88b1b1034231403b807616741d0456780da176495741a982da05bc0d4419180e20582000c00103223382274c4e91b9e372c1f38dac89d313a46db83db1b6513a61ea83d31bc106466909421032247c43ae4191812a35fc28e852309d21d746ea806f00d6138c0c88d7b1ade34c46bb856709962ac22b3cdbd27fe35cc1ee83f31b9d0646274875d1afe191c037819089d350848f843b982ce13920e6c03b0b3a47420c8c5270a3a01a4232406380ea4fca017c07301e900a600e90f0800300a46b98d7f077200046b7819100c600bc67d92571b0619246c8402f9afe0ee40008d6f0322016c031816f005e035c8f8822d049203dc6a080870eb21e4c2b391d0805335fc32a802883230f441ec93e280030ee46bf80011aee0fd41f78d731a9e35aa000c4e900ea34441ca83b92832)))) (q (q (ReplayFast.packedGroup 6 0x5640b1815d02aa0ac415a8ed704aa166c6b48fd32032097c6b2459b837203dc2cd94c51c76352c775958701be238271dc1f51c36097c71d54c5a32e03d22cdcd4d03ea338a12ad49b2989014e017805304aa30645818b6b069a0e2417a8e2f1fa60204617951d1dde166c0388f59059a4b7cad3c72f1889547607e84752021166e5b582f501ee166aa25c345069a1de4429817323c64cc437a812901723d7615a86030646094212ac34d071209547ae8b831642037cad38b21170601c4a258fd32a3a05aaa25c34d0712512c3978c9cab53172c392544b86c6037ca2092df0f0e1b2ca254f5dab5656a41ae8add1eba3bbc77582c302f23bdc3c386d72897447c94c4f5d95ba01c47ae8fd31eb20b34a254f5d868a1b847ae8f53058e512e96f872f17513d761ae82c3057e0b140bc92df1ebe1e1c5d487170f5a096c7ae4255869a03dc12a8b831642037ca2595a52b4f3bac70d81f51ddd56968e7920704a1512e1a2836301be180c37a885310ba445c3a8817902e64d6e0a3958884ab03dcad5825503963bac903944a84ab56ac07b82551dde166e90380c11d3109561a28add06ba09542cd81790f0e3bdc88f85e38dae1bca12ac345069a03dc8e7935a80a700bc03f834d07120a540b381692b4a014c034806f012a09546178c1916d60bd42f19013201e40541ed865920213bce7778edd05863baa12ad5ab1dde3b747758ef71db23bcc161811b0996322c0a9810109fa1dcc0198254ab4b0d341c495a50e5e30640178b03068a311498c93e110c94d6e903935b04a156960b3834d07125694ad355ad8d4e4b7aad3d5ab0e5e569aad5d4ff01be2c84ad4c1cb05ea3f4aad3ceef1dee1b447778edd0b362c8496f8c9cab4b01fc01780db01820402ad1c3bf2b43151c22d559f8646092aacec54728b5564e9439592ab37187422f55998b961af2a8ec12902825474996c34502e61e0c996559780d2029c00780f48707125c2944101a3c60e0c0805595894635baac9cc19187a311458195918a7a0d9c6d6814d2439563e1b292fcab1b0a94197558b83ce17640b382e2ab1304a40b555858e22373c432551b8c3a1c8a8b5c03d049534463508714805f28ac513957519720d348b582872b0a00bc0ef87ab0dd21bac93c85868f5703dca46912e805f0da45a58c4301be00bc96f86a10d4a0b8c0ae8cd8805f03dc5a58c4301be00bc1b181c92a36337c197821b04c249043d58cd90f1a507a017c16f005e3442ac2c34d2aea32e48b5836907120a1c5a582e12b12561462155898d42087c8a9826f0e2e036c96f8cdeab0b45ac143957519720da417086a105be2d2c515834d01be4b7ca8d816302aa05641589587035237526b2cd652b0a3bbaac3c34d065e535409e91eeab0b0cbcab9c071239d543e10f826f22a6036c30e9573282545aeaba8cb922d62d2ca87836b043e326cac28cdf0d4e4b7c9c0c0db270156161a6836b2b071cbc1c45581a8b2173c138550f99362e9c621950f01be0bd4a5655619fc64d8477f54b380da20f2a24c27504de1754944c06d03d145aea248cdf035a0d348b58287056255d465c83691696558462180df25be1a849445449a2d606b4ac0820f03a645ac1439233035a55d465c80f714560da41a686e72b0208642d0820f03b207245a58a2718860d8c06f94491a22537c197942b04360b8c1308147296556060d6834d050e55fe0b482b0a2d72d2caba8cb9193645ac66f86a725be036c06f8c432afb0dac31c9172a2d72d2c64d835f2afa55d48b5557d969606b4aba8cb9069a0e2418d831d06da0dac158913719be310c09480b9288255e43c3557b9d3e38dc07c8ef6aaf31dec0b84d91a4f2183c6c855778432084403692029e8f01b47a3557586ee4622ab9d11526b155c624f906aa4f3185493c556f86460ac2ab6c54706e21adcaab556b86e25462ab1d30d2ac555a621a86f4aacf479c2715565a6d245bc0f1807709cd558e8b7936108bd55861b7821f069a06b40e9824d22a6191c108555f8fa6438208fc289023e0ac2a87d50f1935557612583230571556e19c86f2aab31adc39255578c6a1c92aaacaf128822ee224dc6e319222c8424d842b0a7e142aaa9c7d1070110f65f98beb018210f2aa8d4a10fa5553e75380f91dfd5536a60870eaa970cdca0a55498ef6551e19b8174aa8b11d421055438a4e1802aa0c141056d54fe350861d0e294ba61a692e9056154f603f816aaa7706b412754e1866e5382a9cc641235d54de158832f033e086c11955358e124eaca99c22728d14e6e235939aa8b7516c2715531884654be31d8600aa5b037c77f552b877e1062a94d11701be5194283817ea7c70cdc9f15527a4861e52a92c53d22395316a628b6aaa471be489a93aaaa4344d4383551f83660adaa8ecc3703963242a8dc6e70dca337aa8cc6350f154f8e1ab93e2aa2f1c9c8b8551585e643c619b90f0aa2704f41585511866e4f8aa87cba70396310aa86c5df0db5542e179950987021f4c3bd9507866e1e52a82d18b0981540e2a586350f25540602484bca9ff2dac06f8adca9fb05840b554fb82ce4f0aa7cc0db29ef0efc22f54dda9ba2f5221ec46b073a10f26cac31b06463652a7ad21d1d1553ce74592bb02f953c69d78026a9df0bf41c054ed8fa60dfaa75c19d28cd460e9ac9183282553a621b906299ff) (q (ReplayFast.packedGroup 6 0x1352aefc7332bbe0db4a8c55df805e0d1c3998bb915e20d8c1c4836929b957763a88868ab9f1dac09a55cd850e4902a67c341299d570633c94a8a99f1de43ca5349868e19e401795c12b065744ae794cf050e0da4a4d821d2952337c5a58efb288207249a454a9a9524e3aac1c36d2b05533eae08679005e5744a6795cf29ba5764ae68343043a54a4aedc8532661576666f95ad169553766009555222a5372aebd4a70465526e0178bff1802526caaa55d582c60ac2ae9c1fd1fb5562e3c1958a820302fc08055d186c60d945a655cf81be2d2cae6d4a929a5570e1b695c2a537149405a842325354d269a48260ab97169c2d0865aab9302fc5ff55c18cf200bcae055c78a1a12f2ae2c5210a2612f2ae1c72f2a31387607f8e1ca99f533c64e8b210ef20d9488b94409cd702fc73555c198862ee4a68878310be4742ad4c5c92b5156fe35495bd890e35fe29e8d7e9a9718ec6a555bba40e00348f95575a2c61192981d5751f3a4c0c71c5575aaea07e40ff8f80ab6f179c32f55b3877e138aad8c3c929b556ae034806d04dd564e0ac933680a70c8c153824c805f46241a6802f00a606b4abfc7330c2e4b5e96b8388aaeb387c0f98e24aac3466c95080490495014e0178053069a53d61b587330711512e1a681b722d540667e9825f2031014e017834d00a60db4a17c72b07114fb62a587230e4218eca154d4b8c7e4eaa24dc34d0d1e18643814053805e126c56e834d01ee1ccc30b8389063a0da41268251164206dc0688053002e078a24dcd4b09353bee29f8367050e0b84ad78ef18d42051ca7a449b805e0d3407b87330c2e03641c48703063a0d4c1b4824d04a2306464e81b7055e4a8406f944123e63b643c78efb09363bc26a5c02f01ee0d7c6a58b6b1752510429f878d10d22424486834d0e66185c1c4870326ca0c74344868f0a1a1444353824d04a21c540db861d23e64fb26a5c2bd289607248b781e5261a4da49b081e3285e173c03b8d4b01be564aa7fc7330c2e1972a25c053005d3bf6060817080a70af41a680f70e66185c8b383890e061434288831d0d121a3c1268251032e06dc06891f30046014c17a93ed22963bf480e53ed8cba18049f6858680a70af40e5944a805f014c017836b23111646273806d0b2100be029802f06da4622215c42b094d539e35292dea95b04a46c8c34502e51eae1e0845e805f462402983690f560c7418d834d01ee00bc0d691370562492400b917902d2173c10c402f80a60da43d5916f039200bc0f2930d26d24d840f1942f0b9e005c006807706d252b41a983851b2152b660c8b831642037c6a54d918cc603dc0688d91295a352c56e94e7175152b6a7f80df08ea2cdc06080811c1136466228b0319fe14fc3bc911702fa0534a5647ab80a60c6c1a68d9100a60da41a9802f0f5630645908c9d29cf5104ada8786a9b74ccca6ad4690b0d512ead58eea99ff0d143ca47ab80a60e141a9831b005e0d34a2587ab1dfe33fca6d8c4499ff014c1c28fe300a60d4c18d802f069a072c581853f2b0a373c16694d48f57014c1c2836901b61eac67f8c448f57036c029838506d20d4c017956101b6072c3d5544b96d62b745d4949b288136460d6957f041d33fe0e595608f572c0ca25941280a7014ca7386e70f56014c10f8cff2aea56c4a7389cb139e3644ad954e799fe55d465d8b2d0a7e0d9c029821f005e56dc13a861d29ce4d62adbcb2d01b656dc0bf54e7a9ce2192adcc64504f148761b3853f243a4d62adac34527c133fe0178cff2b69364610f834d035a093430180011b21325e3528c96ab6b56c402995b503be0d341c48199005e49e439786392402036cadd88e12b7228baaddc7ab0dd21bac2c355b5ab62014c10f802f2b6618e4900945901b61764ada8b4d193a0d7c1a294e70f2a1e1c3c1817902fe217c0a3814d0a664b4466d923719a956d6ada95b986ce504cadbd4e70f0d56d656e8b2105ea1a9c80e55b38c8a4a5c2ec9458a897445ca2555b180a618e48a9550f86ce543aa73c34529cd56be14382deab4f473c197558b90be1bc2aa7d54f1c7d561e068824a9dfb1a9c622405380a6462212ac167041d014e0178cff00a609540174e1b9c3639ac07f8ef49c77143428884648fd3471c23242559c760d341c48efd050e095417186a10fd22c0c6e788651d16569a3f4c34d071238ec77e828704aa0b8c2ec81e700e645b43f4951d8cb252ae326845e8fd30a1c1a287e91a3719e4a5547e9856a04a40a087e901be4cb459f47e98fd23bba670cd1b19c109561438e3b069a01dc0b1815d02aa079c15882550af2173c0db91ef24a2531419754d58f0e05f2a62cce3296b35a41008d7c9dfb45b40e481e5261a4da40f193610b9e01dc77e8b6b18320bd480e86a9295b4a1c61e4efd9dfa352c06f8b21250e0bd45a286a920393bf65c194ff1dba52b41638efc9c7750bc03682872b15359670d8e0901f638d26a7c6950565352e70d94ad04023be2029c34d0712014c0d6820f1a96084267fc1ad069a0d1467f9233056219e409494b499ff0d141918d4f226e180c67f4d4b835a0d340b482b10ca6353a2cdc5e90b0d014e0178053050e0b8416f86a10b362c0c4b28961050e0d340ac816302aa0ac46e781b710ca009c745816f188a1b9ca6a459b80a600bc07b828705be059c170834d0712) (ReplayFast.packedGroup 6 0x5052b33c77b2c49453eb12914f265559063bd9640accb06bc04d8218acc7065c0cc8210acaf11d4b2b560982665822b30c03d01a1526e37186a72935597e1ad965d85f20df2b2dc6ab103d4c563539314acb30d54a49c34129264f12b2bc5f10cc94c561b082ef04fa14fc74592df269a219c06d821b0f824c541375655a41212fab29c66b0d795946a939440aab30dc4aac564f8b9a161a883d10706fd59361ad90f0abcb03dcaf2564b8cd64e9c35e538184c24e0418a960aa28b074c8a2564986de074cb24878d10d23a2c9ac86a10c3a4ddab24c3670a7e09840be80db028e591e6a983231b79591631c938aa9f753ec6de564385f24d1e9a38380ac831f4ca675613868a584a2ffc28d1b7909a613485feac7f036c6a94747825604bc3a34d6b85a21c540e4861d1ad558ce2d59632ac7b0774137563b851a0cbab1cc24d2c6f011cb1ac5a5038958ce02081c4ac63445c88994f30646460ab17c21f229a21943c39182ac5b44f48a492fcac57169412756298f06217c89e562782ba151c91b5625867a04cc0b956238fa6579a8a6c3450ef6447c8a6518386ce460ab10d13d2c3f21743a88cfea7bb0d7c9ee561d8cfe52a2b0dc67d295158662b58696a29b478c8a686f4ac2f005c00680d0a6d34da49868724ac2b451c98c4fa9809e3ea2b09c77b223e05cc14d9298a627053429e82d3262605f2b08c3551015583e2d08696a82b0baca0a560d8672202ab05c36b071158268ab82a0ab170d14ac591e2a127094412680472125581e010801301a1581602380450561580eb018c971939580e35386a919b5580615f87d0abff3aac72180f91e0100be0179188abfb4cfc43255fb809a0ac2afcc34f002a4eac15a804b056557de00a8ea4abeb39a415a55f38046005406755138366544aaf8c53f06ce05f2af7c34f0d2214bc3844d9d86ce3672a09c1692ae909861b39412805f09841b5802f0e660d3c1c455ed88ea179c1e0841aaaeb3a9402082b084f355d413c4e2d83ee38b2af5d4450b0d579e1aa8378abb716942d082b6abb30efcab3c5472acd57260e495858c3a036c139535fa6be09ca2bac57d0aea1b02a9bd1250e254d261129350a67b066c0cc8270a5e749ccaf552e58a921c928edd0171f2608c474c41ff83fe38ba752c2b12a3e070a67dc1d704e500be017918891bb5774389443d8dd6476a017c8dd005e10f45a5828704c20dac1a3958319be53cc081443da5e62372081c779244900be46e826106d60d1c01795830206326cae48cdf2bb22d2c353834101b63a2c43286390ef61e9413a92e506460ca419595368207098446e81030c720d1c130836b2b0652a433c94d303da00bc07b933d01b648146ea8679017e33ec74c8cfd108e180c21e84670516197c2f486bd0d963a92081c34704c20dac46e95c10c724e3c67d877f0c061d9c05f826126920c8c138827528b2036c2e7810308ce197a9a4c261005e4d24a38821b0ad6516246ec26106d60d1c0178bff2b0a560c600828715e22374a7995db05695616017826106d60d1c5ea958318021a9c1b08bff15e2579c29f863901b656141918274abd709cc9d781dd004d0b2e1b0853f1d160b2c0be533d868e0dac9db827504e64ebc19182b5025204f409b81412bd628ac99e8ba6abd757ac0ea8027265a2812af5c67d173551163749444abd3011402382b6abcf3004ad68bd49c3709d413785d503d117fe05985fe9acb359470d80f901fa3a72af2c0d51d4d578e31a8460a56717c495955e18cd6454434a55dfa21a574619a837eaaab0ad4a8f954d8cda1a52a94c197033a0aca977c46108be108c97752b7aa3e4adc15854f38a7e0d9c88b911329e5547e15885af0569546e35084eaa9bb109423254a7a6a2009a3d7c7af0ad151fe3fc880508721424253430fa8821e3418752ed856616aca3852db8422086403691789267037c96f426184c2462221ed47f25d90afe8898e8a84c30afc1a782610e661c0c30192db1266560c21e4933868202fc10e938f0473529c11c443da5b6098415f834f0e661c14288850d0e06184c306860301b200bc6008365087a1e1caaa443d805e24cc49b877b0ff23bf421e8129056a11d4145858725960f0422d52db805e2ee405f938f0efe1e9c13082bf069e1ccc3818603005e2ee4a6e92db0565537618d8388a9a704f4a8f54d1814a17c410b54cf86b60dfaa4dc35d22261ef4aa687c49cef04ec15a42bf857e462246ec12902824cb45f942bfab860d1c15f8261005e574473b8341043a4d2413d828711b94d2605f92ed86820acc15a819f2bae4b9273bc02f29360a1ca6e48dd91ba4bb45a694d30ef123761a086e30f531f14a6742bf868e09840178c4329a231143bc87832226217c9688c3702820ad41438c1926322c0a130c2612311098e35b922a84c34d24aef95e104c2098c46e88e12bc5098e395836d043a037ca678363222e1ea40bf82630a66546a130d5df2bc20d1c017873307120da407b80d52ba208741a080bf1d3239dc9c787790f520984a698b4d16421b8c15f87c4a9a7445ca949441193939deae880df169a2c84a6986e30d4e1de43e282bf05823a4475281eb1ced5786aef896112ca5784af1c72b1a964d2aaf0d38f0ef2444c88b8b03188a14fc1b3817d028e3a2c35086a71832499e143926689ab1aa424384f1029a))) (q (ReplayFast.packedGroup 6 0x51e2ab0c6e706e2450c99a41258a9a18d432f91930c060004298854b27f61b9c8d697650e4a0c6c188831d024a0f3c24995610ae616acbc45561aac2065c2c0824b0c3504962bb83c9092e0484092816aaac30f3c24893330d2a4bb2a19c1f915ad15f6bb397050a9a15f2338c5a9286515f623d80ef0e4e14c4086841f0c6a197c30180010e4e152c373844f22da0efc8d686710e4a0c4418e84210b52466cab080110c3615f424b5705aece18d423d87270ca65c14bc65791807e51d2bc7d5e91a62035abc6d19501d603b42a593fb02160434bc685730b4a5c9401381372bb55e362f985772b521a5418d8311063a0944a38578b8b9a218c8d685f3092615cc2d29789ae4a009ab82d7670c6a11ec2f385eb2e0a5e22b8ad71505fa0bcc569578981de03b4086854b08b6147c87e81e727f610648cd80130b0e5e1cbc486ad24355e2620c919b00220584bac578786e21abcb415705881a0efc8f6844f2ece03bc07685e703ce0f4432980db0a9a1c9c298854b0c6a03dc39786e70e16042c3ae91ad0ce21c941a985c10b8b5da419b85c48ce318d42a587190ce25c1424b81552b5d5c9609e80508b8b5c941bf45c1a092411c7ec90251c6e17d42e0803100b217140425785a83a1d72bc1cfdb2dd55e061a6953b035a49dcadd577f908e5bfa3a5c60b0e955df61ab9492aef7053411e577980de010405357778f0a05f2bbad2a1056d08f629c823d02f93d0e37382871e855dce5e693a5152d5dc6052841aaedf16b434a576d8c6a152cab68371079e1ad4392576b837216846984fdbaed63f4c7ed82011c495daebb58e3903ee38babb5c1f903ea4052bb4c4f509f632aabb3c72f234d5d9603a85d70eba5d6c1e757638b0e4cf4b6c5761826e04f4939575fa542467c20c54b1a87a56a436094b10be55d762c38695032e0adabadc4d723595d6620c816b027a466ababd031209240dc74f91291c6d5d5603880732b5d5d4e2f89729ae520862ba8c8cb2e62238aba7d3dd152d515e392944528ad5d368a19467a8ce0cbab97c373252e5cbc13a574b9012155aba4d12b07015d1eba09745877e5d0e27d84ff155d5d0627a84fb15715c46b8885390aad5cfe27d8a6b10462af2b9ed6052bd2489c2d385a10cbd5cee12f9048ae7315dc2b586949a9f065c0ce8d4eae6f144422d573580e201a40b5573389f62d02b98c33928d6556ab97c3232de15cb69ea96f506c60d7c6094d4f8b0a15cc6a7572b99ee0ce489c5729a5421082b93d0471d3e10d481b57258fa21f4c88b911f2e3614e40bf571b89ea5c6ab91d0471d3e08c47cd5191a3221082b90c53906b220aab8fd0451c6e0f94818571d8a724472b88d71110465bf2b8dcb3d19ee2d1ab8cc35505a1141e1ab8335043a574428391c2a81f503c0bf571786c64f52b8acad505ea2c62b89c53902f55c4657584fd15d95c3e4208ae8ae1b3f641618f5aae170bcc57345078fa2141c3e2570986ae4384ae88af2ae0f13fc27d8ca0ae0b11d4ad1945708b54bae1ae92eaae0720bc3ed8380ae0313ec53556ff96aa13f45ab56fd89fe2ce2b7dc5390a6a2cd427e8b3cadf30d640bf9553a22e554ab7bc4f515dd08d627a8b2a84670cd411a8233086e10d481156f58a720d6418256f38a3e1192b78c2b50cd65266a8f9498addf20242ac56ed866a0ce453856eb89ea13fc5c856e9996a208c5ef56e78a6a13428c1d113222e087c1b79182859f0d8c16756e588c214a4246862ca24b0d6c89292fcadc7160c2b8869aa36f14bc2a591b70e02459c8e483110c7e1c8aa71c35b29c547ee17691faadc314bc8e48704ad2b0d143bd911f23c61bd405c9694ad431a04b5056df8d0204cc9809132859f445c3de87c502f2096416756bf83a603bc13756978b5e1a5a788cf112d2e31da788c67f2d7d1e2e1b8878a9e1b468c16b4f079e1a3c1c36b8f10adb35a74b6c8586832300640c856dd807a47cab6dc34906da0e2200cc01f003203d2a18d135286214a2b6cc029004603d2b6bc293065d5b560d08f929e4b0a6414b8f24ada70c4438256d18366026c10756cf8ce60a4ab66c27d26270d7c98956cb8a5e459a0bbc33d02ed5b2614b8fa68bff05542ff56c7a2562122b62c33d26295b0e1e484e6a4ff49fc92456c186ca5102b18c36f2c615afe33e8c6cad7b09f4b5056bb84be3f8ab5cc33305415ade3e895d0ad6b151c89f56b3879601f242ac5d710a9572638a82612b920b42b58c56b0b564b6a778c36f03a60d9c29f8dbd1de20b82b57c3592a215ab688c95e6ad570d4419756a9824a14a2b53c5ad0d355a960d88210ad4717b42cd56a1867a5a8293dc5ad24f55a86b049624ad3f490ca0f569d8042006c07a569b8c221864a15569986920e22b4bc68119a55a56301824ead2719bc34b569186ba1e0613e8780ad1f152c2c3942b0c7e1c92b46c6b7246d5a2e8a687d28ceb19d42498292ad13185c8498702ac5f0dac1a4962ead0f1a9cb005685ad0a316c1798c50ad0b0be41778c82ad070a3c170568184fa0a7a948c50d252159fe1b79152aa6f0d6ca9b567d892a19da64bc6a7192d59ee3748291065d59e600f801101a159de88b9113230559d6199965eace70cdc1bf5671867a1e52a60d4c10e2959461a283632ca1526e13e949aacdf17c4b36c3bf083d59ae652966989fa0e742575415866e) (q (ReplayFast.packedGroup 6 0x4c3e2e696b10be5090e39381252ece050c31a854b08f6118421284230a22147c22f93fb0f560f0c987865f277a186ca3386350a9611ec230852708be147c28883bf261e197c21193bd0c364feca1b834d0142050408c824329ca515a987d1ed28e939f645896f511f12b569128ae88e330a1c1b882de8a0f0a2473e41bd959a2b542838ace82871c9c31a976708f6152c38c845b024a06f428f851121fa050c32f93bd0c365cbc1a6810b04960504ab74719824a5d9c0de8143021a1c628bfc5730b02186a7dfc2891f7d1c660a0816b24d24132119c56b22fd050e0de86352ece11ec07580ed0a964fec092814308b6147c28896b10be656a418d83112e5e050415841438b9a47b42f985730d2613040a1972c837b5d9c23d81bd04660cc6050841e84675d9c08685e7024a18d4bb3847b0a9606f422d96b10ca61c9c29385110a3e43f4077930f01b64fec397810b028212fc33c868b0b0e065c0ce824f2eae08ccab6921b09c61c640a3929b0662557429c817b0f0e445c88f87d10de6243ca7789d2aabb065c127971523b622d2119c54b04661b0439283532ea214e4b74817e846706741b882df028e5e441198234837b5d9c08681bca8cf065ca33868b266506f61e0844f2ece03ac076854b0c6a11ec9fd81250dce06f421083a3074a5e7c3018001096e5e6c085955d03860adaaaec34d2aba519e30180010dce065ca33933306361c642cb579f8c6a11ec32f579b896a50ce25891ac837b0494bb386530e4e1cbc2f591ed07820efc22783d10c6a11ec077930f01d603b406d854b27f603dc085814109821a2c0b594330e1606f42e054338a961b040b08725004a0c74a6a41bd828e0504260868b0cf21d74373828706e20554a199791046a06f4b92802704675d441ab88b8837b067c0de823304361802bc8d7132dd31e1c88b911f0fa25bdc27a96e8adef0cdc3d2c35906fd08ce11a96f7066e08cc3e9837f06ae13d458042338f4a08cabc7c24f049a47dc191960494ef29dc9ee8a7eae5f462cb9754c3a98612fabc4d60501a15db619b869eaecb1a4c159575d8d16165abadc31b0b2d4c3e039930eae5f12f415784ba837b065c7c485870d2606f4260972d8276009ab8dc4210746186ab58c5110a3e1a4c2d184baaac3003c00680f4a73b03049ce554d9d3e40dc2199024a9d311b455a54b18dea1e5452e5475828212f2a1bc34d2ac139de3458e76a8670d34a1b51af900a129a41ad72d208a3f6481b8e3707ee50ca338d54d05650496bb38727024a19c48d786350a9611ec230842508be4fec04f81190afa066403d88350b8a0dcc9c183152e5d5186a749078a8bf04a488149df89fe13ec4ef4cbf89ea13ec65f51af8c6a5d9c23d86710a96049423084250846149c28f845f27f61c9c8d7806f28ea197c04b945f069a01bc393816702d251846a78725004e0c6c093545f8c3615cc2d585a728bd51d603785cd0be615cc2d285a128bf5e4415b51af824a19c431a976708f6117c2a58461084a108c29393fb0e4e04648d7865f28be4134a30c6150e4e1c642eb9788a8bf18d432f861b01ae169caf451af8ca617342f985a50b425e3a338c6352ece11ec09291af014617c43388118a35f5d9c23d80a1024a046431a91af0ce3197c3388420a35f5d9c23d80a1024a046405c86350a96517c392835308be0f0c8d7930f077e0f4407b872f0ca647b4a309769220f0cdc88354618e161702a2fc7192ece028423d81250e4e046431a845f077e0f0c3d5854b08c21094211852727f6518436085850cd6517c41a82b6a8c351840b18835033256baa30c2870d5e5bc4bae834d0bd6514c06b4835808a51d22e2d76d22dd15f6b68932101ad0496bb3810d0c6a152c2be872506e20d4cbcd9767024a03ac07680ef01b611ec9fd87270e5e1b9c2a6883508b643f428f84e10b8a194cb588219035a186a2e2c65f0bd245e4990820f0366035c2e29756906b0c7c07680ef0a6211ec8d6916f106a194c10b4835863a0c4432f94690bd217b443184911a9e161a2bec7192f365d9c09280eb01da153439385310a9618d423d93fb0e5e1b9c41a86030ca600042be90fd2eb6043410c4835821a11ec31a865f0bda17a407680ef0a9a14c42a593fb2f3e20d4bb290fd28c21ab42c38197041d51862a5845b0a4e03bc076883501d64fec360828b041e517ca58852701b64a6c19897572e0e5e84b8d94612ded5e861ac85c4aecb1b9c0859764af3f17b440a85e90a9618d49fd82872eda1abc919845b21fa5d74293929b28560aacbcec199041d5e6ebb3847b024a028cba957998ef64892bcbd0c121aa0f9472e530f8a964c3c41e83710e495e0e06e82b2aeb7065c2d594670c3515f6373976d0af95c1692a845aa8bf161402380d7004e0d3411f967a8afb46b42eb975b28bd0496bb3847b0c6a5c1432f857d2326180c00080eb01da03bc2a593fb0e4e042c086812521fa5e5430d834d2ac24c3cbc157958ae616ac2d39725004e04dc15b57838c6a5d9c23d854b0e4e03bc07680eb2e0a15f4085810d024a116c28f90fd0cbe180c00080db27f61b9c30d834d2ac25e0c2bb857b0bba1a5438c946728f2092aa33c34d048206dca3357838c060004393872f2f121c6427097832f195e4eb8a925eaf1b5cb4b8a9012af130d3437387252286205499994450482) (ReplayFast.packedGroup 6 0x2b9aad8ca3f27522932aaac41f27ca01d41e091cf288a5d8a283c48f0a0d516e145975c9d4311a455b93a915313a061f890a488831084b8d83a50dd617ecba642af8c2e57ba092c4691121012e8d38733024a0d342a685310096112432b8659088e1104be297812b4a5584add807100e647dc1288323065255541578ea11d01493e27f8b969d433f6c75080c1249d012e8d3804b2e3e04941a687331a9e0e1406d80a328b603cc078821f2e7a092c3ae81b7288a55343aa854727f65d84a759498a8b7469c092834d0e66353c1c2804b01b6028cbe397c90cbe180c30a80010eaa151cad8807100ea516abe4c34d01b6194cbb597812b4a17cc03880750b96139c3aad7a72df65d04668846d0eaa0982be3d5bb00965cdaad8c54727f60d348e7920f288a56c2b9ed73d01a15f161a680f1043e3f0c126804701a15eee1a681b7295e014c15857b98d7a13aabbfd77f215e0f6486557b783360932bd1c3d71cad5dfe1f283f121355cfe8098e3703f63e6aa67c339299d57862d5861aa73b11a455b5283842e197c1199178a44f180c0004e178366544ca6997250b5a489a092ce1702493efe2498fbe8b330d5cae84125824a012c051859908ce19642a68739042e01cc10c81b3240a1d740da83472346036c1c294e9288a1a549ce904181823a8675086d31d451666092854d01461ce41a397b906ee07b402580db29d25c7c14a973708da38d48088e9d204600ac1f792830eb21d6c8b287c30b320bfc81f86d1057a57848205737ae3e5532a74d581289a28e47de8a72a89b48943bd8783104e217c2ac8823108f11a4a7441258096049432c844908ce028c2a688470e66062a423c0db0a9a1ce41a38d4f01aa14c47ad80f30eba51344239580ae235bfc9c7904d8ef61e0c413885f2e21211e06d904d108d5606b9f970110ba1d44912504d81b65dfca6291352ec205ac8bd904ca89b15644128827222e1dec9ce934ea78b4b1c601534fadd24f541308301278a29ca7adc0db1eb64d3c423cfdb2dfe211c927534f9fb65e8c9ce97369df73bec51b4f5b80e63d6a927c4fb14b13ef61b393d4824b049470bc733234d06ae0ae95ae824b15340518739068e0e14092865f0c0608cc3af92ed06460a1c145944d28b21af4ab0934f2606493c2368f04824b1534051873900960e141a397b90ca65edc19182872f765604bdb82872e3e55849b08fbd024a0aa40d597c308da5c0427d8e17157906ae7cc97bf03550496aed81248357408c8088e35207e0fbc0d5518daaaa070c193918caf8711a42368a569eb7079c2bb8f5aae3f462c1d4873f0b5a0ada7adc07303ce4d842b582870d2a51c2740d0131eb63f6c7ec971f1d0240c2be0d1930cbd5efe8088e3503ea3f5abdec5e922f11d7e2d3875f0c355eee32f91952a995ee6b9e9204af6f5ed42f994710aee1a52bdac5a10b4a0aca927ca5914be294c9278a5caf67168c1d755df809a0ada64acc9506b6577cbd9817f222e1e343e888692ba24b1c5e857b38d4e2c7264acc9506aa5ecaaefd7b325be4cbcaef8aecaf672d0c5fb817f22325742bd8c0c115595ebe1ad9730af5b0cdc8e157ab869e4a841595729a71e2bd2025c04b0be211d4b9457a986d20dac8b757a789ea13ec59e57a599a21554abc8826af472dbcb8b8ae080a70d34029579b80e65692025c4750096107cbcd847500965e862f5919b08315cde29b9736af3f0a240b0579da7f653aa668c4f509f63342ab7c24d008a55babcdc04b08ea107c2a680a30096004c00a84752322194c2f385eb2ac254cc2c394f105161ce41a3979b009a013c158579b88ea012c20c57378aaa209441391170ef60984b74474b949a2b2c53985390e9553c6009801527d70d3c9d58708a3231434b9b4b5996a22d7c5ac95911599171652f93a914a5070e1c19554828714dc6ad40638022050a025c4750a9a012c8d380630ca64642092c1c30249018e0318733077e01d422a844f072a11d432f85eb0b89018e8de80628b8b0d1c1c285311a9e0e0caaa81372ec2009cad280b328e2511434a404b877e01d422a844f08ea153409e91a7068e1cccb9e875d00961714158804f0841012e2f5804a87070a241c153c98a1e51ca338c56f27d5171600885310705166e309919a8097004429883832aaa012c3384383864e0a2c1c14143809e2dfc0b041259d4a489c15b40a3824a050c0519767013e18d42a5847b08c21094211845f27a204649e4859b0afa56a42e253c98c6a152c23d84610846117c9e887270be2197c210971b26524f222e2c1410a9618d49e8807b21fe17142458fbf06e653c2bc8c33727955d460f584e0ae5b051c11e5437832e066410a459bab5206cca6982190d261a2c2cd40a3aece03ac07680ef021a1c9c0928143014611ec2a5863527f60504a1b845b21fa147c288972f097e12f410c86930d1617a4a335437ab5205042e296d1042e009c431848f1f7d028e2a5863508f64fec05185f10842107c32f83a5279245fc01393c1042e05548b753c98c0600040d6943722de4f22b74d22514715ac632985e90bda54ccbb155a9832e5e72aaec1b30431469629c91a4a987194c2f694692ec5519e1d680130b0d515eb0280d6a61f13fc651424389fe33120a1c6350a965d9c23d814308c2144428f845f024a090c987865f0282530c25e928d0231))))) (q (q (q (ReplayFast.packedGroup 6 0x197c2fd875d003e11021c1c079079d070e2e2865129aa012c2a6818b068e1ccc0e183829c2f3f6c8d24383ae3e0354aa68d652b01070e328854d083e10841df83c308a6113495080d50a621d740e183832f051716aef979508ce535402580a30a9a062c1a38733070a41042a393d11c2e04a42e28efd2b01171609480d52e6e55ecbe88287054a08642e24e179a9e03540b58fbf028e056c0ae97110cf21d2cac0904d2e725c9c70b8217004e4d248bc5727ae4e07a47ed5727a71e5bfa3a5c0d52af656c4b93874aae2303543ae82b7056a0c8c19393512e9a06ccbe58fdb1df65c44ac05041a08219e4be9814702d604a415497d12e823bf68268efcafa70354be7957b0ab2209c3a5877b2e4e5ba2be7d7a719a25bec1b39777aeee155a820c0d52f6e5f3c10c979f02520a9482097d181aa55ec2ac88271b9e1deca518a70af3f05ac15a8077050e5e7abe7c0d514b64106820974094b75cdcabd8a5b14ba296452f92c3146d5f2e0b582b500ee0c8c1438e1b03c55ede7ed82172e6a3beeabd8efaaf2b577ca6a804b0a9a5edc0c5873301aa117c1ca971f2f964a8c1e58423084a5e5430d57cba1fe3f6c10b97352a995f162ed8586af6f535432f55dfa9aa153423a842103161ccc32f85a92542466c3af95deae8f0d64ae8572786ce08f2a6ac04b0a9a196432694d503161ccc22f971f01aa5534ba3846d209a03048f1938f02e23acc2508bf4a9ab1934025865908be194c1df80d529aa5c6e6b29740a9ab0354b9354a7833a53522fdd71b22fe17eca5357a386ce46d277dc5c51df6297abced2a3079d5e3e21292a2a9ab0c8c14594d4aec745ec270459b8f56166aba5c2290c01465e1a691871a620ad40dc9196ae6f411471b8201202506467ed81912e6b5cd45c784ed17215cd627c84f317312e7e5cb84f9173d5ac62c3822329b555561a6978eaa0b185c1a686590b9a11848c3851108461d52a7dce4f2f46398aa74c56b079d50ee28f8511097d166e210834f0b364a84009804d28764eb2a51c34102e5527e1a78708a8b35d2c4344d579aae155a9a7c33729ad4c269848824a4ab14dc99751a5a06e411471b8ef707ee03f452b519785164b2a824d25508c91d561a795230e11183e1a0853706b647120c8c273209238dc81290451dee3f641f8825f03f22d92025c04b0c9218e4318862b03220d343aa860f1a6206e4b6c828b24951d5602580a30c92193432886390c6218ac0c891a70e66116422b8451069a5694038854d2ac2461c06d8f5b0a6256ec8fb841f06520cacb9b81b90eaa50c427348fd91fa02cc48b5187832e5eda7adc34d049a528c12841918322012c31586310c72194432684570c1e107ca2c460f8d261a2cb6c4191809618ac31884570c72194432680a3234e0d1c3998385293e09a406d841f29d206446ea9317288a5b620c8c7771fb65f0c7ad40b386b646d2025c0b30096195cbe2819088932b4c9d48ae0832302cc025865703210a9ea828d308097012c2a680b3055e028c39c844901e60dac0a0821f04e249e41a697c50ca6183c95582a704960ac48f98287051201248b1919102d6461c25e42a78c0600040a081b7069a55541d684c12b8a0a9c89644498166153402582af01461ce422486530c06000430a860f070a56ec0a092ab2ac20d340b597352aaa55cc07a83ad04961304ae29196889302cc0c8c04b069a56940a09734823f146c292845a8167012c051811f08ce11d422486570cb2111caf7854d0e720d1c05980f306d6050406a875d28b21a2c349867901b605ac0a391a503224d3cb7e9283042e08648d182a7231657141975283aec2058424584e1109e3f6cb58419182820a1ca7d82b11d4a3e2400a95c50fda077c7ed8a3715be52a456640b38a9a57bc39c8347070a5164ab08693075a1a2c33c81412bde527c06d816b2e6a57140a380f50eba4a0c8d280b3269e0644b7e9469065e122cb6c82a709c2176410c93032d632b34a548a36a8b30504a8282b6a5070a1cbaa80f502de02cc197411f8096153408f928303160d1c3998385028203c4079865f28b205aaa61d76102c1516630180010466530c143828928b2058410c854703665e72a61c43d2a3e186a220d44308814a0e2a6804b023e062c1a38733070a0504b9a80f5016605ac32f86030002530cab0823324265f2cae284c124d20f3c197815d054e4a0c9b093032bef5f0c78254c38282107c0b5971b077e1bac2fd91e90321047e2a680a30096194caf78739070a0d1ca6180f32a6657dc06a875d2ec6050407993c12f9e468c10481d3288a047c0b096b10a8e4feabe7c271041e0c8c8c582b50d165ac41cc83952f9b464425e57638282576cbb085f30b9a173c2e5919104e2467419182b12e5e461c0b555f78bce17aca11945928e21a2c0a095f72ec55166191828728b1530e2a680a30096194caf78739070a55840a095db2f9e17c41d694c2a69f5f342ac8825104e445c3bd934ea98717a40a084c12e6a5f2c34580f5072a02cca6157cf809615340a095db0ca657bcab080a30e720d1c7528323051651a4b6c85e70b9a0eb4be557cd88da3a82be5d1912e6a12f428b920eaf930d145f157c7a2de085abc0c35b29255d86008828902763a92baec1970336092aab7c0d1036e55ba9a7d34f271e5d749ea826106be2f62baecaf52752) (q (ReplayFast.packedGroup 6 0x194c03b85e92b525d4c22180db01da03ac08591792a765b4424b854727f6009c293c1371f7d125e43197572e0e3344bd38261222e1f441b3904d192a574427684f917d1110e22f929102320e548b793eb208215f203bc1910ca64694025854d0146463439c85c1069e11ec03b81c32ed6461c06d80ed0216093c12892a1036e0c8c111978d0886179c20c8395077e47bc2c393ab0d7e59f2221c54d0d861ce422197072e6a3344bd382a984c2445c3e894ee80ef0644329918d0096028c2a68739234a17041ba834f0d8611ec154854727f6110c1df95a30bce17ac03b8527294e4a6a221c54727f64e241a7971f088603ac085875d0786527c8c885cd0be6576cbda813d29d50f0e2a393fb0b421be42f9978b0b965c12154c1910ca64694025918d0146153439c85c106ea0d3c361847b0dfa179c2f583c301da042c3ae82a9293e51c428693fb294d0aa61a786890df2125c14482a929f9125e94d81212ebe5754bac412188aa46b44288497024205aa1e1c45f02320e541e194a71a26515c057832e8dfb413422180db2f1a5c1c27d8c948887117c94885cd24b6527a0c8d18d0096028c2a68739234a17041ba834f0d8611ec32f86030c1a1bdc30b80010322085ca69916f08be03b4075822b22f215e4ba641918a9a028c39c834f009611ec32f86f72a52184c30b860d0d8651c414581910a8e55949fd92ef1fb6161c06d83c9083e20d4b7f97072f02493a0c8c34f009611ec32f86130dee185ca38828b0512180c00086fd092e064420f93e5235a166a0c8d71f0322036c9b084431069064622f916f032117061a7847b01de09cc22f929102324d7c0cc85db072a54d432986f70c2e166ca6990ff01ae007c2e051a580961534051918d0e7211ec0a086910a5e130425f848f03a203b40759199056d0c168268555060a209446d88bd11da444cac7518d8306012a826c5370a7214d45a45041884602bc3004efd8b5a466a77dc0df2e2d385e29b853914992da63bd91e301720d34a41825094ef0a2c345867694b729dc51d47e9a1fe117a3a5c0df297d17ee5b48b6f2b222d8a2e2d5a90be517061ca92a30796471a221cfdb2e69070e1a686590ca654749488443230e0e542e6873903864fac19495428887146c29284608387196432692910b9a194c1ca950527e64faa03bc47500c752ac20f404b80c60d3402580a300ee119c23a86510cae196495591a70e660e14aaa84431c761104b9781c30252058c15283a30b825bec2ab88271b9e13d412145c18ab2209c3bd8a5b017205c20e1d5551c761104b9781b7069a461c0b5814703865f3c2e041c38a8e3efc0e145c1aaaa4aac1a68a5b283a55bc11f8017003e51140b082872931110e03b847500c6195caaa918b036e06e48d38651009648041c2865925560d348c380a3072a45b47ed844302820a9c34595c502d6014cb58807924a20f24197823f2dd63bea221c0770cb219440258063234e4804955916d1fb610fc22183950cae55540db81b90e6615341c2834d230e11d423380a30a62170409481370b8a5cd41e583c9004e47bc3a594da8b8b45b42ac8efb104e02e4abc45c182d601e4bc2918c8747151c27140778746018c02580a3234e1ccc1c285c10c3a192431c86310c5617143f491e710ae4aac1a695552e5e01dc0118397003a55bc22e81e70a8e5eda03bd55503720d348c392ab0b0e0a2c2fd81e703ca01dc00b82e30d6255bc52d8cd12e865e9c23697a28bf74aac2fd47e980c6192431586310c724aac1ca916d0bf73f6c2fd474b82de51122fdc34d230e5554be181b91e0a161c33591fe8b8b018c2e0864907464f94210834d230e18ac318955503724a842c381410d16465a2e0c3a300c6469c95583850e66012c051845f0cbe48048b686031fb600042e085c52f86385c92785370aae209441391170ef6447ca588301068a2974b7e944116d9171622f8395069a1eac21093330516511412082b101ba51e22e0c34d0042065c0ce975d24920ac21d1c06300961934329845f0b9a0e8cbb585f3035a55521d1c54d0146018c025864d2522117c1ca85cd03160e149008733069a194c8c381d107a20efc1e185eb080a17c468996b1294e45b4a22947504420d34b9e9555036e47bc09b8127028e0554b8d957b2b6208f41b385c08387056c9e887e880c7012c05181c30746119c23a86510cae1964af7814102d6051c2a68739068e0e1406a80630a8e122c7df815b02ba4f442e28e3b09c212fcb9786a10cf21a2c10c874b109e3f6c927921f25065bf22e2c5470b8a50dc10c8217036645bc9a480268b8b458c7ed8efb249e14dc2ab8825104e44fc3bd8a37271e2b32031c5fb1c76110425f84bd0d260eb400680628883145cb7943a383861534051804b08821924af7862b0c6218e4326814102d61ce41a38385074617142a3848b02b605748bc8fdb042e3bf442b965509c13bf693495f68b8b0e0c42b91e7097e12f4349868b1dae0e4c01491e50b0e46740128160874705040b5841f27ca10841df83c307460e942e29437042e4b2c345979e8b8b5d84752828702c111060a0816b08be4a440e8839500f212fc25e86910d261a2c39c8347070a11042e285fb25460f2421194668bf749a403c90ff042e4674a6145c588be0e5443191ed0a8e56a4977444188be0e5420283a501aa) (ReplayFast.packedGroup 6 0xf541f78ce8a72b1bac374851b0dce172c36293bf0b0d4db66d283e11b3536ae36686d91b554d869b083d707c236ea9b0cdd307da36c29aecd690d9e363a9abc40707594d361068d7d261335a436c8d78a5db1bac3748197072616c42c352d780da010410380a6a56f16b473e45d58b9217541094d5b86b6356a94dc4fb1b314a2e1ac8539238920ae29c882aa5071dec88f880924b746e494c524f85e6579a8fed1fd249e396a928c04d231b010c0b550c9a31a432485183e7219d3d0614b82991e81493e85183ef219d47f68fe8e6507b242da8fec3d507c6394a8c6d18d216e0f4c86e518d87660f6c8c651eb83de3f8a8e3c2bd0f324832839c5c723d541ae83983d520d5463685683d52191421e8c69086a34b13b46c1519786b614ec9b694cea31b55c484a51058ef636427fdc52b09753fd67fd83d51fe9391e0f78e289c57150497845178a2e1592711d1051c46391c0f78e2aa20b44140fd81f51f1544167d881f11fd9355e29b8d56a0830d2496b4fbfa2be154a752c34b0e0539f629591209b2b15448ae92989ab70ce46cc8143104e20bc88f87db1a6b556c365837c9a270a1c9254cbf851618b46ca471f86e61c7a64ac5e90cbd2fa619982f922492e7e1b392fc96bf0cccb2e4b598a6a13d42aa49fd867a05ca4efc07327a5245ebce845e92030d940a144d58a7a13521d0c05b0741166e19b859a91fb0d7ca1f48bd81e24d2231ec63d2a65218619480010c060c5c1284627a76e189a427d33d1a6920d619d91048eab14fc9ca46fd8a7621822fdc3612699170603c935c8a0f0e942838026892f11a42ac445986c2304a090c337024111260b6967a879b0d9445e43c38a6e4c242aa4305aefe5e5c134ce4f07d2398a0dec2b324d60ac20b8cef700ef5cec7ec405f868205d2014c0770c9a00a402f92ab0eee3f6c1a68649230e012c23d8457083e03ac076861d014615340c187390dfa4d5c2e0405f809611ec03b864d0052115c20f845901d603b406d826900be50dc10b82191e9206cc14383cd0306009c2c183990c5618c431c864d0c92028c2a687390d86213c1a795ef09c220d41e183050eba0d4c197405f809600a408580770c9a00a43bb8fdb04d2012c23d8457083e116407580ed01b618ac31886390c92028c2a6875d03061ce436195ef00be0a1c1e6817113be39f20b8c34f2a4657e49e6947080bf153439c95ef069e1b0c20f8375092e51148a191f925161d52014c077009611ec051854d0232060c014864d043206cc31c92ab00be4c5c10b94370c5618c432487390d8605c406b834f004605bc9f5858727560b5c9e441718c6218e422191788053012c23d8077023202e40c1862b0c6218e432686490c3a028c2a687390d860d3caf788fd1fb623740de9187019603340148287079a05c42aa85fb27564fac01397ab10ae10841e5973482e31874412911302e222cc9ac891682e3209c3bd834f230e18ac31893ab02e2465a014c34f230e02e41ba84490bf64eac9f58d310a2a215c0dc823f005117eea2184ff120117061a791870c5618c42e0444991ba155422488272a922e320dec04b08f601dc08c863900be028c32686490c6218ac2a681830e7223f47ed88dd2bde0d3c361861d106a003c00b801f0042008c0b793ab27d6143c28681bd050e3a9419797ab0252058c1a9842105ca1a842fd8b9f2e0e1c4caee910291bb14dc29c8ae08bf715546ad88272f322d7a0dec05f0a9a1ce41a786c3017218741ba832f288a09ec8fc81bd0252058c272904d16b25e9437184492ed25e9c19a835b0bf64d6410e91fc889311242aa91b326b106f605c816b037a0584b368b9f2e0e5bfc29b833506b623740ba4835869e515c06b831b106923f60cc81e722da007442b93ea90a30c441714835869e0054009804929e2011c9d585150b6657aa37ec90108d223f20ded2b704f606f429c8555104a209c889877b26b248945af45c1a756465a2cdc3412f9105c609481708afb2c646d68b3087870f0c4f384ed13c50f3609b815502d500a61ca974d288a0f340144497ae6a20d2221c017001a035a1e1c4f309f227f2115cbe527522f320e1d22517990486942817480ef1534051918d0e720d3c361804b08f6469403b82870386036c07680eb02161d74090854702ba149cace83bf27f605acb8f813d004e06644ef95292b5239f41e18fda8243012c2a680a3231a1ce48d28077050e070c076810b0eba0d3c361847b0242185c12782510cbe06dc18e8fad05be4a540b195f48243012c2a680a3231a1ce48d28077050e070c076810b0eba03ac07780db069e11ec115865f024256a4ba9951310c64644a4f8e69088605ac158814702aa0824013919d06a6125c1824443850e04a409b8163004e0b8c1a984428243153439c834f050e5ed436194710d121be42be844f024115f614397b528e239a42be975f08320374158457d8be6173c1729757028e125ebe78469197d08ae06d854d0e720d3c361860d0dee08aca9492ed056a534c1978129026e0d4c0138443860a5da466897a704c2490c88141c3869e11ec08c96050386035cbc784428387070c30b865e88870d3cb02845f072a4a4406b8021015e110c32985cd28d24faa221c45f072a0d3c32f86f725da166c87f82168323554c130407780961534051918d0e7246942e0847b0322))) (q (ReplayFast.packedGroup 6 0x27e43e184ba93f30e548c888570c6a036c4fa826111a525f621984311a1d240e31a845a90ab1dec88f8d91094a4a623cec1850f391e6e1c983990a561e6c3e1d4b909791e7644883450f2a1e0c42f92990cf21e6c96989e28f370e4c1cc8ffa8d8b126437686e1072636dc29891350a6610bc3e546858aae14e446946438c0602e468745dd893e1284a5b45b58726371c6e4855b2269163e88f877b07264a646c886790252128c26089e287e30e541c983f507c642621e0c9f113c6453c4be43a1807a514a17fc48b2b8e4bc2104c6911a25022e25e9311097d021e027802b237a4f1a015c02b010e378c10492ed1b3e1b4436c8ded0b96379a043c2092316082404383a101164aa497682ff0822103c20183c10412103c1d086d91af90f063738d231b4e33946cd8dab0bb235447a681f90f350e8604580872552349c1048da525da16d417f918b0822103c2018cef1be6374c016820100b648ea043c2092542022c1048fa906320c9c925402b84124bb401585d708ce174408f402ba6ba00ac104858f082635f2015c02b0d0a0e846b8402b8766119c375820907261ba42d887c307820824976808b0056021c6c08d7d13f2172467e91291b09021e1d984670f3a33ca015c3f119c6177c1d9820925da17741e0808b05fe1b9c02d94b50c861e6c42a808700561b1242ac3c1011603fc362479b8eae471c62546438782022c6af8d6113f2501467c43f184124bb42e8935c87830f04671808b04123e24301832b0632094423383f10f36082497685250a36117432180690212481a1f8c3f10f370824366c40723150f06233820925da01fc8c585e707811a16233820925da177c2c783c18782107a2c7d18b04110fc6233811e841335b43cd83f1041235f41ca86e9032e163c42a86d30d9a381470386850bae4cca42ac3950dd61494196851b0a26065c6fa8df70b561b1c42a43f187e235c2342c6eb0dca57821f8c3f11aea240c342864d1b251a166b6808b086210cc3428e0113f23422342c9031ada10cc1f883b30a4a146c22e808b0eee33f46a680470d0a0fc41d9808b03f2338c03481092801240e1d983f1023d1e762e4811e8d0b35b4342879b88620fc46ba46858d0a0fc417f879b1bd21e746f385b9251e12846f1479b8b1e1a1409495c507e20ecc17f808b0f36177c20b8b8f094212946fb479b8d0a04a4ae282ff011610cc3cd84a5171e240c6c0808b0dd61ba40cb89f90b5634242f385868f87479408f479b811638144fc8d0a8d0b1e6c34283f101164aa46f58d9f0dae378a3cec6531bdd1e6e218843301161b1667e89f91b011a166938d2307e20ecc17f808b06321b9419381972b8a1b142d785a52a3e34ac20b86848d8b1b143688d2c8d8b1b141d986eb0dd2146c290879b09c645ec68e879d0db234a23cec5cb0f391e6e4838b910b0e172c20b46c58dd21b9c26384cb1a2e45ec68e923d057a1b1436c85cb1a510fc61f8858f8b5e1e6a1f8cd7907e2163c70186d71b4d1a165ca8b8f0d0a2dd23cdc08b0dd21b9495495c50d290fc632c8d9285ff0f441f882ff2316339a17fc3f10116010417f96351f521e6c9b08dd68f370fc404582ff1f520104b1a879b07ae34da3cdd3611b7d0bfe67a80690a3600741f886eb0a4a1ba40cb82ff0f36375c2d28d550b0d1e6e67a806b07e234e40368d5900d23454047808b0a4a146c19083271ac607dc16182df14a62b4c06f8b630c72119217fccf5052a0c84035806d01161b9437383271a7e0f846b182df1aba34ec16181f71dca2e145c38ad30f361b3c1b387c31d160bfc435833927fd358e1f8936c9a7f33d4034851b07e2149469f8d7d1aab17242324d3f99ea007437586e9032e4bb42c385a51b7e34de1ea8df299eb022c02083d1014e045c1e883f1231633a66748cf51ba60f4c6f14cf587ce0f546e64ce99b6236d41ed8dba87e30f441f8918b1ad9215642a8df887e30e841f68d78874335f4104c1970b4a34ba045c3a11ae2022c104819707e216bc6be858f99ea35a21f8c6eb0dd20e54be243a1a69a338c04582091afa022c1d092ed0bb24d721d0c3a11ada362402d81ed0dd21b942d78ce90eb2459434a849907e10e862c781ed07421b546d2458f8da636ea1f8c58f07e2491a625c75723a641cc26386be8f3b1ba437386bb0d7a131c15e8d3e8117022c9a68216811717a40454623989631f41778c54811b158c6f1408b832e16946978d371ad2022c9a686eb0dd24bb42c386231b6200c467381ed0dd21b9c6aa8d591bb202343ce922924ad188e31183d91ac6363c193832105c207b43738d970da235726cbc2c5136a1a9469f4d638dd21b9c6aac6bb02ba1af269fd23520e5188e0f686e90dce35542e386231b8a1aec35e84c7057a339c906923927d1188e6aa81ed011a1e743f886231b7534de9a68ce29a5f1bac37483952c9d33d636c86d51bed33a61f8922e81174d3410b85e9032e0c9c19082df269a085c2d293950dd61ba4976808b0b0d26964da86a51349022e1ca832706420b7c0f6808b19ca354469b8da51b3633a46cb408b8a3614841ca84eb011634bc6ac8d5d1ac6132416389a481170e54673851b0a4213ac67a8d3f1a76022c69c4cf5872a1b9c16189b5134a1a9467a8dd91b8a37e4674c03123ad339e6738cef1ba60f646dd4ce799d2339c1f18db099d3) (q (ReplayFast.packedGroup 6 0xbf484345b588fe11f468085430b6a19342b24d0d841a0712685c52d0a8a1ca42b24d01872a0e4c23f855b88e6105a23fc03508fe061c4dd447f806a3404685855b0dca11fc4f84d0b8ac6007400a80231a16224406880c11a19342e08a875c9a030e541cb854308ba036c2da8035003a008c19b818511a603d432289f50a7e447267ac4e913e128568a48cf6912b0e541cc83f18a82138a105d0351f2e08c474d408d89d222a201ac03507e20f6c105808d0726408a046c03507e20f841058393204e196404643f184160e541c99020841700d41ea83e71a02023401a83ed07aa0e5432c9032811b0fc41e8801d002a33d444a80351a16346c01a83f1072a0e4c046820b2146059c0b48f37094213fc50a420b83da0e541c983d507c242f40b3816904163dbc79994031fe9346e1ca839320d534561c983991dbd342e27b80349a0713a45154a15872a0e4c50282ff142933d61ca8393219100d61c98cf5006a340a450c52d022715042b240359a160fc4450820b19ea07b48098fd9006a1e443cc920d02ce5c3201ac3931a160fc44509025041a3e6c68a904703da073401a822d1d3e044caf948a199ea22841eb90449a2f3b442678e7a9a2b195432b90ed072633d41eb90b69a170e5481883931a1641141eb90249a170e4c68183d1003a0fc41c9941b0caa3a7c8128437208d340e81b83d32049225608b80a687e30fc41c98395112a340c6724d05adde2172681c65923f93396bbf83e307f20fbc84e489587e2340c32c889519c9340e1c9839523f922561ca8393112a1e761ea83e11ca10fc61f8879c99cb0e541c994fa98970e541cc8f82912b392c1f68e588ab70e5c1cc855a8f3b0e541c9879d1c9e395c1e98e5c8f3b0e541c9879d072a0e4c85283d921811a1629c835f2eed16d62a193fa89d31274342808d8b6a0e541c9808d112a13a423385631a0a0f546ed408d8b6a0e541c98ce908ce158c04683d51bbd22561ca839707260e6467290c90ab7157c2ad85288b6b0e541cb8393073216d423390c90ac2157467484e90a511a161c983950d0a312c44a849d1a020f9c8104d01872a40ba44ac49d07260f6c1ea902287e30fc41ca83931129312e450849d18960f4c67ac3952061312e3429036921b0d64b9848a18726409244ac7c31c960f6c72647c387ce0f5472a479d87d60f7c84d43f187de0fc2342c34507261a143e18a05112a312c48688a1030623844e783590f3a53b2450c015004612741ca83931142034406080811c1e386470683d70cb23852625cc4b0f8615fc2bc85710b0633d4a088823227a180ca378ce7131a0454a9d4cf58d0a1f0c50283450afe15e42b8858310ba217c3a887db19fe4894450946f030623844e793cb249e0be44d5898d069a344a625c7c30d0a28141a286ed0afe15e42b885830cf21a5c94c82950282217442f8ce70ea21f6c0c189cf249e48944d5946f16d30a1c1a69324912b1a143e18a05068a0e4c08b88a102d2346c26047c388f61a1423386ed002a0e4c01180d10f8614c444a8cff01821dec5b48d031a02209c89a85330aad2da6233849d072a1dec3c1882710be1564a0883ed07aa10dc76086591d851f0e233849d0f86209c27f8558910733e467f47c387261e723cdc193032a1eb2342c47b08ce127434284f90ab2209c3bd914f0f36447ca088603093a0f4437695b5289a2da443e479b99fe220a342d14f08f6339a24ec49d1a161e6c23f8a05229e17766798ce688ff12742ee8395072611fc34245dd893a1e6c67a87c3002a008c0688c4b1a2a177444a80c108fa15847654d158abe158486e4c4b99ea1f0c62585dd011a34142a191349a0b37842b18dfa811b02346ff4c4b802a008c24e80d10f361f0c44a80c108fa34147658d070aba44d23cdcd0b093a1e6c6254cf3872a0e4c6794d0b99ea342c413877b223e478c21b94109a171f0c24e85570a6614e429b88ed1a130e541cb8475120533e606092c099eb1f0c1c98cf9215a16d467a849d072a0e5c684929910ba20242ab8533082e193422d4d098f860e4c67c8d090dae418a684c7c30726429467cc475093916d667c85630abe16d267cc393215a36d46d98ce499eb1274625c3950726312c679c4770d09312e37685710b060e4c4508ce7005e453c89e8697140a2174260875129591f0e24e8467072a0e4c20c87c30142312a677c35b06f9312e2c186ed0ae21e6c34a8393189619f44be90bf1b8637046724c4b802a008c0688393112a03044be8ebb1a02157462547c388ce0e4c1ca87c308321bb42b880150b06008c4be80a11142339c06880c1005e19fc34b8eb899cf2284017898c98970e4c75d8d03189533962ae8c4b8ac244d23e1cc4b0f862e3c4134c4b88ce0e4c1ca84190a66312c0b393be989714dc29a853308ce0e541cb890314451f0e3e1855508ce0e541c9841910ab13d423680a111351f0e5c7878708ce0e541c98419072e0e642a383a308ba051c06d817b0142163a3cec77b223e509c6c846c587260e54342c0a10831163e2368872893b1e744f587c30d0a1e741c98825104e1dec88f858f1b22478c94c9411025219e426089e310aa12746dd86c48f871f0c5c7c3450ef6447c4fcd56923c51f0e233879d13d60e541cb83990f0e209c3e189e3234a279c2a383a308ba051c06d971311a51f0e23383930732) (ReplayFast.packedGroup 6 0x20bc3ed88f186b659ca1e6c49d14462844276849d079a457c6c143cd802a0cdc1e68174802b23c4679801513551fee40387fa91e3005423f818a91cf36648e0857e916f445c889910112ae4cba459c5450e3915fe19b8cee8ae30dc439141258a8e2572046c36d1a6d008e77f96bb20b500761b59152802b00540c188b3004611fc24e89030afe15e42b883950b065b64473808d146a25ac06f92df2a3a3c0a00ac02308fe12744818125016615e42b88395003a00541cb836b2402087c8a980db116e239c51a892b04c24b7c23387870d4a116c08f851d0a8e3eacb4a8a1c916f049410f836b0306008c23f849d12060234495846708de163c67a487d81660e5443e48b3830604941a4960b004615fc2bc85710b0602344b596d92a5a239a011c1250046185c39988e112ca0d240c1956f115f3e3c1c448a98a6e225243ec47b08bd21ce39591be89d319f48e843c19f3a38e40fd9014824b060c092846708fe12741e0887d10e614e469d43c189d20f02448d33f104d0f0623f849d024a119c1e088a9116e02fc9c7877f08ea1d9c9cd88d289d30494233847f093a13a4481889089d30494233847f093a14e42ab88270ef6209488b83c103065b04274836b222e098406d80b30af20074b3b8273064653cc0f448a9916622a429c939e91534e3c4784891928e23b429c93a08e831d0445781ef2ba521fe2b88583072627aa274c87f271e246a1e0c01d0af20f04274836922f2060c23f94d10af215fc2c185712db212740598395072e11942998035112113a60c1812508ce11fc24e88a907120d2c27448a9824a119c23f849d0e6613a6473853909d10c3e3718367061d13a6274939f11510f061e081250cb20dac092846708fe1274059960b062a0d2c9a5892b91ce28d429c967723010f062b880151256582c1a58347078124ae2b880150e6624ac1e0c1c7078208624e3c67f1b290f062b885830d2e0f02495c73308fe060c49580a5006a33d2495c04b0939215607782728b1f0e541c985f12ee1049623f849d0b1e21540c1812490ab24ac81d88550b1e194c01a80150046035c4e38eca9257163c30180b30cc21ccc01a892a93e308c481d49dd81823a72362c5372749163e36280150046035c2c7857f0ae2186c1c9903b1d3a10dc8114855816615fc2b886630cbe1ccc30d458f8b1e1b161a58395016615fc2bc85710b06117c36294f52db1163e1c98395083211fc24e80b3072e116cad1845f0a96036c362858f146a21547de492b9256182c4f848cf865634fa464d149104522be7e981f320290f3606088ae816702cc23f849c816718e405988c90a6e1874a2c9359079a1c4a059c8cf0c72232429b80b30c3a0e5423488d325c64d64434878d101205fc0be80db028e559c5ac89e6919f33cc4648537016618741ca801d072e008c236863910fe0d943898869101203d422e854716b2226a092c46d0249232605988c90c9a240c1ca8393119e105c4fa48cf872a0e4c234903920460f5c81748c992060e4c464846d08d222bc4fa88cf0c8e41644dac4312059233e0508d2a9193410c059c903016611d42dac03513e902ce46484670c3a02cc2da48c9919e19443258467120618744e789b5236a0d9c1b088c8936b273c2bc858311da1af44e789b5072a0e643428a35028e05349b28a230a1a13aa4e7c3470f61233e3288903139e187423388cf030634b2467c467120618746aa89dd236a0d9c4674d558c3a240c23386510166273e51a80150046273c06b89471aa3032475346cf834239fa363c6cf0d8e43e4365908e8d8f1b1c36a90968d9f425487d86cf21ed353606d80b9023126964d286a70d52288a69fc02b049934ee9cf9224946b13a451a4d398a6e14e44764d37869650ba696c537236a155c1808367104e4f844394d2b872a0e4c23b841a9a530ce48e14d2785d60cccb5693dc9a3b3efcb124d17866e4a2a4b5c4e912d5342606d84672e4124fe8e0837c915322a49c7893e9a07028ca8c4a2faf32209a515c7272ad5273e1a888e10c2e5b2cb7149bb85e60e02481c9bb06ee15340c5847b120526ee2a586351a12361c4d5c03513750f061c980a502d200d426083c084ab095416f47858f0a154a473c4e911cd240e1ca83970a96240a4acd4e507112246448892b11a647344ac498d8d0244ca470c3510c2e1c0a3c0c35125cd12aeb129301095512763c089cf066e1274aa8837f06b223824b2c5710b061a5c34d89378a5e2446399861726c91e066818a2b069624443c087330c2e1c0c9b2852f2dc51e0649b8d1712ca08746818a2b069624444c6833d0e66560c1c48a2f06a60da491286e30f0226aa681c6ed1a05345e681834b1a2e582a68dc61724ed345e27487331455244614a89109a2b1ccc06c4d01a2564f2a673c347263d312e1a782b4940b187406d86a1250d177613e82ef0d524c4a24ec0350bba127451545dd8252283450281330bb927ae2608a0d0d2d177601a85dd13d528361c983990a5e12f24e3c0c9125527061ad814292af051c35084e69223060c673489588da155a446c6a1189516d631c91b506ca255a23fc18508fe16d40c38395072611f420c81691a2a270400a8167112a271c278888d0af2160c01180d101823afc68b86bb0a8a34222dac47f072634042f885710b0616d4296852b0ac21a542748911141a)))) (q (q (ReplayFast.packedGroup 6 0x2e921e0c51d0a461382025d2090a3a148c0258ad30d56138456d404b8c3a1474291921d2c5e051c27583c11a7a012c5c243c19746012e344862c802b0c9c1b5821f068e450c89683c1002a1da41e0836b064e087c1a3944502a252f41c48249056e169c3e1810b0c92213ca25804a8f8709d44ac826e802b44440dc804700291da61e080b906d6087c1a39445064e450ca5e83890e661cdc93c862d005e4804427810b2bd23d6c56386790c06562a1e0c327225e0dac896821f068e44dc12581b707822f040788e1a820b04143b485568f3b00bc55943c1868e087c125836b064e3f0c2d59445228618b490080730039054610f8327068e0dac0a8948510c20cba152c07500f609ba0a8c36b043e0f048888347064e0a9419781ad02de461c1cb956f0b3a0454137916302a10f061938603000244bc1b5821f16ae15ac2ce826f078207a40c19616860b339418287c30f3a392a1e0cb570b3e05a495541ff8782363c0fe81fe9b1f387c1008f9296af0dac1938603000244b41a39143008a0052193c347064e1b94374802b05662d5c46785a70d2a0d1c193802b05620dac1958b57049658141c4813b1b1d2d5e0c180d5068e0c9c01582b102520acc08f86e90dca05a40a086952f6a169ca3b94c510fa2d749968b569b1f00ac19588cf049619244274d8589e256fa6c0c6e10f8d142621c8509095135f61ac94910e9535e619196769aeb44fc3e84d71aace117c6b7c1470c3a487237ec6810df935b62d088149ad319149004d639a1a1c826b0c6b30d5a161a6afd2fd221a15fa6aec5390e95356619c946c9aab0efc1d14303843e0c0a6a5c21f22e60c0e13791410606092a6a4c3372aa215fa6a3c129220934fe88b91009a73152438e4d3788e64992699c77b223e364489886f29a5b1ca4695c34f0e0934962a2852d0e42343439144ab826612aa31fc63f0c76161a120c241048e0cba691c2c705863f82162cf5f058a3d4a04ac09d012a009a68cc691224134362e891670bee1c1a684c5f70ba6161a160c11d05820a143b9815299fb214c42e91170ea205fc67acd911ade478a679c541252533be0238245055a4e1265fc6c11e861aea00ac015197d141e00a850699d30054b584ce3802a4faa5e0c01529d52dce00a974c96e30054b704a35802a5b92511c015236d287600a969a94230054b474a0d802a4bca4fac0151a9527ae00a92ee93cf005496549e3802a4fb24d5c01524e51fb600a87ec934b0054a3d496b802a50aa4b2c01528a9257600a9334909f005442741a9802a06a24acc01527cd255e00a93328c5b00543164947802a4fd2495c01522e9241e00a93ac920700549d548ed802a4c8a313c0150c4d236e00a91ee91a700548e44707802a1c1a2c3c0150b0d009e00a8026916f0d1c4ac489b80864d5a446c0411a191f863f08fba90ff010c1d545c5907a0b8c0f1411fa612047a2ddc5bb2441144e37485130dca148434b86990b5a12f228dc6991e1612f208fcd7d0a36047a25dc0152b525a8a08fcd930a421b9437485c52c1e144c08f85a3097619646bc8d891aea21fc6b68ce3093e0fd463045c586320c9cbda811f8b8a34bc08f45c58af6171243fc02b1ad2350c14c8d888a3735f401586e906320c84372832702ce05a4158888d007a044473782df0b1e146cb07887e8a37148428d84e500560c9c18c82b11ad235e4190832705be34cc6c782c7099a313a446c02b064e0c641588d930656144c290824b0ca621f423184bd111a168443f8bc117860e746dd8dc30946349243fc02b10fd22362908513097a1b94015832706320ac4374869d0cb2223443fc87f1a8e352414d8d18911b2f0448f8d2f19d121fe6d48299053a348a43ec02b1a8633f41188d80823f193432c811e8b6b13dc66d458f8dd21b9cacc458396e20bcc5b945798ad61aea24ec359220d11fe87091192d810e6600a8251049a02b48c24397802a0dbc10f8287225e52f40b788612c0a009cbaa963c872b0db4972439386460c541584237834208da181c0150b564f9a154c01503521d72092c12505523b142188eb4855310d421b90a4824b435c7678433216102ce27d96f4806b0c0c1be401588fe1274481847f093a00541ca8d3907260aa409280b3006a234c27d88b713c61de41cb945f10fd02ce092888d01650e5e1548141006a283467a40b3872e0e4c96f80db01650e5e1548396824b0aa40928397806a234a092c393024a4b7c06d8397016611fc27a849c81670e4c23f849d002a34e49978869101202cc1ca855908ce117a1cbc39308fe127400a82a906b6279c27f8142824b15e42c186bb055200541c9847f093a02cc1ca8397134a0e644f384ff0b1e226c2378559104a1d5488b910104c25b040a380db024a451448382fd2e05163e1cc847f093a005415489e709fe5bd406d887c87331a941c942a9872602cc1ca847508be036c15494e7055202cc1cb84752b4600541c9835b08fe12741cc83cd89ea050a154c395016611d422f80db072e568c2c780150726236c154890687330e4c35288da872716d4476847f07260e641e6847f093a00540598395072e151cad18d0908c90e6600a88ed06b211fc24e8d3907310e4e00a83370b6a0284476847f093a00541ca83930832119c9454399802a0cdc059839507260e64a6b91c50252119cbe6491b9b32) (q (ReplayFast.packedGroup 6 0x270492089928d3b21b40c694b72ab6214c88b88c106b214e40bf910100ba046c67e4025857236ac0128989131e25fcaad885d101222ac29c88c0804b0094009814505721a744378a268d3b36ac2b985850d3a2684504896d11a9268609984fb1e7921be8a78a00909b19e4426484fa6c6159215cc92f057206740c289a1109e2d5c920886e9343263c47188a505f20d64aa54999830a21d249dc2f905e625c2427c5730b0a1a5c19b837f2e621f4c6d5877b109d24be15c81991b660c441a681ab10de24bc4d69515127524be0cc82b91b660c440d5886f032e0cdc1bf892f2e610ae615c872d0af6161490c93752a31260e1a68d96925f19e43e98d47056d23a615f877885c304a4a5042b9857223a41ad85850af61aec0cc819d125e0be417282e1028e0c446d988c113064bf488a95f0925f23a41ad892f1abe2862497c8e906b60cdc0cb892f1016352433c867f02520adc4c1492f86b6357a474c5850af61aec51888e9033206740cb82f905c226644c948e9866e24bc3e993cb11d124be0cb877b223e364494c913d025219e415b899285730ae450f89b113761f4488b93dd11d10ae619b819d032e0d6c4d0857f0fa21f4c889877b223e4bf450c880b1b22478c89e86790252260c15c834d019224ba4d0c2f3135a268435291969b1315149be4d858fa2445c88988b49acf0ce4b084d238fa6493a680c539299526661888da492db0ce417c8d012279254e8ae8b58929f1f6ca674921829a3612462c337110922d6130958526b122ae27d8554910b14e41be81210fa21f6405c9117101205fc2ab80db08ce0462437c35906aa2312427cd91109b04a473e47a981b6046237dc25f1fad0a7629b871284ab3c4c7be829d1e9508be0cc819d032e56a40b48d3d02ce1ea4117825505ca36f44bc831106e21a8415886fb109e006c01080f506e20d4cae887d122262134b2188c0909b3a2c4b6899301be0be477746fb90f221bc4558881066a3a2c886965e845f08bc44282f306aa43c443c422f845e542c49042c986e622d2117c33502ce05a40cc81971b4e1bec1aa82f31eb236846b38f931fa63a6416487d1045e1f1237dc19d032e02fc74c8e9f05f21b5c4b88ea329523a9c15886fb13591ea6ad481670af6065c69e8169046216140ce87a91332213445a831106e60ac435e89d91b1225ca45ac19903364fda426c99912a622240cc801b0042232c07a80df1de51ea669e88892b52059c0cc819d032e09541728dbd11960dc4350895301be4b7c4ec46dd86fa213436e42cdac0215fa118c8b50f5208c41b4836d062215ec2c2819d032e1af4aea8199058b253c16682c51eb10b361668d231fa5253e80e8d231ebd252e07a845e916b1ea41188369062206740cb88b511ea0ac40b495a8928706640cb8fa723d6407a45ac8b506d216141b6857b0d7a065c48fcfa51f261b447cd48b5916a07bc1c2901e916b16141b683690af61af40cc8fe11fa61b447ec47a98462247c1b588b9116a230410e833b06d223144a588b106a609f41b688e90dc634f43d4886e923f08c41b5836906da066400d81970042247c4c98943136225b44a589132b5234f407a88ab01be3b847758eef05863b7414b81651db1252e0cc8197039606847c0491f84620dac00d8021030603d41b4836d0af616144a586bd070a247c6c4952d1109247e0098021019e247c44080df1cd5252e118836b12960da41b5894f06da15ec2c286bd1b11008e30e80229b131a9c177901c90fb19fc4604231846236240c186e500260084067917f10f936266da85730b0a08c43728697126636226dac23106321b946d9c19d032e36961588d4f8282353a6cbc19d032e52ec159423183360674118834b1b6508c66d28d9704620d1c49d85730b0a1a5c4998347123e065c1c394b7212a3f440948f40846336941188d978336006c0ce832f1b4e1d72118c3871b4a365c6d38ea7032e08c47d34da78026008408880ce9b4b365c6da83472b52369c6d281871b6d36961a395a91b4e004c0108da49b4f15cc2c286970332065c47789331b4d36966d28dbb0306033a6d2c199032e08c46d24dbb8332065c7488e0903e239fa6dbc199033624240c18875271e1de488b88b10a721d2c9fb88f29b6b066c0ce8db3865e060c6ca4dab9b56263c3408a089b63065cb9f4dab8cfe19f44bf4da98332065c3a086531c45369e7d18fdf03e238f26d2ce1f1b3f3e4c0fa8f809b373e4c71781f11fa5365e000914322fe0e1c82c4d958026006c01080cf0eb9364e0cd819d0692461c913832e9b1f262433f8a269b170d24009819b032e0084ac34d3d813e56a2672c2eb0701338688287d2974b0bacb4a9622970f18d46bb4b5786b20d6c4744adb888a139a176c2ed05ee2662569c52d13db11e493249798af606642c2819d05be0b941b886ba92b325e433f89ec9267247c33f893a92331adc94b484f8d4206640ce88b5248205744a18f09126624623e1c31105bd1da617596cc8a3318343b487230a1a14648b383150c011da6188831d22ce144430046ab92d646aa1e0c6b31a710c9e17596bc854b026c0d7820e83531a447e0415183a64672025cac90d4e2a7a00ac01510c20c9c1b594bd043e0d1c1929605109e0e240a882b5056206b432681a92b560a940cb83972412362c670951f078219140258b870d52) (ReplayFast.packedGroup 6 0x33e00988ec8077004c41840278026234a012c0130e0d008600985868037009c009c025045e0bf40098199004a065c3a081ed0af615cc6f580a10be5004e0cc8025032e1d040f68013003616140108253019e583c0cd8deb1f263f4c80d8f511e9e029c34e900d07a2404c2e3849f00761f7c8e980e51eb205942608daa833708bc17e8024819f0084129822f06ee066a010c22f06ee0084067819b925e062a067c021114a08bc0cc8025032e1d042c288812c1e0bdc33f901a8043066c37e822f004a004c0cb80210dfe0d3c1a88881019e21e417b91da833708bc43a8253057221d41298231032e066c0cc80250e821bf4329824d1b2a19340ce822f06ee1b0c8a1873905920dc4176858112c25a74437458186e200940f682c904a61bf411789330b0121d60cb819b033200943a086fd0ca609340ce8231045e220443c82fd2da906761178377032e06741588129066e21d4a6b4231845e066401281970e8207b42bd85730be6028417e8dea845f08bc0c18231111208bc0cc8025032e1d0437e81ed0af615cc2c2819d05620acc0a086950be61ccc39880a1137a272c27d8db0911308bc0cc8025032e1d0437e81ed0af615cc1888319134222241a6834f124a17cc0508e031b5122261888319134208c64b9822f033200940cb874103da15ec2b985f301420bec6f5422f80260084117888901a23812117c2311b1608c412989d31306094c4e98199004a065c3a0858512e6583c45882fb045e3ed2118c025002600841188925019e222405f88c0917302840144835834220d243ac87506ae0d6416488b88dfb250c012469d804a06640cb8f971faa07bc807422f804a06647ef81ef2035009647786fd045e06640cb820f1a7a05a434e802504a6232c44040258dfa08bc0cc8197041e05a434e80a511de00942b985850d2e41748278d8f09fe2562477c8ef0dfa08bc0cb8653049e34f4b0348efacc61bf2465c197203e5b247934025832e066c37e822f004a0d4412581852c0d009637e822f004a1a741a68d4e804b061c15c89d30dfa15cc0cc8585032e1a5c01288b11f46083c80d81691e4922c633f89728303036c0c0487596ae27641b388ca8dfb23bc37e88f9131e08c237ec8b10dfa244c29f88ef04a621d419b835903320dfc3e891172226098445a8e8b0e26036c47986a10c3a008c398847b1212074434f92fd09fe241490d88fe8dfb23bc39388b1121e2424477825310ea0cdc1ac869f09ea13fc48288ff2396028437e88c4921f23bc129899891df22c470488f906b2243c703946311dd3826487819b032e08c47028349017209343018d0e9c0f0ce40cb837f2d2a1f4a702c19b032e49841184e038c16274a28ec31f0a3a1c8a700c2f721e137fe06493412449289e08d8033098926b60f7900a92cf423c7f881f31f71238e411860b242116062c285730b0215ecb6c8199114a259c48788e3135a037c17881cb2df23bb429c872d144d37ee4fc85569bf314ac23e85649ab70dfc3e8911324aa1f4c88f955b0d92356a6f7c35712ff19fcb98493ba226445c29f8def02f924ce051893b12fe1f4c88f955b268e24ca6fbd2cf173d37d60a3951a9be7445c88995f11bdf4c6c7454deb8332065c6cd4de9896e0e9c93a4de783aa03cc1394de3a9522ce26efd1632ec5376e33185f70cc90b5616c82d5065d376608d805d0e75131602e80ab0989375e14693669ba716942e6840d0be536de03d8db69b9b013c8be4dc98b42167c3804ab18a8a14ac2f9847d1561352e01883ef24990b5e122823f05ad09be0b688ed10c107761b7821f04de077437283511a9623b40b6963a9a970d44372836f043e21848d08d4a9b8f0d64bd64dc58fa2533a6e1c2f9127d36fe2a48dbe93e327c474e4a0d86de28326e0c35d2949090601582409a3314bc68c492186be24824c6c13313191e5e2ec87969b7f0574b464dbb86de5afa2b3c02b0acd36de0158fac822714ac0894db58a5634da28cc7270a3136ce1a4960a9b4f14ac96c4209869e08226d2c5a11e1d0cae18e832a911b169444648cf8632233a6a1c02b1a8536861ae94649b2f1b94a904d9386365142506d33d141927ae2a389ea9b0b0d748fd4d63827a5eea674c9e719d128461b88a109abf004cafc4d4786a255fa692c28b1ced278e2cf976a934b0dc44f1432b8656269268dc5491ac21c8268bc549174b0d2c1b68ba49a030a3c33b4cfd891635525d2c72b1ac621ca569d2e1146346cc5cf4a1fac621f4249fc93f0aa928663948d24931f0d444c74a098dca5aaa500c337174926c66c293ca9343364c118499385d609f4b5c498f8c2e461a4c4c33706b214e468b837f01f6446a43ec3511a3519ee060867a84a721f41a880f70336065c30b960704a525fe49d838092f300a401749718a6e4e8247ac13305f2352246ac48b2b650bb6176897305e225c2460c199032e39fc74881ef1d3121f6118886d231121be80c8eee90db1cc4569474f85fa43c237ec2f311e91a0e09986fc8cf7357406f874e804b00944b945698d0619ec2b4469d833a065c1a682b089e70bc41be418d89e6360a012c02512760632012c02509320ae44c4898f0d3a21f41ac818d0dae21bcb968978831b0ae44c480250932263c34e887d0a720d644368337031a340409094d70d3e5be408d805d2b2921be0ce86cb0dae))) (q (ReplayFast.packedGroup 6 0x2d5e27a8a1a91ab051c46a4a3589ea13ec4fd487b87220e3c966836710f5288e350962693eb03e417982f9135257344c549d98c5e0f024e5c2f305f226bcae6899093730e441c7853913723c624dec2f305f2268c104898493730c1c34f4953ad8e208a4a1c391071e14e478c47fb941e1b2e29a838b072222ac3fd8883104e1b2c8d7488387220e3c2aa8883104a0c1c3e5492f92a644f2441c391071e24fc1848f18910314bc44048198a962202407c41321951fee1c8838d2dce45846c144a987220e3440744398252339a1fec4390ff612a207cc185030e0ff407c881913b6222c44189d508f2342a07cc18707fa03e44dc846b137920660c386e307fa03e44dc818511162334235853f07160e441c780c11031220e1c5838f110524b67718d90909b447c3bd8d91109a4a6245dc541246d1fd629687f490f725cc3e3c4cd1d150ff61fe854501f21cb49b9887b239611e445d8d0b022606143e38a23125a27844f5899c925b272c27e889292530eb46d3487b87fa03e4241c72d0a8a18d490c84791ae615948c885d726fd0ff623c848307fa14ac39892648feb1cc42b2448381f206143e387f50dc20e441c784830a7e24ba3fac7f513e51f1e3e389ee8feb272c45647c79396229a1fec0f913b20ff43e389e1030a272c44947c7830a1b8c07c8391071e0cdc241853f0f961de442991032a0e128c43d86f3114d120e51a88d087fb276449488d70a7e03e44f086e307160e441c6838f066e272c3e587c711261de43fa88530f0e120caa3922504c202e449680db25fe282c08c807f2ad20ff2494c9d90dc603e41c8838f128627d449488d10a7e1f2c08149f593b206144fa8a35939621c24fac6e307160e441c7853f0f961f1c3e8880310ca129c4fa8e8a93b303e44f989cb13b122ee1ab83591175288e5118a35139711ac4e54a3593de250c4f04a239126250c4534a1d8e5a22ccae58814943344e44114a1187560ea400694e8925303e44f792ff125127d6365857e8e0f0c7c18b870693b3061445640f9830a03e24e9d13d05f25d2207cc9d301f226ac47244ab8d0212aa4e9c9d913a653844ec80f911d6274c07c95071b121decaaf88ba93d70bccb9549e78a1e0e8a4ecc0f910e11ff63fe843a93a7061c07c88cc93970e2c1c78cf92a0d26f60c2888a90f70e441c781850f961de497f922510f503e607c89ab8a5a1cc469b4819903210e24b9c391071e142c3c7817c92b34974ad1495786724f2a07cc0f912ae26ac4b989589357256429f89ab030a5abc45649ab830a25641ac872d135636d4a88889293570ce4b98837f094633824d2c67d2e6125ae41884bf0b5a4eca4b0d1170f1a1f4443493cb0da24cba4acc9590dc20e441c78185030e222c4b589db134a258429e89c508e60efc69b8635232126960c389a512d71b841c8838f0a7e1f2c3bc88531b22128c94c495992b225ac6da8187134b1cb44ed496b8a7e25aa4d0c3390dc20e441c787cb0fa2214c9e589998dae556a4abc185030e229cb5789d49257051cad940f981f224ac07c81852d5e229a486c391071e142c3c7878302fe03ec0ba40f981f20e344ab8943121a27ec1df89990ac2433a4cccd37030a224c4cc853f0e5a283a4ccc6e107220e3c28587832a0d263e0948983814205aa486c0f9130614cc29f8957121a19e44c78a210e5a36d24c7c48b1cfa058cad9498392ae25ce1ac83390dc225761c8838f27fe142a4abc95712ba25ae3708391071e06140c3888b12c3142c3c18cfe92bb0e2c1c685330a7e11cc6da8185030e27144ed848b077e486c978909b0e2e056c0ab83a508be0ae4907495792ae25660c389be92af0e2c1c8867d094e201c42c9298929f0efc867494387160e44499c67d23aa33da497c94f0a15221e1df8d7090270e441c6814d09a6204c3c793dc81f30e4407c86a906be05346bf40f9925e14f41c8838d071e26bc3708185030e221c4cd80f90f8e1f2426887d310ba2492497c53d07220e3449786e30d4a203e26888d3101d24be29e8391071a0e3c49786e10f8e1f243e9880f10ba134c2688147030e1a8489e892513b625d41b8922a925f28cc1b885450a7a0e441c68185030e229c4ea833701f2134435087251afa19144b440f986b20e2c1c6880f10261dec469878f2a8e37446dc817f01f603e420184071cb924ae0c389d4924b0ce41ac8d3492270dc4383490f868e47a2484c54b2aad241e0d885ed043124160178ac69207423c73381f5201523fe1b781d304e20c8c77848f9850e312a479c8a911df457cb3848ed835a55da469c38f07221f1a03ac07510c5232e8a392c691830dbc9bc48b18a6e14e45a148a58ab2155c29b853909f62d0a444c63508f6185c330479d9c7e07d47f141dd8f3a3192009c01303b909be009826e9103004c5d248798026345a43ac0131a351aae00986aa812b004c04a486f8026342231fc0130c7d20c60098d608fbf004c6864707802628621cbc013072d0e6600983988dff004c69745078026141a37ec01319d11b0e0098ce28d3b004ca18462d80262dc22c3c013146916160098a228b03004c50e457b802628422b9c01313e9127e00989ea85db004c4f342c98026269215cc0131355094e009896a8463004c6cb422f802625720cec01312ad066e009862c8333004c49541978026241a072c0131205) (q (ReplayFast.packedGroup 6 0x1d4e0e580f906ee4404881818b028e263a31fc1cb0a721d4c46988270aae0e3c1c8850b0fb618fcb7b87748c7f060c31f4775974a072a3b4c5ad07511d4e181838d1bba072c27f84fb077e2782365c0071102072a31fc1cb08da200a2c2c7270b090c0e0e5853907160e441818a35128615541838827105e1dec40287db02e604a431f87690d961d4c4e289fb249e129c3ba89a28d97072c4a183070a721554413877b02e604a4184823d028e20bc3ed8805104a20341c8838d10265b9c35086cb137e267cb2e837124562602365c1cb07160e44365863b094e266c4ba87758cf223e23b4c1cb146a001c4ed87fb144118fe0e58539060628d44a18769061208f40a38555104a20340038391071a1cac51088132dce1a8431f4769839628d46fe463f800e283c4d9863b24ce2652181c1cb0a720c0c31f89c5066e0d644de837d0242220c3e887d909fe445c40489e502fe155c07d88990ec70284442463f8606072c29c84f51026250c18483070c7e470c4cd463f8606072c29c84f51026250c184830716b220bc3ed863f104e1dec0b98129071a0e44412880d2dce1a8411e8147222e08243b1965d0ed2222ca0f929712a91da6350838d05ca260c87f87271bb91d8e18383090396470c4ba463f800e276c4d9965d0ed10c0e29781cb0a72001c31f84f51026250c3b189b306061da610489948c7f001c31f4303867a14bc00381cb0ed20c0c27a863f90322882181c3690696072c29c8007128615549d283090ec62094413894527aa28843bd80db01be18fc0ba896f051e02e418192008ed3072c003876909ea250c3b1818311591d8e3958dfc800f072c0048007000a0e441c786e30a6e4ed43fe8f1910ca1e1c413855711be23c4485892526b221ec1b382612be23a2c0a386a1125a4b1c4d1815306d208241718775130a09ec3b1833d0f9a243412e80e6925b0e441c781cb276a21944928e8b0d421e1caf8814726b214dc413855704c2036c30e8ce2924b237c0e58391071e4ed44138183115221c2485c90b039614dc1c8838f276a209c2ab84670dc63c643e4885d0f0e21949ac82612be23a2c30e80db028e1a8467086c916ad242e0e5853707220e3c9da88270aae1b8c3e4885d0ffa1e0c472834513f11b26364929891e3072c29b8391071e4ed4413855708ce1b8c78c878710ca28d446b889fa6b20984af88e8b0c3a227a46fc1cb07220e3c9da87d311e2072c29b8391071e4ed4413855708ce1b8c78c878710ca23349ac887b04c257c4745861d138a227e06d81470d423382449c6791a2512b61c5838f0c06185c256488189f6283a401c1cb09f6224a3ffc52f004e1c023fec1cb07220e3c37185370a151da60c188988ea727ec31d8984895b251406492250ffa1dfa18fc48b2d69072e07c81cb145a0c7c07c84ad139a0cdc0e58a2d06b61b8c4ae44ad830612b2392c391071e24b2256c0f9113e0e3c1c880f9039628b437184ad0f961de40179671131512b607c81cb145a0c7e29f88de839703e40e595c31399072e07c84ad14060c7c50981cb14520e2c1c8833711be0d64278892113520dc431d898b069e0a1c31f8779100605cc25381290cf24c7a31fc53d07220e3488b880d02fa4aec268463b872212aa256c0f9039628a429784ad0a3915ce19b94cc8a3b1c9cb6995188a330dc43578724895b03e40e58a290a9622044e6868d0d22262c343863f0a9603e418f8a13039628a4393871d0592237c350876889531244a39431f81f2072c5148727063d10ee1ac90f0863f10ec2a480f90e4234e418d831106da0dcc4e68963063e03e40e58a290e0a143c33b870301f2072c51486031bfe24d430c863e863f03e418f8a0308761524390836d139a472c4d48d39039628a433c83270ae6262a18fc0f908761524390831f062234e40e58a290dce122c297870522ce14a4346868710de4972118c6e70e46147418882310a5217e48b3443b81f21adc4d486ad0d66072c514838b071e12a4501851923f218ec41884ad13160d3c24d80e5126a1c0c1a08603019210ec78d87fe895b0cf413e868105de04cc3a984ac90e709f417796a08a3303e42548a030d6e26a42a481cb145221cc4e6833713ea0d5428c85111376048487887d3017224d43bd962502e6262c094890b04461844300490b86a21acc41880e50c3206e4a1c451981f215240e58a2910e627344fa84a914061adc4d486b30a3220c41aa80f913761f4c3bd962513161b0c30c890a8a3303e40e58519145118a63148518895303e435b89a9039628a42a48881139a0d544fa852f0952312c1a8890ba1e224d2254c0f90d6e26a40e58a290a9222044e6835513ea14bc24586b321e224d41a884a9004e20c430c87088953108c3088832839703e4ae189cd068a237c1ac84a90a7a284c4fa837d1016497c09087d30cf219fc301877b131636440178129113e518c21a89352ada4f3c23d93291352242cab1896303963f5a254c38f07221b843e588530fa203e4ae189cd068a26849e5892513ea12a450944ad87160e4409984ac99f3026c2ff8093003533a626690a08ed31da44d4458f88d2155a0b2c48b0746056c0ae854709c205940cc952b083e05bc212858f096d338e2338ce1a72e4a8a4acc3bf0e261c4430e86a112b1312e38b87de91af13ec46b4ba589f626fa5b8c3cb0745) (ReplayFast.packedGroup 6 0xe461c88ac30e6629b406a8d5085970d9c371911722260b2c3e244df868e0a1c6e7826289a74bfc1578ac111562ae222dc2871de10ffe10f836f225e543ca2288cf03be06721c5c003067a0dfc3e9877b2e6235648f18d910bea02ac3a38568861b061c560430986122a3c19e8257158a0d9c44b838b15520dfc3e887d3222e1decaf88261061a551a1c5cac506122a3c1c58ac3071f0d2ca7a438b867a095c29f8367112e0e2c554934f299e5cc43e9829b0ef60644090830d29950e2eb17839086132b141b3830914da0e2c560818707fd0e2e2a68ac5061229b41b3838b071e1ccc1ffd49315510e46a318a6c871f062c1c6c3472c150e2e562830914da518c56143098006095c1b38897002a2aa419b837f0fa21f4c88b877b2be209841849546861b000c184ca2722050c0e18e94f285a70c44a7942c7800619fc02e913d296e217408d812f0ea2054c8f192ad0ee5098e3c388651d1657c4350814724cd072e94e925281f31c9c3c0400988d25bba003c0b9024100163bc882510a637ea001c0f903960b1c00184f511b1000e16380f904c6233400388eb0396000c1c588d6800703e413188cd03961f4c3bd91030fa21ef400388eb0a920b1c19b8009000a000c1c8838d071e235c27f84fb091623446df921b077e231c35092f10f2a0d54179814710e20b4c40f847701420c3409a87cb0eda153c3ac80851ca90b1e07c8263119a0cdc0e582c711b20c0c47283090fa61f643bd911f1012551cab48558861303e416388d904c6233400388eb137655b446342c781f2098c4668337000e23ac0e58391071a0e3c29a8d831e32220c412882f061220343ed84d32dce051c35082c7118e0dc4915965d11850e2e4dd8dbf118d0c0e07c800711d61c9c07c81cb07161564181846911a10e2e07c8263119a001c47591cb118e0c1e41787db1375098eae1826286070e344a7426381f2001c47540f983960c0c4a186e101f2098c453830708b5098e07c81cb0606250c370830713aa0c249ea80db0a721554412911704c64e946ae893d1ad225a2183c1cb13720c0e13181cb0a720e441c7830707161b841a2850b0f92234c3c1885d104e4a648dc83032b8626fa1c5c30701f2072c27d8a0a860f098c07c81cb0a720c1c37083090716286c245854909fe27bc6df89af07fe24ac0be445b830627521ffc26301f2445c3e889bb07fd0e2e18386e101f2137c0e5430781f2072c29c8391071e1f2442e838b060e19e494c845b09bf131c5ab445b871e0e440e585390f9221741c583070cf24a6428587db04c603e450d845b066e0d644e5837c88b703e41c78391039614e43e4885d07160c1c33c929904c60ffeae189d48717072c29c838f0722142c3c180f902521c944fe814113210c1e0e58539071e0e44285878f04c603e4260830706020cdc19e834512e627544c8814719ce26bc9ee8a1b091615240b595410d9a138a183c307071e0e440e585390f92217430194110a161e0c3ed826301f2489449e822f2b8626bc4dd89d4860f072c29c838f07221304a1d88d3104e155c23387c910ba098c07c8307282211a44f7854b0c6a197c202845a860f072c29c838f0722142c3c1817511a6209c21a855686070e3c1c881cb0a72142c3ed87a484c703e40e58539000e0e441c78a330dc20d1428587c911a61e0c42e88271bf503e607c83030396098c4a183070a721554413877b02e604a4184823d028e122c297838b071a37446dc84bf0d1a226c0b54263860603e4245852f04c60ffc2a484ad277a1374382868709be34e41e0823089bf1f7c43784e089bb152418883170e464eec43a44ad8a92122c29786e50e02459c3468311062e21d49dc872287ff03e413180d90a5e001c4ca83ff26ca459c4ed835105f210ec4a243ff800e12b2131c72707fe0d6418180f904c614bc0e58539000e13fc4f981a9132a0be4a65854711a90ffe39380070e66276a131c52f000e0cdc19e82630e5606a44ca42638a5e06a44ba40f9839618fc1ff80f9060e0cdc13143ff8c7e072c184835904c70ffc4a140f98c7e0c0c0e5853901f20e2c1c6826307fe0ddc0c5863b01421d4c2ab84670eea1fec0a384df09ba25cc6d7841f0b461b2c418871721f91fee07c863f04c60ffc1bb863b031602843fd958902e51fee0e58539060618fc13183ff0c761d4c2ab84670ef2445c0bf80db2bb11dd631f826307fe072c29c8391071e1dd43bc877b0f961f4c1be86d11b191dd60b9812901f218fc13183ff06ee062c31d80a129121dd231dc63b039613ec4f047758c7e098c1ff81cb2202445c3e887a48c7713fc0e543ff83962e9439586ca84c7072c29c8555104e1dec0b98129105e1f6c11e81470c7e0c0c07c873303161fec1ff89bf249e59744cf898106e2098a1ffc1cb1286368c0e585390aaa209c40283910716129c33c863b0ef605cc09483ff05fa0bd44ba88f913350ffe0e585390aaa209c07c818b01ee1dec0b98129028e0ffc3ba88fa87ff072c29c8555104e20141c8838b094e1b5433c863b0ef605cc094882f0fb620a43fb8303098e00240028003071a493c0a982bb0eb64f6c1ff8753133a23e44bd4753904e1dec41291170ea51fee0e58555104e2014003838b0722276c50788830c76129c4ca8679069e4c7c4d982f1122a1dd604f816a8c7f072c31f8dfd1285)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14bc2118425004e066425f4973955e5894545496f952a453c5654969a29e2a0a4aec95d12c72cec3428c8e92bb14dc2ab8825227e23cc5864959a7c630ca4aaca3d148a453c525494f86b22d7a4a2c81b2e85250e1798d66927b19647ed49358c6a11d48c8492da3ce13aa495c29126cd206e23a83bf1035249627d8c20922b2bfc67b8b04921b17c4052966c921706b48884293852615dc0f448fb86b62094891882e91f32af455a839d09f211a485248f189f62afa475c50f1f8d239667b8abe91bf29145208cf71495236627d8a448e7b1cf448148d7a9325bc424884ea91ab4ea45b148d38922452a468c02b2b1911661ad836508b1233624884e4918f124433b48c388820e8a456c15d1f9921c60ad88709153185c8a048a7851a282244cc54707464e4427048978a8e139c1d186a10a3e4b7c3aa80db104a559c23388a4912b31bc27c83bf18cd222e10f824a910713ec594488185ea4baa43dca3d119628fa438c1570035206e907815b2b390b1623a895883c713ec657405390e2096c41f834b0f62582c440825b107e244429781cb1036072c438825b10f6220435f883f11c2185c1a5805307120c7412896172f12078c00f8161058a305c3128b1e9103096c046883e90f7096c41f89110a5e21c430b834b03961ec4b4c831d06da09340d6881b88da206c452487184b61ccc41f486f8ef259c240dc825104e444c3bd9671103631d2420c2530e9120fe12d886d031520d62118026903f13ec5f8481da2be22a240dd2c7189d204e45e801a834f06940d387fa901b054c3d2c2bb00151d4e30c861100411c4eb0089ba8c7758c43bc4593996e1a9c640425b8e26096c2c98bfb0396336431d938f0ef2445c88995c319ba1d4c1b58b4704c2036c31c827506464b1ca798c988ea72fec9c78779222e30fc6ae8b468b27164c389c18704b632d412d81cb2a220d645a3459384b6072c66c863b0e260dac10f8b470b263374b3b882511511d1e19e81748e27096c66c81cb187e2d1c6ae9117104a1c4c4548cdc8e27570c31dc25b19b2072c65a849d168d18966ae9117104a14e444a425b8c4a061c31281cb04b6362431d862504b6362465b81cb165633fc29f877928c6444c5ef92c9043e1d4c640463b8e8e544212dc25b0e261e9212dc25b196e308c0e596511655096e1a281cb0c4a308c39686e119fe03043bc84790d9618d490c83711656320406f8da10e0211ac6518db51aee32ac50e95bb111e19f476a825b1d2d189631d83770c49202e17d88348c77072c312863b2d5e2d123d2d511039518ee3d2863b0395200e2f68cf9278518ee06095470ef61e0c3e9882710be0e04aad86d708da1562312c1cb0c4a1e9431d802f18e2200cb0e8bf8900718ec5a285932c5e336a2c9c72f0b2518ee0e5880b08da072c1b588030aae2094413877b223e18ec1a39583271e373c5fe8d7915dd18ee9c7863a9017072c2368349100617d42ab48038a6641343fec72f26e51fee39187248f4b072c659846d165614e43d247c986e6340a3d7c55722ba208a3d2c6670aad1e3e33388a88d930d9406f86c91ab91dd63bd94208edb490c9c7473d840238b2312c1cb0e7a1892364d2df0f0e4f5488f86c88ecb0d0c1c5473d8eca1cf461e884117f11cf6ae1873c8ecb072c1a495830e7a30f45a2965119b51cf6236866711522d2462080c101be1c02333d5b5104d18960e58cb3184611b433d8b2a8c0f06b445b46058a7e0d6419c8d592e620dfc30386050fa2444c99793590b7a199c312883f0e791d6637491a08ea70dbcb3b474786b60d645a4400380063762262c00309891d160018cf48017000c005473b80061cea39ec00310351c96001881c8e47000c3a2471780061cf2389c35906ae2c02380c76523c51b361b886cb8e5a54621d0c1d1091e0ae2069c3a101a64814940465b8ac642da31fc61d2a6d10e621c8d908c7744f45e2449d931212722fad14d104d15a63058dfe8397072c523454f8fa626ea1c5d2d322ba22aa186c77b104e22aa184c8e10c2e126c34482ed0dfa179c32d41cb8716072c97f854e83970c34554835915860d14184853915820e2c0e5872d2a3218d423c921906e22a74a1e82f31016497c090972b0cfe180c05c8ab9151e196ca9d85cb15610c36184853906190c26561856915820d140e58d8914fe0d8c1848aa92922072c6c48a7f06c61cb40bf80db170d164e1b996988ad315342a7c1cb0a17570c0c544d38fa22094429837d072326642aa438b86122aa41ac949314d90c26ae181cb80060e2c554830914fe2b1429f8367112e0cdc9a7837f0fa21f4c88b91130ef657c4130871302ea046c07180e104ba00cc16581ca87170e441c58ac325fe2b0430b8ac50a7e244439990590a5e238455c84d3151e5894099877b1e4e209c06e89b50aad134e1c58ac30e660e44562853f09a6273c80f88251b3a2a721c5cac5061229fc29f83670dc6225c2858aa9299e3b6c19c87d10fa6445c88995f104c21c4438980e30b7a097430f82cb0f5a04743348003253250441c585930f5d142e1848a7f158a14fc1b383450a9e445c88982610e26097428582cb1539153e1c883490ef2214c8f18d91227a4a64a0880b902522a3c33c8f5c8a170d141b386e306d2137c547913d0a16214a1c8c30914fe29b41c8977d1551142e3e2827b29e5) (q (ReplayFast.packedGroup 6 0x18e0ff83bf00c507fe8d38733040207fc23391a7016a565c1a4854d2ece25e432b95a5078e01cc49e41ffa34e1ccc261846f0a9a469c05a82012b2e5d9c4bc83492ac2194433d81ff1fb64bdcbcd467b8ca658d48fb465196ca2e5c5ca86c915ad130e2a680b50402565cbb389790a8e0f1cbdf916d0eee01cc90744418ade4542100c0b50402059c22086570ca2230c2059779049d110605a820102d2469c0b383492ace45b40379779014e00f4127824b07261cbc39986530e825f0c1e34201816a469c2a6872f0e6625e410084670ca20f1c49e916d08810f1e46e8557104e447c1e3913d16da19ec56f43c796c219ec568420188da02d480883c72f7e08048b6951d20710f1e6b2854d12f2469c399872f016a0f1c326951d0b9a58dc94892a303a247b42f9922d0b42130c44a88a522ba1e121e3c3c72021257643896b28403080471a43c7a0721b6481b420788da16cc0a7c4ff12b902d68d38349070a053c05a8069014a059c00c91df240e047c6ea91370496081c55c8675078d271635c82e4816b053c8d383850692153405a848b120e25e451489c502ba1192514c5f1142711d4b3649c580325584245811f2b760eb46ea8947878e058cab989470981266e24886bc816b469c1a480b5077e17c44e240b5829e469c1c283492b76375448380b502ba28a45198217239e56940ed8a7e816b469c2a68349070a053cadd8dd50e6625e429885472ac2047c4cd88712ae602d45094a7f8eb20672514c6530bd2261412849f9835a0e4c89b499b920e00644bc83c713f219d42f48a33239d0f1e2a384e516e25b3cad3414f878e053c8d3899b014a0d240b3848b070a026c0b48a290a1a022a514c09b246e1ac435c819d1562081c8fb499b878e053c17f91a691db594c78785e911d90bfe397848b014a026c049816702d2283c4f983ad097a130417f88eb0bae594a4a3c51325611ade021803f097901ae035806f25e117560b58b7103310f1e0a783c7120e057424584658a8e0e8c27283c90d621bf21e3c3c70be2251a1e3c465234e175408f8d65078e585c068864d0bd202c448b45d5801a06bc10c97bd041d10fe2a395590d6e2b6a0a7c14f234e0e141a4854d087e05742ea809b0cae47dc1038ab8930b0c8c11182e30d6200824a3ca29043117563998659120e25e434c821703b61bf42488aa8887f053c8d38385069215342ea80a50126059c08f8a0f0e66196432889f3298e084429889471186151c1e4843f13f214a22eac14f08cb1964328821722de11062a38465088249740f584e28b671564413877b0b661752487d45d0ef626122d9c74714fd0f1eb0b8217078e15dc8bc43c7870a0d24b328219255647c4068823f003e5b5a03ec3c700f9053e8d38733070a15340a7899b153a00f4052966123e2047c95282210162243c34c92a31586192432681b10b652a7654e8653049208624cdc14f234e585c399854d133600f405281672cc2047c50780b113e62b0e2a392a314da1244176499ba34e053c1c28ac513362b0a562d617141e05ac152932124fd2b0e08f91a70e660d242a681572c2e151c4bc8ac323e2236c33a8a6c95875994152916f2a392ae617286b91561266e2f897c71571053e8d38385069235940b38169029e559c1e48ab1040e093c324819d0d62338244ac46d114a209c3bd9695112a266a558c9f305be0a3c37e414f9aca026c0498dd5141e27ccab383c915621bf4324865319c2531c108814f2d9e0902560c3bf10ad2ae620c841f009217bc8cd415f82be375a558c24f04a206b40d8832311b627e40934aa98d62340254ec34902ba05ac022924923ee007c0d68144951f193410b4a7fa752478c62945d5a3c605d419e8c7a8733236c1cc4213842617548bc4a778a8e117421296608a37146c25f4a6d8a6203448f8926e931745644c5824c948f3e6c7ec81f3208928d650591b516dd26b6b1c825092cf56ecab092fa83e33e644b38e4303e23f9a4b3c1fb1c8d041623681049207010c77e473d92ce26b40fb81fd1f2107e6481873d1c9207e47f849ad935a3f3a519c07300d2085a516c21f06924be48ac4a29842e151c1df841d2542122c97881eb2435289e3c391170ef6447c412925a94432e5c3c78b94943b2c5c8a78b4e943706b4a3c9136942719d42944a0fa2de480c2734a0b8cf62b84501c3650047008c8da478594061e1456c8ad126562b7a501cb6716da4cac5b047858a721e146ae49fd8796236a4fdc2510b56092a33ac5210cea0cba292c5252b46047a4fcc4910cea537c01049f5aac235924f9c5ed2d4927be3148831004218bc69c49e589f234724f0c3f907da39324eac34513a9276e27d8cb093ab21949418868835314bc0d449cd8a924dca4e5c4ff156d271620f841d0cae4a84127804923ed26fe1a693fc937b0bf452f49b988d22a624dac5d70b96107a4d9c3bf2b3926be24584e100f248da4d4c547091613841e48a770df90f061a686350146340c1e08d3906361ab437e81b92ec9268e1ad83551649268628188aa933f4b4427d8d04933b1adc172499b98f6589466b49999942589462a4995841a26468218eff01fa38fa4c7c5ed0cbd25162a388d911e225146b788969317011c8f94989951628f4234831f230122564798894930b59c46334981a21e4cba4b7c96f157d25ee021921292eb) (ReplayFast.packedGroup 6 0x122c1a4894685ff469c4f980d1054a0eb417f85470916085c54786592a3a118494883cb084a066425e467595962a544e5939d138d008e29b85570046209c88f864e8cab209c292d11f0a49193e541913d14e9081e51e913d149503468d3834901a21d041c4831d0c9e244430b88e1093614347ad890b0d120bb440d82068c9f469c1a480d10e820e241a9831d00c61dd470b87b1115e230c44683c3028608f49ea861d0d42051c06d86550c9e151c943956510360f2c33a944b014d19560318775234e385c4618555104e447c1a480d10e820e2418e831b255e1e7448592332a26449c32a86030cf21bbc47c474180c61dd48d3834901a21d041c4831d2d120d243d887850c2e03c470b96992cae351c18e97431d4206bc128855523e6585c41391790ef6280c4b98a7d13ca29d23c2cabf152a21cc551474180c6034434c91dd20b903463c280d10cb219343298d630052059c0b4959d137e3d42068c88f02d2059c8d383490f0a1e741c287330a8e03440d5828722da235a068d1a700c61ccc3ba88c3111e059c1a487850f3a193c70b88af01a21d044468897077e5de2461d745128922be5658abf112b0d141c5488f80521e12446d3a9147d1e7695581ad298e05a4158828701a11e168d380630e661dd44b7895506ce1e141df9743047a0f0c0a193d5028e187435080db0f3a1964670479d80c6469c399877512de25541b38785077e5d0c0a186a123ba1a643bb478586ce018c3ba8945047a0f0c0a193d5028e281201fc041007d1dde84190e8807f00fc1c9944a8eeb570c8d346758f3a407a327ca5d14b228dc325c3450a720e2a224c4491f3116ee021919a8b673cec0fb8f1c8a4b4bd43ba444ba2de5d42205c349049a093c110966086431ac4b4140d180da059c507406380c603446d991a685273bdc07e8e3683cb079498685cf0cb907e60fb85ba829f056c5b840d1a34e018c0a795bb03f211b406841f98692185c45740d1829e469c03180d10526151c40d95972b76410c1a487b12aca4d54190838903f20c7432a82508643288427f904e829f0a4c2a391a710360d2403187b101a255949aa845108ce081c0a7816711860e24bbc840b063a092a103c91111c253fc71d85a10895053eaa780b906921ec40a7820703f20e244f1831b0be65e242e694dc840f16cc27f890f104e155c29b85391675053e5108a0b09fe23545b740d1a34e018cb4c8353063a151c14993550692034406d95bb049644dc128814f02ce223430b866308ce111c41592f109ce1a846ab8a1d1685053e8d3834900c65a6418e80d12b7627ec12891370f62053c10b8a33111e45e42bb86170d2e1b1a0a7d1a700c65a6418e834901a256ec128865508da410a068d1a70a9a018cb4c8321063a0c6c2a383490f620a4c9aa80d102ce05a404980a501364d9c4618a0f00360f249a889f30dfa170c24884e52ca623842608a6c81a3469c031969906921ec4149954f2c2e053c99080d0829f151cbd49203209103468d3829300c62644aa789070a8e206c23383490f6252349aa8217054a17a406886fd084a1244103852509ca26442338147029e413a103c0b9234e1534031969906a60c841a487b105264d5453685b3040e051c91b86a111da355c27f8f071866037c59d452591c2130cb2544518cc6198422f859f077e112e1e485f2888b266c27343c790e235521b6c5ed00410a4e1498063234e0d2422584572ac20db41e3959700d2477c90395a513f6191c20b919b02ce33f21e3d1a70526558422b844b06920f1c20f952b0c8e17ac8cd95a502b633f21e3d1a700c60a4c1b684450b9217ccadd83c6888b11448d3806305260db41a487b11e92558422b844b0cca484c30b8fdb060a28821b6c3490f623d24ab0845707120c741b691f304a2191c10b81670a490a4e14985c9291a018c8d383490a8e0e2418e83210c9e191c82082510b4a011c17680d1092210942948ac1132a17ca149d1a70692018c3d88292857327ec12781bb01690a4e2a38063234e114414986310572192c222816709ce234c271464b869219940ce84910712059c18e95672bb22dc4bbc916b014d0ae6149956508a2469c03183490572119c1c48fdb06a6559430e8a348a4b139c46983a28527151c03191a706920e24b32831b063a18c496d81b105da1244149816902ce024c9b384e30036111422680b704921992149c631042e45e4b0b82930c963592228d1a700c65b6a224cfd703e640e215cc06313210a4e1a488ae81e70da43ac40f1a2ce1c0c29793a680c7469c031836b043e0d24a4680f102ba1d643648777033a19ea078d1a700c652342a697670eee19ec3998649003b185432b801d00e619ec00a836b043e0d240788525065e5a4c07985110a62568c0cc8f87098103ce1a48015043e0dac33a8547235a14a4228801d01e647cc00896cf09c103ce07980f10a8e00541b5821f0692092c14982b9145a21c422481d72f711dde8d3957d00c51b260ef89c4852700440d782928cf7087c1a4898a8ca3122c28d921a89871b9429787e683ff5bc4933406380c611d40ff43c78b3e58aa05ac323024e236a031c1ff234e018c05a8069040102d603180b503fd08062a3834910361924ad240b582ce5762031c20100c607fc1df80b508da5efc4ef841e8403469c05a976708da15344bc8733078d))) (q (ReplayFast.packedGroup 6 0xbcc2b94cf5a7960df41ab8b02906f094c41b4ce7890e13c42554ce385fa2de233ac6750269312e0c981950f8930ce667962518e12e9633f833f1bed2e1e243931d25a52dbe0db801a9193232497e4a1586b6285497e4b6d85fa44921bdc2fd06f52d9e1b79382890b14fc3718485227d286eb45895687ff0d341ff46439436190c48540358a7e0d6435382f325be4cbc06d886710d609cc3e087db039200d416844f386ae13ca5b2c3451a652d8e301925e96c30bf45ab4a1b835a44dc50d94b907252d5e1ad8121018e02f42bf8d490fa2445c8898a77ab1e29da56dc53f0f092b5e8c991950cc92b1617e972a8c7718ec9124ac38dc6121c96692fc9583589417b928495730d24a7a4ab191924c62554c0c92bae489254ed16d01b6566a547d6872ce92106393884094ff0d5c17c8be92cea04846a487d1018e02f488b911314ef57c41308e8b0236038c353880c88e711cca954a6d8ac641da389c6a70e2520d63728835235128fe0678118946b0d4438495ef2125161e22685869467429c86a83ef1cbd229e10f836f114d28b6806901108663a62514c0eb003513be27795bc9443046c3a24a1d828e22ea507c35511191dbe39386290ede1aae2b586aa94171a1c346857a8ba31abc12981970ba11aae31786aa940b48945ed4a038692560a420c6290c6e4dcc420850d0c26372432e4115a42e0454129492d8c722832306c34b0a5e4d9438286130c1a1a1c496802693f7186ca1241158b5e168408a49f3a7ba2f324f7d22514d509be3738373297a087c1a69327261603a413780cf27be2dca30cc8e1122218a4072850d0c5e361a308c3711a05160630c86f70c22160441b857a931f08944c749e586460c5415a49e3843e36ea4efd22514cd272e9128bb68ec31c5c3b049c79b5a563c57c409181da024408c49c58cc6197c30b873893731a94480432d865a0e5a4d6c33906b6356a44bc897249d26a6077863908be488c4698272858f44f442991172be20b1c13049a38ef621ea448c8910ab1266e29793bd0959265618a9166890b12143e549918bda186a3d7c46d0f5d18ce3198cfa931f0dbc8f4497381de25ca174c1d305d2354a4c5c727139926262a4883124d925e6077964492e711ec9af496b8aae119c4b3c0ef0c724d7a228c0ef0c7211ec22849639abe006a009c013021622a2002c34500091f7e2a487fc8f3b0efc1b1817f02fa036c0a3845f15821f7c3ce4239a44a032411c49559f124af425e495388d211b4534492d85da24b24a3c69309812516bcc887a927b036c0a386fa8ea70efc3aa46fb88ee576230ac6152869045612781150cc9080617182e506460a3414781db03b206741004171a07a1bec77a410f821e05c20ddc0cf0ea60944127822311b606ec010492d8bce198a3aad113222e151c3aa95f11d16147c6fa490f81ca51ca47cc0c1019229ca038c48b0c6a151c1df95a329ee24d487e807091db11b49ce430988ea0c222b9c35f0ae50b5e01582d683631c9c0d848d78c2a263a468c72713dd0aae15588d0901f101c40748898e4e222246ac359134522a61a888a880a7006402948d3a37a36da0a8c36f02a1232e07b948c918708346e948b786b2532a3f0c3ef0fc10e5e1a68396915f0d4430b8708893f1a1c346849e80e31094038489f86ae0d6c1ac8b06912f4434963488f8e4e18a41a7876f01ca143c3818613032e20c4a39488d866e24fa43dc8650f0e227a3c2c3670f0901c61df854719fa01c40cc896b09c1206ea7c817e8f3b151c4964785877e151c88b911302fe05f406d814729ee479c30e8d1109d5165e2cb81968edf0d3c07287048e8348945f2449f85da127a377c617050e242c0d6831d044634c433dc2e30d72039233ac76f0015193e1aa90f08c0f0d3429245d1869e1a3c381444b866a2122205c33912a5081e06791368403033c12841b988ee568a0d8d2190d5a27ba0b2c4272e9503462cd81748047414c20e401da8d2008200cd1a7069200641b58389234e00641b5821f0692008c00e815d0eb21b24031c19d0cf655f200ed1a70032153401187330e5e18e4900801d0cf5008e000948b10c100668d380d109160d242a395c300321ec40118141071222dc18d8353037206dc15a89a90d16594c350914b0792172c40d83a30cc60eb40a3816708ce47f46ab89628047008c8d3834900321ec4ae1854701a2122c0d88d5508ea0efc90d881b02b605942e89653097e2b048e789668047034424591a7069200643d882ff2d32534401181410c0d008e06883530916469c1a480190f620bfc03195c31c2e24dc33a89890402008c2ab80db104e20ac88f820684033a844dc84ff11962ad200cc547234e034400c840b0a4e00a4035803f014e236c00d8475077e080453b93508817006403191a72b86385c068893709160d2420581b106d20574b13867516e211941d18989107a185416f8323135a094412680b92ef21d1c7ed8779063e28da205c9370916355423a83bf02b605941008ac10ca106c603191a72b86385c06889370cea26240d8831f10f6292a0d8c82510a6155c32789b91b0a5f0a00cd1a701a2122c0d882ff0032531c0a08653137d06c6245815d08ca18540d8840b120d0066068848b05fe534400c42ff8a8e0a968b7844b074500668d380d1023e0a944f983ad05fe0064add8861070a) (q (ReplayFast.packedGroup 6 0x82460643fb866e0d4430b96412206551c09480b904a20fec15789f913fe2d845cd43fb866e5904aa380b9130e0fec5b08c7116f21a9404f87a925bd088e63c82af19a90546444861701ee12640a8895f19f63114143857f05fa2dac04f890b2466068e95582230d1212ea0a8c88908f60cdc1a88617034605740a896412206551c09480b904a20c8c18e822307f619ec98f43fb863a0c8c0ae898716c22de416f809f120e076c4c2415182ba12641ac861718f20a1c3778d6302a22ea434782fd2336441c05c8a2c834712641ac833706a2185c0d1853f2c82440caa381290172093c12892a10646088c1fd8429263e547c34480e505da197c73485cf252910a624c8ac318650fee2178429085a42a20d1c4990c2e31e466d828709e2358c0a8868f0d12466c37e82ed0cbe17a42f38ba919960bf41ce906482a312641ac92331a622ea495082fd0345045626a91bb11f9021614a8035010a5a1408a87810a5e0544193819516990c9e3c0852f052a23842b683510c2e2c8459f83fb1a361ee405c87cf049e09444c685af063a21d45a2415191c219e43c0852f0666185c23d88890cc218740a8853f2a6d054664e832719a9045614a80852d0a00d408a82952d0a05441998b211606526c3e88cf4832b0a54b42833316422c0c59f949b0f660fea0a8c72716990456393944706660d4430b812119ea02e43e887d3049e09443bd87b5033e086cb1281150dc60b2c2a78b571831045664e8cd52d0214bc33c88ae810b0a5401a861702a21e04470852f0ada021459f8b0306ae0be408a8b4d0c9e065208ad1cb242e2d141298d390b5e4b52042c7810a1a14bc470850f0c2e0d6408a80852cea35d4199829517d259046194085895e33540428ba8822b1e04297829511c215b430b8114895f0a5433c809f120e1a6c335921719aa595c099962519961df427e839d100e12ba0a8c0350e4e05445a684ef05f218fc327c15d0666185c58188490fa61dec3da864f167e14bc2458683915e1a34232464f82661a040bb9307054518fe19985b595ba2db45a244ef969a027c17c82f702ba05ac0948d4885ef2fa45a24195968a1a0c59f4151857a0ccc1a8861706b20544371853f05f2048467a8d49116e02e405e80c70fa204ac1289117043609843e2805d032a1c5c3b98be902a505461ac872706660d4430b82f9024233d405c87d30faa09443bd874d0446589466a847b0a5e22bc33c80270c62197c2ef85cb0bce1b7cb1385b5199500d60a882f709de193c5ea8bc7066e2bc417986bb180214fc31f80348d77262c3938bf901b224845f9464f82a218ec59082f30c9e2c8231dc359292513be14a968509de2f5431d8c0115e20cccb62803504d626c231dc98b15e217745fc44ef852a5a14b2682952d0a10eca8b8b4c804b18a43a493730a1a00920a8c2f7066e2104a7184ef0e4a05445e38af108b6178417e8b5a82a32104a71815121e105667e695af266e1a840ef87150c3a09d49d78227026e039498f415186de210417e863b16262b741a78287013e074c2ff8151278636f4a8981ab041e17a40ac801b0d760aa411287588e4b095c07b872512622bc417c857e8e4b0be442094e321e113be42094e318022d343928c7904123354277874f175113be143836f2852074c0a88dbd199606ac350814709de336a392cc0129c6097a2f0ca1f06f90bde2f082f7188a5e045dc472386b6097c5dc42f78bc20bdc391977d17aa0bcc4988b5715e11c8e6008c9d06ae545217bc5e10e465df46008bc7069e0a1c17b8931066e2d84b208b5b02ea027ca89847b0172046406d80ed01d64b7c00d86a50a4e2fe2391c72318022bc44988a7e8e470d5c12f471d8dc6444c3e28e8b0d460b022f0c7271456178460c8bb90e3a303406c84a5186e30f44908b028e3b306458180c9244a1de488b93dd187a19a468d8c368bc328ac2f08bd515e21c9c38e8bc701b212945f9892117f11c7613e82eb0bba2fe433496a117e519a631487270cd1178651594470bc11976393834f0c52459c381850d01ca1c742e5865c84631c9c23d854b24320744948845f0bae08c2334c99b11a221d441886872eb506c6393847b0c6a06c4ae586130e05178610e83350c521c9c2f0834f21e237fc55494950c06067c04f8703043217a407245e1ad0a43c22e8c6290e4e1ffc0138613106e065a252c72713b2223a17bd77d15e1097e17c90f0840b18a4393876f242e1ad42e8420381da006a0d1c337201a0de480d87d3094a3b9a042c3371581002e19b853f06b61b8c1bf96410fa21f4c3eb95472206445c88987a1017a031caf8817f26b23a2c08d805d0006188430f825d04be1c8c00587570f5a0b2c33487250e86068c17b820504061784042457f8a7e0cdc1ad857f024222dc6a487d1018e046c88b84c502fd153e19b8193032a269c3d6854e9a9f0724990430386460c0a6a3c33d02ee1a04b044d3d996634e6b6f8176941714bc3848a0b1a6b088ca984d339e224dea697c08f003534761bd8b789a370fec8ab81769a2f03b4b59499388ee26ca1fdc1331325020e1fd805b0e2e020a688c41f24ba168c4184137826e04f400d49938d02264a4cdc48b1335343617c940e9a13088499c483390660082682d513003520ce211883299f72c0c61b8c0d19f30be4b12913b2f2133de0648be08ae7) (ReplayFast.packedGroup 6 0x21406681b081e3185c485809f03463482042c007006a1a9c581861706a2093c128953b036e16d456e852711b6212404787d11b82036ca034013806a185c009804790fa22a4023847b1351004e01a8617000e1b8c009819508b203c40c8821b010a309462d8c8317160cf4353827d054102160a88084832b045407880350c2e004c29788af0d1a19e417b800702a2316c5c582fb08f60c8416682ed10ce197c3a6950c81e302140a88c5b195a1a0409980f1017234e40bb8cb30ef21df44039669194a120456d800681e300d40a88c5b195a04cc340801317160bec19e8617049e067c15187b90ea208c2042c0851659004e01a819511c211ec30b86650bda0d4407882850ada0084337866b000e1c2cb2b87810a2a143c330832708b20dd45048221035e02e400941afad0a027c1278119035e115c1c08c9720ae41f421a8eae864f0e64066810b10ae0c9c6bd827705c605540674399849e09440d79085252902160428b12850b185c29782f7115e1a341464013ad0a004a0cac2852d0a001c22c803508f6027c30b8907051a0bdc0ca80b9002704840094195806a185c23d809f120e0a342bb82852d0a001c38583510dca218412782511a1204640d7832301b603b41cc8495032a1be4b2991ad0702325c80e43818a8e21c42754195806a0bdc00386770d424b7c596819516250a1623d809f006a185c483828d050a0bde2978687115d0a3637e82ed19290a1601a83510c2e027c23d8907050a042c146823f05ee033408a93a70d3619ac1c0861d07f5045608a8b2c87f7001c9ac88650ef608c60a882308703197c22f85f1064f4214172815d07050bde384850f0a2a4a44176864d051e1d6433b82db042d0a3604f8907049a35ec107821904ee076c2f8951d019e43fc0aa8984850b00d404f890708f6185c0038351049e094408c81af06460c7406d80ed0732055417182df0d42076c96f8985165a0bdc5894231995a589462d41b18a4e06c404780ce8363032c29388712aca345c06741918a5e28d20c0c09f2c65001e0038181030632ea0c0c8890069004e6418cad2d0a06c462d40078026513c1bb803503022d3464e815105e6001c454418186ee00d439387810a1a4dcc0a880350e4e23843148617064e2c4c072862f0cb9004e0098377023b054408a4013802600d208ac377006a02141fd4035806a060c0c84035830600d408e8c83165a045465d86a711d2489208ac1810e4e129406c8cb3195a045406d8158804b00942ec827282b318d4118411d806a2cb40c08341040a32ec1b3853f050e0af41a792250ef2445c889817d04c2051c06d811d184a0dbc0ac411da22e09841b3853f02fa017488986e303020a5410e87c5023a0d9c29f8b9f0e22054c35182850ee508ee31c88548303060c0c08191806a2f820c0c183030200d462d418183060a3401a8c8304fa2cb40c89685067614bc06483810b0a19ec0d0823b030218fc35385af0d7e122c4aa8f928b5f3edc90a8eae830314bc3938995030108ee0c880c919060d7cb4286030382351411d821b0b5e06063349327030232ca2c2c585190516be31f86a70a7e0d7c9128779222e444c3de95c88b0b11ec2ee8cb3091618e40778de7254618cc4ba4381832200d41468b2d184a0874641833b0702180c2c285fb0c7d0e0610e827d06be0cec2ee8cb30cd218fc37185ae851b0a3401a8b2d07020642277c44301ae0664a8044bb81d24eba1c0d2250ef2444c166428d8322174431f423986261f0a09cc28d02724c120d2c21d067608e455482610c12069407180e10ff50c8635086a52c4e32ca166cb9f1d16288c659419183060642150c7ad0f7e22020d8c27d1a8d06460c896850362316c6288c6d054230341908c790d4e0b3458943218e4e2734589892118e10a86bbe8c5a83630cec0c8968503620c846568cbb165a320c340813304fa1a9c15082bf0f650c860d8819106420e04b3a8a8f0fa6599c6484381993a21cc66a41b183225a140d88cad190609f467b8d4683635a140d88321964221cc59f41b18e4e0e043e995190ef60c440d884ee8323193c62d8c6d066a0af45898359145631e429f977d181a1a3c63883210852347445b81210fa602ec0c8877b00ba12ea190c36f013e074c9e188ff064217b40cd468f86b20cd435284f1173e56f496f886b028e036c3ed96471a39193e355868f0c7e193c01a8cad0d024b14099877d0f6e201c9a99669171650a4652468f8e4e21048e5868e8d5728ac12b868f0c7e057401a8cad165a1a0496281330ef21df4889880726b218744c9966a8d1f02146568cf71a7917ee29f85fa8cf700d45c5464f8e46309231fc0351975174639386290d561742174c367222e444c13095f101b6051c9c5953f05d116be5f08cf70f4515fe33c94d28a9f046c09884c489df58946198d27192112eeb128987024205cc06284af825a2032214c2f919c50b2638291670b4e0b22174c36f05d10fee30b847b11122c4ca71822315ba0bf48089017086a0482111c90b035a26fc13b8221026d054601a808502a20d4430b80f708f62224111895f188a3064179857e84470d6419b822307f61b8cb20854f2206551c09480b913f252545ab43fb86b2327417985730242336c05c8527049e09440db940d11b5088e63c89872d0a2d5a0a8c47b1112054411183fb186e)))) (q (q (ReplayFast.packedGroup 6 0x1f457b85391292301c1ac8269181e0ce426989ad0716445c608910102fe017415f8c0b16b2052c0ed8826857f01746048339129236fc15f8c0484d301f46038af706b219dc07b8949066e09a427a8b592dea08f4413814b0ef605d42da817284d301f460382690cee2bdc07b894918160e44604852f091619ec6088713180a0574341467b80fa2bdc4a4867701ee0e44604866918150e4629c854f115509a633b807d04d2060c603426980fa2eb41a08af70a7225241ac82690722303a134c07d15ee0d6429c826900fa2eb457b8949181619ec60486691822489418f87788cf70d6429c84fb11565bd4446823d104e0174179877b095d19de03e8af714ea19ec5d680530cee301c5ac882522262e7c5018c108cef01f433b8a748cf701f457b85390cf61ebc607467b80fa19ec6038af70a724e3c3bc877b2226209c5ac8c0b0d1e21e460892c71d1622ac60286a12c4e3022347c07d15ee14e42978c0908da4d1233dc07d0cef127457b466f8306014a2d7c1eb2781153e1ac8539104a209c88b877b269e44040bf854f2a8d076629c87ae80fb01f40c181d900fa0d1c2d781d900fa19bc29c946314c219d61a2846d273e1e52337c183068e518c57185af80a619545ac407d83b216bc03e853906b2088230cc79b0aa501f60ec85af0a72186427a84ff124a193c60f81410a4e518c0028bb1222e014c9578481014201f40ae898280fb304cab2835f02fa05fc0a380db00fa28fa30cc95103b216bc29c8555104e1dec88f834525324b4433c8c210c320d346898c1306be08f42a993d48c33518c5d845af95f626b458385af0c3213d4580946307822b8a30cc9ad160e18645ac85591602119c038846915f918664d68b070c320c4468146198672209c417911f0fb6556c92786791a262be22d7c9ad160e0ce43768aff122a0e2c42f85350fb62c0492795cd15f10e46269838b222e44040bf85530ef61e0c3e9882710be0e444ab455380ba28840b942bfa49e05243e981db8ef61d120ecc1d903b60afc0c195c3188e154c27a84ff09f630fc61893931871154e1b38a830a724e941e6805317750afe29c82bf0306345427a84fb00a629f41938bb4857f060c68a87330aa614e42aa88270ef620948899117068e0afc2d787b100a64f745cf8c1c8b5f14e42d78b9f1395154e29c8555104a445c3998205094a186429c8a5b274a2edc9ee8bae857f14e42aa88270ef6209488b84c7003216bc1b393a902860984af886a100ba051c9338c15129a12bc5d741db960a076c15f8b010a6a060c51d846d0aa6209c3bd938f0f2a2b8c1808a03079a2c1a15fc183094a28ec00c8b070d8a2b8a0ecc1d903b60afc61384f509fe13ec61f8c31187219bc9c98c468cdf0d64ae68c1b05e6127419b876315050afe15f864f09ea13ec61a8515041231043898c16857f06a415f89248c7f1e143bc460f8a72445c6ce910102fe04846a481490b690afe25281a909f630ec27d81a909fe30ac30780a10e2630540ae816b0252440c6a487790da20afa307c539003218fc5da860f0fa20c0e233878483b72c1427a84fb160206a457f41d983b2076c1818c27187e0d6433783cd188d19be1ac823d029a184460d465d806619d231fd74717690c0ebb68c23060620945ac4303a22e444c9ee8b9f1826081461441db95f62c14580853503b615541e6882f160e1f6c10289bb15f1076e1aa889f040a2be20ecc1d90a7218fcbb684a503520d3c29c84c712a2308461488ab06ce4ea49ea823d104a209c609805d0ef60c0c0ed84af1762185c2e2c0ed04a112be1a0805f017605cc01984ae83b700642e28a7883b3149c57d8b05069e06a42528aff160e227c29b93a92536050c1e18af9104e1a8430e828702ba1dec172888d22060bf40948acf263e547ca8981d903b61a2400d819702ca0082327c4f5184518fe6e38c268c4306b40948b7e8c130bf444645fb8a725eb22ecc15d0d720b942ed84e68b8b4e945d845b5806613122d7ca85274a2ef22c9c5772c3116169d28bc88adb32149688c7e8a2b1c9c06c44eb836a5d9222cc4f5261d0fee3528592879b1a941e6439997ba57f4963438194ce518c555432788da4e82190c6670aa90b8e27a89b8859b13d435289c085470d5cbd642a189ea20fa110c33904420dfa134c4f52f5908c6601938f159508863e98b8f2389069629f86e306c6087419d92250ef2445c88987c52be209ec140827f028e0b8c35087150c42187c0d241a38362068a008c011001a05820f0c1e1044207f40f7900484433f240fb8f8a83c342247d881f31fd906c60d889e1146506c61f383f307ea39420d7ce5f2f2e0f8472a41a384d23972042cf11212900d6066942c8027171416f4007830600d430b8047006a004c07882af010a32b40038c830346033464181b1165a248465941a3806a0abc656861706a2093c12881b7165a24846598527033f236c0a8c08f022b11eca044007810a004c08a8151006a001c29f82af195a11ec0768cb30d4a13c42438b9f10ce204426883b30216065642b845f115e18ac31880e481db11ec30b8527019e03b41e5938910ae18ac31886c282a300d400986171ac602141578cad06a2093c12886152542047465984f108f6049208ec31d02ba149c0d5898503c2236a042c013023a054419b803501e252540038b210b6a) (q (ReplayFast.packedGroup 6 0xa7412e81470d420b2c34141038a8e1894ae183630a721aac0819117222605f474581470d4248dc186d463244a0c3455e46ab8c4a1a3ea318aca894b00642e287331a2a129432146778be2107a321c0d506c614e431286430cee5c0411e89012752051c3508683a4ce299233bc5390192489475887790ef63674413826311562a6a321ca7311e218669d192248b8b060c2e280192b86054429b861514721e3c5794615a8c60c9c52545c583061ccc68a84a5003203542e288270ef65ba491280c10cf63b4a2e2c8a508da385c46c85548ad313ec55e4485912a2fda22ec4ff17cd10e62a9817c8783025c6974277a9524e9433e88b084870d0c8e8838b0cf210e458e419f948a385c1c54195868e560a059c0ed107e076c0ca819f0a720d5c07b80b304ee0f041108337142e3374005869f17464abc12143c19a060dc4059853906ae088419b853919320bcc44688850142090a13bc0b32efa09dc059847b014618d4681921906e250f42ba861b0cc109de35d8bfa816702cc07882af111216d466884fb13ee2d845cc40b3aefa0cdc0598bfd0e261a7c5e984fb04122fc2059c51502b22fc406d80b2833f0d5c41f819f168e26b42b48b4915de11ec05186351a06198418e83710c06190cbc9419f86ae0cdcbbe8aef055e5e9c8e188892099065607681db1656065465a83630a72270c41f8345000a0e2c88b8cab038605f40a08459028e260a0cac3630a7220fc23d819f104a209c88b91130ef605fc91280db17be06540ac80f122da32dc963893b1901067e41f88ab0aaa32ac22c88b901b105465a7946315e904762a3811d10f61dec88f859b244a05d45f19411000a10bc242411d997a518c5f240ed82a203b40ed819f0782014c23d867706c614e4bb684fb09fe09dc08e85c5044211722e2c15d050e0d3424581412a3e119222eccd7140e2d845ce4277866e14e413b8005135a195488b855702fe44045c780db028e1f4c37d924f191d09de10383c7199a1c4c646420799261c4c66b411d850e0d3429381ad013e241ca898277023a081a1e0d1a707825db427f845d078e5df45f789ad17d911761b185390c2a1aac22e43c1866e18d434f847b06c614e427f83c1078e5df41108bec87830d8c29c86150d56206a0cfc527069e0f040cf8052878318941e084a503525db423d834f0a7213ec30a80a100521e7419b85c48c2b13fc27d977d17cd171688b89610fa216645fb43c18352129429c85b52e865c0447884750b321e143e840ed81da06a40a8853903b6153431282690b8a18541e383c10e72413c002831f09fe32a230ac5c5035218941348615078e518c27f8bda8c2b14e42aa8825104e0c7c3bd87410146413a2e2c1a90c4a09a41c083c70d1e14e42aa882507820c7c65e43818a722f8c912877b104e15541e3868e84d300641c041c3868a09a2076c1db02a203b41b185390386014c2929707000a445c0bf893d02f9149637083630a724f5411e8555104e1dec1a286df0c31070e0e184fb28c62f720e1c5390c4a0afc1b193d5047a155406d8147104e1bec3bd911f140a208c234899f17b903b61b1854d0386014c0768caf09f64f5411e80db028e11ec37d8677194e1ce437c40ed81da5c1c05083c380520c22076c36327aa036c30b8035069a149c23d80ed032a27f412841c38a72070c3418a2f17c5070e29c86250a4a12940e1970709f61204658894517b9070e25283630a72149c9ea823d0aaa036c0a38825104e1dec3a0847b0eaa1bec9d483c307960f240e1861d122e0a1c211842512c51496553830d13bd0afe5338765154d05460ed85c5057e054430a8053135a149427f83c1078e2cea32ac34d0ca914964d6834d06ae34a431094ef0a4a209c2ac8469078223749578b3a8c431f4c3ec8b8f2ddd18562b4833906ae26b49f18af514725734573970b249e048492f87d9086a20242ac84ff078e2baa0a8c2bf02a2185431086c5135a13ec27f8b431666120433b46c5935a1b1436f8b428d8b11ec33bc0a30c6a48644ec86610d5a0672310c6c50ad21b7c5764615803243843e987d9223e202446f856908da19ec2ac42bf82a20d5c9f1977d14962bcc15f861509fe0f1c59c4615aefa2bcc1ab83c1169e050c9d486a12c4e2c8a15fc34d2e660afc5a78d992752239c4138b2305fa1dec56f862122050afeae68b2305e6048405c8615014648644ec86ad0df9054625281a9057e149c33b86c50c2e00d40768d0902a2006a362c357292619ea33bc4a503520afc1a785270cee067e30b80ed006a067c1284677894a0a8c29b977d15e90afe1ab80190cee14dcbd688d909f60afa2e2c1db0b8a2cbc36286ef165e1534a318ae9078211ec1e38739164e1be627f846921b91bbe59488830dbf4b4442c88070cfa0d144cf838b12fa4b72362c0192e1e29022e2c4a503522cc4441836503522ca4252938d16620d3c0a188ab27521a844138b190ef605749158ad5063a185c2e280528d870d1451346bb935a2ff2355c33706c614e488b87d10b32134c351c4fb17e91a3e27f8ca68d0722ac657467b89f62bb233bca4d22162bd22fdc85310ba445c3a8817d26b6364222ec17f127a4402134c539047a4f542aa8269104d0f1e2458547077e11dc0508419074a0f1c21280eb08b916d61b185fa857f442c57642698ef6154a0edc6770306) (ReplayFast.packedGroup 6 0x275a0f1c36f0641040608081e30bc22bcc51c818315d2192e3e489ad15e9178636f85e103c60404355864b135a2fda325c64b0bc11aae1a285390dce060c35546e7871629aa36fc5e103c6040414a864504ae1b7c2a797010c8a1b7c1ac83450a720c3405088850bf6178a36fc3450a721aae1c58bdc8d4727cc5ef454f86b20d1437085390aaa5bd411e88270ef61e6c2a785528bc3078c0808a7103062f8c2cd87c918061a8c29c8555104a23ecb188bd6894b26b45a141e3a8c612940f181011496060c59787c912362d3a2b4c6e30f35129613c81e383c6518cb994485ac624ad21c6d5f104c2268c2a94207a43e4b7c2528e8a83c71f241a0810128c615a40c181e306b213ec66b84ff040e3304a1485e105fa2e7213bc5532be1040607b810104ed0a7609b951e82030a7407b8101090a0c3413480a500520e32242c1d9053b03dc13b973328c619ea13bc2770a724e9414e432183a606aa14ec2770a721554413911f01760c8414e845b27521ed4242432186421916397838c8a6714e42aa88270dc20d141c5879b0385117657686df15e50c8613b85390aaa209c417911f0fb60c84ba387ad0f9d0c8629c8555104e447c24e85330f9d09de1908537072a1f2413b8b4e872b1f2457a43218aaa209c3bd911f06424e949688af286434e3c57642798a721862134c49d0e49090e24e9768820b0d3ca7a40bb8f02041405d8755072a096c293826909fe090c55a42698eaa09e40a087a9020a0e5412d8269291e19e4190845d0a72149c8e8885310ba20242ab84c58486151c18f87fd11d91176a318a4a872b13d405d432184f2041405d87a90eaa299c1a384ff2ec2090c5344279820a02ec3aa9743064204b627a825a820b041409681d98a720c9a096c1050202050405d8755234e0d1cbb0948f0cf213fc1218de2820b04040a080bb0eaa01fc0ec91a7068e0dac0969761291e55d419186ef09ea096c245854701aa01ac45e801b0d6e144413c80db0a7204120ecc10101761ea43aa8ae9068e13fcbb0824315d5040605d8755020213d427d84ff04b60c8466041018eaa02ec08081d909ea096c18683218a4e090a186c4fb08b9090e3a18094833f13ec5e8412d868e1ecc3aa410181761ea43aa807f11065ccc33d834706d652a4080867901b6059c0b4874f13ca512205dc2430f521d5414a812d093205040cf85390aaa209c3bd830d068e55d41438321114629c455086ab29460d7c05d80c5047a4f540a480032b9d0c8614a8141068e55d414385390aaa209c88f84990f5e299443b835f03850c3629c8555104e1dec4ef419f9496518c51c412d84861ea43aa825706420d1c0cf85390aaa209c3bd86ab061a228c5388abd2946031409681292aea0a1c550835f047a13149ea430d8a72447c18692d114d5067e3d4824306420dac52583451a06067a190c2bf0a722902121c24302821ea43aa8321068e55d414383950a721b9c9d2853916ba2f5c9d482f506be155460193d5104a036c3de92970c8a1a846c947af8f464742373c5390aaa209c88f81412662523a1cac755048605043d48321068e55d4143839515be1ebc5914395848605041ca95c1291d0e563aa824302821ea419083472aea0a1c57393a915ea56d44138d830fbe096a190c3950a721f3c29c8320872b2cbca318ae88487090c29c93a50f52090c29c87b90f9e1d541a394130f52090c29c87b90f9e0dac3aa8555104a445c88988270ef61b9c191828717ae12141af823127aa0e5406d87c28dcf14e412d93dd173e08c437387d5274a2f5a3eac347050e1dbcaba47cfa74a2f8a3dcc2430a721554413911f0f521d543d687b9068e504c1af93d501b60af41b5832328911f0e94495b88f730dac1a385390aaa209c88f8825274a1ee2159c2b300561dba3dcc5390f6a0a1ca799575053a1b9c3b747b5a5a22f423d6d3a50a674b445ee42438f521d54121825b0a662bcc59793a50fbe14dc5a745338eaa1ea43d683470a661ece14394128a671ecc9d282770a661ff23d9cacd15ce1ebe17a90128f5b2ca4b0d8ae8848714d42aa8825104e444c3bd911f04864e3c57942438a6a1eb41a3836b07121cbc2c8816702d236b43a7824315cd1eb69688b288f530ddc8d347a38cf2523a3d0c35f2ef51e7627d8c7e83d3458c0f485cf083d1e062a6918f29ea062a3b7c2872b261d6409b4763af6a17ca3acc16f131d1d562a6918f234e00a4b05474f86de0a1c7e695931e12077c98f8b7f2a3e19ac015874985521fb215fc2bf15551d0e06a88bc8e570504348948e8e132d4c4dd8b508caf1c1432b87088e4b13ec5ee47238c7225ca274cbe509d232c2320cc870a2a32122c8d72914991256a518bcc887b458c2c84099842e08640ea82a90132085c00d8bc116e6075c21e832b092a243a1cac6410d660e5238ad4a1104d1be61ef90ca85270a4c81b409981325572267cf75099e4302275c32309d60caa377c6930d16066a362d0b5099e3daa35dc1df24c51aae8f1805f14e104ee09d801a888b111427146838c5e17ca337c72b01b117161718b4e894b57742a9409188ee0242059c0b30cde040c05981db0306072cae1904d0c4a0c9c57741038166060c08144858d464ea45eb429d890a300a081c1db0b8a1294ae1801906c614e4312810314e229cc1a28005222e444c0bf817d1d16))) (q (ReplayFast.packedGroup 6 0x90c15085b5079a2ab204cc295005202cc26380992f4e360c412882722261dec4e385912dd24e3c16595c315d1026614a8029016614d4263807d06c602640a882a11b0608f4417814d0fb61664bb9424384863bea0a8c7332b860a54014864300f9040627a8efa816f4e94b74409986c6131c1838efb047a053453240298202054425780b701d20fec1c880990052518c5a382df15bd12be1fd8391013200a4b2c946316450fee1c880990052192c579439180520264080820903520b2c19b851507f6178427a8321912e2c7a165caef2e162b9c27a8535141d05463d480998052040404c818315d20544162d463165d05460c181a9165613d42574099813200a43c0825b0a6a185404c878104b600a45798a390cce2d6205dc20915d22b9c27a866f27522bd204cc7c9013204040d480290c2a14dc0a84099820206a40148af315d228e4322878f15e900a6014863b072100a605d8391020200a404c820901d20b1204cc0bb0722040404c82c50e56040204cc0bb07220cdc1ac802901ee14e4080849904ae0a5404f8099110a078c2a781d70bc5078e1658bfa81770e440148101016e18ec05d40b783c602da05dc029052a04041c88539035202ec8808147072a1264190896a872b027c9e040bba22e1f4400280ba872304040148395072202dc262946303060824517819e898b04041ca802903060e4405b87c90c7d0e561c88029030604041ca8149098a14bc1a786910cae259a1cac39100520a540c18101035213a41ca41d790a6217488b875103ad13a629c8a2f12d50e5624c8bcd12462f8c1af81c309fe0f1c5ed4391820200a40c1809f01d20e441ca8099098b518c1ccccb504d2321204cc0e9013e1b941a780d92bde14546e586490ca6184c35f831b097602621cac1010052060c04f80e9072205040d4816b028e518c29c8c8506be05f4bcc8786872314e40a08bcd02920d7c0d4816b17c6051c0be8685171e1e1a16fd4ef23822d62162c33706b214e414a814109320c84a478679071a1bcc16282df10a50e365ac8bfa86430cdc4128827105e445c3bd87db22020bc4bc882fd16b90bc61ac8539036a134a09ac17f02fa017408d81350ed61cec4cb814d13850b7e0da8d3e858b05043c1885f0f46556a15ac7d104631f4c3bd81b4816f149c0a0828706de564c0ae88ad0d92523c0b586b10d26044404b810d0656008400d82750bfa02da0ebc17d036b445c370817f1896154a074c28703a617fcac996d1003603a41128d52833f2d6465a417b996a05346424149979a09a45ef40bb93762f5a014c54d28161e04014825b02f62d62014c54d03160d1c080817b029202ec29c81410aae1554233819f068600a442991d10dea19e43019541056a13040da828b2316066ca11419f8c8a02ec0f181010f0214e40a080290ef208c41b3819f0f1a21a427f92c7058a32320cfd5f1028e05ac052884680530d1cb05852702021314014417b829215340c58101104e447c3bd882501761e040a0864502f6208c118417b86d60d1c88991172cee22d40eb819e82931e040a4817b16b2096a0bdc7810a7205242aa8557052a02ec080814103c605ec3e48467093213fc11582df27262f3a16fd3190d4e21a490f878d028e05ac0528927068a0e32115c46d14e505ee2368a70829302ec3c08539104a445c889814904b608ac143836f03a617fcac982df2da2006c0a382252c7e05ea115d3dd0d4619145cf8bd88293209c3bd882522261e0405d82950202078c17881490c8a08aa0a4c8250932052418f8bd88293209c3bd88252226445c29c835f258e05f40bf894100ba05243a242f197c62f5c32293c485972f5c134c4f50f4108ae5f18cff14cd067e275868b13c9064e5918b4f1b5a2d1a0a1c4e9197904060a18193072a050c0c98101020a2ba41ad867b27520f34573860f15dd064e0c9814302020c1c4c5814303260c1c186810104ae041430782690e4a067cb80822b06b20cdc05082cb110a1f4417887090c720e62183c4f5103d08ae5fb89410721064e0a18101020a14e42aa8825222e064c4c582051b8e1a8a0c9c5390aaa20bc3ed88270ef6209488b8295020a0d3c115863f06b20cdcb7a91012206551cbc8830700ba051c094811b006602ac0c98321079a2f6231fcbe517be15a61b383cc845714e42aa882f0fb6209c3bd8825222e0a5408284c70c1e08ac1ac83372dea440488195472f220c1c02e811b006602ac0c9c1530ee61c5c0c9871d1281050e0a181010ad20fec2b497a71316183c46a85e1244a43c43bc91130da249521fdc7c907f6183c82686188c1f0d3c372876f263e1a24143951f16fe564c1b7815d0d921d221fdc3fb0bc32354a8a8b248ad3041444184af820a1f249c6861887f714dc30c439980524aca0a1c63b02850c86143836f263e3f3435d82de804b18dc39380250e3d050e08083210ad2041465881432e0e0fec55380bb073250a43ce43fb820a15a465881432e0e0d9c1e68cab0a72120431f922482870d9c0a1823d27521a840a38fcd18fd0c8625781010ad213ec1b381050a7215540a1823d104a1a840a391131f9a0fec26392c7064112be0808569020a276c08284ae8ad314e44c586452ed21862165c49d06b2183c0c982ca895f14e42aa88270ef61d02190c5390aaa209c3bd834127aa08f402e84af0ad2) (q (ReplayFast.packedGroup 6 0x163c5ed419faf32209ca318381033d069e88f9799177e44f45f1411d803e002c57481590589007e005802500524e3400f847b038608840d3863f09160f1c44c811d17b60f241e5820908d213fc6f041a786ce1b8c1a092250ef21dec88b91131896209c43d82612be23a2c9ac85550c9e038c07085bd04ba187c26687c51552316413f81a684434e343a0877b104e155c2aa846919520f1c27a8cb683874e345748afb016e155c2aa8469164e0f1c11a400b804a1264139800b050214e41ac82a32efa11ec0ac81c308a2155c234844300e208841c641c3866e0d6429c8029123a2f2417881d72532070c2ab95690dae0482151c3590a7218ec0ac822117750a0600582730052056424a828106ae5df44bf8af285032b8ca3182d2801709cc012889f00160f1c8268281066e0e9cbbe82a30dc659048819547018e02f41bf87d1222e444c6258a7685472ff427a82a2874f076c22f8bbd17d22eda140c3c700520a04bbe8ae515ea2fa45774281913e524c571400b88f609cc14084ab074e5df419b80f72c82551c05c82bf251611a45aa892700150e9e19b977d074e2fba255c33708be0e9c5d9445f913e524a1d3c46925150a06139889f066e0a04bbe8af515d614dc23491c485032c1c5718afd0a6e11a469d41a78502069a139c025003e0dcc31b9327275e09cc113847b03a24a441d380a109de04621d3c373275e117c03d81992522074494b926921fe189c41883a7097911461ac882f0fb62d7a178c029104a209c88b877b220248941788bc8803f00942a684510142120408c8639078e1eac0e8929109de003c00f84bb141a0c6c4b385f12566488c39c86bf0dee165a228c0250a9a11ec11d863908be074494885db21fe01ec951842512ea13bc39c82bf08a11256572946316291176b3a8af4888725b45f6430792da30c2012c02507f614e4183844317ba4894a3187790ef632bc88b9113104e155c23384691942056465888872be23a2c2668caa888713ec183439198aa31643c28c5e860f00941fd85390aaa209c3bd8391004a0c1c1fdc0291616050c5944391a44a2f72183c5390aaa209c3bd8029244a0c1a186c7c72be10096012863b07220cdc1ac853905f224fc44280a106190e4619b8029178613ec34f42dfaefa076a150c4f518d5009601282a105be0a841c88aed16865df41ad8aff21e238041758ad912f22c721c8c143054300a427d8b0e804b009415082df82860b7a150c14305410d1e9128bdd060f58945df42df95da518c0ac8b4085a7056458242a1916215544178783244a2bb2012c02915ca0a84bbe946303b62c54993831500490afe04f8118854300a448d8b16848705140b6920a8413122c4ba84c283ff339455141e3805229cc0da8bca826b2aac09a8aa0836b23bc2ab414b9eee436c26590c6828758943bd882709f6268425541359b5a4434672412d8022110c8bb80d6818b0cd41bd40bba2b6135205bc827105e1dec3ed80ba813332f4ac88c8480bf0b4ca40402981320a54014805f016601f45ac8827105e1dec3ed859915aa060c14a802900be02cc5ac88270ef613d404c8535016d026614a80290132017c059807d16b220bc3ed80c52e122ba2062c05f052a00a40598b5900fa2094889958f032a2bd204cc295005202cc27a8099052a017c01480b30a6a01f42aa8827105e1dec3ed80c50177166456a4099852a0264104805f005202cc26382cb0175031614a802900be026410480b30a6a15544129113138e209c3bd866f0306164202fc295005202cc27a8295005202cc29a8555105e1f6c413877b00fa0d8c11e814b104a4f5407180e1025a031404c8499026a16642cd81b52946017c4e8865c826b0d8c14a859b036a05cc0ba89390cb904b614a8029016613d40c18295005202cc29a8555104e1dec03e83631df602640628499244a29c443b81c2818b0a5401480b309ea0a5404c8143041200a403e8363093202cc29a84c727aa155411e80e1104a209c417814d222e1dec3ed812d0b32125402f80c5026904b604c81e3041204b20f1c143052a02641048029016601f427a83630a6a3bec2aa823d105e05343ed97730b3229920a1cd1501330a5401480b3098e050cbd38d83104e1dec04c9225052a00a4059853500fa060c1518ae882870a5401480b309ea078c14a802900fa07fc1b180990166360c11e8827105e053488f87db0b32060c2b682430c22050a121ca311b05078e0ff8295005201f41b180b3098e0c1c6c1823d104e053488f82a103c6184418385b50c7d078e3da81e283ff0a54014807d0166131c0ff824305425df4bb442a183060262121c1ff052a00a40598a2f1b0507fe14a802900fa0d8c04c80b30a6a131c183812d040a060cbd6863e825b0a5401480b300fa0d8c29a84c703065eb40a44099852a00a40598535098e026409697a703fe0d049d28a450716292a0ffc295005202cc26397a708b904b604c8295005202cc29a84c700fa0d8c121828705420b7c0968d83047a209c41781470ef61f6ca51859902520afc1a381fe85bf1db4a0f42a1898e0c1c6c18efb104e29ac9b88a7084870d8c2638101025a360c11e8827029a447c55092d11535054627a853281330a5401480b3098e01f404c820502a25e9c6c188270ef60b8c2c841518132081414a80290166131c03e836302a2) (ReplayFast.packedGroup 6 0x321460d819f1709018629b8060808f060c13f800b0322095c07b8047040e32a459d8ccd066e0d6429c896d071631a42a781d7069a556c36b8a1a840f002c10f8b6704be14dc11082810e264b1c35389b7194e27541a28206850332344d68c7c8443097c1b38280808f002c0c88617008d06460c1827f03220a7c6548b3b199a227c4b68533044231a214fc27f032245541e6807d04be0a0462a89ad18cd0a061e68281194e26dc05f425f964e26b459c419184fe002c0c88ca91676227c29c847b04be31a403e80f109ea18245cb425f8a720cdc0a182f90272330ca078cc70a5e036c24f88ae832309fc23d91550016185c1a883cd00fa0a7c0c88c5503b625dc19b869f16c213ec12f828516e9064600583510c2e0a7c8aa83cd02860a0408f8ca3194214bc142848b115e064444c849f065246b214fd155079a01f40058b27161a2cd419b889702860be458d8b33024235240ae848b017204a45b882b908c90a0638983cd066e14dc37182f92cea04846a488b7281e1f4405e80c7025601749298c4b0f4909fe23d84ff08d240da100c5370aaa20bc3ed88270ef624043508365079a4ea40058b0b16122c44aa394ef02ba02e45688251063a080213cc3510c2e18a439380f90e061984332850d0b4218bc2f880e50042424c335831d0e4109ce1a886170e4e1c0c33286610b421a0a115c47b0c7203bc8b9836f12ce17c44e2422189ea01f20c8c6170321080e011820283c70d4429782c90b020d4450541d986de4dda0cfc35706f501c623a807082ab0d640aa4103898e040a065c16d114d02ce0ed8c0c80fb0a540594025852a01f2011c0cb1a11007e19c84d2801700a4011800b003e09cc01281d90a72001488b91130cea298c89e885d223e20242ab855508ce570c0f1887b033d0766ae181d8804b00a45798a71004a2f2200fc0230016007c014852f103209cc0ec853903c60d9c110895327260f341154221804609cc005801f0a5e20640ec853903c600a42ab8825063e0884115c22b1789088629c8ad303c507660148ae515ea23cc51c40bfac2a0b1a011c0230a720c9c1108273004602fc00f800b03b2096c9c995c30d1d0886005801f017e1ccc23a860c83b313d413c40bf804614e400f800b04e602fc1938279244a13d43bc81cb2b860c7c55b419f861a096a05fc02309fe09e2041c083080102de4f88f988047002cae180b70052008c2f880a50432414caa2402384e6008c05f833b033e19fc89e885910ba1edc3a8938f146e0bec0d0829f0616238a0cfc273004602fc1108a4a817f00a424a4023803e02dc005802906961ccc297870526ca1a1c0cb85e7017e534405285db0046086205fc2730016007c06480d5016e1ccc165852f069600a49a18e8f034228dc4798ae0816f002cae18273005202dc1518a42816f00a413980b709fe076405f8a4b08de067a0ecc00b04e61ccc14040bfa27a02fc42e419f949625c45a740bf8ea2202405f858e816f2c5c58680b7147902fe29b8590816f11bc4b8401f816e02fc576827314d614e4014801f178502fe05b80bf033e00a40a181d8833f13ec0cf800a845723cc0e541e38456078a0ecc539112a2f22099c4ed067a04ca05fc0b70052050c57240b7805202dc13f800b04e6076405f427f8052002c13980b7017e27bc3bc82792e8613d40e587532b862afa05fca45161e23ccae18b42816f02dc05f81432c3600a458a853909f6161205fc0b7005209cc13f914f147a14e405f427f82862a4a110c8f3169d02fe3b28a92816f02fc29c8327016d067e399904e816f02fc139819f04fe002c11084ed03964b143bc877b104e570c05b4221844209fa05fc273033e0b4c00580bf01aa1ccc16242d384e6002c06a873301922364769427f80161ccc01482cb03b213ec13f42cb81aa00a451e80bf058b11d42368eca833f13ec1398029033e0b142368890858b290c5458221868204ca0cfc273058a00a40cf827e826704cc110419f819204cc0cf42c588de2242151cb0d11e62cea140c0d501923b4a13fc279147909ce0c1800a84bf13fc63042218a721c542aa4061acee01820e1c5a70d2d069e0a382f9116d067e234839d09f2067c41385510a0a140c1fe419f8ff2201428441398a6a04e20a4c357160904e627a8dc2816f14e42aa88a52e860c0c4784027a5a62c52005d1a70272002c06d802901de02dc29c81c3004e067c0d38bb10f0e52fa013c2210016036c09c80ef016e070c29c847b0a5e19a42e886290e4e14740a49219004e18642eb85cb06621162110c0b70016036c09c80ef0386088413087870ef60554415922508d218fc9c98a04838714e401483470ef21dec88b882702fe15541b18924816f002c077813915d20fec0e18afb28c602dc5978b590cd22caa11acc5904d23122104c143195d06d60a18cb082b32c2c594914f165d05561b38363185104e62a6818b066e002c06d971d001603bc09c815515c60d5c0ac814312fe2bb457985d10cd20b2a0acc33715ea11743e88143112e2fa48898aed15ce2bbc511925482ab002c077815902aa04e439382f92a320d4c8784159801603bc09c889f04bd0556bbe9463160904e601482df15c904760aa8138804b14e400fc46d0369002e2a6818b00520094005801f023a14e423d8159033e2efc5f1892f227a2f7c42e80711012))))) (q (q (q (ReplayFast.packedGroup 6 0x1f629c807712de2afc5658029069a01f436191a527ba209ca408aa2817b002c02980bd0c4a15a40ed8077026630ea05ec00b00a6039405e81da81cb002c02980e501cf0d8c1e640e586c6002c30b835100a601dc55f91a509da04cc417823d152a1f6c0a68aa30446297ca778aad0e661ec205ec13314f902ae47981da81475d3c5204091869a1d643b7828716fe564c5b74083893a2a4a03bc0050ee901c6029800a808f043401c403386262142013c639047603bc3f4401fa22e444c6f98261153a4d62004c1db1876453c62340058306002c002932900160014004854d045500160c18027006601f45ac8827223e1dec00f81db06c613d49ea80db0a6609a4005800908ee001405081190172551c23b870b11120174320856c8067009c00f81db000a0d8c00484770a72002c050888900ba00cc023823518ba01c41a2838b18ad011e29c8337118a0bcc6278c5300e20e2c626403389ea09a42998c52804f060c00484770016007c002888900ba009c5858b2f00fa028c5ac8827171e410a013c1db00160cdc1ab803306fa1f4c3ec911f10122d6403e8b11004e01c4587403385e65c549578b08803f060c0238009000a007c1b1800908ee050c29c80a1001600cc03b913d08ee222402e839900e232ba02ec6350a9608bc28c8d350cbe17ac2bd401f803e060c041401f8a720cf407b835905f2007c45b80250242036c055814700ba4d3c37d80e7025e04ac4ad87608107050c0058c21078e308c134892f1826078c613407790a6217488b875102fe35343a3403386b200ca023c183000a0024050800b090209e4023854b0c6a01dc1df952b037243f4688407796022cac6f78b46808f002c0028009090209e45ac892f02922cba012c33d027100160c180250a72002424083d102aa011c03b8083012201f41c8800518b9024627a83cd0a6632f2041c009004a011c03b81550902028446282fd012201f40418c752cde2df2041c33700121204050869f135a020c1e38c728123002c27a83cd0a6631ec9578baa80ef011c0128155001212040508143006601dc6588cbd078e24bc65b407780160f3403b93932a5621ec10492a12d2901de65a89c3017d011e01281550a720024240800b01420f4403b83c3008e024462b8c5f11560f341c8882481230094004848101420cdc46282fd0d3e020e27d82a12cde2dda03bc02502aa0024240800b0142050c0198047036a0f3465583bf2a56226420f85a30922179c37e40478c2e14bc17b88af0d1a1bf417695b680670be446240258306009402381db006601dc03e84f50b8a14d40414077962a26b458b4047804a002414a8143008e0f1c5a084a502b1011e0238b3115f60b8c5954047867a227c4bf8139168d00960c1800b0c2e0d4400480a1004a076c019889f07862c5c1e68201162213ec1e38b0e8067076c5988b0b06ca0f3403e40258012050c0128b3115f62ca41b283c7079a2caa012c00b02860cf414a86170902028417c889f024204e405c824f00660f1c0128321169100ce950952b1679009630b824f01220d4424080a105ee0a1408e8fa92bda06ea004c00b008e4ca4004401f8a720d646864009808e060c0128539001200cc05e807703b60d8c07284c701da319c3118c55068a5e4445b972b0462007a072c1db06c603c46538cc50ae6323203bc047001200940c18033017a14e419e814300ee0d8c07280f90dc225b489e8c7d1942214c42f827d0916445c31a82ff0f9a05fc12c825d1fb903e6023800903060cf41b180e50a920a5431181430a72329c6468cc1034e253c462827d246e1f4404f86a10f7a22045ca40e581ca25b44978ca281cb329c09c8cc4817b14e41b880bd01ca57346df8c67112a3182072c1db06c60394078c53309ea01f463140e59a06319a05ec33d028601dc1b180bd194e32844978dbf194502f64b68139198236fc6624077860e307a019c19f008d00960c1800b001200940198b0d167201f432a8b58806700940048b2715fa37bc59c40258012011c00580f915fa14bc599814309f600945864009808e002c9948183001100961028076801313fc023800b0066002414a807d020600940c68827105e1dec3ed8077017a09a41b193d5047a14cc06d817b066e551c23d819101720afa05ec18d105e1f6c413877b0016181c05e408386ae34a203bc6170c521c9c47080f101ca09cc0f2862f021d0026019804709fe067c004808300ee076c6248c5d06ba14ca03bc5390aaa209c88f8143227a32141cc8caf184e0d7c2a4848b0c6a4f5415280768013011c27f819f0066081c5978b0b227a002442e420789fe081c5848b150c4226ea103c4ff0292125a0cfc889001500ce02383711a0600ca05ecb2f066e440caa3819f025202e44fc8ade8067011c00580f7111200cc005804709fe222429c8555104e1dec04180bd03b6149462e40bd808e0dc40058747017211ec31a822f1a6a242432f824f0b4a094a041c4ff0a72155441787db104e1dec19b96f527960d64aa380db05f20bf405c853316f611ec15f403380662cbc5858159125e36fc595403388d20cdc27f8559104e20a4417877b223e1fdc3ed910302ea00cc0a481db117e2c540138357033e02f4370941125322c3c1be8437085e36fc36a8b11010614d42448f18829320bc3ed8827223e44f40a48b5e8323) (q (ReplayFast.packedGroup 6 0x60412844018626567a0f3c08f013e079a1d7c41300860eba1ffc48b0a5a1b942a08707095a266c29485f909ba20c431688b30ba64a4a002c005290d0ff60028428800f001400343fb800a51f21e6c00519ed0f0e0028f1083bb00140ee404b800a012a1d3c00529c50e66002968487230014a27438d800a52521c5c00510410e0600289a686f700145124365800a22721a3c005153d0cc60028a80865b00145dc4327800a2c0a190c00518850c7e002895e861b0014280430b800a11c2184c005199d0c1e0028c18860700146284301800a322a17bc00519050bc60028c9a85c7001464e42df800a2aea169c005167d0b360028c908597001465642c9800a30da163c00519a50b160028bf8857f001465942b9800a336215ac005166d0abe0028b208547001458942a1800a2cb214fc00514910a1600289c88503001465c427f800a329213cc005178d09ce0028a9084e300146364269800a316a12fc00518ed09760028c7884b300145374257800a2f52129c00517fd08f60028af0847700145f04235800a2fca118c005174108be0028b5a8457001456e4227800a2e0a111c005171508860028ba6841300145d44207800a2e6a102c005172508060028ac683ff001461241e5800a2d2a0f1c0051991076e0028cba83af00145a641bb800a337a0dcc005159106d60028c448363001460041a7800a332a0d1c00513d1067e0028ab2833700146324193800a30ba0c8c00517d506361b3853f109a21943c38e8b02fa1a8450e417b888a18c4ace417783fa07dc7c64159a0123f2c0f7908a82131a6446340ad815a0424b3041558cc61984211899082a3005c2128de882931acca9c414383360cac13a4139800a061465c41358dd21bac01041338e72020a095c06f079d01c60028c5b196601c40028c5b000e32e433f913d10b21d341b889090d5e1ad4350822f0c6a11ec37e865f11ae177c06586da8207001465d962d1971017602e81850205043e002944f12fd040e002800702060be44e9843b1695040e002946318ed0176099810300ba0014095800505f2061489e885f0fb65e445a2405d800a04cc0878103026a06145ff8cdf1696001417c83330bba326c23d800506e20d64484863500ba08bc3508cc90cbe13dc2ef86dc826b04cc0878185000a0be489e885f0fb65e445788b4d12fe4ca4a43412fae5604ba099c005020604cc0c28c7682670014099818518e104ce0028103021e061463c8bc7162611ec002853d06b204cc78892992c1a214c42e80cb222e1d4404f817f1a9a478a099c0050ae6314429e8359066e12640eb812f2822032c301809f120e152c31a8519051904be1ac83372f220ad445b412b830a3362087c103030a043c002835b17d225fc66c410f800a0d6c638898718ee1a9429d92fd142a2194434877b0f1a2c4c1a2835b08724b7a081c005030a001a080c1010eee420c84586d121e9040633c882d210643ac36b908c81f315241b9926d04e2089c41840f1800a319459b8c8b151e332a076c1a3036203b451983eb215d03b61fb8e80810b001434c808481cf03f477740e5a026405480683ed000a404c80a900d1e461f7425087ba819700142148c5b05f62e2a055c0ab173a19fc5bb40ab8cfa1a045bd4089800a316c65c8b2d1906585465d4083800a34ca03ec53d0dc22e1a03bc63706e6074c460978704e21ad41128803065501c60028c830bba2cb2029c005120900be002802e805300140178a4912422a7a00ac2ef2935002e1e880888013580c002c00b000a00a40048015234d009619683fe80331b9406580908017001400c80090016009429a807d1572014c038962f0cea28f2038c0190ad22c52029c07d0012002c55c801900ee31ec038805280fb01f4041878f0155020e00c80ab01ca31740418b1481cb01f440e8009001622a405c807d004a05d418083cc815701f40128019059a2a2203ec01900ee2a5462f849d162d01c627a80248033009427a801880c30d54a0a4019800a01c4030800900ee002c0128019043e360c412911300fa02ac1b580532cee064a055c0251b062094889807d1b5a209c3bd80ab2c26239cb388a96815700946c1807d104e1decb38813480fb00946c188252226445c005801900ee01f40298c9f27ba064a03ec0251b06209c3bd882f0fb60cf43ca807703fe2ab2029c00900a60d242fa8d8280c3469c004836f00e2002c012821f06920cf46c188270ef6453403e806111e6292a03ec0770f2a2b2a038c009001600946c188270ef61d1c05c88a8804b00140384009800a00240128a3b00ee02ac5834025804a0d94076800a804b009400580530a6a002403b867514990096005802506ca03b2012c053001201dc5268b4f0c2e14d403b846d27c603042ab8b31104e24dc3998ea50ef62d0c33c817709da51fc58b839d06122cea004c0090016014c012807d0ad214e403b8675188d01f631280258016014c004802503b624bc54140258012039403b8acb0016014c1b1892f02a10026004802500e201f449b800a80fb01dc0aa81db00fa0f3403b849d185100960058025001102f606f94e6804b014c49b82af01ce0d8c0808077155a009454a407d950a2fa453c4009817a01f4004800b06ce03b61e68052801301dc004407d8c4a02f403e81db12d229f203ec0bd00fa039600580e700a5) (ReplayFast.packedGroup 6 0x9cc04696152db606e2046c259011a518c10040bf83160a7c1b281090406472c0dc84c7043a09cc05f820104a30d2c3d8421d8212273c0c542038316042414f81cb0a1606e410e8273174a08041a5829f03721ec4101421d8372273c101d591068d04260c5829f021209cc1b2872f0e6606e41008195974a02fa084c109068e0a7c39787330372137c1004109853e0af41b280290e5e0d140dc804b2c2a03860709318820b1cc4450407182ba1ac4147923702110186038828080a70ce41a1823a805300a4029918900c21ccc06095e480c300a4029918906961ccc1c4831d071e03dc30b82512c2e481c80f802f00c23bfc06f82af05de0a8a030c30705de02ca029c02901ee0414030805304bd041601482f101ee07941af810500a6097c19e827d05de177415c8195139a06ec353853f27c221943df8d6a832b03dc029825f05de09f40f2832104060d7c353853f2d820c3c3c4878d0f8221a4a60410585e207941af802905c21a9c29f871110d21e3408296c1064104161b5802f2d8a097a030c2f100c20a02071c739203d00a601480e305e2080414082f305020d5401190f104a5038e0148183040100a600383470456023449b82df064a1ccc003893705be238430b89110696126c34480290712072c18e86fd05da3d6c1e48e3a811b001c1a38259011a0a54082833101aa03241ae821d06820a7c0ca81b90dc648943bc91170f8a4f7413095f10506038c1608e98811b001c12c834704e60cec003834b0e66582c198808d043a06e491286e32d210c9643982728457001c0c54203ab8606ea0f9c345005e1e54b148268835f06bc10181f30456395a191c56f0af10c6eb17882304f10c5e19f86f4862714b400342e18e6e1cbc0dd422f8442518c11742cf84be518c13c42b38b9a4e1a158d1952f810a9e153892885530d341a88592854f369c0268e7c851714ac3f342898bd20db2142c5632b39066e0cd867f03c509ee37683c3296d09de19a8a1884df09a417b88730595092e13482cb229e0a02118c73f231a0eaa115c20307ba398a101c1af03e60fcc1ed8e5883e70fdc1fa86f8835f06bcbcb83f907c6430a0f3cfef03e605620dbc43508623a4c74181ef1d510606833907908663ab20bfd2712bf60eaa0b9c185004504ce17e813280bf017c1bf413386b64dba090c52d1a5904562968d2a820714f421c40c784a6001c12c405f850e1f4402f87d281730a1c159931e812f19f4bd740778eba0aa419483170002180ca0b402585fa062c1b78025123218dc03b805d046212ec115828704de14f4ac9822f026e5adc88b817f02fa036c0a3932724560c54194951f12c9009617e836f012e03a41438209045653cc01296b7045d025e1fe80c7012e278c0e98df32d6e02e2063c2f9054502e617c8278812f0be412e4071a8c608ea01ac5a30b521992011c097265200d4002833728d6025c9948035000a01c4063813300464a6433c8114804704cc08180c7006a0cdc04b9329000a01c41a68023000e0bc415c89bb05e6149c3e9812107821dec05c8173025227e41589565036e080c4ae801a8267031c01a8097265201c4011800704f60c6c144890907821a84099832105e226ec17987d10f7a4bacb8c8d4f044104ce04b8071018e00d419b9329000a4a64a0886790c0634841c6837d0c0e1f4a081c0c7012e4ca401a80050a9601c41a681830046001c26381032532504433c8603295e04546908bc106360c8c192828b0302023c4849369197e172c7ed4115866e0d346e787d324660e341be410383ca15cc17840c7806a0cdc04b9329000a01c41a68287018e0dfca8f82e10fa5031e1b889090d6a1abc37e4035812e4ca4038834d0306001c150813903fe0d8c0638787006a57341b882bf121214f435a817d028e1c640f385fb25a24a6444982ca806b060c03880c70f0e001c09c8345012e4ca4150802305ee4f7415f85270782040c42e875102ea05cc05c812913f2088cab28115006a006a081c183000e04e403892d12532504416586790c0605041e382a6818f001c3038138812f01c41a682950306008c0038097050a0a8409c81db068a14fc06382f725921a9c070c86510d24b7c3bd911f0f1a4b4413b40c786ce0a1c6e788650f0e3a2c9ac92fd2be20984350861d057e051c06d88ad05ca4a1c293916d00f6341204bc007074e0cdc04b837b03ca06ec38982f106fe1f443e991172226460c3bd8261064205d488180e1018e29da066c2872939025e19b83a700e2181ca7640718306001c06682a1027209a403881db06ce0a1408180be80e3060c0668269000e04e48a782cb0dc20d141508023265201c4ab681ff012e0bdc1cc824b227a09f40a382cf10a5033600380cd03ca04cc00380cd03ca0d6412f80230306017404b847b0916092c0a7814702ba055c06782f10232339406d94968267001c18940cd8046060c02e8097000e0ce406683c32ab6217c3ed84232ada04ca211c39107320df2066c18300ba0ce423d80230496051c0ae887107220e64066837d02321f443e980db222e447c0bc955b0cfe0a8a189c2c719f2097a125c48b0ba9089e17a82f6806b0d340db803504960c74a8c86532605002600486bf20bd0606118822b044e15cc11140b58cbe199431a8738812f0f0404b88710926025c047816902224d9c05a84010626))) (q (ReplayFast.packedGroup 6 0xc5469241a7805616c402788d32316069c44d81dd038e078c1d8854303ae05ac101844d0485080e8de889b02d6150c22684b683af00ac2d8804f11a646f48c5808703a6069c0ee81c703c60ec403d81d683c7039c0c841dd805616c402791bd1136021c8c580e711a6068c0e981a704d6099c20192ab055605ac0ee8119077e04b20eed1bd00f6012c1d881d7877e114c22696a902c106e60258a93031a2a520d7ca41147a292c46a897e834f100c32f41a3a54200ac02791bd034e068c2d8889b02d600ac02791bd034e01ec46991ad091612c4247816105ba04020d3c0e70a56012c077804f01ce14ac025807b22de047451440e78056013c8de918b080616c444d80f701ce35948cd81a7035e069c03d804f0b62466c01591bd0bb6226c8c5840301ee039c6b281b922de047446d848d0966008422b816b28d2091c16a41b9a37a09b41d081afa35a14ac031818a834f16c4027919b005646f444d918b0806039c6b280f711a6414c9e0802f0762069c136943302820e8425f41a7a34600ac8b781eb05aa0ab408040e7809e039c07b91f281cf013c2d8889b2316100c073829311a6069c36c8e38834f013c2d8889b2316100c073829311a6069c36c9038834f013c2d8889b2316100c073829311a603f436c8ef881cf40440738e2e834712cc8d640fbabfe03ec70e8e6c81db03b42108018833f10d4a30419b800e02320c9c3130a5a02320c8c023009502fe05f832081f703f407d8e0a8313107c0d78018819b060475484311d55031620d83050031030e1ce801881230e141c3832e803303140618191018a030c07b80191952062413f40198186031400c80cd01222c9a00cc0c501862c9c06280c319420334552827f0a7e006465185410326329c33e811f25a2453ca54885318aa2f6c88b9113227e5b049648523040a307a0c9c0c3018a21b413f4019803221945cf4019818a030c650892103720334552877b271e26645ed86a525864b7c65380df0032307a0c8c20304fd033606180c5030a09fa062c1870306067c06283412a4e061c066818703220ad40c1819f2d82064c1b593808323061c15a818303ba068c3978733034e06540f141898186075a066d5c3034d0316031819081870334062821d156a062453d835701860cdc1bb89a521c22abc3e9884d107e040c52140cdaa1606e406186cd031203344ac410386fe1f443708c4b13a61f4c3bd9117020654920c4c0c31b12086c066c1890442066c066835b08fe44244938604844303140668a6928c6066e10e819a819b538406680c5043a2ad41ad897e819b031452180cd0e2606e2066c0c515160d3410e8ab506720d6c066421d90da030a102d12f0371066e062835b2a222ad20c4c0c506b6544452140c5830a030e061819f2a220d6415a40c3800e06240b9819081230314385809103721a9cac88e8b107e21a42a0848b0f1a57c40a388bb09c611042eb9653054d024606280c301e2214c3e88091033659d45ed92ff227a329a0cdc0f10fa21de40cd8a6915162a94a778a5728be2da20cdc0df25be1a84352883f02ba22ea048c091183e5abc53d40918186047c1b7819b040a5abc62a809117b5081615e8a69043a2a2a0cdc0c501e21f440cd96751549066e062886f01e314fc1b39117222657c43888b9f028e1a8445d883e818b030c29f870b032207740cf829500c609fc4a7833301e235f43e891830325030e29f979910ca1e1c3e980c5046e07740cf833b2cea1d2c061827f03260dac0cd852f040a592498a81b8840b0d2c0ee8295045a08149a180d50d9d066e29f819f0e96064c06181dd052a08840cd931910b2216c45a81b90f6e1e9c0e9880b040908de06280070313518c0f140c5af321f4c3c38865046e57c40a3853f06ce2e7c38886a10d4e22ec0dc81891946253c2cc80c518c630b40748b90846f48943bf87a701925e643c395f1028e219429f8367173e1c449ac86a10d4e187445d81b904b620fc0e582630e6a1d2c6318603185a08dc4608b908443078c0ee860b062d08760dc836f023e0246a5e80908437086c65481a716760614b578ab68437061c0d34203830e061455242018a1e145a0ffc541109d077e21b84351e61075e41c86ca837306e463e8187060106e658d8359060254440c28a9882130eb495b83aa81e718cc0a140e1817e274c0ff40bfab860c9c0da831f0329022611082fb04bd018e0c1806301c20052031c0890e5e022403180bf0e6606ea05fc063017e09740c196210095018e084821f0112060c1b480bf00960d240dc950f03be232c079806283731ccc0dc41098112060c05f804b0e66042412e962105c104260448183009602fc39981b9021202cc18f8195064106e6151962103c90426b6087870ef633fcb38825e81c31cbc04440bf83060236017804a8113022407b83490f62570c00a40898306012a00ac04b005e022415181d7055e00a41b0833d227a25fc42982a10d4e0d8437182ef04fa444c3de80150f8a1c3c168832704364daa044c04b005e02241c082e30606065401440898112012cad6802f04ba58840144089809600a406f802f2c3e1bb489e825d01661c4c18d808880970d9414f80bf068e023414a8109068a142c0dc804b01c1042605f8028811b02fc1a3818b04e621cc16f808d021224dc10041098212062c05f829f068e) (q (ReplayFast.packedGroup 6 0xe470f802d008e3a1c7ce803b0072387c7cd840508123e540188d4b00163e8c3ad85a1102e09d424c8d6d0336342c1688e68808f3a1c7ce85cb0072387c7cd81ed1f261b5c0fa8fa31f4e3e042d0866b0ca60084023863d22d9011e01c8e1f005b00b47cb4039810e00e42098e8c80733e6c0438039081a3a2201ccf97010e024420b80390b7e3e843268fa680733e5c02387ef102e3e5401c80871f3601fc2508274808f00e413580868073131c0238091098e00e47cc808700aa3e5c2038f9508665b7473f405580aa3e6a048cf9b010e105474440879f36021c7cb821d1f3a07742318f94810f02447ce808701fb0b547cc40919f36098c7ca884b0da63e8a043cf9b019e069c7ca858d1f3900ee7cd8e891f3608dc01d840d1f2e015626581671e8900ee7cd82f11f3608dc7468e1f005a3e5c2028f95098e015401d407f82d23c5a02acf9b003210247cd80191f32131c21884331f3e39fc323865300aa3e8c8ec87e3100209cc07e859d1dc101562e5866b1cd21e2c360403baa7a00b47cb926902c600ea016cf9b005a088201dc02d1f2e01e42028f950b9a350c6a08f170076015402c8ee11f021154227917b05ba07ac0b085ef0aea1afc8b880ef04ca048c06e80910ac2062a01dcf9b007645ec3cb81ed1a963e8a01dcf931f363e040fa8d4b0fc23e8c2c485950cd639a41768f9f0d82152c3298570805b3e6c48f802d03da0b841d9807f05f600ec16b8188807700b40f6891f05be0bec48f83b300763e8c0c38185107e150416892f11ad900ee1748f9a805b3e4c0168fa30dae3e6a016c2d91f2a00b47cd803b1e8a132c17d891f00b60ecc03f8d431a8216b433580870972103c2e58f93030a35b434d8f99108a099c685834f1f024f64b298f0d01fa3b82016cf9b00763d1426582fb005a0b5e2b18fa680770c140b1802d80b63e6c78b802d00160b5c01d82e91f450b5e02d8f17005a002c3ab91d306063e6a01dc91f00fe26d416c8f9500760ecc0c487570f32016c16b8575098e099c17d42d7857a0b7416b42678eae474c7d38267098e1cb4734430585b23e542078e8c86073d142658266860308041f842fb923e0b647ca805b00fe3e6c7c982fb081e1b647ce42fb87663e6c0c485a304ce1fbc40b82750dae12647d1819b8cd6066c40a42f19f4a1b447c942e98dae3e4a170c4cb1e8a0b7e8bd8d9e85b30ecc03f839b083a0b5420c419b83361a6a16bd20d1f010b5632c8fa685a703c43e842d188fa0412166c18700950b260678e44858b0b141648b28858b0b1452282cd29c22d0a166c2c5148a0b4c6c493e315fd0b260c382d2858b0614169407d86724b4403e848709e221744998751085a478a160c3571589089e11e840b064d031e11d82c5018e08f419b810284470e3411382228573518c0d8420785a60b241668207061214f40a6c14d299213ca113c38d044d0ad62a1804a824319e4340867d151204840b942af8cf239f405542ad80860422155c04301160eaa14fc29f055642ac0ee90d88557080c0eb90b2853f433484f80cf2189022e295808a852b42ec06790e8841702dcb91820304150a4e813903303ba4112148d025043a4082147c6c521350a0e5238449034e033c813427f87a2179213ac3d1061909ce1e8830a84db0f441dd426b87a20ed2133c3d1076d00661f7801884c70fb400c40818102006212cc46b0031092627e8018848f0fac00c424587d20062121c39f003108fe1fa8018846f13dc00c422987ca0062110c3e3003108761f0801884370f7c00c420587ba0062101c3db0031078e1ec801883bf0f5c00c41dd87aa00620ebc3d30031074e1fc8018838f0fdc00c41a787e6006207cc63701f1068e23a890c822f1ca41ff405d86ee0172023c117008d009e23d802682e704e455541498b460eba08ac11503350486090819a825b15240a44127868a154a073c53f05d1037609a869c81a73ce40ef8e72819f0f9c00c406182e60182043c0dd083901ee02785b100f6462c44d84030346034c8b780e70232466c043811d019d021e069916f20a60a1c2d8804f2336049c0d1802b237a462c201889b01ce0464043807b11a604741ca801b05b207ac114832f19de0402093c04f237a462c20181a30b62176c44d80e70232034c8b78021009e16c48cd812720a616bca2d41278b62013c8cd848d005608fc16b82451a020b5406e898281cf034c8b781a301ce013c8de918b0806176c03d88d30b62012c2a181272336197c230851f0bf200841478425003604b40f582db0a0e09040e3412d851e16c4027919b1a02516c06e81c70ee20b64120412781ce012c2a185b1009e0ec401591bd0bb6466c3158021091a49f2069c1a301ce00ac02791bd2316100c04385b11136074c0d3919b01a617dc093804b0762150c2c341278b62013c8cd81190b6e09241ca81410c36346409640d38b62013c8c584030346069c043889b01a604642db8249077e100c44d81192336074c09693c081a7013c8c5840301ce069c469804b0a86049c12480d2824f068c9a480e70096150c2d8804f076200ac8de918b0806068c0d3919b010e074c2ed889b00f6234c00d848f0a5217e4010966d0522072c0eb831106a65ea41b98d25038e066409384bf028e20d40d793d70f0e1e248a687c115422b2c04c965b1525075e8b9827520a6) (ReplayFast.packedGroup 6 0x21604280cf086e3a72042c69920561b5c8064083a08e40a4067903a805b05740168083010a062c047809f010e05a4088810d02be0f0445e9351063a004a043c18b013e0a1c06540858306020c046854700e200b40b4804b00c60b3c06a80c11d3239c414b829b010e5a5c751408380b208aa016c02d02ba122c5b8854725e2040c0b5819902de1094041811f096e11ec0c84083884a05bc0b5818b00c61ec418a8319096e0354018844726a100b6081815d02d604a4003818b011a01640414007800e060c042802d05964cb4140408584f6021412582f904bd040e087854702ba06942458dbf16e2040c08f816b033201dc0188425096d040e0038102834b08c4018410f82ba10fc23d804b021e0234031873301020a8c11e961d03c9065e11f8203019e392a099c0ab0e62043a08bc64d0ca605941444115a0de0524830410f84561ce2083c107021e37940e98cea821f08fc0d38cf0820f071c676410383061ce2078c18502d24c7c15b831125ae06aa073c28701ce05749f78b7f030a158c96b82e5020a5bc2073c0eb0a8205740a0848b097e4bc49f7884b1dbd038e3528a5e81b3030c52c4097849e014e025805303960b345338097066e036453580e314e61ca453892d3229e217c53187db2b9a26ec53240e3809628e438988f514ca298c0718a610e6229c476d92d281c728e429f845b115a293c350813281b3014c0e582cd14ce012c19b80d914e6038c0d48a632cea1f440788a3881c7014c0e582cd14ce012c19b80d914e629c40c68a3881b3012c08b8dbf14e229944268d22812f012c02981cb012e29ac1668a6701b229c4b768a39031a213453987d32396493c5324097859a299c06c8a7100a6072c04b8a73239629941aa89ea81b30b3402981cb01b229ac025852d14ce15042b280e3021e29ca071c04b147223d43898a6314ca45a408a85d90d12065a06cca67009603645318117147229cc169967480a7014c1668a6680a7014c53896ed147201f61ac807d0205014e0718a6300960d3c0738a65122629cc352833700a5039e2b98a3881c70be40718a650d5209f49898a3881c728e41ac897f17d2339c5388a730ba229aa059ca5314a2297cb0a8a5c810311ec087847901c60224376804b005e11d423380c10e02478c06d80df0efe02cc3b38639020e020400a8063271608ba044c04b00c600bc014805906d2097c1bd81bb04a6030406a9671034a3a643bc832101ce0222071c47901c5043e23c95c301c711ec0c540cb81de032c07140e181c2033c131903881c3408c0d39026817740948228123048a111c81b40b38642038405940538a760d6c4c04027821e0944ae18023004e02ec2a5926d01ee1bb4063402780a6094437680232b8611ec08780ef0aea50f410389fb004d081e12886ed004602ec08795c301ee031a029c251004602ecae18053021e03bc1c8838d0e465cac10340bbab86043c15f82cb05420944ae180ef25a202ec17b425180520dc4128838b2a31094601481f386ee03ba087c10f2ada00a2087c1f32b8603bc0878261054209441fd83912c19098613080ef05ee0e444d2426186be27ac046802325a221743a883cd23c507ce087808d0dda008c0f942518cfa0b12087d5c301de0944087826e84a30e64134827107225caa0f3c1e71f6906860d882090342097211ac0d513b908a683190750032390a0f1c1e3214a3934110909883c708a400c81e3218108a672a81dd1cb905860b09030838f37840e38df083eb158c076419f8a82458c6ef83f08303576c15b97390be503360c0819f0199064e0c991950321064e295818a8323064485b90dd048e39920c8c191215a08fc7294191819e0064730413786222dfa075c0eb030a03ac295815d0abe08c409b80318062409481b82471c6d04de0758561032614ac0ae850f0a1a1394118828702d25bc418881ab25ae0adc6b684c701ca413c36c905481d702340c885270a2211ec1e581f5254603ac1e0813727dd07d60c995cd03061ce40ae850d03ea48dc29841f588f6064c35882ed006a14c40a08946832305744f3405f81de06440f582b9074e0cdca31805f047900b60f5946303d603bc0c881b11b8a03bc0d8823d0a8e02341439117222609849ac8e8b01b61874350847b03a2118421283b9005a53cc188945683d703bc1d3819104a607940dd8337090a5df4190419181de0e9ca88819081df062c0f580072ada01741b889090d6a1abc01180f70c6a03bc06341f3858e518c11a41438bda4c5a077c28701de564c9c184bb02860c5414e40c7800a031c0f9949304a507ce00289a4818f0014a4980c683d755ac0f5804b03e60e2a0f5c00700c1066e003804a80ff06242b1807f0336088411490ec8337396c86981d3219d058671b81e32049052e11081dd1c61048e149829103be098c818411984f2094c6f7832c81fb46a4bb740bf8296133c26684c91ee101a603481888173547477440919d7a0874763407f9cca399c10e8e5a80b73acc76382631d890166399825080af097433f81ba80ab0d3405c40478a86011c91f8e74808f32248f0403b817e02ca018c031047e033c71840319c6a0064811402d9aca0464025400b9f3600e470f800b03a608fc07e8f9c8017002c7c980391c3e01647c0805b1f2e176c02b8f451f361b5c3688fa323623e92005cf9b05e2)))) (q (q (ReplayFast.packedGroup 6 0x4442096c12d0406033c810412da05e077481141298bae5ce408041238246429484d8205215d048e09190c103be4352091c1d7048a432a08ccb8919560bd40198c7e800b1fd4002408381060012089c19f000904461568004821f38ac002410b86020012045c08b000904261558004820b3b7c0024047808e001205cc0b90009040e4d5800481f30abc00240f384020012078c109000903be082800481d70a9c00240e983fe0012073c6cd000903960c6800481bb11cc00240d794da0012065c9ed0009031e3658004818b196c00240bd8906001205dcdf9000902d66c480048143044c00240899b6a0012040ccf3000901fe6d3800480e7342c00240639cfa0012030cd770009017e2a0800480bb150c00240598a56001202bc18500090146398800480971cb4002403b8a8a001201ac187000900be23c80048053159400240278ac60012012c5610009008e2ae8004803f00141df855a802b34dc002400b80fe0012004c1610012052c81040078016001c6cd400982c2052c00c8e32800f07bc0fd8e24800b005402580050336060c0304005802a012c011801f03da0054025800506ee001c0778722800f0014003802906ee00241d381b1004a09da00fc005000e00a41bb80150336012c00f80090e720e9c0d88209004a182c074909100ae19c40e19094803f0ddc07780150096001431b8373097611ec013819b003e08bc02e809f005e00540258011072900be06b93f0803f0e44002801f000a0dcc31b92e50d5a04b400a804b08f6009c25d80070052066c117809f005e00d401d80f9131203cc1958073033250ec5b1860080770054025847b0bda197c2d480ec806b00540cd8f0f1b4a169c32f402f872a21c42bf960c803f0dcc31b92e50d5a0054025802709160e4425d800700520ddc1fd838d0732027c0a083950286051c43880f30366534c06d810b00a212d40bc8b650f0d0016003802906ee00540cd8005003e00244bf805f04b9007e003802903e600bc002833906fe1f4c179911f003d00be2a58635000e00a400a804b08f6009c017814103e600141bb819b2c1a497c33c8603016a031c24582a5078e12fc2609191253e5b448f6402f83e60ddc1cc800521e200540cd811880530ddc00a819b037603bc0144007800e0ddc00a819b0e160024025805f00b9001e1bb870b002a066c39c8009002a001c025401f9046095a004c01503361ce40048223203d00260048547002a066c39c801f0096008c01a802f0d4200ec02c882310a6217c88987db00c63a2c17181b505e6112a031c3fb044d016611e82570e2606c201dc01f05ee076c1508ab1047500be00a804b0046066c39c80090a8e00bc01ac015009611ec0cd863902aa4cea017c1a3002a012c04f847b0046066c01780b50cc6376c30d80350b5603141e58212805f0054025809f0a8e00bc245929303220bfc8be804f041d00be8ca80150096027c0c84009802a066c39c8008805b218c006929e803f00a400a819b009607ac09c4015805a4624ae18063005e005401d80cb01020164005818f034202ec3bc9631003d016607b81c1242a4ae47c281bf244627d201dc0f72312570c04480a0805b00ec00a81a3005900ee00a805901ee096c00a80592312570c031802f007606ec02b94a9036100ee06e9189002a01640179649017a00ea00ad1892b8603dc00a40dd8142032e0319463047902ee031802f032a4e3c13c40a18052079402cc0592311018e0319188811b404414c903e810f0b14b4f91e28107124c1f840698bd6194c326816501b9001e01980a102ba05ac094818519fa001a019c02d08f2004e019800d02ba00b40468069013605a4020808701061cc405d8287056e039c188834d00261d7c91140bb80d200cc041804302d2023434c84c701ca038408886d52089020e043803300d2010c016803d008205a404d808d0ca61cc40c08082810f00cc0348043005a00f404d808d010e151c0ae856503fe14b407586b9021e17cc2cf808281571a64081873d0155023e0f3817702b101a6019802d030e021c2a3815d00d2159492880ba80d300cc0ae8069011a1934158803080d349440764033805a0574047820100660f2cace95670c9a01a2019c0cb02ba057c016808f0926006c1008491011a045c0b6816901e2039c893803309ae048a0b6c287005a0804046815d031207d426b803302fd057e01680cb0bb20a1c0478201011a021c0ae80a702d61cfc076864d0ec60a1426b8032819700b404782010e62023c249801b005a0804248851f011a021c065864d2f664a8c50681172b2e00c2088d05120961b6480d40cb811a023c1d5808d02ba032c26b80852acd032e34c8100811f05745b880cb011e05bc0b6801a819700b42a3808d010e159407580cb0221047686f90ab04c64362088c5470aca14b4087c6990206477412c907f21ba1b648714103a1ee43cc0d390e6819700b404381870a8e159404683ab017605a40af815d16e2029c075852d0a2213943588289125a18ac3c980cb2086033c81640cb8d3243cc76980c123b902ee0c980ec811f00b42a3815d09ca0fc45b8808d0ac2047c26d83ab084a006c0af816900610236016815d023a122c5b8811f011a006c0b7842505150236016852b02ba122c09f86b702d5021e0c2802c810b038405d40838106021481284371d3d) (q (ReplayFast.packedGroup 6 0x14e021805f098e014c053806b00de052489390cb0daa4332029c407101e3dcc0fc8f34809f007c021800302ce05a426383b300ce171c0878149009e3d8c7bc81f700a6104413680390fe23dec41d858b04fd014e7b183b3021e00d40199271224e095415b8582809f007c0b383b3021e05242e3806702d2131c80983bd058607243f787f305761e7c0a981cf023616ca00fc02f0027007c01c80130006059c02b89b3002e013a00fc0390026015c00f804facc2049200fc16700ae000c00b8039009e193400f404f821610343324041823600ae918826c8027004c806803502d2000c042802b0066131c124811905fa0bcc5c04013808200ac0678057002601bc00180a7007a00cc8b1977902d202140b3802f00723e6406980cf0942013c74a84371ffd013e0f780d9170203041618e78808300ac02b801300de000c053803d005e00e4066402b877e004e009801f02ce020c00980950746148c28f850f09ce017c2e5841500d200a2009c1670746143c01980130196139c2e5805f0055004e0098027004301040d380208083010410180cf2139010602090a68027059c1d1850f00be00a4009804f04c6434a00bc00f002e029a001c02f0005013e0ef81dd21d9004e85180c5043a42f2001c169014a026c0788085000600e40b480a5013603c4042803500ae013c0778013024a03544df869923ba42cc21890ee802703bc0428033019e004c34c91dd00b241a2009c039002626fc06a8052809f05a404280a5006600d402b804f20c6429402cc24915360bcc5534053819e069c85c84351d6d013e04f8003014a030c43f8039009e035453580b70192467c02d404f813e02940198a9b0072014c127804f2cc1014e10681ad151a014c17582cd154d014e83b826320e9013e057803902720934546834906a22a9c5008abc8007029443f809f013607b401c8259009e08344658f99031e408c1218053045a233c12781cd2cf2598405680af016204e43c880a9049a05141a880591e023ca40b380031ec1016681b86d10dae1a6487390e5053e009426d4053814a027c12c8234809f029443f8259009e408c052825904c640da027c0a510fe096407090d48083077486140218246087413190988027004c00e83a9004200242e680130be600cc01c804112164c8410f916e808300242e680130be6149c019802100ae01040d986ff079601dc00d842500a605ac9d88059009e136a02cc0e90952045a029c3cb00ee017c26c8529009f00940c84041841e45bc0ea80d52e4a204a010c0090b9a004c2f980ef0a4e007402f88c30136024c04f8077003610940b48167056e35b434a88eb0cd9004e00981692bb5004e2d1803080130104aed8041003a00e402f80ef0012012c01480f30a2213846b6883113ca54ba004c0ef0082004c00e805f0042014c2e5844502ce013c004405380be138492e80f30c9a5682010c0ef0072017c2f38445026a059c20c804f09c2497429180f3092203f4326802113ca1802027cd6d2ee90106009805f02c6042c27385cb0057012c2224013803a004c0ae83a30216139c287851f0a4600ac0b4813d2f4100ae2ec852700be4fbc0348094803b00e405080ef00960074326802b0082018c027868b00a6020408785cb02ba594a029c5a30916016402f85cd1065013e0208063003a03bc01585a30142012c02c848b00be015c01c851b0a261a5c04089af077201c403b8dcd22fa46b40248d65049e06bc02981b923b6518c08e4041803a03bc0158163027e45f4087402b80be021403f81630282369491b401d803a02140b480ec803b02342d6801d02ce044a00ec08d0b5a12e4245804100b2017c0b5815b02ae00740159199009e05bc0458529078a109c010868b00f6071200ec48b0082023425c85ad007202ac345839307920bb400e40ab8916023425c816b00be057402082191bbe4c0c050804b01de016402b8513016603741d28049020e46b407d97150b0604744b680aa81bb12e402c80ef0916194404540ab81ca2e32046c06302c6018c03f848b00be053c6aa8199023e054407540418746059c0c4403981ba05a40a3808502ce03bc01a80570c06010432980e9021635b4461840d056e00cc055808d0071047617782f9190902ae055811d18a63174637825905e6092483a411d9a3e02ae8ee8a871526250c544408d9e4a023480680cf2025010606e8169028e021400f8040810b122c08240418066052c301800101ba059c0b480ef006a01040748ddb0cc618e47a3863506ea1104b2986bd0c3619cc1209577056e02aa020c0dd02ce03bc02f8041248a169c46686948083180c0008025029603740b3805f0066012c222806f023e19240a3816901de047404284db0d7a1094338892b003652bc04d804125120a0c07c4085810a33820a5c0dd02ce052cb61411d823a0a540d382452165052e0a39399006603740b3805f0bae1acc0bd414781ba059c02185a92336044e44d810e81bb03bc02b805f01ba16a40a38033251a052c0c481072326016424580a10096047c03d85290226462c95f85f92606186c1e491ad033a359434580b3816628da0a5c65301422b5a0a3c0dd00be59b43298647080a4644014407b842e01ec10c41438452050c12382c88287390411f906481bb03b432980dd032103fe751903f01fe38f209cc0d5015e) (ReplayFast.packedGroup 6 0x602b883f00ba02f4002800101da0b9c09585770ad6174c0058233001a23e478286a5086a415a006c05b009e069c0678eb68017004c146400180ae20fc3f28191000208dc0924009800e000c004800d001643fc00b801b0fca173400781430be6006411f80cf0b4a07bc710401b80ae43fc07697790e7a00040db81e0802f015c00680070006002c004805d000a20fc11b800f01da013c01180172ef20b9c095806f007e0004080812903324ba42c9400f8fca0644000812480170034004800300ae20fc003801b02ce08dc012800f0866002a007c00d003e000c00e400d801e015c001800d0312010c008c3ad0b5a00e4080400f80ae01648f680032316284402e80bd000a00c4080926b096205ac04583830022164c09b802a8013000c004800f23da02f47828031a4d20c8c92883ac801f00240018057107e000c00781890086059c0b483ad017e0424191804b01e5003e02b8003001b4a7c421800f001a49442e585cf0b9200440ec894a8013000c02b883f000e002400f801b02ce02fc00ec5cb007217ca004c05721fe02f400e87e510c601d42e680790be6169419181f105ca3594004401d81da0b9c7824007800e00f402b80032c2e02b40234007800e006c8fa8188800f000c02b9617079e218c2b585c301da02b401e80468007000c003801d0ed24654018804b00ae0eac05a95610d8e031c38d80608063001c001801d07521da48ca803308820402001c02f000e000c018401d805e00d400e400788ea000c003952a801328dc5298a550e26297a003c0410bd611d401a801d0be2000c02b80ef080a466c9508009001e0034024804d24a21a640ae81e9017203d405a800701f203fc05940418006284a01fc0c127f100e619180e7287900de025921880570a1c87f85c12b5d009e0158ec48033009c7f980191c51009e067823f1c4d00967628eb503ae3afa011d0ed216e091486e40138002198a005c28f001613242658f6c801733a47b440018002194c0054001806e000401b80130dee169c3298023004a009c08f810701da462c8c99213251a12c48d4800d235a11341e780410b26100415481bc806f009c01c4001a1fe004c37b8653004600940138603023e01bc4bd83cf247e08ccb9c8593000200dc0e8803f021a531ca6c40378a521adc08284250275004e3298027006e15ac2d480ed00de004c1e7404f9d6a0914766403780ae00da020c2330c3617e448b40378c9201443298025004e00dc037897b002605a41e784c1025100de076918b2326484c94692bf01d6003c00681d121fe0f3c15980f511160c448a9400b804e007c4bd800a80573afc1028ecc8043194c32391910195007e01081228037078c0cb81e30036393c0eb8e568037078c10d82472135000e02b81670006007c02c810f09ce0e8c04185210a461244027802b0036017c04a80371fee203c21e94b305b6089436a927b219900de001801f02ce015c02c810f00be020c04a801b0056013c1d184910a4614840a484e7006e10f4a5982db044a49ec36c86d721a100de36c8ff88037007c0b48111098e05a40b3801f00ae000c02c810f0292013c015801b00a600dc1d184910106139c01a8411012a00e408580a900c6400c7aa90010b1601942dc804104da1fc441d82f504fd018e36c8ffd1eae018c2df91f9200d018e08d806500823ecc3f587ef102e09d417982f511ee04c438b40539e3a1b6478f4037803600ac027816700ae000c00f8059074612440878149010605a401a84c7057a00cc11c899d0822025408580a925422dfcb538053006e3c7c78a8f2103fa04ca01bc239057a2dfcb5386d9006d006e015816700ae000c00f805907461244291852109ce043c0a48083008605a4263856700da10f4a5982db014e006c15e8225015249ec02986d9098e00dc36b8f3e806f00dc36b8fca806f00dc36b8f7e80a7014c7bc8f3b1f8a00de032811b006d014e02986d51e79014e2dc80410daa3df2020c065008100ae027801f02ce015c0018059021e05240b484c700a6018c7f48f2b1ec641b4840843d023601942dc82bd0055018e0b380570006007c02c808300a60254054804f0746148c087814909ce0e6c0b484c700c604547f58f2d1eca159c21e811b00ca3ebc15e8037a4a6063c01b87a480c7059c02b8003003e01640418053012a013c1d184910a461484273810f00c63f9421e94b305b6089493d86d320e1018e0b380570006007c02c80530822013c0878169098e16e4031843d057a240c369907b1ece3cbc7d980651d09018e36989031fdd014e027801f02ce015c0018059021e0524019843d1fd23f9410e8fea809f059c02b8003003e01640878149009e014c03180670406087406b908e80cf018c02985c700ce013c0b380570006007c02c810f02d2131c13687ef102e09d403484c70b8e019c13687f1107607240a486d3120616ec950808f0b1209fa034c1491e5a128c481908a80c7014c2e38067009e059c02b8003003e0164087814902d2131c02f826d0fde0aec36b86d900c60b0c92989031e7d018e02c810f0292240c7bf405f803e05a4088405380a6013c00f816700ae000c02c810f02921b6436b890321a1014e027816700ae000c00f8059021e0e6c08a86d3120641c2027c0570006007c02c816702d2013c029906c80b3010c0378407014d))) (q (ReplayFast.packedGroup 5 0xd4004800b001e2cc429d86a502062cbc0018b8f10ca4bf4ac7870d06a62bec30e80350012001c06080f723c6343ca3187830c062ba442f821f22e644f47ad8b0a8007000401a800b001e2cc40818b2f00121a9400380c101ee11d400a80d5000637b48f187790f06444c42f958f002215f2001c0150016003c00186bf0012001c07b8001006a59e4b0b80d508ea000c002801715f656ec41e81712086193476b91fe802f00140008639125a59fc04e804522f605aa00ac001006a002c0078b3102062cbc00486a5000e030423a80031a0e3b2435f91e328c61de43c18ae92226217cac78011a27a2bec1cb8b0a801f002c01a8009000e003c00480110d4a001c060801501b6037c0048001006a040c61386391d160264432836f0ef645cc0684015a9ce0022008c001006a040c65e400f81ee003cbd891e30ef21e0c88b885f283e4f746148011190d004e8f1877d100e1de437084870cfa13c43e5842b2b150046a319299227a2f9433c805518bd003e1a286e10a7a1a941b38ba525862e7c96f886510d21dec3cd878d024e05f2005c00b001b0d640049511000d002e0048007000a538457082fd2a110026001803500ae20fa003c057000e001600085f108ea0294076807b0009001e0038035001205cc52e8337149614f41ac800b159602d4541814d01ce2a82005c007001200d40b98a5d066e2db2004c00900161c2c00680e3232d0036004833916da002e004800b0096297c526896d05fa14f41ac812e8017002c004800d001e297c1ac800101122b1455f400f8a7a506406d800108ea00ec01485112bc500360008a4d146e00ec05a80bb14760b04522400b800e000401a8787223e002c526803b009602ec46f400ba22e1f44004833906b2002c02589bd06f9002e3c3911f00120004044801511ca14f488b87d10f0e1dec19c80b501ce00dc49a86a1076600340059102801b296453e84f31535002e3c488110f0e121c00584a309a100260008035056a0024556804b01762904553853d090e00343c381210015003607380a2801300d4004400b868a1dec88f8d8102ea10bc378400994820d141b392c3174a2e7c6fb88c9154e2a24434867914ce05043c6834d263e028a003c103000100160008475014a19da000c02f006a000c0048001000a43fc8c5802d254e0852002c001000a0624021800300210016000918b000a001c01080c100ae082c04b400580020024003800b001a083492c8004801b009c0488203034e3b02005c00b001a3af41108e10801b08fc1018e0e80173b1475f821b1c2500160008009041e118c10840018012000c0038001000e007c09680210249) (q (ReplayFast.packedGroup 2 0x240028001000600ec02580bb08ea01cc01a8caf1242039c64240058006001400580090a7a000401d804b017602d400380350182004c0438c2080170024002833900f9001600480030076000402580bb058a121c23a80290a2202d400380f70182478c33e84f10efa562c40384a72a0610c476240038002) (ReplayFast.packedGroup 1 0x401a8009000e11d400180b500e600140058b05165e0cdc1ab80c12a8e1dec3e9837905e6039c591400b801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40183 : (runProg 6 (evenMask 217) (s40183,get4 s40183 0) p40183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h60 h64 h76 h79 h80 h88 h92 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R Z7612 u108 108),(R u1 Z3 1)⟩,⟨Z1009,Z4654,Z1009,Z1009⟩,⟨Z1844,Z5502,Z1844,Z1844⟩,⟨Z2731,Z6656,Z2731,Z2731⟩⟩,⟨⟨Z160,Z3998,(R (R Z7712 u92 92) u108 108),Z160⟩,⟨(R u29 Z1261 29),Z4821,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u120 Z2075 120),Z5657,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u60 Z2962 60),(R Z6948 u92 92),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4276,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1468 29),(R Z5229 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2264 u12 12),Z6062,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3205,(R Z7120 u92 92),Z3205,Z3205⟩⟩,⟨⟨(R Z750 u13 13),Z4443,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5356,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3456,(R (R Z7489 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R (R Z7643 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z4691,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),Z5535,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2805,Z6796,Z2805,Z2805⟩⟩,⟨⟨(R u76 Z185 76),Z4032,Z7739,(R u76 Z185 76)⟩,⟨Z1330,Z4847,Z1330,Z1330⟩,⟨Z2151,Z5710,Z2151,Z2151⟩,⟨Z2999,(R (R Z6976 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z441 65),Z4322,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1492 93),(R Z5253 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R Z6190 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3260,Z7224,Z3260,Z3260⟩⟩,⟨⟨Z894,Z4490,Z894,Z894⟩,⟨Z1736,Z5403,Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R (R Z6506 u92 92) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3512,(R (R Z7508 u24 24) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R (R Z7665 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z1128,(R Z4773 u79 79),Z1128,Z1128⟩,⟨(R u103 Z2007 103),Z5576,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2831,(R Z6829 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),(R Z4202 u79 79),(R Z7769 u108 108),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1363,Z4889,Z1363,Z1363⟩,⟨(R Z2186 u108 108),Z5772,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3049 u124 124),Z7003,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z501 76),Z4365,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5296 u79 79),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2409 109),(R (R Z6354 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3321,(R Z7291 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z931,Z4528,Z931,Z931⟩,⟨(R u103 Z1797 103),Z5433,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2588 49),Z6558,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3575,(R Z7532 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R Z7688 u92 92),(R u1 Z101 1)⟩,⟨(R Z1169 u24 24),Z4799,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2027 103),Z5610,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6862 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z314,(R Z4236 u79 79),Z7806,Z314⟩,⟨(R Z1408 u92 92),(R Z5207 u79 79),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2236 u108 108),(R (R Z5982 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7083 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z564 u79 79),Z4402,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1566 29),Z5327,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2477 80),Z6436,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3384,(R Z7345 u92 92),Z3384,Z3384⟩⟩,⟨⟨Z982,Z4563,Z982,Z982⟩,⟨Z1826,Z5459,Z1826,Z1826⟩,⟨Z2644,(R Z6602 u108 108),Z2644,Z2644⟩,⟨Z3633,(R (R Z7576 u24 24) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,Z7620,(R u1 Z16 1)⟩,⟨Z1019,Z4666,Z1019,Z1019⟩,⟨Z1850,Z5514,Z1850,Z1850⟩,⟨(R u38 Z2753 38),(R (R Z6719 u24 24) u88 88),(R u38 Z2753 38),(R u38 Z2753 38)⟩⟩,⟨⟨(R Z165 u12 12),Z4006,(R Z7718 u92 92),(R Z165 u12 12)⟩,⟨(R u93 Z1286 93),Z4827,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2096 45),Z5666,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2979,Z6953,Z2979,Z2979⟩⟩,⟨⟨Z380,Z4294,Z380,Z380⟩,⟨(R u29 Z1476 29),(R Z5235 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2306 45),Z6080,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3209,(R Z7152 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z823 80),Z4450,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5366,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2522,(R (R Z6484 u24 24) u88 88),Z2522,Z2522⟩,⟨Z3463,Z7495,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3761,(R (R Z7647 u24 24) u88 88),Z35⟩,⟨(R u93 Z1088 93),Z4703,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u38 Z1928 38),Z5541,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 Z2815 120),Z6810,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z194,Z4044,Z7743,Z194⟩,⟨Z1343,Z4853,Z1343,Z1343⟩,⟨(R Z2158 u46 46),Z5716,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u60 Z3009 60),(R Z6982 u92 92),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z459,Z4331,Z459,Z459⟩,⟨(R u93 Z1496 93),(R Z5261 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z6212,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3293,(R Z7240 u92 92),Z3293,Z3293⟩⟩,⟨⟨Z906,Z4495,Z906,Z906⟩,⟨(R Z1759 u102 102),Z5411,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2554 113),(R Z6524 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3536,(R Z7512 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R (R (R Z7669 u24 24) u88 88) u108 108),(R u65 Z68 65)⟩,⟨Z1140,(R Z4779 u79 79),Z1140,Z1140⟩,⟨(R u103 Z2012 103),Z5587,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2868 120),(R (R Z6838 u64 64) u92 92),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),(R Z4208 u79 79),(R Z7775 u64 64),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1374,Z4897,Z1374,Z1374⟩,⟨Z2197,Z5781,Z2197,Z2197⟩,⟨(R u60 Z3055 60),Z7014,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z524,Z4369,Z524,Z524⟩,⟨(R u93 Z1528 93),(R Z5302 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),Z6392,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3328,Z7310,Z3328,Z3328⟩⟩,⟨⟨Z936,Z4533,Z936,Z936⟩,⟨(R u103 Z1808 103),Z5441,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2602 113),(R Z6568 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3594,Z7552,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R Z7694 u92 92),(R u65 Z115 65)⟩,⟨Z1190,Z4803,Z1190,Z1190⟩,⟨(R u38 Z2041 38),Z5616,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2908 49),Z6887,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z329,(R Z4250 u79 79),(R Z7820 u108 108),Z329⟩,⟨Z1412,(R Z5211 u79 79),Z1412,Z1412⟩,⟨(R Z2240 u108 108),Z5996,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7088 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4415,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1580 93),Z5334,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,Z7353,Z3399,Z3399⟩⟩,⟨⟨Z986,Z4569,Z986,Z986⟩,⟨Z1830,Z5467,Z1830,Z1830⟩,⟨(R u120 Z2661 120),Z6612,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3642,(R (R Z7581 u92 92) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R (R (R Z7635 u24 24) u88 88) u92 92),(R u65 Z21 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4672,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1857,Z5520,Z1857,Z1857⟩,⟨Z2769,Z6723,Z2769,Z2769⟩⟩,⟨⟨Z174,Z4012,(R (R Z7726 u64 64) u92 92),Z174⟩,⟨(R u93 Z1299 93),Z4833,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z5688,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2991,(R (R Z6959 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z390 80),Z4308,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1484 93),(R Z5241 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R (R Z6122 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R Z7171 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4463,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5376,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,(R Z7500 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R (R (R Z7653 u24 24) u88 88) u108 108),(R u1 Z39 1)⟩,⟨Z1114,Z4730,Z1114,Z1114⟩,⟨(R u38 Z1936 38),Z5549,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z6819 u24 24) u88 88),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4190 u79 79),(R Z7749 u108 108),(R u65 Z227 65)⟩,⟨(R Z1354 u92 92),Z4862,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2170,Z5737,Z2170,Z2170⟩,⟨Z3041,(R (R Z6991 u64 64) u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u14 Z477 14),Z4349,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1500,(R Z5267 u79 79),Z1500,Z1500⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z6246 u24 24) u88 88),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u120 Z3304 120),Z7249,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z922,Z4510,Z922,Z922⟩,⟨(R Z1763 u102 102),Z5420,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2558 113),Z6536,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3561,(R Z7517 u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z87,Z3868,(R (R Z7675 u24 24) u88 88),Z87⟩,⟨(R Z1145 u88 88),Z4786,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2019 103),Z5593,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2874 120),Z6842,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4215 u79 79),Z7784,(R (R Z295 u78 78) u102 102)⟩,⟨Z1382,(R Z5195 u79 79),Z1382,Z1382⟩,⟨Z2210,Z5842,Z2210,Z2210⟩,⟨(R u60 Z3062 60),(R Z7020 u108 108),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z534 u12 12),Z4377,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1535 93),Z5315,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6408 u92 92),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3337,(R Z7319 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z962,Z4545,Z962,Z962⟩,⟨Z1818,Z5447,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R Z6575 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3614,(R Z7565 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3983 u79 79),(R Z7702 u92 92),(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),Z4811,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2055 u39 39) u56 56),Z5638,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u113 Z2933 113),(R (R Z6905 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4256,(R Z7830 u108 108),(R u103 Z342 103)⟩,⟨Z1418,(R Z5217 u79 79),Z1418,Z1418⟩,⟨(R u60 Z2245 60),Z6006,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3180 u64 64),(R (R Z7108 u24 24) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4422,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1592 93),Z5340,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3422,Z7362,Z3422,Z3422⟩⟩,⟨⟨Z992,Z4584,Z992,Z992⟩,⟨Z1834,Z5488,Z1834,Z1834⟩,⟨(R u120 Z2673 120),(R Z6630 u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3649,(R (R Z7587 u64 64) u92 92),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R (R (R Z7639 u24 24) u88 88) u92 92),(R u65 Z25 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4686,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1866 u108 108),Z5527,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2778,(R Z6730 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z179,Z4027,Z7733,Z179⟩,⟨Z1322,Z4839,Z1322,Z1322⟩,⟨Z2136,Z5696,Z2136,Z2136⟩,⟨(R Z2995 u124 124),(R (R (R Z6971 u24 24) u88 88) u92 92),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4314,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1488 93),(R Z5247 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6180,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3244,(R Z7204 u92 92),Z3244,Z3244⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4470,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5397,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6498 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,(R (R Z7504 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R (R Z7661 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R Z1119 u24 24),(R Z4769 u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R u38 Z1946 38) u46 46),Z5570,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z6823 u24 24) u88 88),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z247,(R Z4198 u79 79),Z7754,Z247⟩,⟨Z1358,Z4883,Z1358,Z1358⟩,⟨Z2182,Z5745,Z2182,Z2182⟩,⟨Z3045,Z6998,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z489 76),Z4361,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1504 29),(R Z5275 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),Z6260,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3313 u124 124),Z7267,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z927,Z4515,Z927,Z927⟩,⟨(R Z1788 u39 39),Z5426,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),(R Z6543 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3569,(R (R Z7521 u64 64) u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u1 Z91 1)⟩,⟨Z1160,Z4792,Z1160,Z1160⟩,⟨(R u103 Z2023 103),Z5602,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 Z2883 120),Z6850,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4231 u79 79),(R Z7800 u108 108),(R (R Z299 u78 78) u102 102)⟩,⟨Z1403,(R Z5201 u79 79),Z1403,Z1403⟩,⟨Z2230,Z5855,Z2230,Z2230⟩,⟨(R u60 Z3072 60),(R (R Z7041 u24 24) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z546 76),Z4384,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1556 29),Z5321,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6416,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3352,(R (R (R Z7332 u24 24) u88 88) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z970,Z4550,Z970,Z970⟩,⟨Z1822,Z5453,Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z6596,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3618,(R (R (R Z7571 u24 24) u88 88) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3990,(R Z7707 u92 92),(R u65 Z129 65)⟩,⟨Z1200,Z4815,Z1200,Z1200⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5646,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2946,Z6924,Z2946,Z2946⟩⟩,⟨⟨Z354,Z4270,(R Z7842 u64 64),Z354⟩,⟨(R u60 Z1426 60),(R Z5223 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2253,Z6052,Z2253,Z2253⟩,⟨Z3196,(R (R Z7112 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4430,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5347,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2513 113),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3451,(R Z7377 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z999,Z4650,Z999,Z999⟩,⟨Z1838,Z5494,Z1838,Z1838⟩,⟨(R u113 Z2713 113),(R Z6648 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3672,Z7599,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R Z7613 u108 108),(R u1 Z7 1)⟩,⟨(R Z1010 u24 24),Z4655,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1845,Z5508,Z1845,Z1845⟩,⟨Z2734,Z6664,Z2734,Z2734⟩⟩,⟨⟨(R Z162 u12 12),Z4000,(R (R Z7715 u92 92) u108 108),(R Z162 u12 12)⟩,⟨(R u29 Z1267 29),Z4824,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u120 Z2076 120),Z5658,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2964,Z6949,Z2964,Z2964⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4288,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1469 29),(R Z5230 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2302 45),Z6064,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3206,(R (R Z7121 u92 92) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4446,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5358,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3458,(R Z7490 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R (R Z7644 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),Z4692,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5536,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2808 u39 39) u56 56),Z6801,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z186,Z4041,(R Z7740 u64 64),Z186⟩,⟨Z1333,Z4848,Z1333,Z1333⟩,⟨Z2152,Z5711,Z2152,Z2152⟩,⟨(R u60 Z3000 60),(R (R Z6979 u24 24) u88 88),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4325,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),(R Z5256 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R Z6192 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3261,(R (R (R Z7227 u24 24) u88 88) u92 92),Z3261,Z3261⟩⟩,⟨⟨Z898,Z4491,Z898,Z898⟩,⟨Z1752,Z5406,Z1752,Z1752⟩,⟨(R u113 Z2551 113),(R (R Z6507 u92 92) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3527,(R (R Z7509 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u65 Z65 65)⟩,⟨Z1131,(R Z4774 u79 79),Z1131,Z1131⟩,⟨(R u103 Z2008 103),Z5579,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2832 103),(R Z6831 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4203 u79 79),Z7770,(R u38 Z263 38)⟩,⟨Z1368,Z4892,Z1368,Z1368⟩,⟨Z2187,Z5773,Z2187,Z2187⟩,⟨(R Z3050 u124 124),(R Z7008 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z505,Z4366,Z505,Z505⟩,⟨(R u29 Z1509 29),(R Z5297 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6356 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3323,Z7307,Z3323,Z3323⟩⟩,⟨⟨Z932,Z4529,Z932,Z932⟩,⟨(R u103 Z1798 103),Z5436,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2589 49),Z6560,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3585,Z7533,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R Z7689 u92 92),(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),Z4800,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2028 103),Z5611,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z6863 u108 108),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z317,(R Z4246 u79 79),(R Z7807 u64 64),Z317⟩,⟨(R Z1409 u92 92),(R Z5208 u79 79),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2237 u108 108),(R (R Z5984 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7084 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4403,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1567 29),Z5328,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2481 80),Z6444,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3385,(R (R Z7346 u92 92) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z983,Z4564,Z983,Z983⟩,⟨Z1827,Z5462,Z1827,Z1827⟩,⟨(R u60 Z2648 60),(R Z6604 u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3635,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R Z7622 u64 64),(R u1 Z18 1)⟩,⟨Z1025,Z4667,Z1025,Z1025⟩,⟨Z1851,Z5515,Z1851,Z1851⟩,⟨(R u38 Z2754 38),(R Z6720 u92 92),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R Z166 u12 12),Z4007,(R Z7720 u92 92),(R Z166 u12 12)⟩,⟨(R u93 Z1287 93),Z4828,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z5667,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2982,Z6954,Z2982,Z2982⟩⟩,⟨⟨(R u80 Z381 80),Z4295,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1477 29),(R Z5236 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6092,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3211,(R Z7155 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z4451,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5368,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6486 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3464,Z7496,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R (R Z7649 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1091,Z4704,Z1091,Z1091⟩,⟨(R u38 Z1930 38),Z5544,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6813,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4046,Z7745,(R u1 Z195 1)⟩,⟨Z1350,Z4857,Z1350,Z1350⟩,⟨(R Z2159 u46 46),Z5732,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3018,(R Z6984 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u14 Z465 14),Z4332,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1497 93),(R Z5262 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z6224,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3294,(R (R Z7241 u92 92) u108 108),Z3294,Z3294⟩⟩,⟨⟨Z907,Z4496,Z907,Z907⟩,⟨(R Z1760 u102 102),Z5417,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2555 113),(R Z6528 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3542,(R Z7513 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R (R (R Z7670 u24 24) u88 88) u108 108),(R u65 Z69 65)⟩,⟨(R Z1142 u88 88),(R Z4782 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2013 103),Z5588,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2869 120),Z6839,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z276,(R Z4210 u79 79),(R Z7776 u108 108),Z276⟩,⟨Z1376,Z4903,Z1376,Z1376⟩,⟨Z2198,Z5782,Z2198,Z2198⟩,⟨(R u60 Z3056 60),(R Z7015 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z525,Z4370,Z525,Z525⟩,⟨(R u93 Z1530 93),(R Z5305 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6402 u24 24) u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3331,(R Z7313 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z941,Z4534,Z941,Z941⟩,⟨(R u103 Z1809 103),Z5442,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2603 113),Z6570,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3595,Z7554,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R (R Z7696 u64 64) u92 92),(R u65 Z116 65)⟩,⟨Z1192,Z4806,Z1192,Z1192⟩,⟨(R u38 Z2043 38),Z5632,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2921 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4251 u79 79),(R Z7821 u108 108),(R u103 Z330 103)⟩,⟨Z1414,(R Z5212 u79 79),Z1414,Z1414⟩,⟨Z2241,Z5998,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7095 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4416,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1581 93),Z5335,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),(R (R Z6454 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3412,(R Z7355 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z988,Z4572,Z988,Z988⟩,⟨Z1831,Z5468,Z1831,Z1831⟩,⟨(R u120 Z2666 120),Z6620,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3644,(R Z7582 u92 92),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),(R u65 Z22 65)⟩,⟨(R Z1038 u88 88),Z4675,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1860,Z5521,Z1860,Z1860⟩,⟨(R u120 Z2771 120),(R Z6724 u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u76 Z175 76),Z4023,(R Z7730 u92 92),(R u76 Z175 76)⟩,⟨Z1304,Z4836,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z5691,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2992,Z6961,Z2992,Z2992⟩⟩,⟨⟨Z392,Z4310,Z392,Z392⟩,⟨(R u93 Z1485 93),(R Z5242 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R Z6126 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R Z7181 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4466,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5377,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3489,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R (R Z7654 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R Z1116 u24 24),Z4731,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u38 Z1937 38),Z5550,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2820 120),(R (R Z6820 u24 24) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4192 u79 79),(R Z7751 u108 108),(R u65 Z232 65)⟩,⟨(R Z1355 u92 92),Z4863,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2171,Z5738,Z2171,Z2171⟩,⟨Z3042,Z6993,Z3042,Z3042⟩⟩,⟨⟨(R u14 Z478 14),Z4350,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1501 29),(R Z5270 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R (R Z6248 u24 24) u88 88),Z2382,Z2382⟩,⟨(R u120 Z3305 120),(R Z7256 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z923,Z4511,Z923,Z923⟩,⟨Z1765,Z5421,Z1765,Z1765⟩,⟨Z2574,Z6538,Z2574,Z2574⟩,⟨Z3563,(R Z7518 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3873,(R (R Z7676 u24 24) u88 88),Z88⟩,⟨Z1146,Z4787,Z1146,Z1146⟩,⟨(R u103 Z2020 103),Z5596,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u120 Z2877 120),(R Z6847 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4216 u79 79),(R Z7786 u64 64),(R Z296 u102 102)⟩,⟨Z1383,(R Z5196 u79 79),Z1383,Z1383⟩,⟨Z2211,Z5845,Z2211,Z2211⟩,⟨(R u60 Z3066 60),(R (R Z7021 u64 64) u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4378,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1553,Z5316,Z1553,Z1553⟩,⟨(R (R Z2457 u16 16) u46 46),Z6410,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3339,(R (R Z7320 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z967,Z4546,Z967,Z967⟩,⟨Z1819,Z5448,Z1819,Z1819⟩,⟨(R u113 Z2613 113),(R Z6576 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3615,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3984 u79 79),(R (R Z7704 u64 64) u92 92),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),Z4812,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2061 103),Z5641,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2934 113),Z6909,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4258,(R (R Z7831 u64 64) u108 108),(R u103 Z345 103)⟩,⟨(R u60 Z1420 60),(R Z5220 u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2247,Z6008,Z2247,Z2247⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7109 u24 24) u88 88),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4426,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1594 93),Z5341,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),(R (R Z6462 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3424,(R Z7363 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z993,Z4587,Z993,Z993⟩,⟨Z1835,Z5489,Z1835,Z1835⟩,⟨(R Z2678 u124 124),(R Z6632 u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3651,Z7589,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R (R (R Z7640 u24 24) u88 88) u92 92),(R u65 Z26 65)⟩,⟨Z1042,Z4687,Z1042,Z1042⟩,⟨Z1867,Z5530,Z1867,Z1867⟩,⟨(R Z2785 u102 102),(R (R Z6736 u24 24) u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u76 Z181 76),Z4028,(R Z7734 u108 108),(R u76 Z181 76)⟩,⟨Z1323,Z4842,Z1323,Z1323⟩,⟨Z2145,Z5700,Z2145,Z2145⟩,⟨(R Z2996 u124 124),(R (R Z6973 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4316,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1489 93),(R Z5248 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z6182,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3255,(R Z7208 u108 108),Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4471,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5398,Z1712,Z1712⟩,⟨(R u49 Z2531 49),(R Z6500 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3503,(R (R (R Z7505 u24 24) u88 88) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R (R Z7662 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1120,(R Z4770 u79 79),Z1120,Z1120⟩,⟨(R (R u38 Z1949 38) u46 46),Z5571,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u103 Z2827 103),(R (R Z6825 u24 24) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4199 u79 79),Z7756,(R u14 Z255 14)⟩,⟨(R Z1359 u92 92),Z4884,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2183 u108 108),Z5746,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3046 u124 124),(R Z7000 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z495,Z4362,Z495,Z495⟩,⟨(R u29 Z1505 29),(R Z5276 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),(R Z6268 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3317,(R Z7272 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z928,Z4516,Z928,Z928⟩,⟨Z1789,Z5429,Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R Z6544 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3570,Z7522,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u1 Z92 1)⟩,⟨Z1161,Z4793,Z1161,Z1161⟩,⟨(R u103 Z2024 103),Z5603,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 Z2887 120),(R Z6855 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z300,(R Z4232 u79 79),(R Z7801 u108 108),Z300⟩,⟨Z1404,(R Z5202 u79 79),Z1404,Z1404⟩,⟨Z2232,Z5856,Z2232,Z2232⟩,⟨(R (R u60 Z3074 60) u64 64),Z7054,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z547 76),Z4397,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1557 29),Z5322,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2470 80),(R Z6422 u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3355,(R (R (R Z7336 u24 24) u88 88) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z971,Z4551,Z971,Z971⟩,⟨Z1823,Z5454,Z1823,Z1823⟩,⟨(R u113 Z2617 113),(R Z6598 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3619,(R (R Z7572 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3991,(R Z7709 u92 92),(R u65 Z130 65)⟩,⟨Z1254,Z4816,Z1254,Z1254⟩,⟨(R u120 (R u103 Z2066 103) 120),Z5652,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨Z2953,(R Z6925 u108 108),Z2953,Z2953⟩⟩,⟨⟨Z357,Z4271,(R Z7852 u64 64),Z357⟩,⟨(R u60 Z1428 60),(R Z5224 u79 79),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2254 60),(R (R Z6054 u24 24) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3197,(R (R Z7113 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4431,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5350,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3452,(R Z7378 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z1003,Z4651,Z1003,Z1003⟩,⟨Z1839,Z5497,Z1839,Z1839⟩,⟨(R u113 Z2714 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3674,(R Z7604 u64 64),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3708,Z7618,(R u1 Z11 1)⟩,⟨(R Z1011 u24 24),Z4656,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1847,Z5509,Z1847,Z1847⟩,⟨(R u38 Z2742 38),Z6680,(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨(R Z163 u12 12),Z4002,(R (R Z7716 u92 92) u108 108),(R Z163 u12 12)⟩,⟨Z1278,Z4825,Z1278,Z1278⟩,⟨Z2083,Z5661,Z2083,Z2083⟩,⟨Z2965,Z6950,Z2965,Z2965⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4290,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),(R Z5233 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2303 45),Z6070,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3207,(R Z7122 u92 92),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4447,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u80 Z1642 80),Z5361,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2519 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3460,Z7491,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R (R (R Z7645 u24 24) u88 88) u108 108),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),Z4701,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5537,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6806 u24 24) u88 88),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u76 Z187 76),Z4042,(R Z7741 u108 108),(R u76 Z187 76)⟩,⟨Z1341,Z4849,Z1341,Z1341⟩,⟨Z2156,Z5712,Z2156,Z2156⟩,⟨(R u60 Z3005 60),(R (R Z6980 u24 24) u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1494 93),(R Z5257 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6196,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,(R (R Z7235 u24 24) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z900,Z4492,Z900,Z900⟩,⟨Z1753,Z5407,Z1753,Z1753⟩,⟨(R u113 Z2552 113),(R (R Z6508 u92 92) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3528,(R (R Z7510 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R (R (R Z7667 u24 24) u88 88) u108 108),(R u65 Z66 65)⟩,⟨Z1138,(R Z4777 u79 79),Z1138,Z1138⟩,⟨(R u103 Z2009 103),Z5580,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2833 103),(R (R Z6832 u92 92) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4206 u79 79),Z7773,(R u14 Z264 14)⟩,⟨Z1369,Z4893,Z1369,Z1369⟩,⟨(R Z2188 u108 108),Z5777,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3051,(R Z7009 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R Z510 u78 78),Z4367,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5298 u79 79),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2411 109),(R Z6359 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3325,(R (R Z7308 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z933,Z4531,Z933,Z933⟩,⟨Z1799,Z5437,Z1799,Z1799⟩,⟨(R u49 Z2590 49),Z6564,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3589,(R Z7546 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R (R Z7690 u92 92) u108 108),(R u1 Z103 1)⟩,⟨Z1186,Z4801,Z1186,Z1186⟩,⟨(R u103 Z2029 103),Z5612,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z6868 u64 64) u108 108),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4247 u79 79),Z7815,(R Z322 u39 39)⟩,⟨(R Z1410 u92 92),(R Z5209 u79 79),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2238 u108 108),(R Z5988 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7085,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z593 76),Z4404,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1568 29),Z5330,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2482 u108 108),(R (R (R Z6450 u24 24) u88 88) u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3393,(R Z7347 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z984,Z4567,Z984,Z984⟩,⟨Z1828,Z5463,Z1828,Z1828⟩,⟨(R Z2651 u56 56),Z6606,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3639,(R Z7579 u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R (R (R Z7633 u24 24) u88 88) u92 92),(R u65 Z19 65)⟩,⟨Z1031,Z4668,Z1031,Z1031⟩,⟨Z1854,Z5516,Z1854,Z1854⟩,⟨(R u120 Z2762 120),Z6721,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z167 u12 12),Z4008,(R Z7721 u92 92),(R Z167 u12 12)⟩,⟨(R u93 Z1292 93),Z4831,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z5670,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2989,Z6957,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z384 80),Z4296,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1479 29),(R Z5237 u79 79),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2313 109),(R Z6098 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),(R (R Z7157 u64 64) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z830,Z4452,Z830,Z830⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5372,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6487 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z7498,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u1 Z37 1)⟩,⟨Z1095,Z4707,Z1095,Z1095⟩,⟨(R u38 Z1931 38),Z5545,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 Z2817 120),(R Z6817 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4047,(R Z7747 u64 64),(R u65 Z221 65)⟩,⟨Z1351,Z4858,Z1351,Z1351⟩,⟨(R Z2161 u46 46),Z5733,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3037,(R Z6987 u92 92),Z3037,Z3037⟩⟩,⟨⟨(R u14 Z466 14),Z4343,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1498 93),(R Z5263 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),Z6228,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u120 Z3298 120),(R Z7242 u92 92),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z920,Z4506,Z920,Z920⟩,⟨(R Z1761 u102 102),Z5418,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2556 113),Z6534,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3555,(R (R Z7515 u92 92) u108 108),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R (R (R Z7671 u24 24) u88 88) u108 108),(R u65 Z70 65)⟩,⟨(R Z1143 u88 88),(R Z4783 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2015 103),Z5591,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 Z2871 120),Z6840,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z285,(R Z4211 u79 79),(R Z7779 u108 108),Z285⟩,⟨Z1380,(R Z5193 u79 79),Z1380,Z1380⟩,⟨Z2199,Z5788,Z2199,Z2199⟩,⟨(R u60 Z3060 60),(R Z7016 u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z531,Z4373,Z531,Z531⟩,⟨(R u93 Z1531 93),(R Z5306 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R (R Z6404 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3333,Z7314,Z3333,Z3333⟩⟩,⟨⟨Z959,Z4535,Z959,Z959⟩,⟨(R u103 Z1810 103),Z5443,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2604 113),Z6572,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3596,Z7555,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3923,(R (R Z7698 u92 92) u108 108),(R u65 Z117 65)⟩,⟨Z1193,Z4807,Z1193,Z1193⟩,⟨(R u38 Z2045 38),Z5633,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2927 113),(R Z6890 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4252 u79 79),(R (R Z7822 u64 64) u108 108),(R u103 Z333 103)⟩,⟨Z1415,(R Z5215 u79 79),Z1415,Z1415⟩,⟨Z2243,(R Z6002 u108 108),Z2243,Z2243⟩,⟨Z3158,(R Z7106 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4418,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),Z5338,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3413,Z7360,Z3413,Z3413⟩⟩,⟨⟨Z989,Z4582,Z989,Z989⟩,⟨Z1832,Z5471,Z1832,Z1832⟩,⟨(R u120 Z2667 120),Z6624,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3645,(R Z7583 u92 92),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,(R (R (R Z7637 u24 24) u88 88) u92 92),(R u65 Z23 65)⟩,⟨(R Z1039 u92 92),Z4676,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1863,Z5525,Z1863,Z1863⟩,⟨(R u120 Z2773 120),Z6725,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z176 76),Z4024,(R (R Z7731 u64 64) u92 92),(R u76 Z176 76)⟩,⟨Z1307,Z4837,Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z5692,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2993 u124 124),Z6963,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z394 80),Z4311,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1486 93),(R Z5245 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6136,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,Z7202,Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4467,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5380,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6494 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,(R (R Z7502 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R (R Z7655 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R Z1117 u24 24),Z4732,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u38 Z1940 38),Z5566,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 (R u103 Z2821 103) 120),(R (R Z6821 u24 24) u88 88),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4194 u79 79),(R Z7752 u108 108),(R u65 Z233 65)⟩,⟨(R Z1356 u92 92),Z4866,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2179,Z5741,Z2179,Z2179⟩,⟨Z3043,(R Z6994 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R Z483 u12 12),Z4351,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1502 29),(R Z5271 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R Z6250 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3306,(R Z7258 u108 108),Z3306,Z3306⟩⟩,⟨⟨Z924,Z4512,Z924,Z924⟩,⟨(R Z1786 u39 39),Z5424,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2575,Z6540,Z2575,Z2575⟩,⟨Z3564,(R Z7519 u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),Z4788,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2021 103),Z5598,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2878 120),Z6848,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4226 u79 79),(R Z7797 u108 108),(R (R Z297 u78 78) u102 102)⟩,⟨Z1400,(R Z5197 u79 79),Z1400,Z1400⟩,⟨Z2212,Z5846,Z2212,Z2212⟩,⟨(R u60 Z3067 60),Z7031,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z541 76),Z4379,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1554 29),Z5317,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6412,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3341,(R Z7325 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z968,Z4547,Z968,Z968⟩,⟨Z1820,Z5449,Z1820,Z1820⟩,⟨(R u113 Z2614 113),Z6578,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3616,(R (R Z7569 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3986,(R (R Z7705 u92 92) u108 108),(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),Z4813,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5642,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u113 Z2939 113),Z6918,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z347 u79 79),Z4266,Z7840,(R Z347 u79 79)⟩,⟨(R u60 Z1422 60),(R Z5221 u79 79),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2248 60),Z6024,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7110 u24 24) u88 88),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4427,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1604 u79 79),Z5342,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2511 113),(R (R Z6464 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3425,(R Z7370 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z997,Z4588,Z997,Z997⟩,⟨Z1836,Z5492,Z1836,Z1836⟩,⟨(R u49 Z2682 49),(R Z6636 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3652,(R Z7596 u64 64),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R (R (R Z7641 u24 24) u88 88) u92 92),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),Z4688,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1868 u108 108),Z5531,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2787,(R Z6737 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z182 76),Z4029,Z7735,(R u76 Z182 76)⟩,⟨Z1327,Z4843,Z1327,Z1327⟩,⟨Z2146,Z5701,Z2146,Z2146⟩,⟨Z2997,(R (R Z6974 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z420 1),Z4317,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1490 93),(R Z5251 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6184,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3258,(R Z7220 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4475,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u38 Z1723 38),Z5401,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2532 49),(R Z6502 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3505,(R (R Z7506 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R (R Z7663 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R Z1121 u24 24),(R Z4771 u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R u38 Z1950 38) u46 46),Z5572,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u103 Z2829 103),(R (R Z6826 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),(R Z4200 u79 79),(R Z7758 u64 64),(R u38 (R u14 Z256 14) 38)⟩,⟨Z1360,Z4887,Z1360,Z1360⟩,⟨(R Z2184 u108 108),Z5752,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3047 u124 124),Z7001,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u76 Z499 76),Z4363,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5292 u79 79),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2395 45),Z6286,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3319,(R Z7275 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z929,Z4526,Z929,Z929⟩,⟨(R Z1791 u39 39),Z5430,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2586 49),Z6546,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3572,(R Z7524 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3878,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u1 Z99 1)⟩,⟨Z1164,Z4797,Z1164,Z1164⟩,⟨(R u103 Z2025 103),Z5606,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6856 u108 108),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z302,(R Z4234 u79 79),(R (R Z7802 u64 64) u108 108),Z302⟩,⟨Z1406,(R Z5203 u79 79),Z1406,Z1406⟩,⟨Z2234,Z5862,Z2234,Z2234⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7056 u24 24) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u76 Z548 76),Z4400,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1564 29),Z5325,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2471 80),(R Z6424 u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3357,(R (R Z7339 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z979,Z4552,Z979,Z979⟩,⟨Z1824,Z5457,Z1824,Z1824⟩,⟨Z2626,(R Z6599 u64 64),Z2626,Z2626⟩,⟨Z3620,(R (R Z7574 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3992,(R Z7710 u92 92),Z139⟩,⟨(R u29 Z1255 29),Z4819,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2073 120),Z5653,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z2958 60),Z6946,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z360,Z4272,Z360,Z360⟩,⟨(R u60 Z1431 60),(R Z5225 u79 79),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2256 60),(R (R Z6056 u24 24) u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3198,(R (R Z7116 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4432,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5351,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3454,(R Z7380 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z1004,Z4652,Z1004,Z1004⟩,⟨Z1840,Z5498,Z1840,Z1840⟩,⟨(R u113 Z2719 113),(R (R Z6651 u64 64) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3675,Z7606,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3710,Z7619,(R u1 Z14 1)⟩,⟨Z1018,Z4665,Z1018,Z1018⟩,⟨Z1848,Z5510,Z1848,Z1848⟩,⟨(R u38 Z2751 38),Z6704,(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨Z164,Z4003,(R (R (R Z7717 u64 64) u92 92) u108 108),Z164⟩,⟨(R u93 Z1281 93),Z4826,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5662,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,(R Z6952 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4292,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1472 29),(R Z5234 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2304 45),Z6072,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3208,(R (R Z7127 u64 64) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4449,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1648 80),Z5362,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2521 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3462,(R Z7494 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R (R Z7646 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),Z4702,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z5540,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2812 u39 39) u56 56),Z6808,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z190,Z4043,Z7742,Z190⟩,⟨Z1342,Z4852,Z1342,Z1342⟩,⟨(R Z2157 u46 46),Z5715,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u60 Z3006 60),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z455,Z4329,Z455,Z455⟩,⟨(R u93 Z1495 93),(R Z5258 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),(R Z6208 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u120 Z3292 120),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z901,Z4493,Z901,Z901⟩,⟨Z1758,Z5410,Z1758,Z1758⟩,⟨(R u113 Z2553 113),(R Z6512 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3531,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R (R (R Z7668 u24 24) u88 88) u108 108),(R u65 Z67 65)⟩,⟨Z1139,(R Z4778 u79 79),Z1139,Z1139⟩,⟨(R u103 Z2010 103),Z5586,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2867 120),(R Z6834 u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),(R Z4207 u79 79),Z7774,(R u38 (R u14 Z265 14) 38)⟩,⟨Z1370,Z4896,Z1370,Z1370⟩,⟨Z2189,Z5778,Z2189,Z2189⟩,⟨(R u60 Z3054 60),Z7010,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z512,Z4368,Z512,Z512⟩,⟨(R u93 Z1527 93),(R Z5301 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6360 u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3327,(R Z7309 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z934,Z4532,Z934,Z934⟩,⟨Z1800,Z5438,Z1800,Z1800⟩,⟨(R u49 Z2591 49),(R Z6566 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3591,(R Z7550 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R Z7692 u92 92),(R u1 Z104 1)⟩,⟨Z1187,Z4802,Z1187,Z1187⟩,⟨Z2030,Z5615,Z2030,Z2030⟩,⟨(R u49 Z2895 49),(R Z6873 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4248 u79 79),(R Z7816 u64 64),(R Z323 u39 39)⟩,⟨(R Z1411 u92 92),(R Z5210 u79 79),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2239 u108 108),Z5992,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7086,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4414,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1569 29),Z5333,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z6451 u24 24) u88 88) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3395,(R Z7350 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z985,Z4568,Z985,Z985⟩,⟨Z1829,Z5466,Z1829,Z1829⟩,⟨(R u120 Z2660 120),Z6608,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3641,(R Z7580 u92 92),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R (R (R Z7634 u24 24) u88 88) u92 92),(R u65 Z20 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4671,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1856,Z5519,Z1856,Z1856⟩,⟨(R u120 Z2764 120),Z6722,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u76 Z172 76),Z4011,(R (R Z7722 u64 64) u92 92),(R u76 Z172 76)⟩,⟨(R u93 Z1293 93),Z4832,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z5671,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2990,(R Z6958 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z388 80),Z4306,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5240 u79 79),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2314 109),Z6118,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3233 u64 64),Z7160,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4462,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5375,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z6488 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3467,Z7499,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R (R Z7652 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z1101,Z4708,Z1101,Z1101⟩,⟨(R u38 Z1934 38),Z5546,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u120 Z2818 120),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4048,(R Z7748 u108 108),(R u65 Z226 65)⟩,⟨Z1353,Z4861,Z1353,Z1353⟩,⟨(R Z2162 u46 46),Z5736,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3038,(R Z6990 u92 92),Z3038,Z3038⟩⟩,⟨⟨(R u14 Z476 14),Z4346,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1499 93),(R Z5266 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),Z6244,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u120 Z3299 120),(R Z7245 u92 92),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z921,Z4507,Z921,Z921⟩,⟨Z1762,Z5419,Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z6535,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3559,(R Z7516 u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u65 Z71 65)⟩,⟨(R Z1144 u88 88),Z4784,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2016 103),Z5592,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2872 120),(R Z6841 u108 108),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4212 u79 79),(R (R Z7781 u64 64) u108 108),(R Z294 u78 78)⟩,⟨Z1381,(R Z5194 u79 79),Z1381,Z1381⟩,⟨Z2209,Z5838,Z2209,Z2209⟩,⟨(R u60 Z3061 60),(R Z7017 u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z533 u12 12),Z4374,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1533 93),(R Z5312 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2440,(R Z6406 u92 92),Z2440,Z2440⟩,⟨Z3335,Z7318,Z3335,Z3335⟩⟩,⟨⟨Z960,Z4536,Z960,Z960⟩,⟨Z1815,Z5444,Z1815,Z1815⟩,⟨(R u113 Z2605 113),(R Z6574 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3613,(R Z7556 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3982 u79 79),(R Z7699 u92 92),(R u65 Z118 65)⟩,⟨(R Z1195 u88 88),Z4808,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2048,Z5636,Z2048,Z2048⟩,⟨(R u113 Z2928 113),Z6903,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4254,(R Z7824 u108 108),(R u103 Z336 103)⟩,⟨(R u60 Z1417 60),(R Z5216 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2244,(R Z6004 u108 108),Z2244,Z2244⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z7107 u24 24) u88 88) u92 92),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4419,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5339,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3417,(R Z7361 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z991,Z4583,Z991,Z991⟩,⟨Z1833,Z5472,Z1833,Z1833⟩,⟨Z2670,(R Z6628 u64 64),Z2670,Z2670⟩,⟨Z3647,(R Z7585 u92 92),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,(R (R (R Z7638 u24 24) u88 88) u92 92),(R u65 Z24 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4685,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1865 u108 108),Z5526,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2775 120),Z6726,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u76 Z178 76),Z4025,(R (R Z7732 u64 64) u92 92),(R u76 Z178 76)⟩,⟨Z1321,Z4838,Z1321,Z1321⟩,⟨Z2133,Z5693,Z2133,Z2133⟩,⟨(R Z2994 u124 124),Z6968,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z397 80),Z4312,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1487 93),(R Z5246 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6172,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,(R (R Z7203 u24 24) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4469,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5381,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6496 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,(R (R Z7503 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R (R (R Z7660 u24 24) u88 88) u108 108),(R u1 Z43 1)⟩,⟨(R Z1118 u24 24),(R Z4768 u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u38 Z1943 38),Z5567,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 Z2822 120),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z244,(R Z4196 u79 79),(R (R Z7753 u64 64) u108 108),Z244⟩,⟨(R Z1357 u92 92),Z4867,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2180,Z5742,Z2180,Z2180⟩,⟨Z3044,Z6995,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z488 76),Z4352,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5272 u79 79),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2385 45),(R Z6252 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u120 Z3310 120),(R Z7264 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z926,Z4513,Z926,Z926⟩,⟨(R Z1787 u39 39),Z5425,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2576 49),(R Z6542 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3566,(R Z7520 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R (R Z7680 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1148,Z4789,Z1148,Z1148⟩,⟨(R u103 Z2022 103),Z5601,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2880 120),(R Z6849 u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4227 u79 79),(R Z7798 u108 108),(R (R Z298 u78 78) u102 102)⟩,⟨Z1401,(R Z5198 u79 79),Z1401,Z1401⟩,⟨Z2229,Z5852,Z2229,Z2229⟩,⟨(R u60 Z3068 60),Z7039,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 Z542 76),Z4380,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1555 29),Z5320,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6414,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3351,Z7326,Z3351,Z3351⟩⟩,⟨⟨Z969,Z4549,Z969,Z969⟩,⟨Z1821,Z5452,Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z6580,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3617,(R (R Z7570 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3989,(R Z7706 u92 92),(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),Z4814,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2063 103),Z5645,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2942,(R (R Z6920 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z353,Z4269,(R Z7841 u64 64),Z353⟩,⟨Z1424,(R Z5222 u79 79),Z1424,Z1424⟩,⟨(R u60 Z2250 60),Z6046,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3195,(R (R (R Z7111 u24 24) u88 88) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4429,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1606,Z5345,Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3427,Z7375,Z3427,Z3427⟩⟩,⟨⟨Z998,Z4649,Z998,Z998⟩,⟨Z1837,Z5493,Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R Z6644 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3656,(R Z7598 u108 108),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z4690,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u108 108),Z5532,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2802,(R (R Z6794 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨(R u76 Z184 76),Z4031,Z7738,(R u76 Z184 76)⟩,⟨Z1329,Z4844,Z1329,Z1329⟩,⟨Z2150,Z5707,Z2150,Z2150⟩,⟨(R Z2998 u124 124),(R (R (R Z6975 u24 24) u88 88) u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4318,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1491 93),(R Z5252 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R (R Z6186 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3259,Z7221,Z3259,Z3259⟩⟩,⟨⟨Z883,Z4487,Z883,Z883⟩,⟨(R u38 Z1725 38),Z5402,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2549 113),(R Z6504 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,(R (R Z7507 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R (R Z7664 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z1127,(R Z4772 u79 79),Z1127,Z1127⟩,⟨(R u103 Z2004 103),Z5575,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2830 103),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4201 u79 79),(R Z7767 u64 64),(R u14 Z261 14)⟩,⟨Z1362,Z4888,Z1362,Z1362⟩,⟨(R Z2185 u108 108),Z5768,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3048 u124 124),(R Z7002 u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u76 Z500 76),Z4364,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1507 29),(R Z5293 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),Z6288,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3320,Z7280,Z3320,Z3320⟩⟩,⟨⟨Z930,Z4527,Z930,Z930⟩,⟨(R u103 Z1796 103),Z5432,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2587 49),Z6548,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3574,Z7525,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u1 Z100 1)⟩,⟨Z1167,Z4798,Z1167,Z1167⟩,⟨(R u103 Z2026 103),Z5607,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6857,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z308,(R Z4235 u79 79),Z7805,Z308⟩,⟨(R Z1407 u92 92),(R Z5206 u79 79),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2235,Z5868,Z2235,Z2235⟩,⟨(R (R u60 Z3078 60) u64 64),Z7082,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z554,Z4401,Z554,Z554⟩,⟨(R u29 Z1565 29),Z5326,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2476 80),Z6432,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3359,(R (R Z7341 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z980,Z4562,Z980,Z980⟩,⟨Z1825,Z5458,Z1825,Z1825⟩,⟨Z2628,(R Z6600 u64 64),Z2628,Z2628⟩,⟨Z3632,(R (R Z7575 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3996,(R (R Z7711 u64 64) u92 92),Z141⟩,⟨(R u29 Z1260 29),Z4820,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2074,Z5656,Z2074,Z2074⟩,⟨(R u60 Z2959 60),(R (R Z6947 u24 24) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z366,Z4274,Z366,Z366⟩,⟨(R Z1434 u12 12),(R Z5228 u79 79),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u60 Z2259 60),(R Z6058 u92 92),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3199,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4442,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5353,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3455,Z7385,Z3455,Z3455⟩⟩,⟨⟨Z1005,Z4653,Z1005,Z1005⟩,⟨Z1842,Z5501,Z1842,Z1842⟩,⟨(R u113 Z2720 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3679,Z7607,Z3679,Z3679⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40183 ok40183)
