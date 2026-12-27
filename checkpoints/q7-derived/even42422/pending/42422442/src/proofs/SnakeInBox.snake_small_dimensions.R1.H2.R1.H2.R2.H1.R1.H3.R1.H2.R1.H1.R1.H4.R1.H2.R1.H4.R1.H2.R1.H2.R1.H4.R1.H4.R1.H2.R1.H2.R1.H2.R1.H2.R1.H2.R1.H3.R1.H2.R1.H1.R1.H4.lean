import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s26398 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473761) (lf 90117) (lf 90117)) (node (lf 3825508361) (lf 138553498501216) (lf 3825508361) (lf 3825508361)) (node (lf 48933166964805) (lf 1153040261392826382) (lf 48933166964805) (lf 48933166964805)) (lf 9224444023324234301610)) (node (node (lf 40133852274697) (lf 12885450816) (lf 40133852274697) (lf 40133852274697)) (node (lf 131954281660588) (lf 137998105182220) (lf 131954281660588) (lf 131954281660588)) (node (lf 130856783528134) (lf 8707755005684329529380) (lf 130856783528134) (lf 130856783528134)) (lf 7986913395)) (node (node (lf 5435957263) (lf 7895891089861657165840) (lf 5435957263) (lf 5435957263)) (node (lf 7010591510958326464662) (lf 140754334302278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 1062957271447371844) (lf 53332287348761) (lf 53332287348761)) (lf 9445872513900345131196)) (node (node (lf 3825410069) (lf 9371909843336049639448) (lf 3825410069) (lf 3825410069)) (node (lf 16980123837) (lf 1153029265873731592) (lf 16980123837) (lf 16980123837)) (lf 1990887) (lf 3211553))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 11068316684945203691532) (lf 9371954890327439704108) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933703852041) (lf 7305649325995941199894) (lf 48933703852041) (lf 48933703852041)) (lf 132507057627309)) (node (node (lf 1006739467) (lf 16912769148) (lf 1006739467) (lf 1006739467)) (node (lf 93089501971846011145191444) (lf 1130531059885998102) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396644407632368042000) (lf 1153040262869221412) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 8523800663)) (node (node (lf 945853788350218387) (lf 8264925050528321617936) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 35737953542169) (lf 1130534363923857512) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622395033) (lf 9076861042636729712710) (lf 123709622395033) (lf 123709622395033)) (lf 9408965512754617893054)) (node (node (lf 828746454143238280) (lf 100067235512366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114341567) (lf 9003074032256896827400) (lf 17114341567) (lf 17114341567)) (lf 6778560549) (lf 3359023))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 7896107289032050409536) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 9076861016248450646038) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140203907735783)) (node (node (lf 11610988683) (lf 1144021519279570988) (lf 11610988683) (lf 11610988683)) (node (lf 103915996881045) (lf 1130533259983028262) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443449541) (lf 891803991053746214) (lf 16443449541) (lf 16443449541)) (lf 1144050110474928310)) (node (node (lf 1220741) (lf 95667712540696) (lf 1220741) (lf 1220741)) (node (lf 101717040857240) (lf 8707502788712033533960) (lf 101717040857240) (lf 101717040857240)) (node (lf 8389402717) (lf 9076861061328427384936) (lf 8389402717) (lf 8389402717)) (lf 1157563658807279808)) (node (node (lf 158336117047312) (lf 138550545711156) (lf 158336117047312) (lf 158336117047312)) (node (lf 581699) (lf 8707601870102859120652) (lf 581699) (lf 581699)) (lf 7449927719) (lf 3547567))) (node (node (node (lf 9597689991) (lf 1080971122617221136) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 1130511267736879112) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 8560118002699601379364) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1657386792662171752)) (node (node (lf 9961448974183116652550) (lf 1135017070347386952) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407855638) (lf 138001863278660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 8781623057767711047736) (lf 122610110881991) (lf 122610110881991)) (lf 1024123)) (node (node (lf 118209782145159) (lf 7084333434206809341976) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 6789149491433807593480) (lf 1564843) (lf 1564843)) (lf 141302345490649) (lf 3326217)) (node (node (lf 1368103) (lf 112163608428616) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 6051207674188580175886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 925801) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122668064718884) (lf 139654889193596) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 57729796874311) (lf 6125057704176870785044) (lf 57729796874311) (lf 57729796874311)) (lf 62129722466349)) (node (node (lf 84122371432583) (lf 13691543628) (lf 84122371432583) (lf 84122371432583)) (node (lf 1466419) (lf 1130538755796418572) (lf 1466419) (lf 1466419)) (node (lf 130856783495310) (lf 1153030367264423972) (lf 130856783495310) (lf 130856783495310)) (lf 16577880243)) (node (node (lf 5435957257) (lf 95667175669776) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 138004682096720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288921) (lf 1153040265016705092) (lf 6510288921) (lf 6510288921)) (lf 2089087)) (node (node (lf 5972893705) (lf 95669054717996) (lf 5972893705) (lf 5972893705)) (node (lf 1548461) (lf 9076689871766028861448) (lf 1548461) (lf 1548461)) (lf 1925315) (lf 3211559))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 11068532865973856010252) (lf 8265060175009817395246) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 99135754527523827993837576) (lf 8707601875600417259542) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 9298240007368016167116)) (node (node (lf 11476787339) (lf 17046683715) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 1130512369127571492) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553901350691461164236816) (lf 9076843009546522525732) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 113039213249465437307715638)) (node (node (lf 1243022086067363844) (lf 8265006115321614434320) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 3825639449) (lf 1130537662727225452) (lf 3825639449) (lf 3825639449)) (node (lf 761883) (lf 1071984262045827152) (lf 761883) (lf 761883)) (lf 141304358904033)) (node (node (lf 972878684850651272) (lf 117659421818926) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1144019871287656622) (lf 1153056753664835592) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 15638241445) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 9298167925027583557696) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679563) (lf 7305658340891777351716) (lf 1679563) (lf 1679563)) (lf 16175194287)) (node (node (lf 112709673787525) (lf 864790095440904244) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857885867424759956) (lf 140754334040102) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134154915823812) (lf 1153049059096592422) (lf 134154915823812) (lf 134154915823812)) (lf 7986815065)) (node (node (lf 47832447000599) (lf 109961363914776) (lf 47832447000599) (lf 47832447000599)) (node (lf 499755) (lf 9076464691784659927048) (lf 499755) (lf 499755)) (node (lf 8523620447) (lf 9076870070726705397868) (lf 8523620447) (lf 8523620447)) (lf 3219847)) (node (node (lf 1351843) (lf 112162400469046) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 1153011673955860492) (lf 1630403) (lf 1630403)) (lf 16040927463) (lf 3260741))) (node (node (node (lf 10134610055) (lf 878307490654584856) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 1130531058946473992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 7305793448880598712356) (lf 130305886871749) (lf 130305886871749)) (lf 132507192107241)) (node (node (lf 96216999387271) (lf 1135019267223158860) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015777091751) (lf 1130534361507938372) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 1153049060304551992) (lf 135804250415255) (lf 135804250415255)) (lf 2056435)) (node (node (lf 7896026202252887867526) (lf 8264952076524132401176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056363) (lf 7231952413996934955016) (lf 2056363) (lf 2056363)) (lf 17181712600) (lf 3326221)) (node (node (lf 127005875364007) (lf 138551887888456) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736542807803314182) (lf 7305649321597894688782) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1080992019110461640) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 7896071249239915102252) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 7969732111551181389844) (lf 57729259986953) (lf 57729259986953)) (lf 139104396091627)) (node (node (lf 110511187435657) (lf 14362894422) (lf 110511187435657) (lf 110511187435657)) (node (lf 12282388627) (lf 1130511268139532302) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 1071946878650286116) (lf 62128917192781) (lf 62128917192781)) (lf 16980549875)) (node (node (lf 9731940489) (lf 109960827043856) (lf 9731940489) (lf 9731940489)) (node (lf 31339772813337) (lf 1130531064315183192) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384969) (lf 972886377069412422) (lf 14564384969) (lf 14564384969)) (lf 14093884496544365527102)) (node (node (lf 101715094462613) (lf 109962706092076) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592311) (lf 1107960283043332104) (lf 4362592311) (lf 4362592311)) (lf 8929278100447367282850) (lf 3457321))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 7896071253637961613364) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502125705) (lf 8707691947592964833302) (lf 119310502125705) (lf 119310502125705)) (lf 9298226494919463764140)) (node (node (lf 24740152582155) (lf 864785690951942188) (lf 24740152582155) (lf 24740152582155)) (node (lf 99517816152213) (lf 1130534359360454692) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 1153052357497307172) (lf 16309215443) (lf 16309215443)) (lf 140204310323415)) (node (node (lf 12147925139) (lf 8265060158517142978576) (lf 12147925139) (lf 12147925139)) (node (lf 466969) (lf 1130538762775740532) (lf 466969) (lf 466969)) (node (lf 1827027) (lf 1108015258624950352) (lf 1827027) (lf 1827027)) (lf 141304224686273)) (node (node (lf 1212556) (lf 139649654702126) (lf 1212556) (lf 1212556)) (node (lf 141300197744825) (lf 6051207673089068548108) (lf 141300197744825) (lf 141300197744825)) (lf 16443547845) (lf 3359035))) (node (node (node (lf 2617319431) (lf 878285499884830736) (lf 2617319431) (lf 2617319431)) (node (lf 11745452175) (lf 8265105225299742343240) (lf 11745452175) (lf 11745452175)) (node (lf 1663115) (lf 8707610890496253411364) (lf 1663115) (lf 1663115)) (lf 16040911023)) (node (node (lf 13758472325) (lf 918839882200670272) (lf 13758472325) (lf 13758472325)) (node (lf 1499191) (lf 138001057972280) (lf 1499191) (lf 1499191)) (node (lf 134154915709076) (lf 882806687403638840) (lf 134154915709076) (lf 134154915709076)) (lf 7852597305)) (node (node (lf 10256777044238889312262) (lf 131951596797976) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 417835) (lf 8781325793804024987656) (lf 417835) (lf 417835)) (lf 17114603743) (lf 3350935)) (node (node (lf 3557138469) (lf 138550679928886) (lf 3557138469) (lf 3557138469)) (node (lf 11953940561512800755778) (lf 828739302619283468) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 16577847527) (lf 3211591))) (node (node (node (lf 13355901063) (lf 11543273516) (lf 13355901063) (lf 13355901063)) (node (lf 12953444497) (lf 1130538755527983112) (lf 12953444497) (lf 12953444497)) (node (lf 112713499443340) (lf 8707745998485074772004) (lf 112713499443340) (lf 112713499443340)) (lf 16175194345)) (node (node (lf 11745222791) (lf 1135030259721961539) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 140754334285892) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 1153052358839484472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020088513050675347516)) (node (node (lf 13745439023113) (lf 8855256894083166552088) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 8781478916191355863048) (lf 4362575917) (lf 4362575917)) (lf 827459) (lf 3260687)) (node (node (lf 1035927981061849222) (lf 131955086458956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512007) (lf 8707601871202370748430) (lf 13490512007) (lf 13490512007)) (lf 131957033582792) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 9298077842039919706156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 1153051256911921172) (lf 57730333745221) (lf 57730333745221)) (lf 132507057823949)) (node (node (lf 900803497552822404) (lf 15033983072) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339638579237) (lf 1130534357884059662) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750363153) (lf 8560262117887677497380) (lf 53331750363153) (lf 53331750363153)) (lf 16980549813)) (node (node (lf 3422740499) (lf 131951059927056) (lf 3422740499) (lf 3422740499)) (node (lf 4362543159) (lf 1130538760896692312) (lf 4362543159) (lf 4362543159)) (node (lf 119311441666201) (lf 140750776565830) (lf 119311441666201) (lf 119311441666201)) (lf 9445881521099734106334)) (node (node (lf 101715094446217) (lf 131952938975276) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341879) (lf 8707908112678497615880) (lf 8523341879) (lf 8523341879)) (lf 7047258181) (lf 3440941))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 12684992653) (lf 8855446060660679245876) (lf 12684992653) (lf 12684992653)) (node (lf 128106595131529) (lf 1062931982679932950) (lf 128106595131529) (lf 128106595131529)) (lf 13503584177088541573222)) (node (node (lf 81000834017446539126980612) (lf 1008900880973979692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702859493557) (lf 1130512369261789222) (lf 134702859493557) (lf 134702859493557)) (node (lf 14564352149) (lf 1153022670817132582) (lf 14564352149) (lf 14564352149)) (lf 1144050111280365782)) (node (node (lf 1253525) (lf 8855446040869469945872) (lf 1253525) (lf 1253525)) (node (lf 106115288703129) (lf 1152998479547695112) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056403) (lf 9076861052532334362712) (lf 2056403) (lf 2056403)) (lf 1157564759124345024)) (node (node (lf 4362280977) (lf 112162266251316) (lf 4362280977) (lf 4362280977)) (node (lf 17248559293) (lf 7305649320498383061004) (lf 17248559293) (lf 17248559293)) (lf 7449944167) (lf 3408193))) (node (node (node (lf 4764852231) (lf 878307490117713936) (lf 4764852231) (lf 4764852231)) (node (lf 16040452263) (lf 1130480481410842632) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162573) (lf 7231952429390097743908) (lf 59928820162573) (lf 59928820162573)) (lf 62129856946281)) (node (node (lf 25839664226315) (lf 918844288233209928) (lf 25839664226315) (lf 25839664226315)) (node (lf 65424633258023) (lf 1130534360702631992) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254295) (lf 1044936275599687736) (lf 65426915254295) (lf 65426915254295)) (lf 1693418338862825528)) (node (node (lf 100615582834823) (lf 7895981166252251250712) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548467) (lf 738665111048454152) (lf 1548467) (lf 1548467)) (lf 1843297) (lf 3178761)) (node (node (lf 1026919682631049378) (lf 123158187999296) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13758963909) (lf 1062926485121794060) (lf 13758963909) (lf 13758963909)) (lf 16577781927) (lf 3342663))) (node (node (node (lf 1140924423) (lf 12080021539) (lf 1140924423) (lf 1140924423)) (node (lf 16174817453) (lf 1130494775330652172) (lf 16174817453) (lf 16174817453)) (node (lf 16040681671) (lf 1153029267752779812) (lf 16040681671) (lf 16040681671)) (lf 17248952557)) (node (node (lf 1140973581) (lf 6420151563962208682000) (lf 1140973581) (lf 1140973581)) (node (lf 135801968418967) (lf 1130533262130511942) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 9076689904751377694788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224719085)) (node (node (lf 5972893719) (lf 7896107267041817853976) (lf 5972893719) (lf 5972893719)) (node (lf 8389107757) (lf 882780299124572168) (lf 8389107757) (lf 8389107757)) (lf 1990885) (lf 3162391)) (node (node (lf 7046750245) (lf 131955757547606) (lf 7046750245) (lf 7046750245)) (node (lf 15503777927) (lf 1153012773601722382) (lf 15503777927) (lf 15503777927)) (lf 16040960235) (lf 3440987))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 7046897701) (lf 139653010145376) (lf 7046897701) (lf 7046897701)) (node (lf 57729259987013) (lf 9076861011850404134926) (lf 57729259987013) (lf 57729259987013)) (lf 1941613)) (node (node (lf 4899086345) (lf 13087801408) (lf 4899086345) (lf 4899086345)) (node (lf 131953073684624) (lf 1130531059214909452) (lf 131953073684624) (lf 131953073684624)) (node (lf 122059348295822) (lf 8781541981979301953572) (lf 122059348295822) (lf 122059348295822)) (lf 16577896691)) (node (node (lf 1140957193) (lf 8264825971336519286800) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 138003205521488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 1107993268392165444) (lf 5973401673) (lf 5973401673)) (lf 1153060609606975676)) (node (node (lf 5972893717) (lf 8855446045267516456984) (lf 5972893717) (lf 5972893717)) (node (lf 12685058221) (lf 891787498379329544) (lf 12685058221) (lf 12685058221)) (lf 1892547) (lf 3244321))) (node (node (node (lf 1597587) (lf 3309943) (lf 1597587) (lf 1597587)) (node (lf 11068532865973856059428) (lf 8264952088618760306734) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874249) (lf 738672807629848598) (lf 57729796874249) (lf 57729796874249)) (lf 139104127590605)) (node (node (lf 9597722763) (lf 16912449603) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 140754333909014) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716465226405969936) (lf 8707908128071660404772) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 8523800631)) (node (node (lf 1220629) (lf 7084360451406527102992) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 1130537662458789992) (lf 4362543157) (lf 4362543157)) (node (lf 1008925627905540248) (lf 1044953867785797712) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 141304359002353)) (node (node (lf 972861642219094152) (lf 105564793733166) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819292335) (lf 9076861008551869251592) (lf 12819292335) (lf 12819292335)) (lf 15906709733) (lf 3457327))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 8265060184905422045248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044953874296258696) (lf 1153051257046138902) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16175194343)) (node (node (lf 13758472331) (lf 819750800632234030) (lf 13758472331) (lf 13758472331)) (node (lf 134702322458773) (lf 1130534359494672422) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564237461) (lf 1062940778772955174) (lf 14564237461) (lf 14564237461)) (lf 7986913385)) (node (node (lf 1482901) (lf 98966247473176) (lf 1482901) (lf 1482901)) (node (lf 105565532897432) (lf 1152999579059339272) (lf 105565532897432) (lf 105565532897432)) (node (lf 8389369933) (lf 1153051262549065832) (lf 8389369933) (lf 8389369933)) (lf 3162371)) (node (node (lf 158336117375000) (lf 139650057355316) (lf 158336117375000) (lf 158336117375000)) (node (lf 614467) (lf 8781388846397831544844) (lf 614467) (lf 614467)) (lf 7986798663) (lf 3178821))) (node (node (node (lf 10134560903) (lf 10939990040) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 1130512367248523272) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 8707691955289546227748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1657386792662171728)) (node (node (lf 1215997189231337482) (lf 1008918473160097859) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 101717107957927) (lf 1130522266879852612) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653084887) (lf 1153040264211398712) (lf 135804653084887) (lf 135804653084887)) (lf 1040507)) (node (node (lf 819738705199775878) (lf 7084360455804573614104) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 2056383) (lf 8560036922513145774088) (lf 2056383) (lf 2056383)) (lf 15101313240) (lf 3195149)) (node (node (lf 3691372583) (lf 117661166649416) (lf 3691372583) (lf 3691372583)) (node (lf 1630279) (lf 6125057700878335901710) (lf 1630279) (lf 1630279)) (lf 7584161865) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 10920940896786177097736) (lf 7084360466799689891884) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 44535120453641) (lf 6789140490831622602772) (lf 44535120453641) (lf 44535120453641)) (lf 68726792233005)) (node (node (lf 110511187370119) (lf 13690830915) (lf 110511187370119) (lf 110511187370119)) (node (lf 3691421747) (lf 140754333827084) (lf 3691421747) (lf 3691421747)) (node (lf 1071978770662473870) (lf 972867685371740196) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2007157)) (node (node (lf 79724190736521) (lf 98965710602256) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 138005084799056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 9076843027138708570180) (lf 5973286937) (lf 5973286937)) (lf 14093884496544902529118)) (node (node (lf 5973155865) (lf 98967589650476) (lf 5973155865) (lf 5973155865)) (node (lf 16980091053) (lf 1153030365385375752) (lf 16980091053) (lf 16980091053)) (lf 1925283) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 11611234469) (lf 9298167915131978907694) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147973) (lf 9002749780780306956310) (lf 128106595147973) (lf 128106595147973)) (lf 9298240007368016167084)) (node (node (lf 13624270987) (lf 17047249022) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 137999715794980) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761491) (lf 1153049058962374692) (lf 1761491) (lf 1761491)) (lf 140204310421719)) (node (node (lf 10268876947) (lf 8855301925681393827856) (lf 10268876947) (lf 10268876947)) (node (lf 4362543129) (lf 1130538762238869612) (lf 4362543129) (lf 4362543129)) (node (lf 778315) (lf 1108013059601662032) (lf 778315) (lf 778315)) (lf 141304358904001)) (node (node (lf 221203) (lf 123156980039726) (lf 221203) (lf 221203)) (node (lf 1581121) (lf 6051171644292049518604) (lf 1581121) (lf 1581121)) (lf 16443613413) (lf 3506485))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852390) (lf 9372081002112122585152) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15772262603) (lf 747687703466000420) (lf 15772262603) (lf 15772262603)) (lf 17114718443)) (node (node (lf 11611021453) (lf 963869282075697204) (lf 11611021453) (lf 11611021453)) (node (lf 9002839869819446395028) (lf 1130511270958104632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118761350267028) (lf 9076861025044543668262) (lf 118761350267028) (lf 118761350267028)) (lf 7986815033)) (node (node (lf 10256632912558071889926) (lf 112160387203096) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 516147) (lf 1153002877594271752) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 9076897092324469669996) (lf 8523604055) (lf 8523604055)) (lf 3227907)) (node (node (lf 1368227) (lf 117659958689846) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 747674509326467084) (lf 1663171) (lf 1663171)) (lf 16577798375) (lf 3293509))) (node (node (node (lf 11208351879) (lf 963853888912908312) (lf 11208351879) (lf 11208351879)) (node (lf 12953444525) (lf 1130533257969762312) (lf 12953444525) (lf 12953444525)) (node (lf 112713566560397) (lf 882795692287361060) (lf 112713566560397) (lf 112713566560397)) (lf 141303419363565)) (node (node (lf 9731956871) (lf 1135019264605519939) (lf 9731956871) (lf 9731956871)) (node (lf 105015777091735) (lf 1130537660042870852) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116164807) (lf 9003074058645175894072) (lf 135804116164807) (lf 135804116164807)) (lf 2056427)) (node (node (lf 963870386017198214) (lf 9297969744653746339864) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1126004373065187498) (lf 828737103596027912) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 843877) (lf 3162383)) (node (node (lf 819750800901554310) (lf 139651399532616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 738668409583337486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 131957033582820) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 8265006130714777223212) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 8560027921910960783380) (lf 48933703852101) (lf 48933703852101)) (lf 132507057873101)) (node (node (lf 684626317392527492) (lf 15033172003) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16308953267) (lf 137998239399950) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395921) (lf 1098968476817162276) (lf 53331750395921) (lf 53331750395921)) (lf 139104664576181)) (node (node (lf 79724123619464) (lf 112159850332176) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825655861) (lf 1130533263338471512) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 1044943972181082182) (lf 14564384921) (lf 14564384921)) (lf 141304358953199)) (node (node (lf 101715094462601) (lf 112161729380396) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592303) (lf 140746615816200) (lf 4362592303) (lf 4362592303)) (lf 1876069) (lf 3522857))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 12684992677) (lf 8265006135112823734324) (lf 12684992677) (lf 12684992677)) (node (lf 128106595147913) (lf 8781478923887937257494) (lf 128106595147913) (lf 128106595147913)) (lf 9298240007367613317292)) (node (node (lf 42334217707533) (lf 900827139401121836) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573461) (lf 140754334023716) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 1153056755543883812) (lf 14430134419) (lf 14430134419)) (lf 140204310323383)) (node (node (lf 1220755) (lf 8855355968876922372112) (lf 1220755) (lf 1220755)) (node (lf 106115288719541) (lf 140754334679156) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 140753326932048) (lf 1827019) (lf 1827019)) (lf 141304224555201)) (node (node (lf 1540244) (lf 100067638165556) (lf 1540244) (lf 1540244)) (node (lf 17248559295) (lf 6125057699778824273932) (lf 17248559295) (lf 17248559295)) (lf 16443547813) (lf 3522875))) (node (node (node (lf 4764803079) (lf 10939924496) (lf 4764803079) (lf 4764803079)) (node (lf 16040452267) (lf 8855446073854818779212) (lf 16040452267) (lf 16040452267)) (node (lf 1679437) (lf 9002758795676143108132) (lf 1679437) (lf 1679437)) (lf 17114718383)) (node (node (lf 13758734477) (lf 1008911876090257472) (lf 13758734477) (lf 13758734477)) (node (lf 31339772698647) (lf 1130522266074546232) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 8560172056890246201400) (lf 1761367) (lf 1761367)) (lf 7852466233)) (node (node (lf 10256777044238822162438) (lf 138548666662936) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 417819) (lf 1153003977105915912) (lf 417819) (lf 417819)) (lf 1827031) (lf 3449251)) (node (node (lf 3020201989) (lf 109964048269376) (lf 3020201989) (lf 3020201989)) (node (lf 11953832472922519257092) (lf 8560117989505461846028) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16040911047) (lf 3227975))) (node (node (node (lf 13356032135) (lf 13087637548) (lf 13356032135) (lf 13356032135)) (node (lf 16174817455) (lf 140754333794312) (lf 16174817455) (lf 16174817455)) (node (lf 129756131049612) (lf 8781532974780047196196) (lf 129756131049612) (lf 129756131049612)) (lf 17248952559)) (node (node (lf 783705509597364358) (lf 1135039058432458864) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802102669463) (lf 138001997496390) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 891820483728162884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020088513050675216444)) (node (node (lf 48929945346069) (lf 7379562404179991855128) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389140541) (lf 9076626821371245559816) (lf 8389140541) (lf 8389140541)) (lf 106994141370981130044981282) (lf 3326223)) (node (node (lf 8486322024707295297670) (lf 138552156323916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 9002749776382260445198) (lf 127008023060679) (lf 127008023060679)) (lf 131957033566408) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 8265105209906579554348) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 6125057705276382412822) (lf 48933166948361) (lf 48933166948361)) (lf 132507057823917)) (node (node (lf 900803498022609030) (lf 16107462768) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 31339638464533) (lf 140754333843470) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843385361) (lf 8707836070477622345764) (lf 62127843385361) (lf 62127843385361)) (lf 1135041812513980596)) (node (node (lf 10134659219) (lf 138548129792016) (lf 10134659219) (lf 10134659219)) (node (lf 466999) (lf 140751984590875) (lf 466999) (lf 466999)) (node (lf 15101272265) (lf 8560262136579375169606) (lf 15101272265) (lf 15101272265)) (lf 9445881521099734106302)) (node (node (lf 119307280490633) (lf 138550008840236) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341871) (lf 9003056017858387312648) (lf 8523341871) (lf 8523341871)) (lf 7852630117) (lf 3457325))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 15906349229) (lf 9298167918430513791028) (lf 15906349229) (lf 15906349229)) (node (lf 128107668906121) (lf 140747555340310) (lf 128107668906121) (lf 128107668906121)) (lf 13503521126143666995246)) (node (node (lf 9731940491) (lf 1080958479508570156) (lf 9731940491) (lf 9731940491)) (node (lf 101716973625493) (lf 137999850012710) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443400389) (lf 882796791798988838) (lf 16443400389) (lf 16443400389)) (lf 1144050111280365750)) (node (node (lf 99516071190661) (lf 9298167898639304491024) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845495992472) (lf 6051171642093026263048) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056395) (lf 1153051261475323992) (lf 2056395) (lf 2056395)) (lf 1157564759124213952)) (node (node (lf 6509764625) (lf 117659824472116) (lf 6509764625) (lf 6509764625)) (node (lf 17248559289) (lf 738667310071709708) (lf 17248559289) (lf 17248559289)) (lf 7047274567) (lf 3440961))) (node (node (node (lf 2617434119) (lf 900827137522073616) (lf 2617434119) (lf 2617434119)) (node (lf 12819226767) (lf 1130481580922486792) (lf 12819226767) (lf 12819226767)) (node (lf 59928551661581) (lf 7305739405685070168100) (lf 59928551661581) (lf 59928551661581)) (lf 62129856946257)) (node (node (lf 25839664226311) (lf 963880282359513160) (lf 25839664226311) (lf 25839664226311)) (node (lf 65424633159703) (lf 1130537659237564472) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1062950674377605176) (lf 65426780905495) (lf 65426780905495)) (lf 1693418338862694456)) (node (node (lf 118207768879239) (lf 8264916047727113371672) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548459) (lf 8560027915313891016712) (lf 1548459) (lf 1548459)) (lf 6510338129) (lf 3211529)) (node (node (lf 1026915284114751620) (lf 131954281152576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495621) (lf 1153049057351761932) (lf 13490495621) (lf 13490495621)) (lf 15503777959) (lf 3490121))) (node (node (node (lf 1140924421) (lf 12080144436) (lf 1140924421) (lf 1140924421)) (node (lf 16174653585) (lf 1130504670935449612) (lf 16174653585) (lf 16174653585)) (node (lf 13624729743) (lf 891802891542118436) (lf 13624729743) (lf 13624729743)) (lf 17248952553)) (node (node (lf 44531361898509) (lf 6641512492847125954576) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642742935) (lf 1130534361642156102) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1153030369411907652) (lf 1777753) (lf 1777753)) (lf 141304224653501)) (node (node (lf 31337759301641) (lf 8855337958876459368472) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559221) (lf 7969876220142187741192) (lf 12953559221) (lf 12953559221)) (lf 1876163) (lf 3211543)) (node (node (lf 3825524745) (lf 138552827412566) (lf 3825524745) (lf 3825524745)) (node (lf 8486466154191170060422) (lf 8560117990604973473806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726059) (lf 3318163))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 7046733833) (lf 138554572243056) (lf 7046733833) (lf 7046733833)) (node (lf 40136939708425) (lf 6051207677487115059220) (lf 40136939708425) (lf 40136939708425)) (lf 68727060930637)) (node (node (lf 4899151881) (lf 13422362659) (lf 4899151881) (lf 4899151881)) (node (lf 131954281660560) (lf 1130533258238197772) (lf 131954281660560) (lf 131954281660560)) (node (lf 130855441318030) (lf 9002902910864219226148) (lf 130855441318030) (lf 130855441318030)) (lf 16443662515)) (node (node (lf 44531361882121) (lf 8855121781696298680336) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 138004279394384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401625) (lf 140750642348100) (lf 5973401625) (lf 5973401625)) (lf 1153060609606910140)) (node (node (lf 48929945329673) (lf 9298167903037351002136) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548469) (lf 8560181037701221892104) (lf 1548469) (lf 1548469)) (lf 1892515) (lf 3277089))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532857727317475340) (lf 8264961095818015064110) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745161) (lf 7969732112650693017622) (lf 57730333745161) (lf 57730333745161)) (lf 139104127590573)) (node (node (lf 11476770955) (lf 16913031292) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 1130494776941264932) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078755344) (lf 8781695104366632828964) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 7986667575)) (node (node (lf 1243006692703223812) (lf 8264952072126085890064) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 3825639449) (lf 1130538761970434152) (lf 3825639449) (lf 3825639449)) (node (lf 778333) (lf 140751984590928) (lf 778333) (lf 778333)) (lf 141304359002337)) (node (node (lf 972878684850667668) (lf 109962840309806) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17114325175) (lf 1153051256106614792) (lf 17114325175) (lf 17114325175)) (lf 16443580645) (lf 3391797))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 9298077853035035983936) (lf 1433647) (lf 1433647)) (node (lf 1044953874296242312) (lf 6789149506826970382372) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 17114734831)) (node (node (lf 9731940485) (lf 864786796906020910) (lf 9731940485) (lf 9731940485)) (node (lf 6936804533563976614036) (lf 1130537658029604902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443449493) (lf 140748629082150) (lf 16443449493) (lf 16443449493)) (lf 7986913369)) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (node (lf 105565532881048) (lf 8559955857719852957704) (lf 105565532881048) (lf 105565532881048)) (node (lf 1826911) (lf 1153052362060709992) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 1297089473536000016) (lf 105565330604086) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 680003) (lf 9002749775282748817420) (lf 680003) (lf 680003)) (lf 7986798631) (lf 3195205))) (node (node (node (lf 11208302727) (lf 10201096216) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 137997836746760) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939107644646129676) (lf 9076626836764408348708) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1657386792662138960)) (node (node (lf 1215997189231337478) (lf 1080976071694614604) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 101717107957911) (lf 1130531062973005892) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 8707908139066776682552) (lf 135804250415303) (lf 135804250415303)) (lf 2072827)) (node (node (lf 963853893275631750) (lf 7379508360984463310872) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1466539) (lf 8707610875103090622472) (lf 1466539) (lf 1466539)) (lf 140752589668568) (lf 3244301)) (node (node (lf 88859811120685952352403462) (lf 123158724870216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504451858498) (lf 6789140487533087719438) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 860233) (lf 3539277)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 1333122668064702472) (lf 8264952087519248678956) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 57730333745223) (lf 7305649324896429572116) (lf 57730333745223) (lf 57730333745223)) (lf 110016824881924623630630988)) (node (node (lf 84122371432581) (lf 13691805772) (lf 84122371432581) (lf 84122371432581)) (node (lf 12282405043) (lf 1130494775464869902) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1044925280483409956) (lf 53331750395977) (lf 53331750395977)) (lf 8389566579)) (node (node (lf 9731956877) (lf 100065222246416) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 138005219033168) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 1153049061109858372) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 14093884496544902529086)) (node (node (lf 48932092846089) (lf 100067101294636) (lf 48932092846089) (lf 48932092846089)) (node (lf 2072765) (lf 972852292208951304) (lf 2072765) (lf 2072765)) (lf 1990851) (lf 3309863))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 11611234445) (lf 9371954891426951331886) (lf 11611234445) (lf 11611234445)) (node (lf 110514274869385) (lf 9076536757075279380502) (lf 110514274869385) (lf 110514274869385)) (lf 8855504637150434525356)) (node (node (lf 909820592747806859) (lf 878297596391964716) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716973740181) (lf 1130531060825522212) (lf 101716973740181) (lf 101716973740181)) (node (lf 1990867) (lf 9076861023945032040484) (lf 1990867) (lf 1990867)) (lf 140204310421687)) (node (node (lf 99516071190675) (lf 8265042144118633463824) (lf 99516071190675) (lf 99516071190675)) (node (lf 532537) (lf 140753326931995) (lf 532537) (lf 532537)) (node (lf 778267) (lf 140753058463824) (lf 778267) (lf 778267)) (lf 141304358772929)) (node (node (lf 12684796045) (lf 131953073193006) (lf 12684796045) (lf 12684796045)) (node (lf 1441187619047702584) (lf 8707502790911056789516) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906676933) (lf 3359031))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594852366) (lf 8855355999663247949896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 7969741127546529169444) (lf 13758980235) (lf 13758980235)) (lf 16040943791)) (node (node (lf 13758505101) (lf 864791194952532022) (lf 13758505101) (lf 13758505101)) (node (lf 9002857884217955877012) (lf 1130512370469748792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134154915823764) (lf 1153051258119880742) (lf 134154915823764) (lf 134154915823764)) (lf 7986683961)) (node (node (lf 10256777027746147745798) (lf 117657945423896) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516139) (lf 8559964864919107715080) (lf 516139) (lf 516139)) (node (lf 15101321431) (lf 1153055660864077932) (lf 15101321431) (lf 15101321431)) (lf 3260675)) (node (node (lf 1400995) (lf 123157516910646) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 8707610877302113878028) (lf 1728707) (lf 1728707)) (lf 15638257863) (lf 3342661))) (node (node (node (lf 13355835527) (lf 1143997876692082712) (lf 13355835527) (lf 13355835527)) (node (lf 11745468561) (lf 1130534357481406472) (lf 11745468561) (lf 11745468561)) (node (lf 130305886822541) (lf 7969876235535350530084) (lf 130305886822541) (lf 130305886822541)) (lf 16175194349)) (node (node (lf 11745239183) (lf 1135019269370642508) (lf 11745239183) (lf 11745239183)) (node (lf 135802505339063) (lf 1130538759554515012) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 9076861034940148318264) (lf 135804116066455) (lf 135804116066455)) (lf 2072701)) (node (node (lf 1253401) (lf 7084369463003828371480) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 8560117987306438590472) (lf 1548349) (lf 1548349)) (lf 876645) (lf 3211535)) (node (node (lf 1035927981531652258) (lf 117661435084876) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504384708614) (lf 7969732108252646506510) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1080992019110461640) (lf 3342673)))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 7527172396562072010796) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 8707691946493453205524) (lf 57729796874309) (lf 57729796874309)) (lf 132507057873069)) (node (node (lf 7379382255801213173892) (lf 15033720928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8929043885775664726162) (lf 1130531059349127182) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418129) (lf 1107975676206120996) (lf 62127843418129) (lf 62127843418129)) (lf 16980549861)) (node (node (lf 1204243) (lf 117657408552976) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 1130534362850115672) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509769) (lf 1062958370958999622) (lf 123709622509769) (lf 123709622509769)) (lf 141304358953183)) (node (node (lf 119307280507017) (lf 117659287601196) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523358271) (lf 8560262102494514708488) (lf 8523358271) (lf 8523358271)) (lf 7315726437) (lf 3375405))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 11611185293) (lf 9298023803242437673012) (lf 11611185293) (lf 11611185293)) (node (lf 128107668906181) (lf 9002839852772854530070) (lf 128107668906181) (lf 128107668906181)) (lf 1957999)) (node (node (lf 9887652990688889487364) (lf 918828892922937388) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103916265447589) (lf 1130504672680280102) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564352197) (lf 8560118003799113007142) (lf 14564352197) (lf 14564352197)) (lf 140204310192311)) (node (node (lf 10268876933) (lf 9298077826646756917264) (lf 10268876933) (lf 10268876933)) (node (lf 101717107974297) (lf 140754334695542) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 140753863868496) (lf 2056415) (lf 2056415)) (lf 141303419248833)) (node (node (lf 1540236) (lf 105565196386356) (lf 1540236) (lf 1540236)) (node (lf 12953559225) (lf 6789140486433576091660) (lf 12953559225) (lf 12953559225)) (lf 15369543845) (lf 3350935))) (node (node (node (lf 1543626759) (lf 9664225296) (lf 1543626759) (lf 1543626759)) (node (lf 12819226791) (lf 9298167931624653324364) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162629) (lf 9076545771971115532324) (lf 59928820162629) (lf 59928820162629)) (lf 9372026984762366017710)) (node (node (lf 7527046280383705464964) (lf 1135012670153392192) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424767508519) (lf 1130531062167699512) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 8707746009480191049784) (lf 65426915254343) (lf 65426915254343)) (lf 7047159865)) (node (node (lf 100615582834835) (lf 139648178307096) (lf 100615582834835) (lf 100615582834835)) (node (lf 94905178124558540946620442) (lf 6125057697579801018376) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 17114587351) (lf 3482023)) (node (node (lf 29140078338053) (lf 112163071557696) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681079912863791333380) (lf 8707691942095406694412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911015) (lf 3260743))) (node (node (node (lf 7305658333200028598407) (lf 11678277678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174669969) (lf 1130481581190922252) (lf 16174669969) (lf 16174669969)) (node (lf 1062962225558880396) (lf 9002893903664964468772) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 141303419347177)) (node (node (lf 1187857) (lf 83572547584016) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 1130522267014070342) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 7969885260326791331908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088513050138345532)) (node (node (lf 1677910025) (lf 8265006119719660945432) (lf 1677910025) (lf 1677910025)) (node (lf 4094074925) (lf 1153022668803866632) (lf 4094074925) (lf 4094074925)) (lf 1892581) (lf 3195157)) (node (node (lf 3825524773) (lf 139651667968076) (lf 3825524773) (lf 3825524773)) (node (lf 15503909063) (lf 9076536752677232869390) (lf 15503909063) (lf 15503909063)) (lf 1925227) (lf 3277145)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 8855446056262632734764) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 6789140491931134230550) (lf 57729259970569) (lf 57729259970569)) (lf 139104396091597)) (node (node (lf 900803498022609028) (lf 16107044931) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64325255864357) (lf 1130531059751780372) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192721) (lf 8781623046772594769956) (lf 62128917192721) (lf 62128917192721)) (lf 2023543)) (node (node (lf 12013707411) (lf 139647641436176) (lf 12013707411) (lf 12013707411)) (node (lf 3825655833) (lf 140754334449752) (lf 3825655833) (lf 3825655833)) (node (lf 15101272217) (lf 1153040265150922822) (lf 15101272217) (lf 15101272217)) (lf 9445881521099733975230)) (node (node (lf 119309428007061) (lf 139649520484396) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575607) (lf 9076842994153359736840) (lf 12953575607) (lf 12953575607)) (lf 7315693637) (lf 3506477))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 15906218125) (lf 9371954894725486215220) (lf 15906218125) (lf 15906218125)) (node (lf 1044953874296258756) (lf 8781623039076013375510) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 140203907735787)) (node (node (lf 95117487743115) (lf 1080971124496269356) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025317) (lf 1130522264866586662) (lf 134702591025317) (lf 134702591025317)) (node (lf 14161584277) (lf 8707745999584586399782) (lf 14161584277) (lf 14161584277)) (lf 1144050111280234678)) (node (node (lf 12147957909) (lf 9298239956233342550032) (lf 12147957909) (lf 12147957909)) (node (lf 105565532897460) (lf 6789041405042750504968) (lf 105565532897460) (lf 105565532897460)) (node (lf 137453853360330) (lf 1153055659521900632) (lf 137453853360330) (lf 137453853360330)) (lf 9482770506746634698944)) (node (node (lf 6510092313) (lf 123157382692916) (lf 6510092313) (lf 6510092313)) (node (lf 1153027620231151800) (lf 7969732107153134878732) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7047274535) (lf 3473729))) (node (node (node (lf 4764917767) (lf 918841536031588368) (lf 4764917767) (lf 4764917767)) (node (lf 16040583343) (lf 1130494775062216712) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939109294114947140) (lf 828752496758816804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856913489)) (node (node (lf 9961448974183116652550) (lf 963880277192015939) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93694038668630720082395158) (lf 140754334187576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 1071957873766563896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1693418338057388088)) (node (node (lf 118209782161559) (lf 9297933715856727310360) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056381) (lf 8707601867903835865096) (lf 2056381) (lf 2056381)) (lf 6510288977) (lf 3227913)) (node (node (lf 1026919682161262724) (lf 138551351017536) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15369609413) (lf 9076861010750892507148) (lf 15369609413) (lf 15369609413)) (lf 1908841) (lf 3375437))) (node (node (node (lf 1677795333) (lf 12215148598) (lf 1677795333) (lf 1677795333)) (node (lf 16174817425) (lf 1130511268005314572) (lf 16174817425) (lf 16174817425)) (node (lf 16040681615) (lf 7969885242734605287460) (lf 16040681615) (lf 16040681615)) (lf 1153054011731837160)) (node (node (lf 1140973577) (lf 7084234350616960499728) (lf 1140973577) (lf 1140973577)) (node (lf 135802505322663) (lf 1130537660177088582) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 972885277557784644) (lf 53332287348809) (lf 53332287348809)) (lf 139104664527037)) (node (node (lf 48929945346057) (lf 8855355973274968883224) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559213) (lf 8560172030501967134728) (lf 12953559213) (lf 12953559213)) (lf 1876131) (lf 3277079)) (node (node (lf 7046897703) (lf 139652339056726) (lf 7046897703) (lf 7046897703)) (node (lf 1646665) (lf 1153022669206519822) (lf 1646665) (lf 1646665)) (lf 16040943819) (lf 3375457))))) (node (node (node (node (node (lf 286739) (lf 3162467) (lf 286739) (lf 286739)) (node (lf 7046897673) (lf 139654083887216) (lf 7046897673) (lf 7046897673)) (node (lf 48933703852103) (lf 1153003977911222292) (lf 48933703852103) (lf 48933703852103)) (lf 68727060930605)) (node (node (lf 79791760533807327459983364) (lf 13422362691) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131954281644176) (lf 1130534357749841932) (lf 131954281644176) (lf 131954281644176)) (node (lf 130856783528078) (lf 9076689887159191650340) (lf 130856783528078) (lf 130856783528078)) (lf 16577880275)) (node (node (lf 5435957261) (lf 94567664025616) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 138004547862608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 8560262135479863541828) (lf 6510288969) (lf 6510288969)) (lf 1139548161054703804)) (node (node (lf 3825410057) (lf 9372080980121890029592) (lf 3825410057) (lf 3825410057)) (node (lf 16980091061) (lf 8707754990291166740488) (lf 16980091061) (lf 16980091061)) (lf 1990891) (lf 3162407))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856059404) (lf 8265006131814288850990) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 99135754527527676485877828) (lf 8560027923010472411158) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 139104127393965)) (node (node (lf 13624254603) (lf 17046986878) (lf 13624254603) (lf 13624254603)) (node (lf 93091568007182266614972436) (lf 1130504672546062372) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12396716473473078722576) (lf 9003056033251550101540) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 69826975031351)) (node (node (lf 10182836929063844724740) (lf 8264961079325340647440) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 466997) (lf 140754334580840) (lf 466997) (lf 466997)) (node (lf 761931) (lf 1062977062656868432) (lf 761931) (lf 761931)) (lf 141304359002305)) (node (node (lf 972878684850667656) (lf 112161863598126) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325167) (lf 1153052355618258952) (lf 17114325167) (lf 17114325167)) (lf 15638241477) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 9371909865326282195008) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 7231871364596804927524) (lf 1663051) (lf 1663051)) (lf 140203907735727)) (node (node (lf 95117487743109) (lf 819754099167117364) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857885867424759972) (lf 1130538757541249062) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443285653) (lf 8707908129171172032550) (lf 16443285653) (lf 16443285653)) (lf 7986913337)) (node (node (lf 47830433718291) (lf 105563317338136) (lf 47830433718291) (lf 47830433718291)) (node (lf 516157) (lf 8707529810309797806088) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 1153056760107286632) (lf 6510338135) (lf 6510338135)) (lf 3195139)) (node (node (lf 319523) (lf 109963377180726) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 9076536751577721241612) (lf 1614019) (lf 1614019)) (lf 6912794663) (lf 3227973))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 1130522262853320712) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 1153022670682914852) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1657386792527921232)) (node (node (lf 9731956875) (lf 1080976073842098252) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669491) (lf 1130533261996294212) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 8781695115361749106744) (lf 119311441649815) (lf 119311441649815)) (lf 2089211)) (node (node (lf 963870386017198226) (lf 7896017195049270280216) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2056371) (lf 1153012773199069192) (lf 2056371) (lf 2056371)) (lf 17181712606) (lf 3260685)) (node (node (lf 100617059360903) (lf 131954818023496) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027664485213765386246) (lf 7231862345302922264590) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 132506789404873) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 9297969755648862617644) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 738671708118220820) (lf 48933166964745) (lf 48933166964745)) (lf 110016382146554406048989228)) (node (node (lf 110511187370117) (lf 14362001475) (lf 110511187370117) (lf 110511187370117)) (node (lf 16308936883) (lf 1130504671069667342) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418185) (lf 1062939679261327396) (lf 62127843418185) (lf 62127843418185)) (lf 8389566517)) (node (node (lf 9731956873) (lf 105562780467216) (lf 9731956873) (lf 9731956873)) (node (lf 3825655861) (lf 17181925456) (lf 3825655861) (lf 3825655861)) (node (lf 15101272279) (lf 9076861041537218084932) (lf 15101272279) (lf 15101272279)) (lf 14093884496544902398014)) (node (node (lf 84122774184073) (lf 105564659515436) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 1044909887320621064) (lf 1564735) (lf 1564735)) (lf 1990819) (lf 3326247))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 15906218155) (lf 7527091336166825705524) (lf 15906218155) (lf 15906218155)) (node (lf 128107668906183) (lf 8560117995003019984918) (lf 128107668906183) (lf 128107668906183)) (lf 9298240007368015970476)) (node (node (lf 1155085) (lf 864785697394393132) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 1130533259848810532) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728659) (lf 1153051257985663012) (lf 1728659) (lf 1728659)) (lf 135805995245751)) (node (node (lf 10268876947) (lf 7896125277042280857616) (lf 10268876947) (lf 10268876947)) (node (lf 4362543129) (lf 140754334613612) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608356753915930) (lf 1099008059235991632) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304224686305)) (node (node (lf 12617678988) (lf 138550143057966) (lf 12617678988) (lf 12617678988)) (node (lf 12953575609) (lf 6051198665889813790732) (lf 12953575609) (lf 12953575609)) (lf 15906676901) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (node (lf 11745452199) (lf 9298077857433082495048) (lf 11745452199) (lf 11745452199)) (node (lf 1925323) (lf 8560036937906308562980) (lf 1925323) (lf 1925323)) (lf 17114718439)) (node (node (lf 11610988677) (lf 918839888039215168) (lf 11610988677) (lf 11610988677)) (node (lf 9002857885867424645268) (lf 101160438923291) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134154513055892) (lf 1153056755678101542) (lf 134154513055892) (lf 134154513055892)) (lf 7852597337)) (node (node (lf 84023517546404981246148614) (lf 123155503644696) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516123) (lf 8707538817509052563464) (lf 516123) (lf 516123)) (node (lf 1843423) (lf 1153056760375722092) (lf 1843423) (lf 1843423)) (lf 3326211)) (node (node (lf 1466531) (lf 131953610063926) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1153012773467504652) (lf 1613893) (lf 1613893)) (lf 15638257831) (lf 3162439))) (node (node (node (lf 11208417415) (lf 11544059948) (lf 11208417415) (lf 11208417415)) (node (lf 16174669997) (lf 1130537656016338952) (lf 16174669997) (lf 16174669997)) (node (lf 129756131049668) (lf 8560172045895129923620) (lf 129756131049668) (lf 129756131049668)) (lf 141303419363561)) (node (node (lf 11745222795) (lf 1135024762163740739) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 140750642249755) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 1153051259327840312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14020088513050675347548)) (node (node (lf 1677910037) (lf 8264961083723387158552) (lf 1677910037) (lf 1677910037)) (node (lf 4362575925) (lf 8707691939896383438856) (lf 4362575925) (lf 4362575925)) (lf 942181) (lf 3244303)) (node (node (lf 1035923583015338118) (lf 123158993305676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430052551) (lf 8560027918612425900046) (lf 14430052551) (lf 14430052551)) (lf 128108541542600) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 8265060173910305767468) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 9076861015148939018260) (lf 44535120437257) (lf 44535120437257)) (lf 139104396091621)) (node (node (lf 900799099506311300) (lf 15033172035) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1482805) (lf 1130533258372415502) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 140748494864420) (lf 62128917192777) (lf 62128917192777)) (lf 139104664461493)) (node (node (lf 1543675923) (lf 123154966773776) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 1130537661385048152) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509721) (lf 1107994367903793222) (lf 123709622509721) (lf 123709622509721)) (lf 141304358887647)) (node (node (lf 119309428007063) (lf 123156845821996) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228309039) (lf 1153040260990173192) (lf 4228309039) (lf 4228309039)) (lf 7852597349) (lf 3391789))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 15906218149) (lf 8265060178308352278580) (lf 15906218149) (lf 15906218149)) (node (lf 119310502109321) (lf 9076626829067826954262) (lf 119310502109321) (lf 119310502109321)) (lf 69826572574767)) (node (node (lf 9887797105876965343236) (lf 918841537910636588) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916265447573) (lf 1130511269750145062) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443449555) (lf 8707691956389057855526) (lf 16443449555) (lf 16443449555)) (lf 135805189939383)) (node (node (lf 12147957909) (lf 8265105194513416765456) (lf 12147957909) (lf 12147957909)) (node (lf 106115288719513) (lf 8707493781512778776584) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728715) (lf 140753998102608) (lf 1728715) (lf 1728715)) (lf 1157564759124345056)) (node (node (lf 12617678988) (lf 109963242962996) (lf 12617678988) (lf 12617678988)) (node (lf 141300197728441) (lf 7231862344203410636812) (lf 141300197728441) (lf 141300197728441)) (lf 1892455) (lf 3375425))) (node (node (node (lf 2617368583) (lf 13087408144) (lf 2617368583) (lf 2617368583)) (node (lf 11745419407) (lf 9298240000213807661152) (lf 11745419407) (lf 11745419407)) (node (lf 44535388872717) (lf 1153012775078117412) (lf 44535388872717) (lf 44535388872717)) (lf 1974385)) (node (node (lf 1171471) (lf 918844280247222307) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 1130533261190987832) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 8707755016679445807160) (lf 48934106488855) (lf 48934106488855)) (lf 1693418338862825560)) (node (node (lf 118207768879251) (lf 6641602569237720039448) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564861) (lf 6789140484234552836104) (lf 1564861) (lf 1564861)) (lf 2089183) (lf 3547567)) (node (node (lf 810742502000967812) (lf 117660629778496) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11953940559313576148996) (lf 1044912086343876620) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16577781959) (lf 3293511))) (node (node (node (lf 1122313) (lf 13087653934) (lf 1122313) (lf 1122313)) (node (lf 12953428113) (lf 1130484879725854732) (lf 12953428113) (lf 12953428113)) (node (lf 129756131000460) (lf 9076680879959936892964) (lf 129756131000460) (lf 129756131000460)) (lf 16175177961)) (node (node (lf 9346855575561) (lf 6346364587667236257808) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418983) (lf 1130531063107223622) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 8560181070686570725444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 114852565098911132447113276)) (node (node (lf 3825410071) (lf 9298023787849274884120) (lf 3825410071) (lf 3825410071)) (node (lf 8389107765) (lf 7305793433487435923464) (lf 8389107765) (lf 8389107765)) (lf 1925349) (lf 3277077)) (node (node (lf 2617548809) (lf 123159664394326) (lf 2617548809) (lf 2617548809)) (node (lf 14430036103) (lf 1153011674090078222) (lf 14430036103) (lf 14430036103)) (lf 7449976939) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 9298167914032467279916) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 7231862349700968775702) (lf 57730333810761) (lf 57730333810761)) (lf 139104396091565)) (node (node (lf 1138699) (lf 16107724912) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 140754333892628) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078755400) (lf 9076770951952484466724) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 7986896983)) (node (node (lf 12013723795) (lf 8264916043329066860560) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 1130533264412213352) (lf 4362543157) (lf 4362543157)) (node (lf 14564270233) (lf 1153049061244076102) (lf 14564270233) (lf 14564270233)) (lf 9445881521099197104318)) (node (node (lf 119309428007049) (lf 98967723868206) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575599) (lf 1153049057083326472) (lf 12953575599) (lf 12953575599)) (lf 7852564549) (lf 3522861))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 9371954895824997842998) (lf 103915460010125) (lf 103915460010125)) (node (lf 972888033719779464) (lf 1153040261929697302) (lf 972888033719779464) (lf 972888033719779464)) (lf 16175194347)) (node (node (lf 112709673787531) (lf 1135001675037114412) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025301) (lf 1130531060959739942) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443400341) (lf 1153029267886997542) (lf 16443400341) (lf 16443400341)) (lf 1112522164304265398)) (node (node (lf 12147925125) (lf 94568200896536) (lf 12147925125) (lf 12147925125)) (node (lf 864792845495992472) (lf 8559928836122088685576) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321741) (lf 8781713156148537688168) (lf 6510321741) (lf 6510321741)) (lf 1157564758318907584)) (node (node (lf 6510092305) (lf 131953475846196) (lf 6510092305) (lf 6510092305)) (node (lf 565315) (lf 8560027917512914272268) (lf 565315) (lf 565315)) (lf 7449927751) (lf 3522881))) (node (node (node (lf 4765048839) (lf 1008885487811190800) (lf 4765048839) (lf 4765048839)) (node (lf 16040452239) (lf 1130504670667014152) (lf 16040452239) (lf 16040452239)) (node (lf 100344237589254090412032012) (lf 7969822192339821985828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129722695761)) (node (node (lf 1215980696489771014) (lf 1080973874818842696) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 93696104730989123407855654) (lf 1130512371275055172) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 140749837041720) (lf 119311441748167) (lf 119311441748167)) (lf 1693417238545760312)) (node (node (lf 118209782145171) (lf 9371720692151699734552) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 1153011673687425032) (lf 1564851) (lf 1564851)) (lf 12986944728738600517712) (lf 3260681)) (node (node (lf 8412526040113556504708) (lf 139650862661696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931077) (lf 6051198666989325418510) (lf 13758931077) (lf 13758931077)) (lf 7584161865) (lf 3391821))) (node (node (node (lf 1677860873) (lf 12886237248) (lf 1677860873) (lf 1677860873)) (node (lf 105564794618000) (lf 1130512367516958732) (lf 105564794618000) (lf 105564794618000)) (node (lf 16040648847) (lf 8560181053094384680996) (lf 16040648847) (lf 16040648847)) (lf 1990771)) (node (node (lf 44531361898505) (lf 7526956208386795044880) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968320663) (lf 1130538759688732742) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 1044942872669454404) (lf 6510288983) (lf 6510288983)) (lf 1153060609606975724)) (node (node (lf 1677893641) (lf 9298122867041077215256) (lf 1677893641) (lf 1677893641)) (node (lf 1581245) (lf 9076680864566774104072) (lf 1581245) (lf 1581245)) (lf 1925351) (lf 3326231)) (node (node (lf 7046750217) (lf 131956428636256) (lf 7046750217) (lf 7046750217)) (node (lf 44535120453701) (lf 1044913185855504398) (lf 44535120453701) (lf 44535120453701)) (lf 16040943787) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p26398 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1df40a882d11cce0d0274acc930da23174749c19f01393a4625584f89d1f0b441a147878f0e2d64746c0fd17d601ac0ff8c4a9d1708e4116836a9d1336cc6494e879b2a1f42742c24919211e1e63580f50bba012c555806700ca31ec6608c4b0806071c3c380350066303c5dd81fd18ba066404e843d098a324c3618c95192e0eec1a28343056e0ab416882ed06d608b413f824509ef079427b878e9cfb1ed43ec478798d6019c63d840300ca312c0318c2319820efc647804b03fa317473e8bbb1d021e1c64a82db0d86398426d8c93192e1f541dd8811068a1df415f8153022e303a3c3c04b00ce31ec0328cc100c6308c2018e8118962aac3c38e838776325a3c3c1c7077e03d4025800b002a0d141a182d1051a0bb41c2836b045a035413f8453048a0f543c381e49d0305b40cf81991916303c26b8e7f822e053273ec3bf08b60f543a2c7450f8539ee2c386549cf308f406a845308da31ac01783d49cef002c00a8595191e166411e8c6b08da035273ac2f3192939ce12d8e249ce3071c2de85729cdf0efc2cf83d689ef1ed43ec8e1089eb13d429884f69cdb001406f4e6b9cc239a6731814e9ccf1b543678c5d057e324a732c02d00522eea0a6c3c107d60534731ce510fa939862e184db07d5397e0ca835f80c60262184c5d700ce0fea183c30706be0c2272ec0390216388272dc055029939662d285ee9caf015405080089cab20843b74e5389ce0fea0b1c00f0016058a728c8110ef90b3e21d809c85970b3c1ac82ca9c9f154c1f784ee8a9b15342b14d9380e6364a726c139099936962a78566946b155c3228718941f0e9c6d24a0b82d628d41bc8a0a82d70dcc1b78371141d059e01c8093002a035200bc16b002e059a725c31f12c539260e4804303ad258e198832d12c5391e22484828c67146c2b1462f8c6615dc3174e458dc2150c05984670c16390e1138e41907a1e6e40e879a8157122424080ab01e51e7e3e0879e9c7f16d40ef44bd897a14f271ec6830d3538ee34185b10d3538e617682e706d52f660598bd89c6b38d44a84e3790c606e443f4e358372276a719c3a3060138c608d8164823f047c1b54e2f8aea38b62bb86549c57336466e865919b538a64a081bb1355389e29a84829ad309343718d68998316ec2de8cc09c4b028c0794e238aa614f2710c0a301a91b0637386e50e751af635e85810d81387e09981b29c3b254470dc1bb13fd07ce2ec81f28f67213c1aa87c10f650b8617088490f5f20ac3d74e199c2e38640df89469c33253c70bc1bb037227623a2c7450f9e384270ac0190b21384e2e38e1187820fa2707c199068938361e0805f07d5382e146836a9c13040459f4e0790661d6a702c7cd0fcd380e3e78ded90621d626f3c4230812298a6b1c6e11ac51c5e2c886e90d0e14f2234c5ab0cd61be43148ded08d2379c39c87170982158a700c4350bd1379e39684c11bcd11a637c866b0e6e1b9c2344dff8b9217aa6fec8310e8537ee28d87409bf30e4c1d64df7907620a636d87538ea620a26fac3730de137ce1df83d487cb0f041f247cd90621f3a3a8c7510f991bc637086f0896f12dc29e4df180c2019c24146ef8dc21bba6f7c6e106ee1bc26f6c66b0b561be4315823d0b5619ac37c8daf0c5137ae1df8599082a0f526f4c22f06d511a637c866b08d213046f387170975379e39b8de58a9e158a6f1c6990e0537861ec84709bbf1b9c2aa86b50e391a4634a86910b21149e37186a10e15119e1bc860b0de91186230852708cd37762a186051ac5376e1d0871e9bb3113c37585570c961c7c1b086008e0b1b9438187050d0616ac2c84dd7839200f42d982bd03b9027604e800b01353756031809a8e9300243a3c7490e8d374e6af87fc9ba30e9c3904dcf83960bbc0f84dcd874a1c6a6e5c4ab09e5372627283fa897712ec29e4dc78396173c0f74dc58cf616942f54dc38bae1a0c17986be85270a4c1b54dc1851a0c0a6dfc7c507ad36f608d81688e431b9c3904dbb895614f26dcc8330ee936de2da804907c136d63fd87ca9b671a0c35f4db1823a0daa12ac255049e0daa6cecd9d07ad1fd640887f49b5f11242384dad8bb207c26d5c11b02c536a61c48d529b4f050409980249b4b1b9c2ab86530e3d368e0e585db03e536863e3876590421d926cfc777024d36760938d9b8f9236664088776901b20844064d978dca1c126cac8330f89364e2ed81f09b23203441087c68fdf21143f7479790721e5a3f9c8050fe5363e1bf81b49b1b15cc6aecd5d0f851c6e373871a90870e340da481b8d1e0ddc37945f39036198a2f8c5f10aea17ca40dc843108a205a3aac7551035362e6af88349b130c2c1b282689b0f03440da4d85839a073c1b5411f823e00923c3c78710621f0a6c1c44d0a793606372838b0c4e1c1a332c5e10cc935fe0d182ad034d35f66b883ac8f4b20e43d24d7b87960f3429e4d799ac2199a6bbc607044d35d6146821384260e0c1b54d738dc20c8c34783ad0de235c641b87b89adf25244db8d6d870a04dc0d94d6b90621e1a3dfc84f075a1d5e3ab87be900f1d1440385729ad31c4442587a3903a1e8a6b3c24d102e1e8642287a09acb046c0124d638cc61bd46b0c819106f20e441b4d5f908a210a6aec831100d356e1a682269ab3034c6abc389036935561c68d53827206ca6a8c44f0901) (q (ReplayFast.packedGroup 6 0x3b641424eb998f6325431c8c23032e3b5463d8c950c72308c2e383c1038e2aac16882e505d63a2c712824504a207941b587890f1e0ed441987b5050e20243ec867707d63b2c64746398b8e0f040e382db1cc21f5c3fd878d03ca0914712423b98f607ec62e80770b963b4c6478eb9191618e475f867b0ce208ec1398e24847707ec62e82f30b962aac712825b04763ab275fc5eb0be2169c21f4ead95563a2c76f46398b96171c1e081c718463ab426b83eb0fa21f5c41987fb10121f14409867f1d5e1aec63586390b4e17aa75cced3191e172c0fd8c5d15563ab475c83b507760ebc712825f04a23b1275cc1fb18ba2aac75c833d1c4a096c75f8edf9db20a1a762c36b04771a2435d823b0d7d3afe2e5826f042617c434485190d7d3ab655582d105ce0bb47458ead076a0dac1288e249d5b172c2e383c1038e3ab275cc1fb18ba0d0c1688345051a171c1e081c71556172c76982ed191e3a2c756c27f050e09140f287890f1e20cc3da88090fb2205433f83eb0c723ab2093c297056e303c08b81269d6f040c5dd4e538b9a0f242178e529d6b095c6e34e659b8e095c6fdc0fd17d511b623683e09b9311ac29e48238792172c2178dc88d5332442b7c5bf1c2108ee2aa871e80fb323403e8593047617347728eb50bd508ee75b8c951cca312c0fd8c5d00a215ac63d856f0cee08ec0fd8c5d0ade19dc2f8843518d6167c6498c97077637ea2b7cc9500a215bc2b58c8f0b3616746498c6b0982322c74684d50fae1f3c3fd883110461d6475c8ed90d513ae664a805105a20b6c7708c23010e00ac60782bf03220d02354c6a90e12325c1dd8de50e7d3ade7328c4b03f6317402885930ae215ac55585cb1da617ac2f78c8f0cf619c42cd859d192631ac34184350856322c63d8edf1b661aec26985551bb60fac19e83430f9e0afc0b68831181e1d6401580869ccb164c0e585cf03e217ac2f782d11cca325475b8c5d1b9e308c75c8eb598d6167475a8c8e9d7310d42158c8b045e31ea75bcebf191610bc7624e658b9e072c0f88ed305e2323c62e859d1d8a3b946354e0782ba069a17ec59f19250bde17b82fd06d501f603e8c8c9bd305f40278e06845f05f42e18ec880fb01f42d1822f0b9a3ada117c07d1da6325463d80530b863b042bf85cf189607ec62e8677045e08ee6458e8d0fae1f3c3fd88310f1a1d6411d8e83067a0d0c0b68087005604f4607423b9916071c16881e5048a3a0c140823d1cca3b9a117c1fb18ba08bc7708eb8845f19dc2f8843518d63a740e38c950b86014c1e085a315560b4475c822f048a0e8c0f287890f1e20cc3da87c50fb20f547308453184618b4172823b1bd108be1178c968dfb18a431686fd1bd13b3e2e183c11cc2136c3eb86a90ff6208a117c16d15560eec1408345047608bc146836b05d63b3a6fdc6f91bf53b4e2d185cb1d8f19dc2f5407d80fa17347638c8b1da6325476c85eb0b4a1b146494ed39dca31ac0178c8b1da6312c0288eaf0f8a20cc3ad8ee78312021a769c5cd03963b4c0f84ee58b9a10ac7594ed399160bc417f8c5d184606340278ed30b4e16946358c931c0f00bc7378e07010d3b4e7548c969d8f01f4750c42f1d333b642f8407d98f6014c6478ec518ba3b1c6258e990b92172c64885f71da601f47508ee38312322a770c16d1da93a8664785c9192217dc2e58c950b8e071c1e08e130fa220cc40487c50ae63a843408edd8982324a769cc950b8e071c02983c11d72322c74687d10f9e20cc41888090eb215cc0438681005e00ac6498c6b098e303a75cc0531d3a3b3274ccc8f1da6322c0c480531dba3b1c62585c71dbe071c02983c11d32021c0158c0f1d720fac3e887d710661fec40488130cfe1aec31c802f0bd6169c63546398e12195c3388c910bee18e274cc3c10eb61d8441987b510121f6433f8e9907d53b7e0c482d100a63b2461182f31dbb325474687cf10621d64043802f18d6169c76dc5eb1db319ec64b4ec980a60f0426b83eb0f9e1f5441888110eb21df47644ed59d060d0a769ce9d1d8e312c0298ed50b4e31ac76b8ed29dab3b1c62580531daa3b5e3e288331da13b562f7843518d63a74769c3c107ad3b463e88e129d9f05d46114ecd9d2a021a33fc5790cfe17ac74bc5730ce23a5a765cc950ce232442fb869f0ae53b1e02983c10396173c6e781f118460b441788c951cc2136c3e787d5106220443ac877d1d8e322c0be8ec9810e000c0a74ec780a63a740ba80869d8b31ec02983c103f6312c0e585cf03de330412b824519222fac2df83e90f9e1f4c41888210eb21dbc0708001030e021a761c5a30bd53b062d18eb69d7f1b3464a4ebd8bf218b275dc2f103e13ae626984d7184636f60c88dbc9d6f17ac75ac675192d3ace2d385ee9d5f0efc7574eb18ce217c2703ce070f893abe01783d69d5b134c35c4eab89823a82754c5cf0cf617aa753c5cf1b9d3a963898c969d47130c750c3d718d53a7e0e581f09d3b00bc0158c0f1d37130c6354e9989a61afa74bc5f719213a563b087b50fb2384a746c3c10b8613541f54cc184b2371a3c3c0f50f0e33041fe8e8d16b2019c63d840d1916130474a4e8d81fa10445f5806d18f533063c380f500963a345ac806700c6019463d8c23189633041e081fd18ba3a0404e8437191605e426b83eb029a1f5408b8811181e) (ReplayFast.packedGroup 6 0x18e4043420b82da173c74e80fd010e1d8431c87b509a6136c3ec8c950ade0bc464886bf0d7a07b42bc86470bd5026e75c809a82371ed43bf409b98f62d6404d84d118ba046c037820a823731740fd8c4b18ba308c0bd8e9d0782012c0358beb01fa021c3ad811b10661f143d4c2fd1d45046e1e0804b0eb61d8441987b50f8a1f6408d843518d60f5c2b5c56b1c2118e63b087b50fb20f9e1e083e68237173c72c811a8137026c0378c4b18ba07ec5ac409b96b2026c31c477989b60b5c73546398c72069a37cc65700f2135c2e783c11d8e19c46478c910b7e17dc76483eb05a21f5c0f687fb102518e60258c5d16b2308c0fd8c4b00d62fac2e7816d00323a74043875910621dac3bc863900d62fac02582d11cda052a31cc1ed048a039204dcc5d0136082e0fd8c4a813701ac6fd40798b4e16946358de91925001e646807916b2001c07a809b0b9a10cc31c8e59013a025c649816d0326066401f80391846303c6358bbb0f5204666cd82a68163066c01d80948137001c07a807916b2323463d83c101622594167809b0126322c21c800f004e00e46358bbb02323a9c1058c4b00be171c1f587d110661f143d483d307ae324c229845b0b26323c33b85eb0afe18a437c8c96823301e45ac8c8d000e02c407a8965012600ec60782cf1916308c0b9811892cb01e45ac8c8d000e02c40c9819f02da03d408c40b181ea31740588eb7013513467598c5c8163317463d8eb718ba02c461181951d6502c607a80970076303c08b8039177600fc635802700ba0f042f8865701f22fac33b86711d6a323c6488c4b08b616742fb81c707aa1f2c3e187fb1062203c3a1860f01620022003c07916b2323426880069047072c6c944d18b9a10cc31c8e591dca3a5c0cf819909a118e662e85cd086617bc2d28c930c721b4c64546399926317441186388f53009c01f8e6f18d51b1601d80928237303c62e8c9305960a7c4b2400798f601e45ac8c8d1d72001c0b687a918463a9c6258967087610e46458c6b0236024c01d8183181d046e2e3805f02da0f040c18c0f0236082c1f587d110661f140888bbb006639bc3628c9292cf1ea4611816d1d4e312c2f8809d04b7171c762825a8f531ea421d817919151ea60b6809900761dd60b78c0e800f323403c8b591d7231ec003843b0872322c3d481190326024c007803b0416240425584ca8417134c26a8e7502d10466645807916b231ec1e08c2300ba135c08c85c707d61f44419877512ce024c013803b0416303a4b3c05d1d01046663d8c8b1846135c02e8c8d00f22d641e08c4b0232072c2e781f103320b441788c0f192a045c73547a9991a01e45ac8c7b1d72001c21c8c6b02222eec01987a91d4e312c2e3810f1d8a32442e486710bd616946498ed11cdd1ea6646807916b231ec75c8007087231ac0888bbb0066024421d8c8b0782308c02e84d70232171c1f587d110661f143ba8e6f19260a9c60786c5857e363c1a242a78066082e08b8124823331ec6458c2309ae01746468079061a0f0462581cb0b9e07c416882f1192a13d473087d504161b14408879119261df440e814f0f52046408b82a7181e0afc4b34e7d8b8e071c16882f303ca32543c78e7d1d193b465f580591dad001e0038c2303263a5e04c803b007206c2003c0071896171c02f8e9717763b4404c803b03613b461e0819f0332322c60784d7022e00c41f587d11d9720cc3ba81249d2f00e47408098800f17c41e081cb0b9e373c0f885ef1cb2308c16882f10b26168c649805d192a323c34085c309b639843e887d510662044404877d029e001c74b4ec580be04440878bbb17d602841248e111d83038472a87d29d73317474c8eb788763ace64586d30d9a325c6498c951d5b19ec741c5a51ce7172c2f54e658a6e14cc2774d8d8f8a20cc02f8ed08d8f00e408880968c731b1c64a459b88723aca08fc035022e0f5c0a787c300fb20c43bc4079991a01f408f80790b9a3b94635859d1d82323a236c3c7008a11b217ec4c3098a0bf46354571856e0d122b6c4e905e6005a08fcc7b00a601e407a80771556399462581fb18ba03f40818beb1776028c6c6856d192a18e47568c230b06161464b867b077617c41428287023e10fa2b6cc8b18f6014c2c985710ad615b455585cb1da617ac64786570cf619c42cd8c9119261a0c7418c2305e61aec35f85551ce61c7a6c6c1fb18ba31ec0298aab1b1a325431c8c23032e3b5471283a305ca09441b58eaf876a0e141a24ead8b263b6a6c6c5931b193a0e26b83eb0fae1fec71288139026091431d4d8d8b963b4c2f78c8f086a16746354d7f8892121a2e2cbeb01ee2eea03cc0791d6d08b62fb860e80f301ec07a8e651896071c0fd8c5d045a17347728c6b00f232542e280fd17d635fc7418ec49aff325412f8c911db60efc2d285a31926323c3408e6f0bee363212dc671192108e66cd83d680f308b47728c6b1cca312c0fd8c5d00f201dc7698c8f1d5e1f2c3fd880b0f1a08e46fd423b85ce0bb474542399d06208c7728c6b077e17340e380f50472091412d825f1922170433f81e505a20cf41a186bf1d5a13b46bf423981ea3b12116ce65189607ec62e807901ea01dc5558c7b01fa2fac051823b192a18e46118eb9192e19ec1dd85f11d7e0a1c142843f0b06161408fc239045a096c022811e9d8b))) (q (ReplayFast.packedGroup 6 0xf045ac841102fa134c1f587d510221df43e988210ede07fc62581cb01560004001807b029e0b440f5824504ae03845f540ab96b2001c63d85bb078210440be84d307d61f3c418875903fe312c04380f51bf6072c12b81ef0baa02aa117c00716b207fc1178c4a89a32d64015800703fe312c0e5820718ba134461182ef00de07ac12b8beb02fe31ec00385bb07822d64208817d09a639d41f5422f801601ac3c385c482fb001c5ac8c7b082207fc62581cb040e31740be82ef00de36f40f58c0f04ae35740158beb0f9e20c43ac8e7702da08ba73bc00716b207fc625820718ba1e26177801682fb001c5ac8c7b082216ec1e081ff1896308c3c4806b17d639dc645817d09ae0fac3e7883101fa1d640a68003010d39de5ac8c2302ea308c2688c0f098639da73fc1cb05e217640f64e7796b2001c1038c5d18461344607819d03fe312c3c4806b17d631ec20885dd18d6110401789791cee136c64a47899846001c5ac81ff1896081c62e875f192a1e2473ec6c919151e265ac81750f1139e622484809bdb072c0f881ef05c609523c4cb59000e081c62e84d1181e067463d841103fe312c3af8c9509b617743c4897889a3001c5ac8c7b03fe312c01581711bda01ac5f584d11cee3252268c00716b207fc625806b17d6002c0b884110782398426d87d109a220cc07b87c50f0e2eea73bc00716b210440ff8c4b0396081c62e82f10bb207b46ae8e758f9e20c43ac822e9bdb2d640b88117000e31ec20883c103fe312c0e5820718ba1d7c64a8e6109b61f54408877d029e0b446f681f08ebf072c3af48138782204a736c80b191539ae2608c6a9cd3165c729c3bf07ad373e6e78ded83d6175412b82fc9bd313146074dd98e261ae20f9c06f03960bfc0f94d5d84b21aa23c3c0f516b2001c00a8e771cf21e1a660c0070da23a22646c00712cf16ec708496592ca001a405c80b000d1ec60e587b092cb1b2464a40ef81de0092409c4d707d5202e36a8c5c8f9701443e581cb18951fe61df859907ad1fc626e852f0fe220ac3fc459f8b3e32523e5c051009e312c61187b185de364a3d4c6cb19291e2626184408eff065c64a476b8da23b723afc5d91d7519fe6f6876a8c73194c6e8459f8d8615ce2628c928adb045c0b9814e800f323400383fd1d3109fe0cc827e80e301c472944b9897214f227bc3c900e213b41fd44898ce217b2242c4490a790d5666082fd890a14cc24442cf81c20ab6418876a832f065c2b6428f833609fe01d80988157154c05542638e52096e2a88566841700140a541918aae35ea0a8c1ef013703b404e407987fa17ba03ac8450f620d52025c77d10221d7a003cc8d000e012c0368beb00ce2d640388c230b9a3a846458edb01fa01e2025c0070096323463d83c1013601d403180651846312c2e38e810322322c26b83eb0faa20443be817902a20b4476a419188760b3c2f880f504b501d6646800716b2098c7718c8d000e026c5ac820b189631ec0c8807504c601a40258019002a05fc60784c519263b545ac8e9d0b8e071c1e08aab05a20bac17982e5192a1a0413f83b506d60bf43d481b50f963a2c3fd880b0f1a15cc0f285f5048a086213fc5c7038e13dc5f58aab048a09246488671050a0a04745811284c701d40348beb0322082c6258b590136012c13180fd04fe1f3c418875919162d6463d8087005e31ac2d38c97077619ec1a18dff1d0a39f213fcc8b18f63a342b78c951922172c3388ebe84c731ec74e8e95045f03f4043407596b2308c0ba820b184631ec62585c7038e026c1e0804b00ea322c26b83eb0fae1fec3c6826318f6171c645828f16b101d61058c2318f6312c2e381c701360f04025822f01ea01d464a8e6105b61f5c3fd878d0c7101d65ac822f02062eec07a8e9d041601d46118c7b1896171c1e0804b04fe134c1f587d110661f1473f87a9181d09fe2e581910136006400a8aab0b3e06b415682ed05ce08ec1b580f104fe0a0c10c83bb0cee161c6ec86b8855b006400a834106861afc15683af0b0e3a2c1b582510431167e75781b2845f2d6474e820b18f6312c0258ecc832305b463d8b590136012c1178069032e056c0ac819117d6322c60780fd0056021c3b087b50fb23a342b78c9519223a9435e422f98f6082c62585c7038e2d6404d83c10096308c1178c8b09ae0fac3eb87fb0f1a167c131c0f504c6325416d863983ca325c12283bb0cf60a122cfcb5918f6171c645816d051f3b2416d8c9504c7172c76c8ebe845f308c0b683c11d3a067460781171d2a021c0818bbb045e325426d8e6105b639a2117c0f5033a303c08b85c7038e0f0411785130b9636cc35f8c930af217bc2f584350cee31ac647859f0cfe35741eb422f981e05b42e381c715560b4419b823b04fe09140f28ecb0f11082e5ac809b00960064037806b041601bc6118639191601ac5f5809b0b9e31ec025801901fa135c0be8aab051e13440008c0f045e0d041a181ed055a0adc1cf824506d6098c64886f99d8215ba117c2d105e208bc64a463980de308c0ba809b1d3a01ac5f5806f1846173c63d804b003203f4147c3c11556021c3b087b50fb239842b78c9519220bc41a0834303da0dec1cf826306d60ab41478c0f0d7e134c268420b97d6308c2e78b5918f6082c75f80fd18462d645f5820b191605b437c44d18056) (q (ReplayFast.packedGroup 6 0x12a0f8c3c903e2000a172cc2318963174003805b0056000c15cc07b0f5107c626984d9061232520cbc3bf0006001c013803b0072303c5dd81170ff2395c6fe87c2831300d43fc407b88620f2427283088057001c63d84d1005610342018c8b18d6130464986d10d861dfc62e402b89a200ac0b680070ae6317403d8c8b0d92325464b817d85e6062203dc57318ba1344015816d000e31ec2dd83c100062aac2cb85f5181e06746358035032e3254361817d192e324c62583bb06860d1417582e505720dac0f880f50222043c7628bbb17d63244050867304a617fc14084690436323c05a807b0ed21d441ea41f18ae63174015816d09a2000c64b83bb068a0d0c17282eb0bea303c0ce8c6b0b2e31ec1e08aab0f0e19cc648856f07ae1f420bec4d10ae6317400180070d86324c64b8063005605b455581cb05de0d0c1a081eb03e20ec41db82af0baa05f22b9c33100550bfe00386d505fe322a268c02b18461dd4015816d18f6001c2b88c8b0ef213422b8c0070daa399c62e869f192d1346001803b005605b40038c7b0b762aac2688c4b0ae631743548c95192e0eec2b88343068a0a34176836b0b8a03d47628c910ba219cc38985ff04a619522e2c0031556024c3c380610b3f19cc17e44d1800600ec015816d00ca167c3e98093104203d4088810f0ede13422cfcc7b0b8a167c62e446d8b5a11b23c4c3450f0f0a1410982868ed70e8c6ba4571876e15c22cfc0030ebe3254015816d000e31ec2dd83c107d6398426987891845165e00385970b3239ac649402b98f6000c00385dd0056167c645840d0daa1b243678c5d192a324c64b81990ebe131c625843d0bc21dac04e459f805631ec003859f0ef3100c74d475f80ca1d7a2cfc02b0006066c01d800718f616ec2cf8c4b038e15cc62e8c9707760d0c16885e10ed6024c0308beb191a1f5c3fd878d03ca091412482850ce632423b5c0070b76000c07a8ec5192219cc4a846fd8f6a1e3a354c0070d86325c64982bf0d3f0eec1a245f58006001c03184c519261b0c64a82f309d236f22cfc0030056001c03285f518ba1d7c2cf45f5805615ce00386d10ae5171600386cb192a1b446498683192e16ec1e083eb09a6098435442ff8d9632542ec84e905fe3302268cbeb07d32eec15bc0a101bd08e6171836a824f1f4c410876f01bd00ae0038c7b0b76000c607802b024e10343648c95192e08e40c481931d02308a11cc007081a16ec1e082d105e6308c26b856d1cc60faa0c4c3bb0685049e00385e5024d05a62248472824f00ac64581891896303c0038c7b078205a461182b719261b0c64a8c971926000c0cf8c0f07760d0c1a282e7059a049c6358437013a04440d84127800e165c01a8239024d0f5e41980351b7d0ade00384c118d600d42cc85bb078238443e888330f8a3aaa03dc0031556114c22d807b177509862e88dd8845f043c5f541698006322c0cf8c0f0782001c031819d18d6166401a822f19261b0c64a83d705e613a43e4834102d2204414b81151b3d08be6078003191606746358035000e16ec1e0822f07d61f444198003033a31ac0038599078236fa117c003191606746358035000e1664031819f0782134c11782d1068205a414b81151b3908be2698003191606746358035033e001c2dd83c1045e0bcc17582e5192a1a7c64b826110661f441f44261800e16640018aab10121f1473883d50bea114c03d8bbb08b6323c2d586790df908be0018063000e0d0c0b485e1001e25c413e8092833b00fc21b8e5e831300ac003800300ca1d7c64a8e7d000600ac0328c7b000e067c0c483fd0806026401f8c6a8313000c01580650ebe3254607800718f616ec0c48c23022e136c0a64189800e000c032875f192a1b0c649819f03962aac17781eb03e20d041a185d506f60abc1cf817d86d6098417e402b805639b2025c6d5191500ae62e800718f600ac201876b18d500ae62e8007005607f4625402b800600ac611800700c6317402587a880f7044474581668097072c17f8dac805731746078c7b0006045c0258c9500f6312c032802a80f707f4003402b98f61764015404b87821de2015c1cb03e207bc1688d5d0faa20443be814a8007001c5ac820718ba000c02987cb18f5000e5ac8007040e31740ff8c4b000601cc3af8c951cfa2d64003820718ba07fc62580030f62308c0ba800716b207fc625800300e6176c1038c5d155637b41da802b056e06741a2402b800e2d640ff8c4b0396000c03985db03de095c5f58259048a081c62e8d9305c60b443d88c230792303c08b802b07fa107404183fb18d6134c27084df029e121c090877d08a220440128771008a03840508bba80572d64003820718ba07fc62580030f62308c0e580730bb607bc12b8beb1b260b4408b802b01fa052c025808680072d640018c8b0312000c0038c7b0b760f045ac841102fa134c1f587d310421dbc3e788310eb21f4441987c503fe312c1038c5d00f601bc035822f09ea2fac0438e7f000202ae12280e080f7001c5ac81ff1896072c1038c5d0ebe13d41778dce80071344607800716b207fc625820718ba06740018c2305de01bc6d5400396b205d40038c7b0b760f045ac841102fa134c1f587d510221df43e788310eb21f4441987c503fe312c03d806b045e2fac04380031cb501ee0038c7b0b76) (ReplayFast.packedGroup 6 0x19c032800910550b5600182d510132fbc404819f09822f943688bf285ab023400182d50f960022649cc2708123082004c787033e20c40cd816d18d60f042048059184e2efc6278c1305a6045c0508031038e052c728800885ab023400183090f0a0b54648c27f0361323e19b83350d3618743138281191b0e8c6c442d585aa322e0cd81b098f70c6c63d42d5860e201440181a505aa04f463dc327136531ae3c38c7f106213043688c8498bb309420f8c2698970c1c48a890d123a1a9c63282d518a9308e609841f18210b5616982d518591ed622b8df28edb01645d98c4716b2028406f876d1caa36543e9856b8ad637ca046c1f100c602343c187b4981f2fa41ff8be6811b02340f8c06303e12fae11780de811b02343dac7b5007e00ec0ca88118fc2132a046c7b5001e018c0b280630f0a000c3da800f007e00e45f58195011a2eec6f287d710212fae03189710fee1e145dd81648f171e2c0f24bbb832606543d4c7a918bd2d665d98457188d2aae62c845717691fde3fb8c7f082a31a251acbbf082a2eda4b8c41f082631ba4b2cd951ca524b62288486908b206c2cb48398e06129a419c5d307d120c6630840918b520ae5f7840917d120865f7841517cd20766278415188d206e70284a690231574496480b83260262404cbed083e2fba402cc4d083e313a401cc5f0ff731943648c608ff3115c6f547f788120ffc63747eb88a6115c22c8c69190216b41eb47e38d9a1b5465447e18a6214dc24147df84ea17b23edc0bb00491f5e080810717551e1e3c38c7d081232623e7c7850f970bf43e2c2590f8317540f747b580c6025c0888099031e06c23d6c7ad18fa0ffc63647ad8826101c63447a9989a07f464c47a78ab2148a3c9c54f1c8d1e46609840918191e3e14f8ca68f1b168c2f44787883e101c63f47858bb60fa23c1c5cd07d11dfe3658c9e823f05cc08f414d80ba05323bec6e11bb90a9e0c182a68ef70174767477986f239123bbc3791aed046601c8118824b018409244898b9212223bac3c11cc11dce1d58e4a88cf1b84233476f8dca378a293c54b0a4d1da62d38e008def1b8437b43d1877e0f421e9c3bf07a507960e381e487d70f041f5470d8dc61c32387c6e30e1d1c2e371870a8ec71b8440d46f38dc21bca1f6c3c107d91bd637086f48e231b8c3884189883206223b0c7c10f251d4640288028e9f20143f1474d900a1f6a31cc7b50c711d2e3da87728e8f1ed43b04743903a1f8238fc81d0f211c7641587a68e3320e43ef452f908a14ba389c8450f591c1e40887848e0720843f5470190421e0a37fc8330ec51a7e418869e8a5f1fdc29740098e9a0022354c74b00111a7e3a180088c731d3c00446018b0e18aa2b7c0590add1536287854c86130f2418445f5839238fa2e2c6e71469165e02f8e128ae71b9c6ed4219839a08622b8c6e70e3113de373871c89db1b9c38f41ef839607ba0f6c1cb03d9077e0e481de83bb07240ee41d9839207620edc1c903b507ae0e581ea89cf1bac30044d18dca1c0a234c6e50e010fee37286fe87d30f241fd4295839e0a520ebc1c903ad0f86372870687af0f1c1f043d58aae18e21dbc5d709ed0bfe0378ea685cb01ac75a42b9874a377a0b1c0731b45026e1e38db68097016402f8be280570d941b08302800f00942c181ee80070b9404d8c7b0056017c62581cb00b22fac001804b00c60ae4003809301ce03b40f781eb0b06057c0124007800e058c04d82b90006177401f851108790ae6172809b18f600ac02f8c4b0096005c17782b882c70b9404d8c7b0056017c62580030096018c17f8c5d05de058c04c42e5813631ec015805f1896012c001819305730bfc62e422f855a1f0a08cc1110125026e001804b000e046404d8c8b00f6139c64a86cb18ba018c0c981f18132065e007816482a3064c6ea4119800610c4645809b8096001c36a86c90d9e317464a8c9309da370a025c04b18ba000c61180070232017404d8c7a829f01940e5825703dd0466015800300963174003809b81360ae4645409b9016012e001804b00ca308c0cb8c8b023200ac04d8431076d046600181971916067c02580650396308c02e805518f62fac2ed843102a1026e00181971916067c02580650396308c01583c90bb6364c21881ef05a209fc04c809d07f6091404d8c0f007203d42698beb022e2eec0a780a10efa046407041978006012c3af8964823320443b8404b9846312c02582e5191605e46118c4b00960464607819705ca15c46454125821e024a08cc05b0056000c08c842d18d60ff40928006832f001c02d802b000604642168c6b07fa06646078125822e062401a87c910221ddc092411985ca322c00181970332303c08c805b0056019c0f8822f012d0466001803f00720f5c6358119177507c608b805b005607c400180671cb61dec3be883310221f143b883d507af000c0038027007e31ac20c87f887ab025c07a811107d1065e1728c8b0006016c0158067038e000c0038099013a00fc0878c6b17d610640cb42e58006001c02d802b00f6325417286c3192605bc6f443b7800609fc3ba42e58006016c015843105ca2fac1d8c10f1d250b96001805b005601ec64a82db038e000c0cf802b0862019c749827f013204446078027007e2eec08b8c6b077e052c72b87470ef5012e0038c5d05ca)))) (q (q (ReplayFast.packedGroup 6 0x38c408a8639182120160318119177e02840b28e31022a304c31cc0310c711fe627d8c210fef05e46f2894e8feb04645d980fb0aba311c5d98b5918091fae5df80a108ae1574235c0df08d612823e7c08d08ae1f1c381855d09411e463c88bbe8d3f0efc050808d00661a7c3e14197832e024a3c8c033077e028422b869f0f211eb607a81110aba1e9e5da8aab18091e463e183d28d3f1a7c08a81648f1f153c319477f886e31a23a5cc851912016c17e46c78a1213fc48044db983e31dc6e18c74894b3634046426187a6394c22984550b26328c11e866d1d79054e229845501aa08f464d411b9d0e0232004c00900ca1f3a046c0330ff1016e34182608013002464a86c68013046c5f18bef011a2f8402d80090006054c5f4809d01ea04445d585970fa61c0c252816f02f22f7c5f687a70942115c2618be6894b25e426b8bed0f4e0c262f084a682a7019c1848bf50d962f9408c8c908237002404e811101ea046c02d8003094a015426d8153189e36745d9415380060234004805b0236027407a84a50222136c4a480550b2e1f443e987d51b2a395472880df01ca000400280a103c6054c5df8d7502de2ebc26284c3178a39a46d144db80aa2ee4050894901be05bc0bc82ad181a31f43f3803b0fd61e9c25044a58012027408880f50236016c0468c2118362ec41f6c0590b2e0d5605081268237016c004808d0006019c04e809901ea009c01f80390076046c02a894913c6221c0a38885014205bc5d7411b984e307c5d880a108ae25c202dc00900060d5402d8be300ca1e143bf8c0e80b702341aa8be102360024001805b0e9632545f48c0f0b8e169c3b88453013a03d416a85230be22fd42ac865709b60fb470284a48e9720ac5f78821061213045fa86c317e50d563a580650f0a1e3c03283548f1f1d2c03287850012000c3fb877f807e0262185c35706151aa635480e08ee300fc2d383d68e97002408d874b0a46325c6d2474b8e96000c04680090236324c04e80f50ee204443bf477180aa1fdc05080df0ee21c1c29184c30ab21e440b781c08f1716f42e38c7e8f0f05dc47a477f977e10245dc474b82360024046800300ce0c243c1883307d216dc3a580550132027401f803901ea207451a80a10efe09243c380e105b639543c547879952105463b477f994a1054639474b8efe309c61684c10d8630aa26cc06501310b562e585ee82370024001811b0f0e1eb42d382d488d71d2c3f642d580060b543c3411b8f5a00fc033809880130024088811b08d61364004803905962f8c0cf8be503fa2fbc363ceb105f918ee1bf81b2823713642358be9011a2f845f684d7023629422cdc0351cdd14361f587d50fea1432235c11b00120444235800289b3002408880670072025a235c1011221046e001811b011a00243d6819b033e11ac6d687f688d7019c18487830f0a0c1c410877f103a362420a8c6102020b4c088890c8237000c08d846b0b3620aa235c0670f062022165c065012d046e08d82cb0336000c3c385a705a90b2e165811b0b350b2e235811b00060404001819f1062130416584d90112242c63584090f1e304a26cc6c7001111ae08d80030f0e0bf43f085c91cb2133208dc00908da00e4046800300ce0c243c1878510660fa42db857507ae11ac24385570a9e046c0cc84d8823705b408d819f09b304040888c4a8237308c62e8805022e046c64c8ca90aba13644fb411b80aa107c64d8c9f193a197c2fb82db049218ec0a5811b1029002664580089b5b0bf43f085c91cb2133a4b8c9710ff1368e02a8bb718de31a46cec0a11b2716ec0938e10910b037c44286a89b13362462346a99caa1aa26c4cc6f03fa31623bfcc27082a307a004c009011a000c3d6877f17562f9c5f08bed1b122fa402e84d71b262fbc00187ad1b39364e01985bb0ff23a1c1f54d8980ce1e0c6c98bee9983132c29b8470991f14cc2b1477f8efe325400487e11b121694264474580661fe42dd874498f701943e2477f9b46066400187d70efe00243d6808d05fa37944888c7b01121f146478cc09b4700243bf88109b3f115c602c0330ff21284401c7030f8d1dfe00180090f5a023418480030fae379460281991006367c3bf8c98980b301402a8d9f18da3264117cbbd027a00cc11787f89b3f15744f24c05976230946138c05183e02840c4803108ae25c66d080b68f5b1eb4033878312e231b420a8c989b3b2fb40468be1192a2fa426b8a51800615746f28a509b270c243648bf4801300242d38d89992a0b52004cc8b001135de1eb85b1099935d65d884d7177900260048199036104f615b8bbc801304f40048d5d80ca1f2a004cde5027a002404680031982323c63dcc1d18b631ec62f4cc19836312463d8c4c991f1ea40fe8c2718fe31ee2ae84d714a116b62d681688ff7157463e413d801200fc046806706121e1441983e90aea0f5c22484870aae04f40cd819f09820b2c18389c713d6278c63d86a718c91f8e3f187fa827b0234004806706121e1441983e90b0215d401f83d7089211cc24385310aae153c01f83d7027a09fc2668c8f13ca271c4f589e30d4e13fc64f413d834a0c1c401813d18f5325e33d85f0992b019c3c14009992a019c004859b85fa17242cd4c9580121e0c01f85a707ae0bf42e485e90cd205a216ac48905f90026046800305aa) (q (ReplayFast.packedGroup 6 0x2fa4025805b17ca027c06f882117c1037e2ae83fd00c604645d587d701be2fbc21c8be708ae25e206fc05b17ca1b245fa817d17ed027e2e383fd02da064c5f084d70a19016e36a86d30d9a2fbc5f98bf51d5a2fda002c0030aba13ec0048433085a2fbc36a86c90d9e2f945fa8bf317ee175c341805b1b661ae46f282f30aae2f8424381790a6e253c27d8199099500060018009000a10cc0008c490872311c1fe8101013e04445d980330ed9027e04f80030012001421d8001189a157408084331892065c17c84d71835027e0018009000a10ec0008c4d0aba04042198c4901220be426b84d5183631540c985cb188a1b4c6298dc518ad000602b8009000a10e421d83fd0006052c2cb87d10fa6365437f8e550002027c6368101110a044409e409f800200241fe80030296001421c809f0222157407a85970fb21bf43e987031caa171c02b8979094e114c32b80df02a6115c22a8bc10b4637fc2f58bc30afe092431681e504ee3a3a0a9c057176e028422c80e118e209242d18dff18e5037e1308aab08ae1154117409f856e0022000c00907fa000c0a585970fa639543e88d9500ae001421c843b0122023c1738c6d020204f407280df0492027c0008c9d02a619c46ff85931be50be66f2893685cf002404882b78006001421d8101000615743d6426198b204042ae86d30d9a129c63a8c770cae3a0a117cbc10d9a168c7398bc6829700240028439086610ec1fe800318d204040a5822f02222ee40508457103908be0808c7d105611aa0a5c009086610ec00181010ff602443d641158fa236541e8400580120ff400182f9022a08bc02c80050296313c62685bb086e04047088c470fa21f4c4048d951caa2ecc06f8111000237ac229845502ce08f4628414b80b2000c00483fd0b2e1f443e98d951caa052c21b82b718de040407280df0f160924000826119490ade001810100120ff42cb87d11b2a0f8c02c87d31caa10dc15b82e685db11546f542e7983e368c0fe811101ca3164122824918e6205463c414b800632640fe8101027a317c08880e5048a092464e88151941001602c83fd02da00146278c4d183616ec0cd819f1c22302462287d5022e394418d814a800b05b402c83fd0b2e1f4c3ea8e551ca200140cd819f05ce309c6098c61022e0b4c0a542e782020bb40fe8c0b01ca045c17342ed83fa3072002c16d184a040406f80e5000a0b9e0f1814a845f045417c800900060c2434f80570e9608bc2188c7f1842000c0808aa910122ee4088878711ea316c0b78c0d098a32143618c8719120eec1a182ed05ce167c3c4422f993231f40808067023208ba3a5c0090e9610c40cf8c7f03fa316a3a5c00901220be418483fd0006326408087a9033232843a2cc11006a178448c8679193611546f586399006128a08ac2f900120ff40018063177604643eb863900b204543a58c4f0e8a2eca3a5c00900b2000c1e0806302321f5c1fe81c70b2e1f443e987d91b2a395440282b78b32037c0008e52822b04546268437188d045602c83c100c604641fe81c70b2e1f4c3ec8e55022a10dc15b8bb6822b04543d446398c721a7e6248431189918e61848bbb00c6071c02b869f086218e463f469f80ae071c64c869f17790c2618484310efd0c2663e842d18d90be600483fd000613ec18484db079e10f403382f90e961e44001800909f60f3c21e806702321f5c1fe80570fd6000c00484fb079e10f403381190fae0ff43e78bb10aba1fda3a5c0090122000c080874a8f5b379448b474b800615743c7891685f3002427d830909b60f3c21e806707fa000c17c874b0f231fd4627474b80ae071c08c83cf032e1e4436a86c90d3e1eb45e3817d17910be6004830909b60f3c1fe80030122064c0c781010aba1d2c001855d09f610f43f185d718c21b4c193832d194e32ac34186bf1bca0be4494892507720b123a5c6d5181606242f088390f8d0c2651a874b0612306c410c4d702f22532184c00907fa0c2407a8111000601642cb87d31caa1e2c3818a508f170adc5df43098006165c3e9870302020c244108c268e97000c00480910e96306c08089708e9700240b6800307fa1e2c0cc81010aba1d2a3c5c0030b2e1f4c38183e30f162ebc080830980062d641844baf984e304c26b811702992d662ae8002946b28d45ac8c4f0daa1b246228c5502fa315a5acc00300c604643eb8059078200241fe81c70b2e1f4c3ec8703100a29462ae8308946b000c00483fd032604042ae874b189e1b54622474b8fc601641f1878b0b2e1f4c3ec87030dfa129c2f08c610da60c6c6538cab03ca016c1248ca489b713ec004800309b61d2c60f81010aba05e46f2894f0122245a3a5c009085a31fc36486cf0e96321a26dc145146a10b463786d50d921b3c26d8c58946b31fc36a86c918b6321c644819302f925e62cb8e05094125c626b8914920319c46ff488582022404005813d01be000444249018232024c5de803b10623042442cca10cf60f4c22a81531936027c11e80e1106709141414831806a04040508457016d065e0318196905720ac08c446b8ff611aa415c063184220860bc88f488d72ee422b805708d520765dc8033016e36841e9446b9772028407d846a894b12945d54815877619cc142480981422fac04646398d3e2ee208ac063032604645de80a102ca) (ReplayFast.packedGroup 6 0x1b5467682ef1882040404f405780b602bc0d8403180b6305c0048c03023e049c69c811701ea04446988bdd0306157401880571a42046c05b87670e0e070205bc05b182e045c0888bdd0062002460180a11a6203d441880b71a1e114c04d8771195a07e46a040578142015c2cb87d10fa6211437f8e550e02195c05a80e1038a086c12283ab0501045e08f805b182e04a46a0811700c60c246878035029a10cc6988d210b2e1f446ca8e5307a6164c2d08457195a2f7401e8151846a076a0a6c11700c6025c0a8803d19da07d46564117825235040938c41022e348403385cd08660fa42a98dca822f016c60b81271a7205cc08b811f0b8e135c0a64129842e049e08f805b182e049c21b84310876343c6908d41006a1664094412780b6065408881271a8207e40d78cad07120e140cbc03d03ad065608f81e11d2633b404e819518820c1c16989c6823f34c41fe8009023e34e420f8407082635046908d0f00ce1e0c2d38771091205162a98d7e823f0ff408f8d41024f325c6a7411f87fa102420a8d211a1e019c01f84c10132352c0cf86d119d9016e01d805b1a72066c08f8d2100ce10c404c411f80b634e40048c0300b2047c07a81111a622f740938145199631ec1aa856f1a91051602d8d39023e34c40938009180604445ee80f507d9049e1ff8144823f016c69c819b0076049c665811f013905162618d0e824f0194049411f80b634e421b8d0f087635046988009180601642dd83fd1c221f446ca808d17ba00ec0fe8ced03f232b411a82bb03ad016e01d805b1882018c0c780930012300c01d805b1882063c08f8d2100b2018c07a81111a622f742ae840701420d7c0938ccb18f635242b787d31caa1c0c07084a7048a19746e38d40824f101c4bc884508ae343c21c85e11a81047e031809301ea04446988bdd0aba026408dcd3107fa10b42198d0f1b3e350202dcd310012300c02d8d41023615740048c030202051427d811117ba028408f8d2100ce10cc3c1855309e614dc6f2847313ca1dc42098d0e823f015420384d7024e0f9a02dc55d0012300c080817900aa13ec20f805b02222f74050811f1b26348208fc067042e332c63d85db1a9207bc32e8275023e0fbc4f3411f80ce1e140488de51305016e2ae800900b6300a08dc55d00b7040402d400980c2043c0048d0f007e0c2404b80931a8210dc69c811b045e305a08dc061021e002468783091a8208c409181b08013043c030846b07fa046c676811f19960b9c0498199033e064c60b8d3918820be43e880090f9236641538bdd046235042198d210b8e065a004c11b19da018408782e70126066460b819f1a7200d423583fd0312394c6a085a1001232b217cc11b19da018408782e70126064c620819f1a72066460b846b07fa36546dc82f9054e2f72173c11f199611ac1fe8027007a32b42d081f907a23502094cd8d1ca5047e08d8ced08d60ff4087806105ca053c12b8d410bb607ac2cc8d2105a20bbc620811f001b024c00680f2823f01741df8199033e305c69c84d7023d046e23583fd00c22cac26d8cad007a00246a0823105ce07f45ee8ccb029e095c2ba85db03d6076c0ee8d21051a08cc115836b05f6310402e8e11023634c2004c061021e00f4049846b07fa0f3c21d84330b5234e46908d3103b6077411a829717ba11dc22b8009182e063c62084f5020e135c4974009806605b400481290f9111ae0878061013a025c013803d007600e46568c1717ba168423584a519da136e10181f51a820b9466544a5833e054469c8c41054e366c729446b80c2043c04b803d195a02742358d4105ca332c0fa8ced033e34e42098d3088d7080c20c8ced033e34e2094cd9902510f462198e531b1a3482184c03f0872025a17cc03507a6394c22985a11cba08d465642e78b6e16f40a78cca856f018404942318072043c0308231012632b411a8d6d1c9109861c281b28463018408781f91996095c712422f8daa06646764217842e34e201bc0371ca5085e0fc81fd195a33b46eb86cf1a95012e6d080b8801300d41e9400584ce1f02000c009009600045f48431000a2fb20cbc05d102505f611881538bf6037a0a5c03308ae128c3f487e71b2a1f342b5413d851a0b1208cc5d903dd045610b859081cb14c429b84868097012c000c3e31aba0002071c57f0c51037e0528218813f0154072404b8012000c02580df0202027a06fc0df18fe10ec63e40df886210cc64c409f8012012c184800100ca0ff4001809f01c61f1408c8c8301be2ee2071c06507fa10c43e28119193a037c5de409f8012012c184800100ca1f2c0048091000201941fe80030862176c0f78ca100ca1f1464e865d0e8a24640cc827318be0cb4487404b800604040018009000213ec032809f023204542ae80e318fe10e402587f881c701941fe8433085a176c5df8c6f03de028422b824509421f9c15680e2822b000403281190f8a0bf40018009000201943e2855d0bba0ff421681150cba129c3f48d950daa1b2426d87a7011a1d7c5e3411598e6367c5e140df8cba023422b8638813f000c2ae80090122016e27d87ac809738c4408400180022f8c00483fd0006012c5f6843b086210dc5f78be917ce016c252809f0b3204542cb409f8222114c22a8167047a2fc202dc19f03fa2f92025c00117c60024001855d000a))) (q (q (ReplayFast.packedGroup 6 0x5344888d5913c21ccc39a89e913ce0a9c2a185bd0ec608ac4db45bd892a167e41e87550869165e2a481c08613043c05640c787160c2205ec0c70179164e31b8710817b02f4012456f81ce02b22b5c53308e514366be86f289c30eb46b886f488bb063422e443786ee10da26fc5b107ad136e0f681630c9e0bf226bc5d503d9129e351870f04161b62252c38902991226148805a86131cbc184446b8d421c3a21bc2a50e3a20ec37944358bc2199a215c37d0e4e08f6421823d1b2d0fb6065884287cf078c16f43d3824606ca1e8cc8f08e50e0e28e8de486bf18dc1754355892a1df2184c61f1b2d0be641f87510abd0bae2f9871085cf131426842d38e32118a167c7351b490ab64a481b912210a9e4f3860513c10a567208222847f0e6c4d242338ba21ae2118c847045f20dc3b1422b828606ca10bc6db04171d4c42441c58d4e1c3a0e0c3990d461c3a0cac7f3109906363a7883e831316cc0ec41858d1e060e41d87530dbd05ee41e874308c5053606581b48253011c0eb41278b52076208fc1d903ae15d400581ee81ef0e7419b83bc816f16a405ac03d03b501a60348d64805b047414a402780960daa004c02d004e00245d18005199607dc05a8cac800b01ac00240b5804e00245d181ff00fa3502055c5b50092076a04fc04303b500b60048ba3005a332c04f81ff1a81027e0048ba3005a332c04f81f71959027e013807d8b522402038c6850529013602385b305860772016c0270baa300c0048ba3165609640f781ed002a002c01686711a82081c1028ced195a0ba4171819506d608ac025c5ff043100b601382590baa07bc0398d2103da00245d18b2b00fa15dc32a8557074a13dc04f8d41009a16a42d38cad1a1e08040168ced05c60eec40a828101ea086c7458d3117ba115c050804b00e1027e01382590baa07bc00581ed00122e8c5958207040a33b465682e30776065405b828080fb009c12c85d503de002c0f6800917462cac03e8d41040e08146768cad05d20b8c08f407d9bfe009a026c00917460ff4202804d0bd901e627084df0a7901c62d087b480af169c21a85ee809b169c68740279a9200245d18057004e02ac6a0807d00e22f7402280431a1e32b40fb82010b42332c67682e505fe300c620804d025234c407f807880e302ac6a08027001600245d180b5199607dc6568049008e16a46878c1700e23484698817f013d01c60048ba300e20414698407180e200245d1805101ee021a038c009174605c40c28c4100e234e207bc5cd0eba1c0c69884570946195c2f540b580122e8c1728dc71806091402680a101ee1be469080b5010e0b3c3ac40b580122e8c0a6800917460bfc0388ced031a34e2055c027001600245d181ff040e08146658ced195a012402380431a1e305c5ee841d0156348402980b518820bbc0f5824504ae300c05080f70df102d60048ba302e2049a055c59900122e8c20e820719da07fc66581830f62300c620804d01ee05c403cc08712ca1d6a02bcd4900122e8c595807917ba015c0558cad00fa35040ff82070822332c67681c11a4102ae0048ba3040a350403ec07d1a4200245d18ee51a1e105c698405780122e8c05580b51a82015c65681f70402332c67682ff029b05d4620405780122e8c59585a903ba076c1c1814d1882015c66581fb19da08ac0bd405780de015a0bdc14d188205b459582ab06d60ebc1758342829b00245d1817b02e233b415d8c16816b00245d180ab00fe00a459581ff040e08146658ced195a0534039806f00d634846208c0302e202842b78c170fa20aec37f81d7043602d20a6c1951bda15d40ee81db055608ac12a836b05d207aa055c009174600a4595814d1a420624601804d01ee021c3ad87590dfe0ab40558d4103fe081c1028ccb19da32b40e0c0730bb637b40cac233056a075a055c009174603dc050804d032a32b40fb8ccb00e602ac6e3419580122e8c01485a903b6086c05c8453032a343c22b8d30832b10ac1eb418980122e8c01481831a8234c41728105199607dc02881fb195a021c67685a90eb607746ca82bd1a963b947378d0e830701b40048ba303fe332c12b81738bb607ba0a6c0091746049e04f8d30823f07740ed82b5016f08ac1b5409f8b7e014c01481050236384203ec0091746102c698407980122e8c05b8cad03ee332c1028d4105ca300c026820119da0bfc620802d1a9201e42d38d0f01fa05d408f82451a62105c04f867f010d01e60048ba305ca300c02682ff1882173c6a480fd02ea047c12281271d3e0b4403e875900f2021a08fc2ff188200245d1817505ca300c07e8dc700e63484601800917460134698840b023d04a600481751745049e6a482e5180601cc690800917460bfc62082451a6203fc205856f0fa6395404f40b780122e8c0948ced016e332c0ff8126825300245d18207024f350411a80e0816f2cac05b823503b639242ba8577055637b412a801503da0864174836a823f15bc08dce03010d02de15a80b6822f018c40540e18b52076a06ec4ab1c4501f602a82ad00fa082c06e40b7847e075a02dc4af0241015e2e785a91d3e07bc0ee876b03b500c62da81dc8013015c00480311aba332a02bc0311996019402d8c170012300c2ed882303de091402b8bdd0072044404b842d086210cc6878d391a8234c40c487c3055a) (ReplayFast.packedGroup 6 0xd7e1cd835e8da7181c369414b87fe052a2c9c39b0b2516b622485ac925f12ac497476d864e1db211ec38b047907161cc81c48f53153c6bf478b87021ea23bac05d0ee90ace1b98d7280e30acc038477187021e2a21cc4390ee11e1603987848beb01242fa4bc5836a25c406a4bc3836606d40518da6977f05040db41c58a9607122d6c5ad08e12ef63a08a0e85b3357c388870d0a5a0b6403a411d890e3894036848080e304740384bbb889203725dcc4150299148e27c85670a452ede00d8e148483010c120477b8d021dea5d1c04917452ece2f2814c8f1b19dc2e7878c97630b942434baf831e024a120c5af0482076a5d5c03d174708dc3c84b59883a0532595c40502992aae06b84829007200c6f94aa983f2000a0b9c07302e529463cd87bc948f0f242404433886617ba51ac5cf0bd5077e02381de93d7161c318411b82361dd24f4c3ff0299279e2bf8630932316cc4c849c7807e00ec26549b789ca0c12003c1cb000d1dbe1c3876e934b050c09c833a93230af40ec49798c2618642c845fd8dd617f429e4971908601043fa42c38956144426541df8586077a34bc6170c221642349c6930d2e16424b2c5470a92291a1f9c5e707e610f2114c5370a6613ca112c22906920892497c513101124a62a489de920333fc5c784051a25221620b8415173d21166828b810846343241cc0eb07ee0bf237fc38d09a105ee2a1817b0dfd20c63dc83ac90570dc4383482196ba328c0ff8c50903b033440947a78e3a1e9a0efc5b303bd20560578813827206c2233c53f05f2119a408c61d08dd202e32387fa901304e4265480582b6069a36bc5dd0dad1fee1d384ec826f04dc3fa47f9819a210a3fbc5510e4a159a3fac38d036508be057822e8fe703340d8467f8f4e19fc11047eb815e06ba3f4c5410ec51f8e10887788faf12cc09047cf83a20c9c2f083bb18c11f2e3d087948f930e046cb47c186fe354a0f5c06b03d51ed62f08d448f6308440f1824a8f5b1a3c36d47a987421c9c1de47a786ea074419382a88f2316bc0ed478b8e66365a3c4c5f11a4d16062c08e7a8f0f150c37a47838bc21982344c6e30d460a2c3d9870e8b7f1a3c21b423f8d1200b2117c37505160c3c0e882a10cfe08a2115c5af03b105363c1883d0f36053411789d3047e27a411589e70b7e26441bc8273134a0844311822103a235ba3c1c22b13ce08bc4e9823f13d216fc16789e50a821d8c6b745bf8456279c11789d30b7e0b3c4f245bf8456279c11789d3037616fa3b6c60706f21a3c378883b107a1c743cd876c8eff118c295855e8edb0744111876b86a20a8a3b3cd610cc11d7e396825a8ebb188c383475b8c6e1c32156c211106a20f43d0879b0eaa092c11181f90cc108ae11f89e9029a264411789d3055a26dc1bd822a855b181c1bc81d1055a20f43cd82290c4702bc6c742ad8d1e37ba11fc22f13a608fc156873313ca1d6c6b7822f13a60ab40a682970e62279c1c089910be20c9c2f081d107763184253c1d90b6616bc1f042ad847e08bc4e98381029a26446cb861d0c46279c6d289e50eb6252415689eb07420ef419c85f103b226dc2f081d119550ab611789d3070208fc6d289e50eb6252407b89c7094e0ab23adc22f13a606ec4888759819a363a253cda513ca152411f822f13a60e046cb861d13ce1344345839906261784253423f845e278411f89e513a61d2e3998da48e8b08a433f82a8847f08bc4e98381029a210c6a9822b0366252402081bb122208fc13889a4847f26dc1c08991048a08fc6cb84d10b5613140ef850903a2328211fc9a50e621c9c4f389eb0c12124431b8549047e0baa383c211044d16fe13e8910855b1dbc4db422f829a08bc156891102da06fc4f28d6f064616fa37fc60b0a861bda37cc38d1b2d18e62a184668b7f264437f86390c061be44f085bf13d20e340d983e1098e1c06224846e8b7f0dc430389e704c627ac1ca83ad0f6e1ee46af88370ec614942a685be8c731c0405788430c711bfe34786fe8e0315a409181b3071a18e64f486391bdd1be637c86ff9aaa27a22b4c3710ad11be62a187630c1618e22b4c5690f720eb41a6834b0db3089c152867f8e3a1e622b4c7970f4a19fa117c56913ca08bc0b6814d132204e46a98d6f03620e3405780cd13d227842a087630c1620f43cd83711ab635ca369c3710eee0d346b9469f875a0d2c152468587f20bf22b4c383045f05344a481bd13ca08bc4f48949071a0cbc42180cd13c202bc0d9899106e215a4397872513ce27ac3048395075a1ee43cb8229045607444db456989a213142b4467f844e0d44152446b8e5e3692117c949037a27940a689910cfe27ac1ca8371045e14942a189e10a9a03344f181b5070a26dc19083ad0f6e357c235422f8cfe27ac1ca83710d0a0e144db8321075a08bc3dc46858cfe27ac1ca8371036a03344f0846710821d5c19783ac8cff0dc412d872913ce0cbc30386390de21a3c4db865d870a08aa31cc371107620f4420871d0f361d5c1d6834d0696089c05781b503620e1409189b70d1e0a920a6c14d1b521294156456f88a215ba30dc51d034d18560f38e328bff186c30a85908be70e542f6c54b08d516fe38786a113c516f635082a7872a1c3a0a6c9d31b5225241be814d122206ec4f282a71b490b4e17586630a560b4c40c42a786fa)) (q (ReplayFast.packedGroup 6 0xa2c054891f1276181c1708ab3195e322c49b415382a609dc054815313fe09ac49086370152356411e8931127618142a185e10d1e1d9c3774153873a0dfc1c7875901ee09c41de81af1a821b9437f86f90fea210c2d584c702a60444262862d06d615fc17185eb088a2cf44a7808513c935066a08d4583a2265a6a0c6bf0c5e32ba3d8c6370f6134e672484768f971f2c1114c2b8d221342414c8290f290e3e0548916850737fc2e48e2c8477164c6c5878681530e3c1c480a91aa63862054c65d015106be7248129035d02a60548c2b0f820d02054c0a90aae1b9c1bf83a109ee283c07a8283047630aa698c5df029932b62d9869a99270dcc5ef423b847606d2615c0a906fe30aa59dccf116761642013c01d0522009a512c65d067d25d64ba8a24981715542764b3b976e008407940499676081c0244bef97ca2fec1028b3a97d70d5c268438f815203d41c747fb8aaa1fea3a2c1d10bc231821f3c79704410e3e5078282815302a450142bf8d1e1bda054c2bf071a354c0548e18849b078c18d8beb07cd02a615f823d057e27fc126830d0dfe1be43fa884301521a2c3018123015e265c4de81d10e8909361c083bd071e0e741cf89ab139a18dc37c823d0c06265c108875b10961e8c3aa824d0202198a117c6f90fea210c3018123045d1d161ba874489af0ddc5ef433986ae354a15fc2bf1b520ce215fc2bf09ad205e09a8c9289af03d414343558f7e071219cc2bf1c310b666b88df8857f280416c82bf04d627fc19c82651ab226ac4f78637092a150c30282d306aa198c07c83491acd0ce619989ab0c6e35644f7835506ee26f2105c20b0db90b6615f89ff06fa0ef41ce826b1356273418d81e317de135c65c42bf93fe0afc16c83391402205c4cb42d981ea0a0c1cf837f07790afe4ff837f132e280416c830d1816273415f865d13790afe4cb8a010c0e0a5c0e88cad129e0a2c07a82e113ee03745dd82be98170ccc40bc76d13790b661bc837f077a0e741cf89cd135618dc371860704220b643ca88170e0e041c3314bbf8712302a52bc38914ad033e1c480cf177d28760e88a1c88c306241158e490bea04a423046f18c0e1bc2690c6070565324e06881b083830dcc37a40f19abe03c429681c08e2f175c38b46f18d1e1bc252bc13918151afe35f8a55143e182452b46bf9926181435f4c93992628721c5c38b06d5343e2d7862899e3007c00c80f299db048c15042a385160a8a078c28b01e1332e1bb878686070d44144830285c3052417040f18dc61a8c0784a3f87220e5451f4c258d6a0f524bac323065225d25b1c3a5184928b62e68590944b28cc19789689053357c2c9426596c628941cc8a2c8097099402546a790760ca441443038606092e0f0824a85c30e6435382e1038932b6597822b15652fbe31b8cf08ccb1d54332404984022fba018c0490061011e34c804689d7194c2754ca98e4e283a653c371044532966af82a6993f0dc41134c9d8f2e089a023c387008e0f8264dc0150016035264cc0390595118623a8537099d0636230818d0c7132560fe8b669927182c529421d843a1bc2265c3d9099519863aa86609923113c06e4c8f9c821bc2328c64d0ca21642645cbbb0c5d321e2d185eb190b15fc31544eb89d6122a641c4491bc10afe2288bf481530afc37f404b8152012a63fc68d100d31f625584cf099a14442364195832a1372259c4b30a7931de6c58c40813f31d404f82c498eb0b142d982c898e7114406a46f786f2089c72086f6808f0b1c2d7804698df1b945dd42d987361e8416c40f1872e357c38980f100e931661d08c5898db08441104c6b873618dc12646678bbe199a634c17305f9317e2eb86ba96c70e5c1cd8a3e96c30e6c5014b5596c22d541018b6298bb14e42654c598e562f8215fc2bf0fe90b4e24a839b0c6e0b4a62ac7f5057e0f8230ac1590c291d6e1cb875a8edf0eec3b7496f86360cc44b745d58baa1952629c55709da13dc3258686989b1cc43b74c4b8ca609a25c1c4031705312624a8462984f024c613803b035d309e01c8092967f0fbc2a98480967b309c5b34b3b96762cf41018b3e988f2b74593820315650036030800c98830e6c2f642b185620daa616ccb916ce080462b4c2b87420ef2613cb5f03f22e7a379c3730de5309635a872098471914390475b8d461d6a078c0f10e191a16328802501de1a12609c3871825308634e83d4983f0e945f0c64517c130763918a0e9837155c6bf4c178c3a365a609c69907c130461f782fc85b30b641254c0f80c2025a606c2110445302e06981b697c3155c27644db8a2612ac72642df8106179410640f186a2091c16f40ef81e203ba0f5c1eb09b501be03781ee827f36443074131826204fc0124365872626aa08ac36506b60452023c2c70592011c0ed46bf8c0e285a166c24105991a1e3598be089d71b9c6e8853d0bae1a1c27586be981301142224bf583662fd40da41159b0a04541b54c0587222732601c04301c12fc61c98bf097eb010406a4bf3836a06cc0208e2097e30e445124bed8af215d435f4a478796291a554caa919852fae1a8824a97d30f642374be781520862155c2ab06d52f8e0a181b697c31ab42c848098a3e2022415c79b10550546021815097bf181424a8d790f0f18143c34bdd87e20bf231fc63f0c8616425e3c553090d) (ReplayFast.packedGroup 6 0x1b445658af505e229840ff8ab6972f116407d84a296671bac37285af046e18c257ac35d1bae370c0cf87d103692b8e1f18af5159607f45714af58bba0f8c0928a6103fe2b8e55b80051a91049601e8061021e049404b819f08792b4e02c896693cf001424147d1846a04440b34669806636da2ecc6290cd235222eac53909910bc637486e70bb20bc435d40ad8fa2365405645b58a72133a2cdc6eb0dce09642ea430994e607fc56440ad96662bc42cd8a9e81371b0c58b804d809a317200ec3fd003a0c2404d80ad0b6a102c2028ae08b6b29941ff8a60815b00741fe8309013602b45318adf082e2bca184c30907fa14d41fc80ab172e17242f8862113cd0fe629d824188e209042374309861200740568a6915ee102c5824309815a007405e42c98dca1b9c39b41dd8f62386448b40bd9bce29942088af2803b00740308535015a14ec241401d807a02b41fe8099003a0f1c2bd858303ba0ff41ae836707f236841648e59013f2bdc57283ff160900761fe803d01320d741b3801d0b6a2e8c018401d87fa00f404b8ad3003a0264056835d06ce07241fc828f033e0c2405e809f03ad0c2601e83fd0a760da404b830915a700f41fe83670a72072401281210b6b0ff401e8097015a0fe4055827b0be216d45178af3081a2c12517c41f080e2bda2dacaf51622102458143f987f216d457a83ff160516d6209840115e50fe656f8ae1080e2b8a056c3fd06d214ec1b3853903920f241fc85b5145e00f415a806715a62eac088810f08e602b404d80251b66048672f828f02412e8e26082c895a728b456945b587f228b41fe85b515a72b9404d853b1746367c23945b587f2108c2128dc50b6a1b2c3618ad3195a2c2a2dac53507920724375853b0b6a1c5c5864dc58dd21b9c5718d5d1b8a2bb26aec6cb0d862b2c6568aea8c1f17dc32c860e945f28b42f28a6887f30f2437586e9039235742c883f91aba28bc20a8419083a0ff453281c907920da41b38539007a0ad40ed8b031cbe0a3c0908025017a15ba164c28f033e0b226aeca2f082a10741e783fd0b6629946d98b0b007a019c04c819f18eb1b445684a2f945a3574534803d1b9e16bc2d98b23163e0ff40338099079e14ec1ae836306ce2c14237841308aa2c4472f828f033e01ec5508305153a31d456a8b2505ae0a7c5174dcf945a357453483fd00ce00f415a83c906d214ec1b385390392076c58284131622397c1478121004a02f41844a2d839216a45164d5d882e2c124dbc823136e1e12563c02f05d92b1637586e90792357255ecdcf157a32b45628dd10d862b1a6e8c6e90dce37126e7c3c90dd614ec29a81c90d922b1c38b85b30d9e2b1262fc6e90dce317a2cdc4030b35372e6568a6e9b8b175c27286b89b872bac3678ae29b7f10745704cad8dd21b9415e8cac945b1bac37483c9145936f602182351b7304347104adb8dd614ec29a8aed15be0f2438b4ad38d862b4c2608ada9b6f116c6f94db39b662b8c20a8b029b67106420f8ae09b5b2c343658ad09b472b743658b349b433684204841515bd3686579840315c124f629c893c9b3310c40a64d1d8ac61b02569c6cb0d922b4a5cbc6eb0dd207241e385b50b2124f62d984c8900711542ce8803095124d61c08d98926724d449e860b126524d630486071269103e5cb840f1a3a102c692440f881e108468c4b97972e2e4c2038b8a985b30b40fd81f516bd367e11a80aa980708d460145c78b8e383250eca1d147136766ce8b5d16de07d45b24d9d9b3a08040fd8c509b3b318c0fb8cb69b3733bc65781f5199911a61c084689b331ccc26842e185160b82379cdf70de5364e1c08731182d36460e880029b130c8c3304d4f8dc608443d9859297df353c17e404980922fba6bcc1d703b2002c2ba8e9e9933044464c468987321a22130c2bb04c135d62bd85ee972b0e6c43b4b7b96f610545ca4d738a1224fa6b8c3710cc135be2a4854713f935962a4891c9ac314d429d848689e3154c278448b8a62122a6aec5db0b21353e5e383e890631bd441b83951061352e2a482a6801f007400780d48ddf06fc37744438a3e110a6a4c5350a7612025f1c38517c5350620e8cfc996b04c40d94c8b8b5e18c23dfc7bf120d31562d285a9058d31161c38c548d270e1c34983e093d715e44f541f383e613ba520c50714812d6e4ca89fb0c1627b2064c0c90049279e224846f1dca12020f5c57513cd0466035855703d604641d28720856b019c01e809685570ad41554b5596b6313c62281f9040a2d52627cb5b040e07f45aa4c4596ae07fc6224b5b96b6313c0fa820116a9313e65a81f716d92d6e6308c4f03f62d6a522c5410a7e27ca49bc37106e622fa493c48d08cd24862a0853f148921a62f286de905303340da47cb911a21cc31c88a48f7f18e448d47b18ab2386447a81bd121d122e29b848a8ecf142436e417b8c160de40bd46ef837621a2333c48f0ccd19861ca87bf0bd9193e414870685c70e545014153937a0e3c13b89ff02a60e04132c9970eda28020a9c1530aae15cc325864f13fe225444c89970eda30ac500415382a626f2117c6611095054e50180a902a609dc48b415382a627fc117875904e209944cb89ab139a27bc0e883750f62084430487ca845f054c4ff80a9124e02a411787c1120508be054830f123e07441bf81af045e))))) (q (q (q (ReplayFast.packedGroup 6 0x10fa04cc5eb087902362c1858d0e2a1ae203ec85709262232039c6450901013e37385511af500e601c8c08809b0ba411c40438aea15fc316403d8b9e169c3ef8dc6806b013c08d403186f2181c2a086f4803b00740188d9f17c500ce29a8d1c803b00f400e817300e6071a00ec035007a28b401980ad003a010c5728abf005e167422a8df30f8e1c0c02681fb15aa1b9437384a10946156432b8b2707761cf2026c03d145a00cc05683f901fe041454a8dbd1505010e01e803303fe081c55e8ab4806b00f451683f9006a00cc03b803d145a010c222803d00660fe41038b3315ae32b409f4043807a28b401983f90a762ccc58f81ff158205cc2ed80730f8a095c5f7403d87f2010c01e8b3315f100f60218adf007a2bdc2cc80ad006601dc22083bf07f2007429d85350dca11545638a4f11ae1f0c10381ff159a2ae465689e715fa2bec2fb85b918fd00f6019804315be00bc05683f9003a07242d4803d15f2167422a8df30f8e203403e821b011a2bec02686571bfd023632d822c80fb010c56f80ad007a2be422a8033005e00742ce8df30f8616a41df86eb0dd2072409380e1002616442e7823315722bf40fd82bd1599013637586e90b921644473866f160100f60218a2d07f2176433a8b00806700cc0218a2d14c602dc10d8adf0b5202b41fc801d0dd614ec29a86e703922ccc0a88af914fe167422a86690f8e203401e86570cb62adc57d403d8dd61ba41168afb0b9219c44738590806702b4021801d00662b7c5318af701f62be422a865f007a29fc04687c70e06041c251403d807a0fe43e8403387f200cc04c804d166629aa026c0b907920fe437481c9009a048436786c916522cc42ec807d0bae17fa090c3c90dd614ec29a81c916262c5c2d786c30e2e2c6205cc01d1b31026601983f9006b2ccc58f40338792007437586e90a72072401a80b900662c842e985910b6636642644033803a00cc5748d9903921ba437583c90ba616442d98dc2806700f41b183670066208c04c8120838f1f14092c2571ac10266033843100f6026472f819f060904860e48033127a2b12019c0ad08aa197c01e801d02422b0c0928b1500662c5405683f90a6a158c2ae89310202041c54c8dbd150d00ce07a8111150e00cc2ae8802824b019c218809903fa067c56c412183921ba437583c90ba604842c840b9806a0f2437586e9039229a453685d30b2216cc04dca6f0d861b3c5388dd114cd00d6056801d0bee196c01a8a6914c216542dc84550136296404687c30f8e2034381860d0172296c0928a5d04ae05ca092ca61077e071c0fe880714be1a346e540b98cb62e5a04dc63507f236f46b040358c6a00d42ba809b00ce14ec15a83e9021e2f1a04dc0350b6614e421884c8806b02e401e81db046a010c0e48125007a076c10d853507920724375853b0e2e165403380ad08aa183c4078db5011a0bb454480350d92026c53b826188620a3a05cc03d015a196c2fb801d15ca167422a812103b6054410d80b915050486033803d07920da41b38539039216cc2ea843102420ad401281110add08ce2db85c90b96173c57d8aff157217dc34081c7100d052e0318bae827f2ca43618dd1001104966ae8ada815b010c5798a2d160a01640218af3145a2c141e486eb0a7614d40e485b30e2e32b46d6407d8dd61b94645405996161b0c3678b0d1ba22c0a021c3f905e2010c02c8b0507c601f45858b33015a16d409482bb18e902b610d82f1008601645828599003a2c1c0568b090bee196411a8a8108b602e609f8668815b010c0568235150102b60218b0704360bc402c8b050b320f8c00e853b0a6a00cc22d86690f8e279c3b28abb03fe07f45328ad1024a2a4c05080f9017101f62cc801d0a7614d42d98b3302a22c1c540845b0cd21f1c40680ad0436183c58489e7157607fc0fe807c815b16cc0ed8991007a2b441038a6480fb29946eb8ad080b30f8c6a480430b5237fc3378b0e80872a4403e8a9105e2016422a845700860fe41f1801d0a7614d4599867313ce2c7c5428ac1046a05446de81fd1c9216cc54b8ad7057602b4569404387f20f8c29d85350bb2010c542405995220bc41fc80590466176458f859d003a166c55f87d31b7a052c541423380b20fe41f1801d0466293421e8441007a1f4c030810f0a3e024a119ca9100b2166c1fc85d907c614ec29a865f158207fc0fe8a6b15ae0494241405980b22a441fc83e30a7614d44f38233061209846de8a7903fe07f452c812514f509865468a7503fa08d454782611c910c261f1853b0a6a2aaa119c3e30a7614d45418043808608d46dc848280b3195c54882f107c6007429d853501f619cc4f38059163e2afc2ce814b9b1a19a202cc5350a760f8c54889e705e2016404687c30f9a007437486e71592171c269814b0466368a0a5c3e31536049418440fb87f22cca02cc05901f6052a3e8c2350fa235b40eb45d98dd61b9468742f187f20f8c37586e505e22b942d48a7d0bb22b9a53ec2f115ca2b841f186eb0a7614d43738a7d0cae196c5748ab78b92195412fc25f090529f653e8a9187c6352253ec2f115ca16a457083f90dd61ba40e485c90b222a4453e84590ce2239a548c2f118062b923e9c3e30a76389a178cae107f200745718a9115a61f4c3818b3315ce197c6ae8aed172e29f40a885b315d6) (q (ReplayFast.packedGroup 6 0x6c1e583c7021636ba010c0731132125c44f4013800e0f2c12e804f0b06006c0108bef04e603ca003c073113200dc00382670bee0ad2003c0370b0615ec2f785890af6001c318850d0c59001e03e803707920f1c68a8d011a4e100c046857b0046006c009802104e2001c0ed8aa8811b23644598013004203545ec885a80fb048401b804f0c06023407d80e100fa178c44f40fb8e6219f2046c121006e006c009813f01fe09f404b85b280fb00dc011801b00260084046827d04e60354003807c811b02342d980e19166236430488de811b0f1c67f801300420234001822d116e116c07d408d8af6004c0ed40378af6004c119803703b6000a01bc5890af6099c31680370df200dc1e483c7024211041338233009e004c0108727011a038467f8d29045a22f446088b70c6e116c4568bd705fa03b406a422d8026008410f80fb81f62f5a070c1210b1215ec133862d0466013c1dd80e1040638aa070c08d04ce22f410f83c7079204842208233002600841dd80e101f7044406a40e184062f42046c3c70b1215ec133862d0466048469383c9087a08b46bd83bb19b61b2c07d8008806f0f1c1e48121087a16242bd82670c5a08cc1fe822d0046006c1e5813f01c234546808d270b420b9c697851f0a2212dc01b808d0f86059400487cd0eea30e2173c6d10776336a070c5890af618b407042af8c120d7a090c267024108ce0398899009e0f241e58481167e0bf42ab823301da21dc4558891055e143463b87ca855f2234248889e84cf09f4119c013004203546c7422d809e0f246a440ff91b222cc30588e0813310242118b7680e703fc027c09900e62264167804f1105041e6c58638809f01cc44c804f1156041c039889904ce35ec11986ed013218d42c4857b072a08b442b84a504ba159c4398631111a1f2c337860b106a138c58f8b291abe1b0c3864107820e219a133c0730a9e2262119c0731132379404c88a5071a1cbc17381b2820f01cc1c18898815b043c000407d802615ec0ed8003078e01f410f88b708b632ec0fc8cfe80fb2f2c0fc8bd680e708cc0568107055e18d4039807d0dde099a157c25f02720bc2133c549078e0f3442e88590a7e0e5438881bd109a21443a8855f09f6046c404885a820f1f042db80ad820e02b42dc410784fa0262056c233015a35542cc40ad8132192403e80730a9218d4133884d0ea2157c08384fb0159099e5ca8710820f157c083814c80fb01f403985490466026431a864910ee0e6c3888847106e099c2dc850d094a1f2a133c09904ce01f4246814d07920f1c04886710881099e119888c80fb08cc03e4073813201cc455425f878e0f3409c84ce84732e0411c8b8a84670f2c1e3846f01321884301823300e622ac452825f108e20dc2a086f506f221ca12fc549013218d4388839b0c9221da11cc403173d038609f8d328133038404c41918dfe13143fa40e18dce064204cc89f0b06162432a83c90796038411c80990c6a2264455849d0a920f1c1e58471015e11bc30185d504be21cc40c879705d60d341a3822684bf0f2c1e3846f0c06198a11cc239013109761e583c7086108e61e583c70862215a109c5b7113102662c185890caa0f241e5809901c3153c12f40998242038444c85830b12195404c823904e222641e483c7029a0ba42dc409981c2167444c85890b06195404c83c90e6e346469685bb04ce34dc12e821284cf0f2468c82450b060f2c2c686b90d76134c2a984e905a20f942418c3b0fb2099c02e86fd03ca3312109cb0f0b3213ec2bd83cb0b1a1b0c3658d3519be1a6c25b82af0a8a084c2ec855e81c3167444c85f701c21cdc1e483c71a0a34642018d2c8bef125c24688e68bd32214422459d813216742c4857b071a0fb43fa862d098a0f822cec5830b1219542f4854f113200841c68bf504d616722f4c5830b1219541e483cb04bd04fe09f88a48bb31ffc41b87ca8bab0f2c1e380d308e117261e683c7101116762ce88828243160c2bd85ea8133026409042398472218424988e68473124411c45b990ce06f444145b790ce06ec42b45b387920f1c2d98901080616d62088b788b670f241e38cf3016e344a2d4c743100116760df88568b33150429f88ec8b2b1d8c28482f880e70f241e5855700e5143639886f90c3e364c1c6802104fa2f12271c57b0b1a197434d44a38dfe19e41f044a1871a1be460b861f178910c60668470881b03345f144018e4e054a1fcc7310c3e1f221f1c5e119cd0c261c6869a85e315ec2c6865d0fea1a6a176c38d036d0ba60488440857b0dcc28642bb851a0ccc1ce8300856b236424888de8473127442e42359ba6157a056c3c9078e02b2119c3cb078e2042116c1b91105071e07c80fd166d040e5a08103175904fe09f88e70c1622f209fc6050c0e22da090c11b0299041e1e481070242100420c84131a25046e08d813f020e048209fc11b0826106420083fd0b0615ec1e485ef1a2504861e483c7024233dc20f8cf2824310342038cfe82370ff42c1857b0792046c09085ef1a3504861e4811b078e33d420a8d1082370ff42c1857b0bde046a085c10b17dd046e1e3811b19fa100c691411b88120ffc683410787fa160c6ba41058aaa14f204cc57b0b060f241e3809881ff153c52340fb89c60232070c3fd0173160c2bd85e8816f10745c140ad8122) (ReplayFast.packedGroup 6 0x90a17ac6a10bda141410540a185f60bd41b5405580aa0284354442d8b0e18b220ac4ad09090636305818c881315043478df70ec5060e194868f03060faa1b0c38d07c10b862a485bc816f105405b42b586220b820a5c723056900ee01d814a853b0e9c14e40b1873a02c208ac3610229101e00e8aae88070074558434b803a2aca126c39704990c0e1a5830283370e140cd43eb86ea1bc208bc585022d0aae00e82aa86d30c34627411b874a046a08ac36902290f962aa805787020e8402b43cd8956144412f40578e4e015c02743cb8e46305a119c72504650f2671b8852878f07340e786e707420daa1c5c6e507150ec61d883b307021b946c243b187021b940e681cf06d6226c00882710742229c1d0839d06cf162c2c286550afa072c2c781c90d7617ac1b386a31966333c0fc8d4686cf230c31b87b48023214c1b3801101ea0c221b3c011112a0e040dd8d5310c50c561c684a285af0b5c4648315118d084e1f7821286c714546f24011871a354c00887331c6d00461c68d531c6e0e3416580f50b16161400f8d8f073e0e8411e801119e219543d48bc4861f36a471b40118e5e0042184c87f10a606fc44a430586ae07340e483050196090a182c58b0afa0fb46ac862885ff0cb433042f18a3a158a173c2e7117e22ec30288b485d316142be85ea85cf0b9c479860911d10b9e305860711c90b6e41e88410f361d5c64f834d0759071e45081038c0e21ba063c1c702050046008801f018e305c06a42d7861e0c7c46642cb8dca0e346c242c78cf22f82162c39d06fe361215ac611056a13b42998d9706b6139a15ac3571b2d03ee07d8dcc853b191c390429b8aa60fbc723428f86de362213fc5eb16a9015e02b84f684cf1ac4355803484bf0fbc278425d8aaa15c2119c55109ee015c276422d8d1e0c8c379422582222d52045c08f01160092109c7e11c9d028e204849f1c0a259a020c0a30082001a0edc69918fa304a02bc5d11b2e17e402b419d8bf2174c01a40698aae113c3258486800f001c034419b800e32d20a7c0070d2504fe0038c2a8263001c0984125800e1942090c0070c7d046e0038c5281df001c0774117800e1a1208ac007022903ee00386868193001c5e140bd800e1a5a04fc00712f1026e0038da6812f001c3484057800e1c1201ac0070b2100960038024805f00bc2028034807f102440d8ad2807b00fc033842d07d22eec1eb4033806600f408d801d012e015c5534097803a080c0fe8aa480f7317c2794057840607e455a403d80ae00f202cc9f306f2264a01ec01d155a00cc56a803d040229a201ec033007a016463d84d9022e00fc04f814c80b300745568ad503ea2afa01ec35d007a063c0d9403d8a6a05340198b05003a2ab456a835d06ce00f457280591622158c0d2855d098e0b1c591829d137901660198535029a00f4572803f003a2ab456a853b06ba0d9c0cd82c5153a0a6c02c8483021e303a02ccaa115aa0d8c1b3807b164a0c1416b89b2807b2a84582801d155a2b541ae836306ce0f3c209809f162201ec0cd8b25060a0b1454e82d7053626ca019c14d007a015c08d80c9003a00cc5568abf00b203ec0fb8a6880b30eec582853b0a6a1b943738b11082610845178ae514d2019c01f8563012d00ce01e8059077600ca02cc0c901f60164260809b08461054530409b9b7e299202cc0bd0136108c02c40fb8a7614d41d88486812f1cf404b827f0cf2044407d40c9877619cc064411b807a046c339859a813f368404f411b9a92045e092817281f711cc29c8d7680bf1a6c264405d8846053202bcc97007b017401e805718b9017602b814f023629ca02bc13f164e048407d801d156614d429c85a705aa017402b85cf159207dc539819d033e148a02ec00702422c0409f8b2701f6169c16a8b350b8600f454f801d15661bac37485350a722c7427784d503b6017446d87d50b2239442e78ac903ee017c539803f022e2a8c16d856c83b72c740908b01080e2c3a02ec5c707d62b2402e82ff1545053e07d81210a7614d41d88482827f04845808b0f08120532090c01d156614ec0908b2703f208145648a7318f61e142ed814f178d048601e85390b9a3964267853900ae133207dcadd003a2acc07d820114e5025601d8063031e025207fc5750d7103ee00e8c4701fe2b7400e8ab3024232643c680fa81ff2b7400e8ab301fe04860fa8ac881ff2c3c1b1836718f603fc5938409083e10545808b1d15e206744db40ff8a7614d45d8403d803a2acc07f8add188e08040fa8a731592019401d82cb0f1a3264147803d01f62c745788413161d03fe003801d15661bac37480ff14e608140fb8b271592072c2e785910b4e046e5788b0f0217105c0a640ff8a7614d46f8827e81f72cbc587801d15660da429d835d08e62a2c1218459043e2852079c6e7019a1fcc224855701c312f46d740c98dca1b9c39c40bf83a2089205cc007017e0322039c007018a1f6a003c65d000e15ec2c68d530612097a003c0731132001c2dc4023908618c2003c00704ee1f0401140b186663702046c5490b2501f611a8596809f1c9c2b94037967a07dc1028cc8804701cc10940218736353a00dc54100271d8c27f82f8800f004c2e48073113216dc3ac800680270534009801b017200842d9401b8236006c01180b10c75008e003804f0b06))) (q (q (ReplayFast.packedGroup 6 0xc3c1e488dd0f821974435836711960ca40c888ef0d1e0efc1e080850bca10a41d786de8323363c3998771032211b468443c9861e0f943c787c10cba0f240a68503078a0f0435084dd0fde219443d882506521eb21e4cd8f0f1e0efc45187330ee2064423683c91a110c160c8830487cb15342a5888e860b153c18243c98a0605321e3c6e3078a0f041e1854b0d421fc21d8c44b00690ebe3a6882c87170efc1e1854308ba18e2187c18511010c163998564830b0e0c1a58185060a21b41ca854d071621aa182c185115215341a5850b060906160c2830f111506160c284fb1bc906161d886ed06960ebc2ef8d5903090ec63fb88a2830b21c4451865d10f60fac1918184875f098c44e430f861e37921c5c50303290d9e281850b10d50c3e187836711510af6347839305790c3e131830f11390da634783230a860af21b3c50f09f60c16182888e86971e3c0a64301877e0f0c180430f8f1e0efc1e18887091e0c3c18088a2861f1e3c443838d091e0efc1e085df061e109c3a685df103e20b4333860306c21a2c19686de861f142c184cd5310c90c061b9854306010c161ca8195878a0f0435085ed0a960652180c60508ba1e1a174c6390c160b9e41e874308c907361c681cc85af0fbc7328b3e80cf030c068806700490b3604881a285970dec70542a98aae308a13fcc130d320b32133cce9173e07ec6644249849234342028d1e849310742088cfa83970f6428f81391012072c66084af095a027c061808b0bce1112121c371075908c62a082310b2d030601280c10369015e2a78e788023004402b423380220f92020c011008103ee00880fa81170044045419d802206720e7c01104cd0736008823280e7004403940b9802202e2003c011000d066e008819a829f00440a7413f802204fa098c01102610496008812482430044090411b8022046a077c01101dd032600880c8817b004405e409f8022027a04dc0110135025e0088096806b004401a4025802200920e5cbe90a6e132a0e4c39b1ad1063e33d86770df1017e0e882a8807b08446354023908a17a4696841d17250066066816880230064008858b0afa072c011805f0222063c01e83b104ee0ee41d9862b02d20b9c2038d84807b0064011801100be044401e88430022017c08780190502092439c8022807b00440e681cf060a0e2c39c8011021e00f20c7c01100be0444087802300320eec421803d0e71017e01180190022063c1dd805f01da071e2528280831f16142be81cb039209fa01ec6e7049200f40e38280807b00441d9803c80bf0064011818f00bd07de1a28b54831f072c0e482e916aa0eec008810d01960a04124873905961fd41d189a4807b0c141404023803200442c2857d0396072401e81110045017e0898010807b017c6ac803c80bf004401e80190b1615f402f83ed0c51040e6168cb918ce07dc5ba405f848600f600c80110b0a15f401e810f022217ac02f81030b1615f40b488430c55040e2c5857d0c5a0b5a02fc1c900020d2c1748cab17760724001858b0afa18b4657830f0cbe239201ec0190b0a15f40e581c9004717ac01b40198022072c13a827b06ce006401e802302220c2437c886f10ea040c10888a11112182c14a81f71999008e1b380110226006401e802306ce004413e805f0ce2063a16bc2d703f234b45ed83af1a850b5e0e583c6858b07d4664418f8396073c0da81b106ae0e141b482c505ae0c040c7837d864e258a1b4c1b5070a383c0d842c583960724130cce9197207e4633405f8b0a15f417e84330cf9008e008827b0b1615f4011403d86ce00442c2857d089203340b484710cda0c246b0803d05f9006600883670ce60b1400c82fd022206c413081b5070a35842be8585007a210c072858f00bd0b1600883670cf6072c0e4836916aa044c06680af002209f416287f502720df2162c01104fa09ec13a83c9126e21bc4508889058a182c16d43c9918a22bc46a88cf04220de43058e430c710df633c8c4506890d9e1b38011021a043c0e4830902d20df4187888886fb0044086810f061205a41b3827b03960df41e3cccd198a2f3c1d7c21f08b222d21bec011021a043c184816906ce07dc59c8b93174a116444443678cf619e41b38011021a043c13d8275039607241b48169108624dc450887505b20b121b3c01104fa21fa14ac3790c72182c14a430f80062f2422c8cae8613072c0e486790cee00de01b8b3d18ae07fc65542c5911218e44374249839607341d38c4a838f0e246c241038396072459e8b67168619c41248ba6803f191460d4011803e00440818279038e0ee41d986791b0a14ec0198be917e9071e008810304e621d442980110206163c2be858b04e6161459d81cb038e04046628b0f03c60b1443e41c786fe072c0e48bf917ee2a6c0fa8d85075e2ff2081c30907060f22008c89b0206004445041038206071c1878852850f20ec420871d0eae1a7a0e3c287020700442be858b02060df431583b9076a072c0e481c71b35040e08183671b0a0f1c43a88a70862100a081c0110afa162c135862b06ce072c6c284310206101a218c3bb08610d9e1cf83a1073a0ecc1b388a6886316142be81cb15920d2c0fc85eb164d100e2c5858503961c2432a86371b0a100c56c81f51585101e2038ad703ea2b0217dc3230579090e0e681c90712) (ReplayFast.packedGroup 6 0x1d04322865d067e26d42258cdd159e1a3c1458377106a10dc03a871302de091c16e445d93aa277422e89db0c0a12943178a2519dd117632285c51a4a20e466f84e5067e0bf4073819a847f058c3d8894710860fb44d189d513be02bc05d898f0a1214fc01a872313b6182411f855f0a56118c3f287190f3e2064383866306ea18d44da8839033508fe3ff88010e321d5423186630cce111c31a8b3f13a500d61f686f90dfe16ac01a81e3852618b201ac5c50d5600d20b1c7b102c614fc4ea41638e1215640b1873b0d820f644b6807d09f6141c4b984ab1c9e0ea41c688430fea0644149823f06d6129406f41638aa60f644b0896d00fa13ec2838973079a12ac0b181e319890f664e281f38a1201f62a4807c833b38bc0ce416382c607ca149c6eb1921073e1f7855318221f840e7425f82ae097a130c39d052507a60f48260860f1b9406e41058dce0412162c55516c50466002811884c31adc183425d84c209740fe820318ad099e13383d916ea07fc65c425d858a32aa071c57501c5073e2fe8654806b052c0e780350c82097212fc51904bd1096212841916f1116e2aa880a889f15645de42e78aaa0b9a1c4c09705b106ce1c481b283b705842aa81da889726d43b189dc82bf05840af8024885b142447a4301885a24ba161c2c31c760c02216c4df09b5104635b86af176d0f662088266856300741584249920202dc2da8cf28473092411c415782b6055a16bc51105ad0936351824c818303046d4826b0f610c3e29f85590dda1cdc373836b0512197431d8943024616fa0abc1570049030632e80c1085a24246ac891307b2242c227830f09222462187cd59122614fc187842b1aca247448c88f5011a142411a430f9ab2244c29f891b1232112c3b186050a5620f43a1830f08c5113e13c83d88897246c2ca88f48693055c09581a4818319740dd83d91ab2156421689411296124c060895307f210ac70e8955046318dc0468665109503066ac81bb129614fc4a183890ab21d8c41e87430956387c0678d57018202bc11889550dce09e42aa8e1d0a7a111c1a442318a7e1d8c41f8751106a357c2498549073608c42af870f128a13ec1fb869d02c213d2216c7c107b1022e28c8025011620121ecc3891aa61ec2182c4330f820c12016cbf5014a0dac038802d06c215e4216430581de10cc1828731122a0f646d289f6860b03bc219891508960c141ec80a888971ccc1ec89f6886703bc48a89d7037210ca21ec1e7191910ce6aa894c880f15e430040ef880e03bc28e8de5080f101c4fb89d7037e2452218ce410eed10a60688d8e884f1a740ca441d8e56202a208c2071929101e3e080ef93f6253448a81b901dd0a4e3748292830b0e544fe4055830a01521f2c1850e910d263028c48868f18dc30284950efa198c1a483471acd03be1f289d7059e0f9407784058c761e3c019854f089212e46f240ef87ca153c31989e313f2177c48a89ed0cba135c4dd40e581ca12bc077403980720354710892c880714241fdc32908110f961f289f687e7048c31d43e5922a0f660dd894c878f02145b642fb8d1e0bea069c6271b0211240698bbf098e11d21e2c3a50d6a06521e1c09707f50f063918beb17c10efe1d286ad0e41052e31e814a85cf1ad414e41958aae0b9a0c2c18503290a6e255829b0892132c0208de0875f172c1c5c3670bd5034606180d100490d9e2d285a306c10ba61fb84f0830b0ba44518d55030a1424432430f815e355a16bc70f0e221a7431a82d6839308440e44185832a0614174c2e9061e0f04432430f86ce1fcc187436782722192174c2e9075d0c06255830085d306ec42a87590a820efc1e18d8f015e032c1744185871606140ca83c71146210c05785490dc60efc1e18865037621543ac888b0a7e0f14398889d09220d9a1e2c843015e1fd41df83c507861bfc37c84c70c062bbc20143c7871606541e388808793037441c845101350f1e0de886487173554451430997761124374803317d2027c28883d907e506160c2819485b30bb463e836083b71ad41c58b628323050c0ed82ec830b06440c288a305b20c2411988a8861322040de838d06110e2e23c84f88603144426642d98322223a0c2c88f115206540c285550dce215418084ab0a7a0b6444e8bbb0c8a114441c809b061f150425281b1015e0f2216cc8810dce0b645dd888a860321543ac888b061e09f444e8605071612944384185832a061444087c103762192173c4f70e4219143a042d989220c020c2c185037e225a0dbc2d90c7106460c883c707ca355445181390f8206dc42a8547080a0efc1e181bf11a2124c2af84670ffe22c438c83890fd6117a0dbc7c10272228c202818510be238c0c288d3036e0b9c3058da911710b9e1df83c305ce07020dbc185015e02cc0db838911710f961e38191030a355440983e5080a23ac29f88f0880b06142a0854311c5100e29787dd08c905660aa815900e50f9645180af01960f261df83c305d321c4174888a878f064440e819107831f040ca8855037e22020c8c865032a06441d7c1bd110106462a383bf07860ebc3ac888b0a7e363c057819111520c3c1b3c3670abd0ebe0dd885486cf16a422f434f8aae0042187c185112e124462c889c832b061444b4191878e0d3c0ca4185830a22040c8875f115106462a6878f077e)) (q (ReplayFast.packedGroup 6 0x277c1368bbd07aa194c06b898f10861a740a68609015e177c23e882d0db9012e0088035039e08c44e2831d0a1214fc02583d90abe277c2a2829d183a197434e89dd081226d2025c011091a012c4e94231938a14fc3fe87ff1abe1c6441b859713be155411889db09220b044ee884307da02bc4c7860908c6111c07684ea8463116c391826f046227720e7c1bd055e00d400885590a120ae40e78190857314fc2ac81cf13b61d0424882b91252157a157c1bd055d0b1667682ec855f1ffc01a82af0cae20dc0088559058206444ee42c18c720ba2157c035002209d44ed42318c72263a0c8cc2504da06420edc65301ad073e13a801081af03b460840598c1210d2025c0ed0c92304201ec555083900d61388010804f124423340118022032401a803d046609f400889a713e227cc252899300b2181c018883d0f361d72008c035007a004411980c105ae009c49f895304220de43058c5902c200c441e879b0c46089a013c1bb120e10b448d83790c1631640258918802300f401a8011004e08cc4d7402784fa26b424884ab0cba12946c78105133e2624057844701ad004601e8555006a0044013853f006a09f44a989510c0a19742528d8f128624fc057868f04221bda0bdc6670299035e347817a804f00f401a82330cba00d401384a304fa28144e084a505b2266c1ba804b8c46124423e879d0e0d009e01a803d004e197413e853f01ae12443028509094a012c31c819b907e058e311847c80972634025898a81af273c4df804b863a0a2c34783f3086d009e162837f07421b9c25280270956363c08281db00e500f602580d7007a269a06bc04b13e900f6025803d0193244c0dd894a81271fa434787a7107500f602584af13e20234423884b106e1e8c04983ed132600f406b823103360b02049c9f113e600c425289928097012c4d8804b05ae024c02589ad01920fb44c48609108602bc24885490a7e10542af87ff0e32118c22383068193012c04989ad092215244d784a513121054233404b819225542a480c90126012c060893f055e05862ac8e1d1231012e025884301761fd437280930a7e058c23c816082c713ec283814d013603ac0e741618fea1b9416e40c98126058c0dd891d006a0ef40498a0707da26743048843015e124423a847d103e058431a80c888fb14fc3a8874f0efd0ef65038a09094a267424f8211107a1e6c311877682c715240dd809302c6030448c82af120d058e0b185490a7e0fb41de8491011a18dc425884d0eaa1d440b08d730abd0ef60b187f50dca024c29f83bd08f312340a680c90a22037423e81ce877b11e416ec39b0a920b720b1c1bb0126012c06089191236058c483404b8a9214fc0258491011a18dc425884d0eaa1d440b0839d8abe12946b9404b812628141cd85490dc600d41bf85590e6e11e4252862f13321204108860b06f2119c41a8b2d165e12346af8075029a165c3888289139e18d41ce804b06d50abe24882ae82c7124431b81628127024c25782d7928206ec4844093806a0b5c39884af09420e24421404d90861cc425080a5002a25c437c83810dca0e741de80930cee013401b44af84fa00d216bc03504fa0b5a256c65d12d50b5e16b84ad12a624fc3f188f48097154c1f7804b18210b5e0dd84ad006a09f448e842d1aca246c48387bf0736119c41a848d1abe0b5a11ac549046a1c2a256c03504ee030216bc2d70299012e0258d5117cd128e2848952893f282431c899c8903281431c899888f314244a844758a122552236c5070a12252222fc6050c12257216cc6050c12266a04bc6e501ba114414983f507ee025c16c44158a1225021cbc4910926241201ac03508be06f44a5438786e20dcc50c42c193e2125c4f0429b8a220a6a13fc38704fd00d62298034833b16040ce42b185820ac20edc53703b50b2e1ce82ca85b71ba420a423f86e20b6a109c393134d066e28881ce806b00d4246814d08be06f401a855b04261ec44a08953047e0e4c4aa819b0c6a1c4442388370fd2091e32e89428337304441c80e7033612941cb4213806a124422f81bd048e25420e7cc11039e1744109446587260e544d8445f93aa00d422f848d0299117e01a855d08be251c4ee84ab0a22197472789b50d3a0fea22fc45f048f1ec40f1c38d0526091c064c38d107203240f1445f806a11764ea849113b5070630281c085b3026c16c43c9871a0f164218bf50713029c18342478c8604fc04b866b06c1078e14986e505fa0f241fa838883231cfc37c86ff0b56078a0b0c6090cc500d60b081bd0f62252c4a0803512a608fc4aa81910a9218e40db8467106a1b34652423f92a615641e28945063206dc0c8c4a5127d00d64a087f507da24fc01a89550a921b941c98247109e1d5c22583230322250a01ac941047e25141f6893f04220dc442180af129600d418c8723089625443dc86091939112e1b88df8872f24fc4a18323036f0dcc0db416386f21df20b0c55902c61ec40b083c51252251c4ea89dd0a12119c174c4a5131d05860b187b10dca210c3fa80bb047e24a40b089a313aa277c29f839b05bb157c3fe8d5f048d058627d84ab0136058417442478e2218d41e4423f87da210c1c686e50aa60e9435a8b63004e01cc1fb81611d21058e0b189df0ab21ec411f8947124227144d189dd072e0c7428486e108ba) (ReplayFast.packedGroup 6 0x534317895105b2123c2ef878882f705ec4a34107820e17b20bdc17b129e076c4a5846b1bca098c4a984fb0a8625542a6865d08661a84116894283b7252c0bd827b02f6076c4a741df8c16077c31c41db83b609d44a041df905620f20edc1db1bca13ec32e854304c608541198957045a15340ef42338ee606da0edc263042a11ac4ae84ad06e20c8c33081da842b11ac4af8987065a06da0bdc94f02f6251c4a584a5046608544aa865d12860dbc19186610a9a10ca10ac8f50f1e05342ef82151926254a10ac7250479071624a81c483830934383417b929625444a3817b129e1bb422f854f0a86070410a883c82f705ec4a542339c6a24120bdc951129e251c119893f065a18241b8839502f6090a126ca51089505ee33087bd129a1d541b1817a846725543fb89528463199c1a542158eaa199c319814c81f3150c302834701f20b4a0f9c84b0f4621243d7824c83bf1a844ac41db8a9a25fa074cdb100e603a43298bdc838b0d7c29282d2833733fc691841b171d06461a2829d0685046e1cd811a82cb033c04d8489004901f637c861702960e3403e41638d4a1022007c65d011a003c0de80c9137227541a7827d13e627c42528d8f132602bc09fc6070062390405f40bd8d3a0c0a046c00f13ea003c04681bd13a9023605e808d001e27c406483310bc20bd41cd813e811b003c04641439b1600c209fc271134d046e31b82ac817b06f400780c904fa2752027c501009d023600889ec80fb03ec320813e80bf07446064059871a1c8c32283c11b2e171434180bd0bae0bf40868842801f06f40dd865d011a016403e8843015e00444eb8501131e26d400789db08ba182423e87ab0f3a0642007c7f50022275c280800f0e461bfc37c85ab0236017c19f84c519c501f6008808d00b2003c32e89d7136a2774280855907f61a743528195074a271202cc65d001e0d3c008800f0286151c2808c5900fa01642488481137e281441e860b0f36363c05780be80b314042a3853f0abe119c4008a050eaa016203ec53f1336262c03e8998828724544ca827d13f21824248834f13f618e441f850902c50296146814304fe2f8a046c08d094a243a046c65d001e09e4008842b094a24542a385010a7e0584485891b00fb124417c8cca80bf0ca44da404d842a0a72007c1bd001d00d61b781d1194e0d44150400f837600d44878035001e06ec48e400f806a06ec0cd8011060a140403e8011060a003c421837f17ea029405786e50a02246448384910c1211f4426879d038a2434165805f1215003e421800f19361fd400883050e621bfc26281df0e6214040b2804d187e0524486407d87f2152429f89190922157c3fe8d5f011a01f20cdc011060a06ec28085491236066c3df8907106a119c6af8491123209cc62082d6833714fc0dd85010a92066c2af849104f224620cdc7fd1abe310403ec26b121100d601a807d13be004413b8a071ade124429f89fd0a02157c400875500b2267203ec07d006a00442a4853f13b612444eb85010abe1ff44008d5f0eaa02344d1826d00b2263a0c8c375064a074405f8223015e0d44162407d806a06442a4853f0022066c248807d0a02157c3fe8d5f011a071413889a080fb004429f819b092201f20cdc9cf13f20ad432e89be832300d400882770a9214fc0c88491033614042af87fd1abe023413884910a7e157c400875500b226220cdc4910a922654304835f04e226a20c8c27704e227e42808999135a0e6c35085ed0662211c4248797106e1d4c24086db0dca210c34580af06c2180c0be80bf059626fa03ec1f31395017e1ba8d5b0bd9013e35083fa806b004413e89d712ca277c13a85010a7e00d4423884d106e1d442af848d029a09ec4c7863913ba210c3fa80bb01360fc407582fd009719b433986f8806b31044d140118022252c0de80350022275201ac011006a032201ec32906ea017a008c03d0f6200f4025804f00fa066c4a880110ab2064442183ed015e24fc30482310ca6035c23e8949103e199a0c8c951128e254c3a083730ff618d43be407d8022013c025803d128e116c1738723128a254c1c8831906e609bc49f8d7d0c71013e025803d128e14fc00889550a920e54027827512a212441f6893f0c120bac31a80d700221564236819100f9013e4a38955072a15244a9804f127e18e441a88411abe1d5c6a5827512a2124412186cd08cd013e4a385490a7e086c13a89510922070441f8751073900f6025801103b600f402780c111ea24fc157823312a50abe4a88609016612441cf803106f21de45ef883f041e0dfc507847d0daa0c3a027c04b0022076c2aa82af12a6194c02742af809600440ed803d12a20abc49f86090922167c01842af84da00420edc0110096255401a80c106fe09cc4a881db078a254a03ec07d1289076e02580c1127e182447a84930a9202cc29f846700620de40c6877917be13ec41a8d63069a10646af86350e1e252434e83ef1c9e2fcc245419b8022123424881db12f5012e02580c100220abc2aa81bb0f62241c20e8233126610b448c87bf0922066a15cc9990c162812157c2af0096058406081bb120e12446b2842d08ce0f2448d42af8096004413987b0853b0e8c705404b837a012a118c1db08d9073e1b8898a8097073c01a89c50a7e00442ac8509063a012c4ed849107b2)))) (q (q (ReplayFast.packedGroup 6 0x5ac1d687b90f7a1e5c38f833d05a20d140b6802903a2000c5af820903c2008c205841719123b9463c4029943e0da450b402381ea07446578b5f1962315c05f80510b821f9c3f68d6b0e8e0794043802918d9001613a827d04f60024035802300fa0c3412e803705c605ac1d687b90f2e1edc6af81730e760d1433e8005088605342078513022602bc1758069144217b450d4069835a01a201bca1303a20462011c06b04fa09ec00480370bea3924011411994260a74521402380fa1cec011409b855a0ad2011c0230cfa026c0a6403780fa09f4004873b006d02fe03e80f503a2000c25484590359026e125844080d709d413d807d0cda07ac04d817303de01ac17e409b84f608ac33c803680df0d6418540698e0e02fc511402f96de05fc60a400980fa01a413b827104fa18bc35f809b0012065c088802f002a10e408c81d7143a07d45e68cbd00de330a0ebc6bf0c5e2f040018c7108ae285c52a8a370eda294a08cc6bf0c5e318c5ea8cdb19aa2874037c457142e29543b68a36805f31ec08c4015802a00bc10181f5198d00be65181fd18a100566728c6303f232da004c06904ee075c093809b00fa09f431786bf04e21b9c38480f51b3a371c2e7817303da01bc00a82d102a60ee42f88ea907fa15dc2d285a704320bdc004802f03b208045d08b870ef62d3a0eccceb19ae1dec618402f98c62d746408c2918e2061c01741d7813601f4034827d04ee1afc3178271019607640eb8575001607bc070c2d301c207f41038b6481c3331c0fd8b988197032c070820104062e62070cb6f040a3392065cc631946081c5ae409b80d209f40704069813601a409d816d12ea01f43a0834505ba33bc065862e80d3026c088827b04ea392403482290cf619c408c810284532d54322811880d30cf41d282af00d106b61ba82e880d3026c13d827502220434114864500fa02bc18682c105d60cf41d283451c921b9c03481190552037c173869d05e638e41b681ad034613ec1748a1f1426150c34786f285d307443058a4905d228aa175ca1714860e1c51481d105d3112c5288c6c85cf351441042ad855a10940cd42ad8826107c2108b7c81370ab409d816d013601f40f18741068a33bc16ec9ff140218144f742d399ca2dbc0ff8cb6858f28ec3028a38856b2dec5c642ad855a09d413d809b00fa0b0415a82c5825206c215ac9ef056a265a08cc17302320bf2160ca33065a097201fc03f00050ad619381d104662ed2157c67b17c10ab64098344853b289c524829184220a5212eca3b141a28dc51181b7146508f64cb81d11379026e04d823d04f6093609d816d068908f603e809b0c5e08a619e83a5058d026e03e809b04da09ec11b813b01c605b403241e3864a0cac51940658e8225d47618c6719d2097410281ef00ca2dd204dc07d0c5e07ac33682750cee19e404d403f98c200fc62d409b8456026c0f7806b00ca044a04dcb55137a06d41ab8c0b1a8a026a0e0c6250d2a0d820bec157045101f61f6865d00f9052e30e872302960f2c1e183570c821c6c2e5867c825f17d469c412584ea26aa02dc291025e016a04dc197015901f66aa809b04fa210c05d87f500fa0cfc150838d01361b9413a8315022201c409283a906d608640be857f0df207b433d8b54824b016404d407d813609f403e8275013501f603e8a1314660744513821106ea026c18a87f510861a2c09180af0cfd01f604d807d1406026c4de828f03c627da03ec72300f9026e04d89fe81db024411e409b813609c409240b981da154c05c4125824a026c0e0876f0f16280c4e681f313550896112818702ee2d42112cb7102ea30ca0e0c1250382026a107c33107c502c6199828d18aa17ac51a85cb016107061998047851a011a092c09b0eb2026c1388124828b0d9c6ff4125824a265c4de89ab13de280c1ba82110c1218dc0e882230f2e20643c141258802026e04d89d881d70cc42f082f481d3141410b40bd8dc6357c3d08075017a1c32070c3bb02a502e622481450a7a12c4092402581ce03ac01280b907be11c2052c55701da029206bc553019a1124070409b871a20a404d89ee814b194c6bf409b93fe265c05283ab0e7e18241b884530276026c37c86ff0b5618b42fc816d12de28fc1d687bd0eaa199c3db8d5f140627344f2824d0eb627dc06b89aa814b0eac229813b0c120dc40b6809b12de1b941c68c05075a1ee43de87970eaa199c4f287f5108602bc0e082271356083c1d380e88137265c4ff860901360eac39f845302760cbc372838d0df21bfc3fa88430d1616ac09180af0c5a07042b485fb13560a744de409b93fe265c30483ab08a604ec0b68843065e02bc0e089ab07aa0ebc052884301761fd41d582a10136079c1a2822483830dc40e042a1871a129a10bc6a1042e3102119c00308b2318a09dc13b13dd08560e88c60827727644ff8215072a04ec50083730a861814119427f81d600920f9c63703e61d6a126c39506a9092e23f8112842b08544ec423d8a3e06a210ac13b042a08f44ff8605140100ae107824b005508f61368a0113560dcc2a1839304670cb42704215940604ec5de8280827735540bd412d825a04ec012417b929e05ec0ed82cf129625443a589530c0a197447a84951286167c66541db82f6076c167894e83b705ec13b894b129e05ec3a5854f0c66) (q (ReplayFast.packedGroup 6 0x9e0118049132614fc32e898b0ab213fc6aa899b02c608b44c6869d0d42041c4ce402380de009c32e81bf12160c8c6aa891b0f7e182c347883b0e3a07440114073902a11f202dc4e1069a0a52013c0270092016a037c027009200fa02dc1d7007f04e4289892f0362011405d830102ae0b32013c0490272016c6aa8027036202bc32e89fb13762d6c1918031847e18e2013cd5500b614fc09c80310cba06fc0d880af004e246c48581df0d1e13fc191890918421bca013c139036202bc6a983571aaa016c29f80310cba1564013806f09fe0c8c01f8427045900fe4d7844b0f721e5c08e803e804f151c4e081df09fe01d40138275137d016e02489ed1aaa012432e805b042629144dc82fb13e5016e6aa80490cba016a037c2751aaa113c018405b827229144dc89f309fe058c11681d713921a746a981b100b6056403981e700dd048634e8107874a0652018c1bf006210cc02481711aaa075c1ca8107123500c6024865d006204e46aa81b1148a02bc0a5816b13da077c090416b82d6077c13a8465020e26c20b5c9b913ea1a8427f822c829728244fd828f1381048613a89a8823b07444e040319ade01242ac8d550e7a18bc08e8031106a357c0908a0705c227e2090c12109f6147c0b541218c0e34ec2ae8d32806300c409d411d83b227ca08dc55502961b9c28984db125e36ec1ef8e3b089a05f2072c32705bd012640e8049035a263a024c65d0242012440e89b5121e35544ee85410612072c4eb814d0a8e12640094049837e207432e81210892242c1b88817063e204c1848433023614c402480e50239046e08d866102e104860f089db1aaa277409081e3134504860f089db1aaa277440e890f093a150432e89b500be275c090801283c7205408141e1903a06fc48c865d1216355448d8031107a1e6c40980af0da5055664e882680b7055402d409f8a26027a043c4fd010d076e249801282c713fc189816283b328140ec86091a650766502849113e5075e4ea81bf122506b60df890682e3277c0df891c82d7021c0a6413b890227c2097c04509bd04b61468615009a04b2092c42f05f902fe00884ff017d04862a38d6f014a10ca08fc28d06f6095415d4035872e00d447f40258892009208dc6e70aae121208cc7590609044e49f81bb120d040e1088431006103ee4a981bb1235039e48e81bb12a9038e0578c82817f003c4a640a3881a35b43d8409f8956154c1f78091087e0f6c12f845101ce120a03ac075133d022623e884c810f1504018849705f101d66b6899f00ea250416b8759001d01d63d8840d001e2502035c577043101a625f848480cb13fc520405f977600cc029c29b0799014627f86a104690126321844905b6048404f83dd08dd00fe1b88c6c806f13fc2194035893a124c4be401f85160dd43dc801f0f4a0a8a011c3750ed6008a014c37f035d007e37087b70f7201d441b821c800b26f4002801f04ee01f4132401f800a09f44ff400593b226f403e8005140100262b7827f022500160028d59065a00a41718997000a0dbc1d687b90f4a1e5c00489ff0c0e007a014c0051ab2002400280a50501007e06681b1024600d2004c9bd13b201f4500801f05c600140048018803f26f400f89d88047323c111401f800a09ec011812f005219cc00f8997074a001413d831f00fa05ac0e8812508961ee43cb8c6d015e15ac39083bf0d6611dc23983dd0761007e33d8275000a0cf4114810f003d00a660f8023063e09ec6a2800504f604bc19e8c6680470c7c03e827b02d609d400286030cda19e430c861301f62fc41d687b90f2e008c50f805f1455008e13a80050c3219e4336861301f62fc4004c60305650016011800504ee265a002c005001201f409d81e3005228ec51b8a33147a0dcc2a182c7106100a6002813b03c6008c004807d006e09b435f8a1f142e28845098377005100de002800900fa0a0401b823705ba04ec0f1807d0e7a09346774037800a002403e82dd0276078c03e873d049a33bc126813b02da01f4071806480470014004807d043618bc35f802304e200dc01f8a3b146e288c51c8a3d06f2046c31c403f80fa086c35f862f03a21cdc6574037832e047c0a9812707760382011c07d04361afc317813b0e7a05b40f18cef0676008c65781d1147628dc5198a3d141600a62a18830804704a409381971832350c5d2817103fe310c1778ccc800b09ec01181270ce219dc33d800504ea09f4004807d0052078c02881db03ea00dc08884390112371c6cd8cc5197e2f3c22a821f142d00de08182e518d100a612e8c67006e07441718028804709f401f807d04f609d401182c0807f00fc088827b032e001413a827d001201f412e80370092319c5da8679046627ba01fc27504fa09ec004807d007e014410182010e762e7a028c119063e28ec5068a370522288a01fc005001209ec13a807d04fa097401b8049007e047c39d826680930b8c03e81d1005100fe13a8b5502e6195c07a8c6718c22d5c001803f18b619e40248053021a2ed411980a280470c7c4ec4005861a09d413e827b001201f412e803705c600a4004827b04fa09d4002807d061a097401b82e302d60eb43de871f032e01dc0e88003041a1cec1a28091033e053420f8ca0800b0c3413a827d04f6195c004807d000a177433d86770ce2049c12e803705c6) (ReplayFast.packedGroup 6 0x4e00d868f0026014401a805904de016c004803f0396279201ac059006a006c6d4805b064601bc03ac00913dd01be30580b30061016e004899680b3002448b4051803600243768741071d00fe28180e5007e1d8441740138706004c027c65d007300244de402d862603c200fc843071a00b2009c3830012004c01c828f1405004e1c1800900720eac00983770dda0d9402789ab0d1e0c8c17d8df90a52150c3dd89ef0ea635640e5899713ca007c28189cd02421b6a027c00907561bb43a080a91272348417d891f0a86295c498403987061f0401ac00913b1008e00489aa803700246aa8a00802735541c1801180122802007c1530013004402c882906ba1fcc00480ed001e06f4083400980220164076800f037a0eac009800912a22554051805b1ab20e544a189531a4224fa008c0ed001e06f40df88f4801f03b4007801b026600440dd865d1216004400980750c76048c6ac813302261fa4347883b0e3a00f2008c65d1286004431d81231ab2024c0ac401b803603b43d8827501da1ec402c8d59131e1fcc414835d019a008c06b89d68047003c4ed80ed0f6201640378c830299006e011800f01da004c00d8075007204cc32e813f0026039c0dd804f1215006e0088039026604fc0088d5900a205644a08035089215241088d8f015e091c2a0801b093205345f48603057d014609988f4802304cc12380c90026004409686ed01de15040ed88f4807304cc009816100a201d40dd8d591b1e00e448340518266058432e86ed002625040a080c11ab204b4064803501f208ec1bb88fa806b004c4aa402381da1ec402c8d590046002402f89d68047268c0b580131252003c4ed898f0286164a007c163001e00d402881bb01ea210c3fa838d015e03b40118d9304e61cc41fc80110dfe1be45f98305098a180c05f8c01019225046208101011100d6007803500a303b40dd8952806b021c00781630f8206ec01a81590cba250c15080f502c212746c8403584d603d406083051ab203d40dd803502c203244a086370a7e0142043c00f004703b407a87b0801f058c043800f01f6038c007c6e300b61fd40b883f91b2609cc398865d00460a8400780110dfe23e447d88f7060a1a2c26286c707360dd4108821719422c6c62082990f65021e0b18087020603ee09987c101f5040e04380e381da040a043c17100b6021c0718914810f016c3e0817d1ab219740b08843015e1a842f0890b11ea241c19480870ece0dd417a8827069a0f9a0bec00f11e905c602d80ed0f61058e0b1816b0376004c3e0895482d7004c4ef4163802605ac0b1805b02d7004c48e41638266292a0a5c07f16ad03a619480e8827f0c2418240e380be004206ec0dd0609004e32e80ed01c6004c0de89428027038c00989b4820f035c4a64103829625da071c0e300b6004c6aa87b080230044060802281c7040c07184030d3a003c0b680130ab21ec441483570329040e07180130295038e00980e30206356402c87b0820736a4071c02312a6038c02c80a500261504011810681c7008c3d880138026038c052805881c7038c135801281c7038c0818023048d038e0098ca918b2038c0b6800f037605846c7891b1ab202bc09f811282b3008c49f40e380263164135802302c2254c3b6811280270d3c009800f0eb2038c00981038cba06ec48540e381c6004c6ac800e81c7004c0b181bb18b20564007850906521fa4347883b0ea61b7c2ef890712122444071810282c7246c0dd801282b305b40b0401382b204cc06080ef0a8e1f0432e8c5912a635642a080350026250a0acc02318b225040a0c02312a624fc4a88623020504ce3ac8058825b151c2a48980810f074448340259c920b12004c12d001201640de8759081a26d2004c12d052e016426981bd019a1d643f988291ab20d6c4c781410266021c0e88009004a00020a5c1bd13b904b6096805901da10344a1412d80b21fcc09180ed00b6254c6ac8093127d041e4a0894706460af202dc7f900b3003c076805904ee09c413e865d048e252c4a08951127e124410881d1025a0a544a94059801e03b402c810704da19744a5894712a224fc4a1853f06de124430481d1063e04b402d8952825b0a840014107838e0166076800f04f609d412381071296251c49f8941063e06dc02c8952820f03b40078247002225344a3828f12a903b66d4802281cb074407240b1866a04b204fc37b016100d601a817a811b13ec156408784f6118203ac16d0119003e0b6800e80e70dbc143406f8a8e021a032c513035101263b68a0880471f04011403f864e21a201cc0af0206242201bc1d1064e319a013c129032e06a2011c023131e008c024802713aa35544ee80390aba04e40d880af031a0f3c497803680730124011802713aa35544ee863910761d4c41f860b0cba1564032814d0272354c0d8851f06ae02bc23e84910926248c495868f00721cec69d8d3d13d616ac34d40398aae19140ca80390d3a1b5a013c049007e009a032c639107e182c2468072804f027c03780230cba01d4013814d00ca249a04fc0230092275203ac091027206c428f80ed0346056419e406f804635544ee40278a8e275a011c023035a008c01389951aaa01bc04f814c80df008c32e898b13361fa441f87510092264c29f8559091a141c2af822d0a921a744ce83390329))) (q (q (ReplayFast.packedGroup 6 0xdfc0278297035e018401e8001006a052a000c009009e0a5c011827906fe06bc139827d001a00d40298000807b013c14b827900790026004808304fa027413c804f052e01845ba803d807a0d02004c08304fa027413c837f009e0a5c0d783bb00c200245ab40998046364c008402380460b3c0014023859e026413c865700b600f43f1802281330b3c03a40978bc20cc435080eb0a0a0d340aa86dc81272ecc36e408f8c1208c2031c06305a9020e041814c811b142c0a6404d88160532023c04d008d01f6235807c81170e6c05e4089850212941424087810e2ffc07e8b8e810f0424704408581520162040c081029901ce20280f080cb01941f44051810a053200dc4410036053200fc01f03b9012e0e080cf060a037425580970526154c228815f09f210440b2403d8cba000c02d8211007200d40288011007a1d6414a8074807b0dd41bf80590c4631b43ca87991abe1c7402580f701ca1a3c1e9803c80970844395877900ce039c03a85ed0612034201dc3eb0d1e1a9a013c74b00f9008e053802300e6004401380f11b263862013c0a700e6004401d8da9026e03d4009838d003e363c5f98bf50096009c182403b802201cc07a80a71b2600ea039c01100fa0162011c01100fa016470b80a700461cc400840238022029c03e8059189a0fe41398d9300b600e405f80750046084405983750df21bfc3fa828b0622180c34581230db101be23b84c307a1018e2bc80fe80c30c9c198809a809b05fc0ba8c06808f2d2c0b78b52807704dc00f40318062062c0bb8c3c806333840bc8c32805f0f1c0a6401b8036092405b8098800b1974002401d8cba3794002401b8492006c20b83ff1709006e5be840b19ed005e07a801712a20e0c0534017814e05b426983ab0036273c00b806f062e1a9432e89bf067e30dc5f686bd0fee281471e868f1869006e48c84a5065e006c4cc8d71140d006e19784a5074a073400d8829036a02bc4cc8a0501f600c44f8401b865e0e940e684a51332006c09187f3036204ec07d80af047d006e1c289bf074a0734502868f094a03cc039813a801f0eec5b6400b86620bd2001c023005e006c135805b0016197400187c1011e1db404d400b800609cc031400384e602a41dc800f001609c4135865d02da01fc01c8035064a2d5c613806117ca0404001401b804600bc01d801b009a011c007827301520ee4372800b064e007401c4047809a006c007826b064e011c04d404d803609cc05486e50772003c005826b00c6021c07880e3108625c4061804d01361f3c1c58e1f022d0136139809f0099021e13980a90016003c37283b9003a003c005827304e209ac009830502ba07a41c58086803709cc00d80638f82024a00dc0e50bc209ac139800f00c609c400d40878bc200d4630401b81521c9c1cf87f5026e006c0098135108604ac0618119011605342f8849b19b1018e18d80be8077008c139802f001e002c135803b1c3605b405480ed0bc21974393803500ce02fc63086a3075e319201dc023005e018c139800f001609c4135816d00fe0cc405487f512e2016c70e803500722d5c3e7803b0d8a0adc0a283af0879018e007826b008d0136026813d051a04c408f825500c62d52017c11500450076058813c801f09cc1dd865d001d002e139827104d60e7c00e802f07760ed44c880a901ae021c11585af0f220aac005825104a61344083408788d2021c32e808d0eda028a017c27304d619741158189005e02a41dc808907c211840774089805e09ac32e8197024e392411580e104ae031a017c26b0cba0624115827304e200bc04680d70c0e021c1c083e0805f197413880a304d606240cb8129024e08ac00e80e11af2093c0178cef18320a7c6a6402f877200bc05081a1011104561388058820f0e7c2038107022a09a41658e9e824311242a78793033a121a08dc22f0a4d044e2c380df04c1041e2ba8c8482070b644c9860713e503ee15c89f080df05244e740518fea364c1bf873109a2131c037827d1086059c262818f088a0142037c73104fa004c421806f060900be1dd802f030e06045a340f984720532004c0091a8901f6004807c81e300240bd40a9801202a2077c0090d7d03b6004896e81cf00245b040e58012253a071c00912b5035e004893881a300244fb40c98012070a060c009112502fe00489cc814f00244ff40a38012249204dc00912d1024e0048982811f00244c2408d8012247a044c0091205021e004893a80f314840d340678012280a032c47b00f10016004800480a301440a6401f803e004c18285171bc900fe30489d4804f029c5e3401f80260c146aa801f004e00fc0c9819f0332136c2558d53102624bc4e383590b6238ec1eb87d700ce13d201fc02700260c1409c84db1026144c497812f102e068c0d880c302ad009e6aa8013060a146409c84ab0586393a00fc013060a019400f81390956204c28989c706020d240d2815b01a1007e00983050a3236a4013801f007e00d4633403f9aaa004c18286c10e821cec2aa8065010e12ac289803e810f004c1828519011e0d2404584db102624bc05384ba80cb004c182813900c901be1c484a080a3026c04680510336105c68340518846350201fc9c702360c0201ac0090479007e004832d064e28ca009c65d070600e43e0801280370b2439b801f0fe9) (ReplayFast.packedGroup 6 0x4400187c100e6000400380f5002602742f88bb3169a2e7c0bb800e802703d4008863b012a363c02080010be22ecc04340118006379428d80038cba000c008400781ea001c009807f0051001e00387c10a22020402f80f0800f001c00c807701ea01fc00b80f11ab200c2003c553003a18ec22487c1000e391c1fb83f5085236ac25584b3020a13cc37486ba800f12ac00e8d8f018618ec1bf8d87000e11242a984f100f614f200ec7c100fe03c200cc0190f8201ca00cc78f0101005e00983371c0d00460188d590021000e00180f50002369404240038e66197439386e501ea007400183610d16006400b803900ce03a41d987f510863a2c0258070803b1f0430187330e62029c393801901a6019c421826b00ea02bc0e28e2880331ccc01040179b5235640784011800a000405380590bc201d401c84d70021002e198800b0e1d003632e801e801721243a9802a80130d1400c4005806a002c2528995002e001432e801d006a002c004816d001a12944dd89fb064200bc13a802513520d140e881b7006e02b44f686730cf6008a017c65d006a002c4dd801713f61db44fc4017806a002c03e89f9006a002c2528995000a00d400e800b0fee061400b87f904861ef43aa808f13d900760058035001a00142a784a5142200240b6865d1b4a18cc5188025068a325c5d9804e8033007400c810b17722db200eccd116d62d6466c401996d201746694017865e0022005c01700a6002c13a8009094a0014131846b0032266c504837105fd00661b9832f0cc226744d881b713e9002e00b82750012003400289a30032277c1cd801d0a362ecc0054019802e0014394825b0009005e32e800500121414252803b065e005c01e80430aa21fdc00c899b13161a3c3198d310dbe209c41b8ccb1bea264c301803e8033129432e803b000a005c004832f007a010c3fb855109a605b400680f5003221e44e08049068a00942f086330be200bc630810f022207c40e98bfb17a630bc0a380548093002419781b701e626e200cc0050cba00ec00b84a500120cbc01e80430fee0124301801902050126002803b002e19742528009065e00f4021855100921fdc0b6800d068a009408e85e118c6321c6304049801214140308004808712944e1899d009212944ce89c300120cbc0b6800d0ff2210c1c687f50542015c05781230ad21a2c1f0834500863b0c3a2403d851e073c330403b801a01a44ef86a10cba26d4252898f13b60024282805b007600f43fc89dc80d3003432e89b5094a263c4ed8005001214142a887f713ba01860c186331a61016e00684a5131e0dd400485050d4200ec4ee8843015e025a02bc99d0c1227d2004c005003a14740068009128d00fe3f980cd00dd00260048955000a015c394803f001a02940444057800a002412d8954801300146d2803f0012014c384800d0e721b9401f85ad00a6129449f8371001a0cb404480b90cc22532004c03f00a61124002854f0e120034252810d0222391c3d485d300ae0484129825900121ce476186e50df606445aa4057803a00142a7803f021a391c38087a90ba6044402984490e12003425287390ed2015c4a082590c9a00240a781f680af003401f8053048a0222029c449000a153c6d286790ce605a40868486809f0c9c10a403f800a03c428e801c807b263c01f89da806b1534002402d800217c2015c08d0125008602d83ab01820004001802d014e02a410886230c06181c30483b307720eec6c7801100ea197439383e10072019c34583750c6e1fd409180350392164c06d80d9108e1e5c3d2802104420d4c0d581d5054a0f94194878101910086033859310961e8c31b805b0cba00e41ba80e70dca084412280210d120a2405f836b0226037c015857f18de1ae201ac7f507c21b942a28068805b000405483bb0766188c00180a700b6084432e803906ea089c3ca879b107a00f4008872700ce18dc327802d0a5a00d201ec65d00720fac02d4035811602fa018c001000a20cc001402980e60392009c0130609009e5bf89e9171100566818d1716562e42006c03d001a009c3038014804f12943ac8993007a00343028015800a0dfc0da8111021a1d7c13e8027094a1d6431782711b4a37941d983bb0052032c2f88283024900363ac800d004e00f401a8005094a040c2f0837f036a1d7c05d80c5141218dc0f9811b13a2057c4fd400d84fa009c25287590c5e0014006872d077600f4138803105060054027807901e21784198810319c9013e00a800504fa00342a787590776013c01780f0809f0bc40024015800a09f4006872d04e200c471782830eb2009c252862f077600f463d80b502060052018c759001a013c1dd8027007a09f400284a500a6015c04880f1041e10ec01840578c5e17c469881031a7d014e112861b01e1013e01e80350c6e009c002872d141100be19885f1176600ba014c0bb0c7609c4252802902a201ac158403d800a0e0c002827d007a15344fc403d84fa2544002854f0ebe00d413e8a07007a0e6c17a8633176500f61988950806b09c413e89ad000a00343998271135e09c425289890eda19744cf402380ae11240b9800916a900366d280048003000413e82cf00b10026055824080030b3c3e0863b04f2013c04c81230002038c0e8800306ee363c0578c6d0f321a3c3d3400184f2)) (q (ReplayFast.packedGroup 4 0x10cc0008019001e13ec5d980130cba0df200ac00d0032003c002809d000e006c0318014802725542a586dd104a357c1538946800700040028019000e003c27d8915000600a44aa88fd065a17cc5d9820a800700040068019001e001404e8007005e000c005c65d068a0df45b980630011000e0178001000a002c48d8003098a004c0068019001e001404e8017175203e41db80468017000400e802f002e001c00289150a960064007809d1766002c1988399121a00ac0b78027098a2e6c5b6868f0666242a00bc019001e001404e80070be2018c00b8ba880570cc45d9802d005500be007805080572d345ce8b6d05e61af2013c019001e001404e8007168a018c5a4401d800a2472000c0050002001c48a86a1123900060028007060a1a8400c8955037200044ef400d801e003401984b50056001400e84c3004d00ae00284b50986003400e800f006606c40d9853d008a31ca013cd8307be06cc0d88dc901a9005600a80270216013467c400986fa0022012c06d00c9000e49a800280471d7c001402184c6000a00fcde5000500762b080028033147400140178e6a000a009c73300050046008801317222ee45ce401396b2042c69540119a162dfc02e8d02801f146c001400d9b4a000a003c50f0007000c00280588007000c07a800c8003) (ReplayFast.packedGroup 2 0x1f0002008c0078005000e003400c809d0005001e000800f004217c2001c65d001100060018019000e003c000800d000a02745d98033002a00b400880870bae0092003c00f0006004c0408001001a0064002809d000e002a009c007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26398 : (runProg 6 (evenMask 217) (s26398,get4 s26398 0) p26398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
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
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26398 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1003 20),(R (R Z5305 u15 15) u79 79),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1820,(R Z7157 u64 64),Z1820,Z1820⟩,Z2731⟩,⟨⟨Z159,(R (R Z4211 u15 15) u79 79),Z159,Z159⟩,⟨(R u88 (R Z1249 u84 84) 88),(R Z6072 u104 104),(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z7534,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u16 Z362 16),Z4745,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1407,(R Z6600 u64 64),Z1407,Z1407⟩,⟨Z2249,(R Z7743 u104 104),Z2249,Z2249⟩,Z3206⟩,⟨⟨(R u16 Z577 16),Z5046,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1530 93),(R Z6847 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2512 113),Z3470⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1116 u24 24),Z5502,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1836,Z7311,Z1836,Z1836⟩,Z2776⟩,⟨⟨(R u1 Z195 1),(R (R Z4246 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1328,Z6272,Z1328,Z1328⟩,⟨(R Z2052 u39 39),(R Z7551 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u60 Z3005 60)⟩,⟨⟨(R Z455 u77 77),Z4821,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1425,Z6660,Z1425,Z1425⟩,⟨Z2286,Z7789,Z2286,Z2286⟩,Z3263⟩,⟨⟨(R Z612 u80 80),(R (R Z5223 u15 15) u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1583 93),Z6875,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2532 49),Z3536⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,Z5711,Z1140,Z1140⟩,⟨(R Z1867 u104 104),Z7390,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2818⟩,⟨⟨(R u78 Z281 78),Z4368,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1350,Z6432,Z1350,Z1350⟩,⟨(R u106 Z2176 106),(R Z7597 u104 104),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R (R Z4923 u15 15) u79 79),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6743,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2332 45),Z7835,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u16 (R (R Z799 u14 14) u15 15) 16),(R (R Z5245 u15 15) u79 79),(R u16 (R (R Z799 u14 14) u15 15) 16),(R u16 (R (R Z799 u14 14) u15 15) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6954,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2588 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1186,Z5992,Z1186,Z1186⟩,⟨Z1947,Z7516,Z1947,Z1947⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R Z323 u39 39),Z4584,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1383,(R Z6540 u104 104),Z1383,Z1383⟩,⟨Z2220,Z7714,Z2220,Z2220⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z558,Z4968,Z558,Z558⟩,⟨(R u93 Z1490 93),Z6807,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2467,Z3359⟩,⟨⟨Z936,(R (R Z5268 u15 15) u79 79),Z936,Z936⟩,⟨Z1761,Z7054,Z1761,Z1761⟩,(R u60 (R u20 Z2646 20) 60),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3767,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u20 Z1011 20) u24 24),(R (R Z5312 u15 15) u79 79),(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1824,Z7202,Z1824,Z1824⟩,Z2750⟩,⟨⟨Z172,(R (R Z4218 u15 15) u79 79),Z172,Z172⟩,⟨Z1254,Z6096,Z1254,Z1254⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7538 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z371 16),(R (R Z4770 u15 15) u79 79),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1411,(R Z6616 u104 104),Z1411,Z1411⟩,⟨(R u60 Z2261 60),(R Z7753 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3211⟩,⟨⟨(R u16 Z583 16),(R (R Z5208 u15 15) u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6854,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u113 Z2516 113),Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1121 u24 24),Z5554,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1842,Z7315,Z1842,Z1842⟩,Z2781⟩,⟨⟨(R u65 Z232 65),(R (R Z4251 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,Z6368,Z1333,Z1333⟩,⟨Z2056,Z7555,Z2056,Z2056⟩,Z3025⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z4854,(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨(R u60 Z1429 60),Z6680,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2301 45),(R Z7804 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3298⟩,⟨⟨(R Z617 u80 80),(R (R Z5229 u15 15) u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1604 u79 79),(R Z6883 u64 64),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u113 Z2552 113),Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,Z5745,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7492,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2823 103)⟩,⟨⟨Z286,Z4426,Z286,Z286⟩,⟨Z1356,(R Z6448 u64 64),Z1356,Z1356⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z7622 u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u60 Z3060 60)⟩,⟨⟨Z522,(R (R Z4927 u15 15) u79 79),Z522,Z522⟩,⟨(R u29 Z1470 29),Z6762,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2385 45),Z7844,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3320⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5249 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6958 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2602 113),Z3637⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4080,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,Z6008,Z1200,Z1200⟩,⟨Z1956,Z7522,Z1956,Z1956⟩,Z2867⟩,⟨⟨Z332,Z4614,Z332,Z332⟩,⟨Z1391,Z6556,Z1391,Z1391⟩,⟨Z2225,(R Z7722 u64 64),Z2225,Z2225⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z562,Z4986,Z562,Z562⟩,⟨(R u93 Z1497 93),Z6829,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R (R Z2487 u80 80) u104 104) u110 110),Z3380⟩,⟨⟨Z980,(R (R Z5275 u15 15) u79 79),Z980,Z980⟩,⟨(R Z1788 u39 39),Z7086,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2675 u124 124),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),Z5458,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z7208,Z1828,Z1828⟩,Z2762⟩,⟨⟨Z185,(R (R Z4232 u15 15) u79 79),Z185,Z185⟩,⟨(R u93 Z1292 93),Z6132,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2044,(R Z7542 u104 104),Z2044,Z2044⟩,(R u106 Z2978 106)⟩,⟨⟨(R u88 Z391 88),(R (R Z4774 u15 15) u79 79),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1416,Z6632,Z1416,Z1416⟩,⟨(R u106 Z2270 106),(R Z7769 u104 104),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3235 u64 64)⟩,⟨⟨Z594,(R (R Z5212 u15 15) u79 79),Z594,Z594⟩,⟨(R u29 Z1554 29),(R Z6861 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2521 113),Z3512⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1131,Z5602,Z1131,Z1131⟩,⟨Z1853,Z7348,Z1853,Z1853⟩,Z2785⟩,⟨⟨Z250,Z4327,Z250,Z250⟩,⟨Z1341,Z6388,Z1341,Z1341⟩,⟨(R u109 Z2121 109),(R Z7563 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3042⟩,⟨⟨(R u78 Z491 78),Z4871,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6704,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2318 109),(R Z7810 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3305⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R Z5234 u15 15) u79 79),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨Z1639,Z6918,Z1639,Z1639⟩,(R u113 Z2556 113),Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3976,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1177 88),Z5774,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7496,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2832 103)⟩,⟨⟨(R u78 Z291 78),Z4519,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1360,(R Z6504 u104 104),Z1360,Z1360⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z7689 u104 104),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z537 u15 15),(R (R Z4933 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u29 Z1477 29),Z6775,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2411 109),Z3328⟩,⟨⟨(R u20 Z894 20),(R (R Z5256 u15 15) u79 79),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1733 u42 42),(R Z6984 u104 104),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u113 Z2612 113),Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4195 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1235 88),Z6024,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R (R Z1972 u104 104) u110 110),Z7526,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u88 Z2873 88)⟩,⟨⟨(R u103 Z345 103),Z4703,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1395,(R Z6568 u64 64),Z1395,Z1395⟩,⟨Z2237,(R Z7729 u64 64),Z2237,Z2237⟩,(R Z3180 u64 64)⟩,⟨⟨Z567,Z4998,Z567,Z567⟩,⟨(R u29 Z1502 29),Z6835,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2493 49),Z3386⟩,⟨⟨(R Z986 u84 84),(R (R Z5281 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1798 103),Z7090,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R (R Z2679 u84 84) u124 124),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,Z5479,Z1091,Z1091⟩,⟨Z1832,(R Z7286 u64 64),Z1832,Z1832⟩,Z2772⟩,⟨⟨(R Z191 u84 84),(R (R Z4236 u15 15) u79 79),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1309,Z6156,Z1309,Z1309⟩,⟨Z2048,Z7546,Z2048,Z2048⟩,(R u106 Z2991 106)⟩,⟨⟨(R u1 Z420 1),(R (R Z4780 u15 15) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1420 60),Z6648,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2277,(R (R Z7775 u64 64) u104 104),Z2277,Z2277⟩,Z3258⟩,⟨⟨Z605,(R (R Z5218 u15 15) u79 79),Z605,Z605⟩,⟨(R u29 Z1566 29),Z6869,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2525 49),Z3530⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1135 88),Z5643,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1860,(R Z7372 u104 104),Z1860,Z1860⟩,(R Z2808 u39 39)⟩,⟨⟨Z270,Z4351,Z270,Z270⟩,⟨Z1346,Z6416,Z1346,Z1346⟩,⟨(R u106 Z2166 106),(R Z7587 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4894,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1451,(R Z6730 u64 64),Z1451,Z1451⟩,⟨(R u109 Z2323 109),Z7825,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u16 Z794 16),(R (R Z5238 u15 15) u79 79),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u88 Z1647 88),Z6950,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u49 Z2576 49),Z3615⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4008,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1181 88),Z5956,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1940,Z7512,Z1940,Z1940⟩,Z2841⟩,⟨⟨Z303,Z4556,Z303,Z303⟩,⟨Z1375,Z6520,Z1375,Z1375⟩,⟨Z2199,(R Z7706 u104 104),Z2199,Z2199⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z546,Z4960,Z546,Z546⟩,⟨(R u93 Z1485 93),(R Z6798 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2435,Z3351⟩,⟨⟨(R Z931 u84 84),(R (R Z5263 u15 15) u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u106 Z1749 106),(R Z7011 u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u113 Z2616 113),Z3651⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z4201 u15 15) u79 79),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u88 Z1242 88),Z6052,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 Z2015 103),(R Z7530 u64 64),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u88 Z2881 88)⟩,⟨⟨(R u16 Z355 16),Z4737,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1402,Z6584,Z1402,Z1402⟩,⟨Z2241,Z7739,Z2241,Z2241⟩,Z3195⟩,⟨⟨(R u16 Z572 16),Z5015,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1509 29),(R Z6840 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2508 113),Z3422⟩,⟨⟨(R u20 Z993 20),(R (R Z5299 u15 15) u79 79),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u103 Z1810 103),(R Z7106 u64 64),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u113 Z2708 113),Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1004 20),(R (R Z5306 u15 15) u79 79),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1821,Z7165,Z1821,Z1821⟩,Z2734⟩,⟨⟨(R u20 Z160 20),(R (R Z4212 u15 15) u79 79),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 (R Z1250 u84 84) 88),Z6080,(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z7535,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z364 16),Z4746,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1408,(R Z6604 u104 104),Z1408,Z1408⟩,⟨(R u60 Z2250 60),(R Z7746 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u16 Z578 16),Z5047,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1531 93),(R Z6848 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2513 113),Z3471⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3856,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1117 u24 24),Z5516,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1837,(R Z7312 u104 104),Z1837,Z1837⟩,Z2777⟩,⟨⟨(R u65 Z221 65),(R (R Z4247 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,(R Z6292 u64 64),Z1329,Z1329⟩,⟨(R Z2053 u39 39),Z7552,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u60 Z3006 60)⟩,⟨⟨Z459,Z4827,Z459,Z459⟩,⟨(R u60 Z1426 60),Z6664,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2293 u124 124),(R Z7797 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3292⟩,⟨⟨(R Z613 u80 80),(R (R Z5224 u15 15) u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1590 93),Z6876,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2549 113),Z3540⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,Z5720,Z1146,Z1146⟩,⟨(R Z1869 u104 104),(R Z7391 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u103 Z2819 103)⟩,⟨⟨(R u78 Z282 78),Z4374,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1353,Z6436,Z1353,Z1353⟩,⟨(R u106 Z2177 106),(R Z7607 u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R (R Z4924 u15 15) u79 79),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6747 u64 64),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2337 45),(R Z7836 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3317⟩,⟨⟨(R u16 (R (R Z800 u14 14) u15 15) 16),(R (R Z5246 u15 15) u79 79),(R u16 (R (R Z800 u14 14) u15 15) 16),(R u16 (R (R Z800 u14 14) u15 15) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6955,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2589 49),Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4054 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,Z5996,Z1187,Z1187⟩,⟨Z1948,Z7517,Z1948,Z1948⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z4603,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1388,Z6544,Z1388,Z1388⟩,⟨Z2221,(R Z7717 u64 64),Z2221,Z2221⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z559 u79 79),Z4980,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1492 93),Z6812,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R (R Z2483 u80 80) u104 104) u110 110),Z3373⟩,⟨⟨(R u20 Z941 20),(R (R Z5271 u15 15) u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1765,Z7082,Z1765,Z1765⟩,(R u20 Z2647 20),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1013 20),Z5432,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1825,Z7204,Z1825,Z1825⟩,Z2754⟩,⟨⟨Z176,(R (R Z4219 u15 15) u79 79),Z176,Z176⟩,⟨(R u29 Z1255 29),(R Z6100 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2029 103),(R Z7539 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2946⟩,⟨⟨Z380,(R (R Z4771 u15 15) u79 79),Z380,Z380⟩,⟨Z1412,(R Z6620 u104 104),Z1412,Z1412⟩,⟨(R u60 Z2262 60),Z7757,(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u16 Z584 16),(R (R Z5209 u15 15) u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1535 93),(R Z6855 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2517 113),Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1122 88),Z5579,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1847,Z7317,Z1847,Z1847⟩,Z2782⟩,⟨⟨(R u65 Z233 65),(R (R Z4252 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1335,(R Z6372 u104 104),Z1335,Z1335⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7556 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3037⟩,⟨⟨(R u78 Z486 78),Z4855,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u20 Z1430 20),Z6684,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2303 45),(R Z7806 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3299⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5230 u15 15) u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1606,Z6887,Z1606,Z1606⟩,(R u113 Z2553 113),Z3569⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨(R Z1170 u24 24),Z5752,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1905 109),(R Z7493 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u103 Z2827 103)⟩,⟨⟨(R u78 Z287 78),Z4447,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1357,Z6496,Z1357,Z1357⟩,⟨(R (R u106 Z2184 106) u110 110),Z7625,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z533 u15 15),(R (R Z4928 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u29 Z1473 29),(R Z6763 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),Z7846,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3321⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5252 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6963 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2603 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4099,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1229 88),Z6012,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1957,(R Z7523 u104 104),Z1957,Z1957⟩,Z2868⟩,⟨⟨(R u103 Z333 103),Z4615,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1392,Z6560,Z1392,Z1392⟩,⟨Z2229,Z7724,Z2229,Z2229⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z563 u79 79),Z4989,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6831 u104 104),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u49 Z2490 49),Z3382⟩,⟨⟨(R Z983 u84 84),(R (R Z5276 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,(R Z7087 u104 104),Z1789,Z1789⟩,(R (R Z2676 u84 84) u124 124),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z5459,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,Z7209,Z1829,Z1829⟩,Z2763⟩,⟨⟨(R Z188 u84 84),(R (R Z4233 u15 15) u79 79),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1293 93),(R Z6140 u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2045,(R Z7543 u104 104),Z2045,Z2045⟩,Z2979⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4775 u15 15) u79 79),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u60 Z1417 60),Z6636,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2272 106),(R Z7770 u104 104),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3242⟩,⟨⟨Z599,(R (R Z5213 u15 15) u79 79),Z599,Z599⟩,⟨(R u29 Z1555 29),(R (R Z6862 u64 64) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2522,Z3515⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1132 88),Z5603,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1854,Z7349,Z1854,Z1854⟩,Z2786⟩,⟨⟨Z263,Z4332,Z263,Z263⟩,⟨Z1343,(R Z6400 u64 64),Z1343,Z1343⟩,⟨(R u109 Z2122 109),(R Z7566 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3043⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4872,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1440,(R Z6708 u64 64),Z1440,Z1440⟩,⟨(R u109 Z2319 109),(R (R Z7811 u64 64) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3306⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R Z5235 u15 15) u79 79),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u88 Z1641 88),Z6946,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u113 Z2557 113),Z3596⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3982 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1178 88),Z5807,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1924,Z7498,Z1924,Z1924⟩,(R u103 Z2833 103)⟩,⟨⟨(R u78 Z293 78),Z4535,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1368,Z6508,Z1368,Z1368⟩,⟨Z2189,Z7691,Z2189,Z2189⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z538 u15 15),(R (R Z4935 u15 15) u79 79),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1478 29),(R Z6778 u64 64),(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3333⟩,⟨⟨(R u20 Z895 20),(R (R Z5258 u15 15) u79 79),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R Z1734 u42 42),Z6986,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u113 Z2613 113),Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4196 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1236 88),(R Z6028 u64 64),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R Z1974 u104 104) u110 110),Z7527,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u88 Z2875 88)⟩,⟨⟨(R Z347 u79 79),Z4714,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1396,(R Z6572 u104 104),Z1396,Z1396⟩,⟨Z2238,(R Z7733 u104 104),Z2238,Z2238⟩,(R Z3181 u64 64)⟩,⟨⟨Z569,Z5002,Z569,Z569⟩,⟨(R u29 Z1504 29),Z6837,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2505 49),Z3390⟩,⟨⟨Z988,(R (R Z5283 u15 15) u79 79),Z988,Z988⟩,⟨Z1799,Z7092,Z1799,Z1799⟩,(R (R Z2680 u84 84) u124 124),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z5494,Z1095,Z1095⟩,⟨Z1833,Z7307,Z1833,Z1833⟩,Z2773⟩,⟨⟨(R Z192 u84 84),(R (R Z4238 u15 15) u79 79),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1321,(R Z6168 u64 64),Z1321,Z1321⟩,⟨Z2049,Z7547,Z2049,Z2049⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z4782 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z6649 u64 64),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u106 Z2279 106),Z7776,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3259⟩,⟨⟨Z606,(R (R Z5220 u15 15) u79 79),Z606,Z606⟩,⟨(R u29 Z1568 29),Z6871,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2527 49),Z3531⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1136 88),Z5645,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1864,(R (R Z7376 u64 64) u104 104),Z1864,Z1864⟩,(R Z2810 u39 39)⟩,⟨⟨(R u78 Z275 78),Z4354,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1347,(R Z6420 u104 104),Z1347,Z1347⟩,⟨(R u106 Z2170 106),(R Z7589 u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R Z3047 u124 124)⟩,⟨⟨Z499,Z4896,Z499,Z499⟩,⟨(R Z1460 u84 84),Z6734,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2325 109),(R Z7826 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u16 Z795 16),(R (R Z5241 u15 15) u79 79),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u88 Z1650 88),(R Z6951 u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2578 49),Z3616⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4012,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1182 88),Z5960,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1943,Z7513,Z1943,Z1943⟩,Z2843⟩,⟨⟨Z306,Z4566,Z306,Z306⟩,⟨Z1380,Z6524,Z1380,Z1380⟩,⟨Z2209,(R Z7707 u104 104),Z2209,Z2209⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z547,Z4961,Z547,Z547⟩,⟨(R u93 Z1486 93),Z6800,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u16 Z2444 16),Z3352⟩,⟨⟨(R Z932 u84 84),(R (R Z5264 u15 15) u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u106 Z1753 106),(R Z7026 u64 64),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2617 113),Z3658⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z4203 u15 15) u79 79),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u88 Z1243 88),Z6060,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u103 Z2016 103),(R Z7531 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u88 Z2884 88)⟩,⟨⟨Z357,Z4738,Z357,Z357⟩,⟨Z1403,Z6588,Z1403,Z1403⟩,⟨Z2242,(R Z7740 u64 64),Z2242,Z2242⟩,Z3199⟩,⟨⟨Z573,Z5017,Z573,Z573⟩,⟨(R u93 Z1527 93),Z6841,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2509 113),Z3424⟩,⟨⟨(R u20 Z997 20),(R (R Z5301 u15 15) u79 79),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1815,Z7122,Z1815,Z1815⟩,(R u113 Z2714 113),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1005 20),(R (R Z5308 u15 15) u79 79),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1822,Z7174,Z1822,Z1822⟩,Z2748⟩,⟨⟨(R u20 Z161 20),(R (R Z4213 u15 15) u79 79),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 (R Z1252 u84 84) 88),Z6084,(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z7536,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z366,Z4747,Z366,Z366⟩,⟨Z1409,(R Z6608 u104 104),Z1409,Z1409⟩,⟨(R u60 Z2252 60),(R (R Z7747 u64 64) u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R Z3208 u110 110)⟩,⟨⟨Z580,Z5049,Z580,Z580⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6850,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u113 Z2514 113),Z3472⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1118 u24 24),Z5527,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1838,Z7313,Z1838,Z1838⟩,Z2778⟩,⟨⟨(R u65 Z226 65),(R (R Z4248 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,Z6352,Z1330,Z1330⟩,⟨(R Z2054 u39 39),Z7553,(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4833,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨(R u20 Z1427 20),Z6668,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2297 45),(R (R Z7802 u64 64) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3293⟩,⟨⟨(R Z614 u80 80),(R (R Z5225 u15 15) u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1592 93),(R Z6877 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2550 113),Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,Z5723,Z1148,Z1148⟩,⟨(R Z1870 u104 104),Z7490,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u103 Z2821 103)⟩,⟨⟨(R u78 Z284 78),Z4378,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1354,Z6440,Z1354,Z1354⟩,⟨(R u106 Z2178 106),(R (R Z7611 u64 64) u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u60 Z3055 60)⟩,⟨⟨Z512,(R (R Z4925 u15 15) u79 79),Z512,Z512⟩,⟨(R (R Z1465 u84 84) u124 124),Z6758,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2382,(R Z7839 u64 64),Z2382,Z2382⟩,Z3318⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R (R Z5247 u15 15) u79 79),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6956,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2590 49),Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4055 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1190,(R Z6000 u104 104),Z1190,Z1190⟩,⟨Z1949,Z7520,Z1949,Z1949⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4606,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1389,Z6548,Z1389,Z1389⟩,⟨Z2223,Z7718,Z2223,Z2223⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z560 u79 79),Z4981,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1493 93),Z6813,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2484 u80 80) u110 110),Z3375⟩,⟨⟨Z962,(R (R Z5272 u15 15) u79 79),Z962,Z962⟩,⟨(R Z1786 u39 39),Z7084,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u60 (R u20 Z2648 20) 60),Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u20 Z1015 20) u24 24),Z5438,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1826,Z7206,Z1826,Z1826⟩,Z2755⟩,⟨⟨Z178,(R (R Z4220 u15 15) u79 79),Z178,Z178⟩,⟨(R u93 Z1281 93),Z6120,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,(R Z7540 u104 104),Z2041,Z2041⟩,(R u60 Z2947 60)⟩,⟨⟨(R u88 Z382 88),(R (R Z4772 u15 15) u79 79),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1413,(R Z6624 u104 104),Z1413,Z1413⟩,⟨(R Z2264 u42 42),(R Z7758 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3233 u64 64)⟩,⟨⟨Z585,(R (R Z5210 u15 15) u79 79),Z585,Z585⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z6856 u104 104),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,(R u113 Z2518 113),Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1124 88),Z5580,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1848,Z7318,Z1848,Z1848⟩,Z2783⟩,⟨⟨(R Z244 u77 77),Z4316,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1336,Z6380,Z1336,Z1336⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7559,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3038⟩,⟨⟨Z488,Z4863,Z488,Z488⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z6685 u64 64),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2305 45),(R (R Z7807 u64 64) u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3300⟩,⟨⟨(R u78 Z714 78),(R (R Z5231 u15 15) u79 79),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6896,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2554 113),Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1172 u24 24),Z5757,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1906 109),Z7494,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u78 Z288 78),Z4470,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1358,Z6500,Z1358,Z1358⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z7626 u64 64),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z534 u15 15),(R (R Z4931 u15 15) u79 79),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u29 Z1474 29),Z6773,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2409 109),(R Z7847 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3323⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5253 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6966,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2604 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1230 88),Z6016,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1969,Z7524,Z1969,Z1969⟩,(R u88 Z2870 88)⟩,⟨⟨(R u103 Z336 103),Z4616,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1393,Z6564,Z1393,Z1393⟩,⟨Z2235,Z7725,Z2235,Z2235⟩,Z3158⟩,⟨⟨Z565,Z4991,Z565,Z565⟩,⟨Z1500,Z6833,Z1500,Z1500⟩,(R u49 Z2491 49),Z3384⟩,⟨⟨(R Z984 u84 84),(R (R Z5279 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1791 u39 39),Z7088,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z2677 u84 84),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z5464,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,Z7243,Z1830,Z1830⟩,Z2764⟩,⟨⟨Z189,(R (R Z4234 u15 15) u79 79),Z189,Z189⟩,⟨Z1304,Z6148,Z1304,Z1304⟩,⟨Z2046,(R Z7544 u104 104),Z2046,Z2046⟩,(R u106 Z2989 106)⟩,⟨⟨Z406,(R (R Z4778 u15 15) u79 79),Z406,Z406⟩,⟨(R u20 Z1418 20),Z6640,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2273,(R Z7771 u104 104),Z2273,Z2273⟩,Z3243⟩,⟨⟨Z600,(R (R Z5216 u15 15) u79 79),Z600,Z600⟩,⟨(R u29 Z1557 29),Z6863,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2523 49),Z3527⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1133 88),Z5606,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1858,Z7350,Z1858,Z1858⟩,Z2787⟩,⟨⟨(R Z268 u14 14),Z4334,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1344,Z6408,Z1344,Z1344⟩,⟨(R u106 Z2164 106),Z7582,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3044⟩,⟨⟨(R u78 Z496 78),Z4874,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1442,(R Z6712 u64 64),Z1442,Z1442⟩,⟨(R u109 Z2320 109),(R (R Z7816 u64 64) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3310⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R Z5236 u15 15) u79 79),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u88 Z1643 88),Z6948,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u113 Z2558 113),Z3613⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3983 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1179 88),Z5809,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1936,Z7499,Z1936,Z1936⟩,Z2835⟩,⟨⟨Z296,Z4546,Z296,Z296⟩,⟨Z1369,Z6512,Z1369,Z1369⟩,⟨Z2197,Z7692,Z2197,Z2197⟩,(R u60 Z3072 60)⟩,⟨⟨Z541,(R (R Z4936 u15 15) u79 79),Z541,Z541⟩,⟨(R u29 Z1483 29),Z6793,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2420 109),Z3335⟩,⟨⟨Z900,(R (R Z5259 u15 15) u79 79),Z900,Z900⟩,⟨Z1735,Z6987,Z1735,Z1735⟩,(R u113 Z2614 113),Z3647⟩⟩,⟨⟨⟨Z139,(R (R Z4198 u15 15) u79 79),Z139,Z139⟩,⟨(R u88 Z1237 88),Z6032,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R Z1975 u110 110),Z7528,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2877⟩,⟨⟨Z353,(R (R Z4734 u15 15) u79 79),Z353,Z353⟩,⟨Z1400,Z6576,Z1400,Z1400⟩,⟨Z2239,Z7734,Z2239,Z2239⟩,(R Z3182 u64 64)⟩,⟨⟨(R u16 Z570 16),Z5007,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1505 29),(R Z6838 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2506 113),Z3413⟩,⟨⟨(R u20 Z991 20),(R (R Z5284 u15 15) u79 79),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u103 Z1808 103),Z7093,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2681,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,Z5499,Z1102,Z1102⟩,⟨Z1834,Z7309,Z1834,Z1834⟩,Z2774⟩,⟨⟨(R Z193 u84 84),(R (R Z4239 u15 15) u79 79),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1322,Z6212,Z1322,Z1322⟩,⟨Z2050,Z7548,Z2050,Z2050⟩,Z2999⟩,⟨⟨(R u65 Z440 65),(R (R Z4783 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1423 60),(R Z6652 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2281 106),(R Z7781 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3260⟩,⟨⟨Z607,(R (R Z5221 u15 15) u79 79),Z607,Z607⟩,⟨(R u93 Z1580 93),Z6872,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2528 49),Z3533⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1137 88),Z5646,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1865 u104 104),Z7379,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2815⟩,⟨⟨Z276,Z4356,Z276,Z276⟩,⟨Z1348,Z6424,Z1348,Z1348⟩,⟨(R u106 Z2171 106),Z7592,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u106 Z501 106),Z4899,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6737,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z7831 u64 64),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3314⟩,⟨⟨(R u16 Z796 16),(R (R Z5242 u15 15) u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1655 u80 80),Z6952,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2579 49),Z3617⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4016,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1183 88),Z5980,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1945,(R Z7514 u104 104),Z1945,Z1945⟩,Z2846⟩,⟨⟨(R Z321 u15 15),Z4567,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1381,(R Z6532 u64 64),Z1381,Z1381⟩,⟨Z2210,(R Z7708 u104 104),Z2210,Z2210⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z548,Z4964,Z548,Z548⟩,⟨(R u93 Z1488 93),Z6801,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u16 Z2453 16),Z3353⟩,⟨⟨(R Z933 u84 84),(R (R Z5266 u15 15) u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u106 Z1755 106),Z7029,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2628,Z3671⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4206 u15 15) u79 79),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u88 Z1247 88),Z6064,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u103 Z2019 103),Z7532,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R Z2887 u104 104)⟩,⟨⟨(R u16 Z358 16),Z4740,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1404,Z6592,Z1404,Z1404⟩,⟨Z2247,(R Z7741 u104 104),Z2247,Z2247⟩,Z3202⟩,⟨⟨Z574,Z5025,Z574,Z574⟩,⟨(R u93 Z1528 93),Z6842,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2510 113),Z3427⟩,⟨⟨(R u20 Z998 20),(R (R Z5302 u15 15) u79 79),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1818,(R Z7127 u64 64),Z1818,Z1818⟩,(R u113 Z2719 113),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3765,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z1009 20),(R (R Z5309 u15 15) u79 79),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1823,(R Z7187 u64 64),Z1823,Z1823⟩,Z2749⟩,⟨⟨Z163,(R (R Z4215 u15 15) u79 79),Z163,Z163⟩,⟨(R u88 (R Z1253 u84 84) 88),Z6088,(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z7537,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u16 Z368 16),(R (R Z4769 u15 15) u79 79),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1410,(R Z6612 u104 104),Z1410,Z1410⟩,⟨(R u60 Z2259 60),Z7748,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u16 Z582 16),Z5056,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1533 93),Z6851,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2515 113),Z3498⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨(R Z1119 u24 24),Z5537,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1839,Z7314,Z1839,Z1839⟩,Z2780⟩,⟨⟨(R u65 Z227 65),(R (R Z4250 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1331,Z6360,Z1331,Z1331⟩,⟨(R Z2055 u39 39),Z7554,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z3018⟩,⟨⟨(R Z483 u42 42),Z4844,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z6672 u64 64),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2299 45),(R Z7803 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3294⟩,⟨⟨(R Z616 u80 80),(R (R Z5226 u15 15) u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1594 93),(R Z6880 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2551 113),Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,Z5742,Z1161,Z1161⟩,⟨Z1871,Z7491,Z1871,Z1871⟩,Z2822⟩,⟨⟨Z285,Z4422,Z285,Z285⟩,⟨Z1355,Z6444,Z1355,Z1355⟩,⟨(R u106 Z2182 106),Z7618,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u60 Z3056 60)⟩,⟨⟨Z516,(R (R Z4926 u15 15) u79 79),Z516,Z516⟩,⟨(R u29 Z1468 29),Z6759,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),(R Z7842 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5248 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6957,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2591 49),Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4056 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,Z6004,Z1193,Z1193⟩,⟨Z1950,(R Z7521 u64 64),Z1950,Z1950⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u103 Z330 103),Z4608,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1390,Z6552,Z1390,Z1390⟩,⟨Z2224,Z7719,Z2224,Z2224⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z561 u79 79),Z4985,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1495 93),(R Z6817 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R (R Z2485 u80 80) u104 104) u110 110),Z3376⟩,⟨⟨Z979,(R (R Z5273 u15 15) u79 79),Z979,Z979⟩,⟨(R Z1787 u39 39),Z7085,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2660,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1042,Z5441,Z1042,Z1042⟩,⟨Z1827,(R Z7207 u104 104),Z1827,Z1827⟩,Z2757⟩,⟨⟨Z182,(R (R Z4231 u15 15) u79 79),Z182,Z182⟩,⟨(R u93 Z1287 93),Z6128,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2042,(R Z7541 u104 104),Z2042,Z2042⟩,(R u60 Z2959 60)⟩,⟨⟨(R u88 Z385 88),(R (R Z4773 u15 15) u79 79),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u20 Z1415 20),(R (R Z6628 u64 64) u104 104),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u106 Z2269 106),Z7761,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R Z3234 u64 64)⟩,⟨⟨Z593,(R (R Z5211 u15 15) u79 79),Z593,Z593⟩,⟨Z1553,(R Z6857 u104 104),Z1553,Z1553⟩,(R u113 Z2519 113),Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1125 88),Z5589,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1852,Z7347,Z1852,Z1852⟩,Z2784⟩,⟨⟨Z247,Z4326,Z247,Z247⟩,⟨Z1337,Z6384,Z1337,Z1337⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z7560 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3041⟩,⟨⟨(R u106 Z489 106),Z4870,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u60 Z1432 60),(R Z6688 u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2312 45),(R Z7809 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3304⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z5233 u15 15) u79 79),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u88 Z1637 88),Z6903,(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u113 Z2555 113),Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1175 88),Z5759,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7495,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u103 Z2830 103)⟩,⟨⟨(R u78 Z290 78),Z4518,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1359,(R Z6501 u104 104),Z1359,Z1359⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7632 u64 64),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u60 Z3066 60)⟩,⟨⟨Z536,(R (R Z4932 u15 15) u79 79),Z536,Z536⟩,⟨(R u29 Z1475 29),Z6774,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7848 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5254 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R Z6970 u64 64),Z1712,Z1712⟩,(R u113 Z2605 113),Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4194 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1231 88),Z6020,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R Z1971 u104 104) u110 110),Z7525,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z2871⟩,⟨⟨(R u103 Z342 103),Z4687,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1394,(R Z6565 u64 64),Z1394,Z1394⟩,⟨Z2236,(R Z7726 u64 64),Z2236,Z2236⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 Z566 16),Z4997,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1501 29),Z6834,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2492 49),Z3385⟩,⟨⟨(R Z985 u84 84),(R (R Z5280 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1796 103),Z7089,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R Z2678 u84 84) u124 124),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z5476,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z7285,Z1831,Z1831⟩,Z2771⟩,⟨⟨(R Z190 u84 84),(R (R Z4235 u15 15) u79 79),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1307,Z6152,Z1307,Z1307⟩,⟨Z2047,(R (R Z7545 u64 64) u104 104),Z2047,Z2047⟩,Z2990⟩,⟨⟨(R u1 Z408 1),(R (R Z4779 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1419,Z6644,Z1419,Z1419⟩,⟨Z2275,(R Z7774 u104 104),Z2275,Z2275⟩,Z3245⟩,⟨⟨Z601,(R (R Z5217 u15 15) u79 79),Z601,Z601⟩,⟨(R u29 Z1564 29),(R Z6868 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2524 49),Z3528⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1134 88),Z5620,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1859,Z7351,Z1859,Z1859⟩,Z2796⟩,⟨⟨(R Z269 u14 14),Z4336,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1345,Z6412,Z1345,Z1345⟩,⟨(R u106 Z2165 106),Z7583,(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3045⟩,⟨⟨(R u78 Z497 78),Z4889,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1445,Z6726,Z1445,Z1445⟩,⟨(R u109 Z2322 109),(R (R Z7817 u64 64) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R Z5237 u15 15) u79 79),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨Z1645,Z6949,Z1645,Z1645⟩,Z2575,Z3614⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3984 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1180 88),Z5864,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1937,(R Z7500 u64 64),Z1937,Z1937⟩,Z2840⟩,⟨⟨Z300,Z4553,Z300,Z300⟩,⟨Z1370,Z6516,Z1370,Z1370⟩,⟨Z2198,Z7700,Z2198,Z2198⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z542,Z4953,Z542,Z542⟩,⟨(R u93 Z1484 93),Z6795,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3339⟩,⟨⟨(R Z930 u84 84),(R (R Z5262 u15 15) u79 79),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1736 u42 42),(R Z7010 u104 104),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2615 113),Z3649⟩⟩,⟨⟨⟨Z141,(R (R Z4200 u15 15) u79 79),Z141,Z141⟩,⟨(R u88 Z1241 88),Z6036,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R (R Z1976 u104 104) u110 110),Z7529,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u88 Z2879 88)⟩,⟨⟨Z354,Z4736,Z354,Z354⟩,⟨Z1401,Z6580,Z1401,Z1401⟩,⟨Z2240,Z7735,Z2240,Z2240⟩,Z3183⟩,⟨⟨(R u16 Z571 16),Z5010,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1507 29),Z6839,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2507 113),Z3417⟩,⟨⟨(R u20 Z992 20),(R (R Z5298 u15 15) u79 79),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u103 Z1809 103),(R Z7094 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u49 Z2682 49),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5501,Z1114,Z1114⟩,⟨Z1835,Z7310,Z1835,Z1835⟩,Z2775⟩,⟨⟨Z194,(R (R Z4240 u15 15) u79 79),Z194,Z194⟩,⟨Z1323,(R Z6232 u64 64),Z1323,Z1323⟩,⟨(R Z2051 u39 39),Z7550,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u60 Z3002 60)⟩,⟨⟨(R u65 Z446 65),Z4808,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1424 20),Z6656,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u106 Z2283 106),(R Z7786 u64 64),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3261⟩,⟨⟨Z611,(R (R Z5222 u15 15) u79 79),Z611,Z611⟩,⟨(R u93 Z1581 93),(R Z6873 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2530 49),Z3534⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,Z5701,Z1138,Z1138⟩,⟨(R Z1866 u104 104),(R Z7382 u64 64),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u103 Z2816 103)⟩,⟨⟨Z277,Z4362,Z277,Z277⟩,⟨Z1349,Z6428,Z1349,Z1349⟩,⟨(R u106 Z2172 106),(R Z7596 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u78 Z502 78),(R (R Z4922 u15 15) u79 79),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R Z1462 u124 124),Z6742,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2331 45),Z7833,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u16 Z797 16),(R (R Z5243 u15 15) u79 79),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6953,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2587 49),Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4031,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1184 88),Z5988,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1946,Z7515,Z1946,Z1946⟩,Z2852⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4576,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1382,Z6536,Z1382,Z1382⟩,⟨Z2217,(R (R Z7711 u64 64) u104 104),Z2217,Z2217⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z554,Z4965,Z554,Z554⟩,⟨(R u93 Z1489 93),(R Z6805 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2456 u64 64),Z3355⟩,⟨⟨Z934,(R (R Z5267 u15 15) u79 79),Z934,Z934⟩,⟨(R u106 Z1756 106),Z7039,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u60 Z2645 60),Z3672⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4210 u15 15) u79 79),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 (R Z1248 u84 84) 88),Z6068,(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨(R u103 Z2022 103),Z7533,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2893⟩,⟨⟨Z360,Z4742,Z360,Z360⟩,⟨Z1406,Z6596,Z1406,Z1406⟩,⟨(R u60 Z2248 60),(R Z7742 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u16 Z576 16),Z5045,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6846,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,(R u113 Z2511 113),Z3430⟩,⟨⟨(R u20 Z999 20),(R (R Z5303 u15 15) u79 79),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1819,(R Z7146 u104 104),Z1819,Z1819⟩,(R u113 Z2720 113),Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26398 ok26398)
