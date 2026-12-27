import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s22633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963882476215304227) (lf 57349) (lf 57349)) (node (lf 4362592287) (lf 963865983540707374) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 76967290503180) (lf 843877) (lf 843877)) (lf 3326251)) (node (node (lf 42334217707533) (lf 7527055287578597376016) (lf 42334217707533) (lf 42334217707533)) (node (lf 57729259986953) (lf 954873077803057216) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908937) (lf 108862657576996) (lf 1908937) (lf 1908937)) (lf 3539291)) (node (node (lf 1288081174635470862) (lf 9297933719155262193694) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 6510223377) (lf 10403037198) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 140751447720016) (lf 16577896691) (lf 16577896691)) (lf 918823943845543952)) (node (node (lf 61026049777679) (lf 117653516058664) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332287348821) (lf 134148673929304) (lf 53332287348821) (lf 53332287348821)) (lf 9445872513899808129212) (lf 918841537910636588))) (node (node (node (lf 1597579) (lf 1144030866671910996) (lf 1597579) (lf 1597579)) (node (lf 21475369020) (lf 7896125293534955274286) (lf 21475369020) (lf 21475369020)) (node (lf 7047258181) (lf 8560181039900245147660) (lf 7047258181) (lf 7047258181)) (lf 3473719)) (node (node (lf 25840603750411) (lf 918813493921497104) (lf 25840603750411) (lf 25840603750411)) (node (lf 1044949476249747652) (lf 1144031961552699456) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792233005) (lf 882796792335859750) (lf 68726792233005) (lf 68726792233005)) (lf 3178861)) (node (node (lf 1466531) (lf 1008893184392462366) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 1071947981182058534) (lf 5839167571) (lf 5839167571)) (lf 16980549861) (lf 89620801290270)) (node (node (lf 133052920774802) (lf 7822203208151649861676) (lf 133052920774802) (lf 133052920774802)) (node (lf 2056413) (lf 1044912086343319560) (lf 2056413) (lf 2056413)) (lf 17249067233) (lf 109964249595956))) (node (node (node (lf 1105927) (lf 6420178585559972954128) (lf 1105927) (lf 1105927)) (node (lf 125908377215173) (lf 112155286831156) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 180244) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162439)) (node (node (lf 44531361898509) (lf 9298059812248247402512) (lf 44531361898509) (lf 44531361898509)) (node (lf 12249124496039062568972) (lf 8265096220299510841420) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127393965) (lf 127556637229126) (lf 139104127393965) (lf 139104127393965)) (lf 3375485)) (node (node (lf 1035923583015338118) (lf 7822320294045380313118) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972254741) (lf 16510050422) (lf 48933972254741) (lf 48933972254741)) (lf 16577880279) (lf 963877533244899358)) (node (node (lf 1007677) (lf 963864884029161516) (lf 1007677) (lf 1007677)) (node (lf 16980353237) (lf 140748494503944) (lf 16980353237) (lf 16980353237)) (lf 3482023) (lf 123156241842230))) (node (node (node (lf 9740205138888510980100) (lf 1134986279256391696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 118210990497927) (lf 1144052852273938484) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 13288128534) (lf 16577781959) (lf 16577781959)) (lf 3391829)) (node (node (lf 5704687637) (lf 783713199668396062) (lf 5704687637) (lf 5704687637)) (node (lf 7449747471) (lf 2056200) (lf 7449747471) (lf 7449747471)) (node (lf 16040960209) (lf 936856480538820676) (lf 16040960209) (lf 16040960209)) (lf 711647910458277904)) (node (node (lf 59926403915789) (lf 9371954882630858309662) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426915254355) (lf 138001997561926) (lf 65426915254355) (lf 65426915254355)) (lf 2105577) (lf 112163272884264)) (node (node (lf 1548349) (lf 9371909854331165917228) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 936857579513495560) (lf 17114587351) (lf 17114587351)) (lf 3440925) (lf 123151745310784)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008918479804039244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8523341879) (lf 900815587818078254) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 1044912086343401484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506477)) (node (node (lf 112711552868493) (lf 9371729694952907980816) (lf 112711552868493) (lf 112711552868493)) (node (lf 57730333745221) (lf 1144024264971190336) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960491) (lf 129753378816036) (lf 7449960491) (lf 7449960491)) (lf 3473761)) (node (node (lf 1302673) (lf 7379481342685233922078) (lf 1302673) (lf 1302673)) (node (lf 53331750363153) (lf 1269780) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 140753058463832) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 954870333050617872)) (node (node (lf 11142328850567594852366) (lf 954873077803057192) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549291054346977364) (lf 17181925464) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 14093884496544902398014) (lf 1144008871808172067))) (node (node (node (lf 872488965) (lf 1135024766928781398) (lf 872488965) (lf 872488965)) (node (lf 680003) (lf 8265096203806836424750) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 891790796242731022) (lf 7315693605) (lf 7315693605)) (lf 3506491)) (node (node (lf 96216999387275) (lf 1143993478645465104) (lf 96216999387275) (lf 96216999387275)) (node (lf 127557309112516) (lf 7822338331533634011208) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906726061) (lf 1044926379995103270) (lf 15906726061) (lf 15906726061)) (lf 3482023)) (node (node (lf 125905692565637) (lf 918821190502891550) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430150867) (lf 16845946950) (lf 14430150867) (lf 14430150867)) (lf 1135041812513980628) (lf 89620801388574)) (node (node (lf 33538661720085) (lf 94562295382060) (lf 33538661720085) (lf 33538661720085)) (node (lf 2056415) (lf 107756703088648) (lf 2056415) (lf 2056415)) (lf 17249050849) (lf 123151745187875))) (node (node (node (lf 4764803079) (lf 7526983229984559317008) (lf 4764803079) (lf 4764803079)) (node (lf 8412670172896167502018) (lf 138546787123252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 107758045659156) (lf 7047274535) (lf 7047274535)) (lf 3391821)) (node (node (lf 1225023080250851336) (lf 8265060158517142978576) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 130306960629957) (lf 9298167931624653324364) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438291503) (lf 127557308317776) (lf 69826438291503) (lf 69826438291503)) (lf 3473789)) (node (node (lf 57727112224777) (lf 7822338308443889827870) (lf 57727112224777) (lf 57727112224777)) (node (lf 12544182333624451366932) (lf 1130512371275055172) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 140204310421719) (lf 1134996726899245086)) (node (node (lf 11585104751533025017898) (lf 7527172396562072010796) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 794719) (lf 140748628738056) (lf 794719) (lf 794719)) (lf 3211529) (lf 139646432993334))) (node (node (node (lf 1006739467) (lf 774698305040252944) (lf 1006739467) (lf 1006739467)) (node (lf 8486466154191170060422) (lf 117653516058678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 15972810774) (lf 1908841) (lf 1908841)) (lf 3359063)) (node (node (lf 10256777031044682629126) (lf 900806791724859422) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12322920488879407054918) (lf 16845045768) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17248919785) (lf 140750642413636) (lf 17248919785) (lf 17248919785)) (lf 783705504496336912)) (node (node (lf 11068532865973856059404) (lf 900815587817930792) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 65426781003799) (lf 140750776918086) (lf 65426781003799) (lf 65426781003799)) (lf 2072827) (lf 123156241842216)) (node (node (lf 8389140541) (lf 95661135921198) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 1107994367903711240) (lf 1843297) (lf 1843297)) (lf 3359007) (lf 139646432968739)))) (node (node (node (node (lf 1335429) (lf 963886874261880899) (lf 1335429) (lf 1335429)) (node (lf 12819226783) (lf 1008901980485582894) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 114358605185036) (lf 1876163) (lf 1876163)) (lf 3375413)) (node (node (lf 918828891648401546) (lf 918813493921480720) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 48933703852041) (lf 1135019264605519936) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 8560181053094384680996) (lf 16040943819) (lf 16040943819)) (lf 3162467)) (node (node (lf 1335331) (lf 8264925058224903012382) (lf 1335331) (lf 1335331)) (node (lf 15101206733) (lf 138004279394326) (lf 15101206733) (lf 15101206733)) (lf 68727329300533) (lf 1008913528579162128)) (node (node (lf 855780147877691534) (lf 1008918473160097832) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 778323) (lf 140753327054956) (lf 778323) (lf 778323)) (lf 9445881521099734106302) (lf 95662008352814))) (node (node (node (lf 2483134469) (lf 1135030264486920288) (lf 2483134469) (lf 2483134469)) (node (lf 1728707) (lf 9371909855430677545006) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 108861181181966) (lf 15638241477) (lf 15638241477)) (lf 3440961)) (node (node (lf 96217938911367) (lf 963849490866372624) (lf 96217938911367) (lf 96217938911367)) (node (lf 1679437) (lf 8265096218100487585864) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 114362363281476) (lf 16980484325) (lf 16980484325)) (lf 3342709)) (node (node (lf 125355399856260) (lf 900806791725056030) (lf 125355399856260) (lf 125355399856260)) (node (lf 14430134419) (lf 2056280) (lf 14430134419) (lf 14430134419)) (lf 69826975162455) (lf 900827138461597726)) (node (node (lf 11363716799950764785684) (lf 1135001672419278892) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728667) (lf 91262015422472) (lf 1728667) (lf 1728667)) (lf 3195139) (lf 138549404860468))) (node (node (node (lf 4765048839) (lf 9371657637358869921808) (lf 4765048839) (lf 4765048839)) (node (lf 8412670172895966150788) (lf 1144024264971190324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 127550328864788) (lf 7986798631) (lf 7986798631)) (lf 3359055)) (node (node (lf 114358941237388) (lf 8265096187314162008080) (lf 114358941237388) (lf 114358941237388)) (node (lf 8707800064226900869260) (lf 9298167936022699835476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943791) (lf 16509747288) (lf 16040943791) (lf 16040943791)) (lf 3383707)) (node (node (lf 90068884478223274941366282) (lf 9371864810638310735902) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134705007206597) (lf 138001863344196) (lf 134705007206597) (lf 134705007206597)) (lf 16577896681) (lf 1144021518340046878)) (node (node (lf 1548443) (lf 7896125292435443646508) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 720904) (lf 8523604055) (lf 8523604055)) (lf 3408145) (lf 112161125400640))) (node (node (node (lf 11476787339) (lf 7895981161854204739600) (lf 11476787339) (lf 11476787339)) (node (lf 48933166964805) (lf 1008916274136809526) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282128667113555558440) (lf 114355115524118) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211609)) (node (node (lf 1269899) (lf 6420241643651337650206) (lf 1269899) (lf 1269899)) (node (lf 12322920488879407022094) (lf 137998104690700) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1153052362330144976) (lf 1153035867104346182) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 89619861782544)) (node (node (lf 846771849111306380) (lf 109955995041832) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 103367511432038389123694614) (lf 1130531063778312272) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2072701) (lf 783720904101576748)) (node (node (lf 499757) (lf 954858784151732270) (lf 499757) (lf 499757)) (node (lf 193520556818512) (lf 140751447654408) (lf 193520556818512) (lf 193520556818512)) (lf 3490079) (lf 954873077803057219)))) (node (node (node (node (lf 1335431) (lf 1008922871206674499) (lf 1335431) (lf 1335431)) (node (lf 175926223028284) (lf 7822320302841473335342) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990891) (lf 882782498684698636) (lf 1990891) (lf 1990891)) (lf 3506485)) (node (node (lf 17043571204103) (lf 1134986279256490000) (lf 17043571204103) (lf 17043571204103)) (node (lf 114912455614661) (lf 1135023662652096576) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478797) (lf 107763280150566) (lf 68726792478797) (lf 68726792478797)) (lf 3342691)) (node (node (lf 417827) (lf 900806791724957726) (lf 417827) (lf 417827)) (node (lf 14027399313) (lf 140748495216676) (lf 14027399313) (lf 14027399313)) (lf 13724904574675183108148) (lf 1144021517400522768)) (node (node (lf 1071961176664227982) (lf 1144037459110920232) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1558312547588390986) (lf 9395339272) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 17249067261) (lf 1008913530592428078))) (node (node (node (lf 4630814725) (lf 1144052852273938499) (lf 4630814725) (lf 4630814725)) (node (lf 97926681079912863791333380) (lf 4295409716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 17181032462) (lf 15906676901) (lf 15906676901)) (lf 3547567)) (node (node (lf 783713206245908614) (lf 7527172381168909221904) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 59928551661581) (lf 9371909869724328706120) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484269) (lf 135253084520516) (lf 16980484269) (lf 16980484269)) (lf 3342711)) (node (node (lf 88859811120682653817520134) (lf 1008893184392560670) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933972369429) (lf 16846258284) (lf 48933972369429) (lf 48933972369429)) (lf 13798732086116386390102) (lf 954852741804097566)) (node (node (lf 11437512784544503578662) (lf 1135001672419295276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 11006148616) (lf 15101305045) (lf 15101305045)) (lf 3293443) (lf 112155286855734))) (node (node (node (lf 22541129293831) (lf 79169132494864) (lf 22541129293831) (lf 22541129293831)) (node (lf 5839052807) (lf 1144030862041055284) (lf 5839052807) (lf 5839052807)) (node (lf 15638257831) (lf 1107975676205760534) (lf 15638257831) (lf 15638257831)) (lf 3162451)) (node (node (lf 115460667555987) (lf 9298122862643030704144) (lf 115460667555987) (lf 115460667555987)) (node (lf 5436432455) (lf 9371954913417183887446) (lf 5436432455) (lf 5436432455)) (node (lf 140203773452463) (lf 17181884534) (lf 140203773452463) (lf 140203773452463)) (lf 3506559)) (node (node (lf 8633859947400709554314) (lf 8265105202209998159902) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134154714497220) (lf 140754334285892) (lf 134154714497220) (lf 134154714497220)) (lf 2023657) (lf 10939269160)) (node (node (lf 1564827) (lf 8265096202707324796972) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 936856480001851400) (lf 8523603999) (lf 8523603999)) (lf 3277077) (lf 116553870237760))) (node (node (node (lf 5167489035) (lf 783705503489703952) (lf 5167489035) (lf 5167489035)) (node (lf 57729796874311) (lf 1135024762163740726) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 91270471270436) (lf 15638257865) (lf 15638257865)) (lf 3359067)) (node (node (lf 156134677839884) (lf 7527046288075924013086) (lf 156134677839884) (lf 156134677839884)) (node (lf 6510223437) (lf 137998105247756) (lf 6510223437) (lf 6510223437)) (node (lf 140753462165712) (lf 9003056051943247773766) (lf 140753462165712) (lf 140753462165712)) (lf 79169334018064)) (node (node (lf 8707709974640019669132) (lf 123151745204264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122060220809414) (lf 140754334384208) (lf 122060220809414) (lf 122060220809414)) (lf 139104664527037) (lf 94568939257900)) (node (node (lf 16912982188) (lf 1144009971319865390) (lf 16912982188) (lf 16912982188)) (node (lf 15101305041) (lf 1108013059601661960) (lf 15101305041) (lf 15101305041)) (lf 3260711) (lf 1135017065582231619))))) (node (node (node (node (node (lf 548869) (lf 963882476215304259) (lf 548869) (lf 548869)) (node (lf 8523358271) (lf 1008901980485500974) (lf 8523358271) (lf 8523358271)) (node (lf 827459) (lf 9395404812) (lf 827459) (lf 827459)) (lf 3375405)) (node (node (lf 5167489029) (lf 7822203192758487072784) (lf 5167489029) (lf 5167489029)) (node (lf 48933703852101) (lf 963880277192015936) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976939) (lf 114360215797796) (lf 7449976939) (lf 7449976939)) (lf 3318163)) (node (node (lf 10551960982613777367054) (lf 9371720695450234617886) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 53331750395977) (lf 16845488142) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 1153049061915164752) (lf 16443662547) (lf 16443662547)) (lf 918813493921603600)) (node (node (lf 11142112669538808283150) (lf 123151745286184) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48934106603593) (lf 138005084799064) (lf 48934106603593) (lf 48934106603593)) (lf 9335178535360133824700) (lf 954857684640227372))) (node (node (node (lf 1597587) (lf 1008923970718318627) (lf 1597587) (lf 1597587)) (node (lf 565315) (lf 8265060175009817395246) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1044912086343942156) (lf 7047258149) (lf 7047258149)) (lf 3359035)) (node (node (lf 2080497675) (lf 954842291477331984) (lf 2080497675) (lf 2080497675)) (node (lf 114362699792580) (lf 1135030259721961536) (lf 114362699792580) (lf 114362699792580)) (node (lf 13429720636300764741676) (lf 891803991590617126) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3244397)) (node (node (lf 29140078370853) (lf 1134993975837884446) (lf 29140078370853) (lf 29140078370853)) (node (lf 7718232147) (lf 13154607172) (lf 7718232147) (lf 7718232147)) (lf 16980549845) (lf 86865915314206)) (node (node (lf 29140480991253) (lf 7895990184446622285868) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810587) (lf 140746883694600) (lf 1810587) (lf 1810587)) (lf 17249067233) (lf 112161125400628))) (node (node (node (lf 1006706695) (lf 711647909451644944) (lf 1006706695) (lf 1006706695)) (node (lf 117111478853765) (lf 116553870213172) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 11006148628) (lf 7449944167) (lf 7449944167)) (lf 3211591)) (node (node (lf 44531361898505) (lf 9371846788543219826704) (lf 44531361898505) (lf 44531361898505)) (node (lf 114912724082885) (lf 9371900864724097204300) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 135253218738246) (lf 1957999) (lf 1957999)) (lf 3391869)) (node (node (lf 22542605918217) (lf 8265042151815214858270) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327403610133) (lf 2097307) (lf 64327403610133) (lf 64327403610133)) (lf 17114783975) (lf 1008893184392323102)) (node (node (lf 516139) (lf 1008900880973955116) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 11140382728) (lf 16980353229) (lf 16980353229)) (lf 3514795) (lf 123151745310774))) (node (node (node (lf 9740205152082650513412) (lf 1143993478645350416) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1035945575462789314) (lf 109955995140150) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781927) (lf 13959299094) (lf 16577781927) (lf 16577781927)) (lf 3424597)) (node (node (lf 10182981059645083369476) (lf 86864908582942) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7449698375) (lf 138001863180296) (lf 7449698375) (lf 7449698375)) (node (lf 17248936169) (lf 8560226106682844512324) (lf 17248936169) (lf 17248936169)) (lf 89619861667856)) (node (node (lf 11068316684945203691532) (lf 9372080983420424912926) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 65426915254343) (lf 1130531063107223622) (lf 65426915254343) (lf 65426915254343)) (lf 140753999134952) (lf 116559171977256)) (node (node (lf 4362575925) (lf 9298167914032467279916) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 108857557303304) (lf 14967038111) (lf 14967038111)) (lf 3473693) (lf 123158389325888)))) (node (node (node (node (lf 1106053) (lf 1135019264605519939) (lf 1106053) (lf 1106053)) (node (lf 4228243487) (lf 918829986595995694) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 90169349013516) (lf 1892581) (lf 1892581)) (lf 3359023)) (node (node (lf 112711552835717) (lf 79168461504528) (lf 112711552835717) (lf 112711552835717)) (node (lf 48933166948361) (lf 954875276826345536) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 130852890460196) (lf 16040960235) (lf 16040960235)) (lf 3490145)) (node (node (lf 1843359) (lf 7527055295275178770462) (lf 1843359) (lf 1843359)) (node (lf 123709085556937) (lf 138002668584980) (lf 123709085556937) (lf 123709085556937)) (lf 2007157) (lf 963849490866135056)) (node (node (lf 11142328850567594819598) (lf 1008916274136809512) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549287205854937160) (lf 1130537662458789992) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 14093884496544365527102) (lf 1144008874291871788))) (node (node (node (lf 1409359877) (lf 1144031961552699459) (lf 1409359877) (lf 1409359877)) (node (lf 1614019) (lf 9298113871936450363438) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 78071231332366) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 96216999387271) (lf 900799095143661584) (lf 96216999387271) (lf 96216999387271)) (node (lf 630859) (lf 8265060189303468556360) (lf 630859) (lf 630859)) (node (lf 139104127639757) (lf 140748629147686) (lf 139104127639757) (lf 139104127639757)) (lf 3195253)) (node (node (lf 94569074278532) (lf 1008893184392478750) (lf 94569074278532) (lf 94569074278532)) (node (lf 16309199059) (lf 13959913552) (lf 16309199059) (lf 16309199059)) (lf 2023543) (lf 86865915412510)) (node (node (lf 64324987297813) (lf 900814488306352172) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826971) (lf 108856348934152) (lf 1826971) (lf 1826971)) (lf 2105569) (lf 123156241842228))) (node (node (node (lf 1543626759) (lf 7822131135164449013776) (lf 1543626759) (lf 1543626759)) (node (lf 7822338331541218279556) (lf 139646432968756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986864231) (lf 1044942872669356052) (lf 7986864231) (lf 7986864231)) (lf 3440973)) (node (node (lf 1225023080250834952) (lf 9298077826646756917264) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 130305886822541) (lf 9371954907919625748556) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 17181573200) (lf 7449927727) (lf 7449927727)) (lf 3506557)) (node (node (lf 1333088032240467976) (lf 7896125284738862252062) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12544308436063486623764) (lf 936856485035114564) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 140204310323415) (lf 1134993975838007326)) (node (node (lf 1564861) (lf 8265042159511796252716) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 13153894408) (lf 8523620447) (lf 8523620447)) (lf 3293449) (lf 109962102112320))) (node (node (node (lf 2885787659) (lf 7379472327789397770256) (lf 2885787659) (lf 2885787659)) (node (lf 1035945575395639430) (lf 123151745286198) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621353597059760200) (lf 16509747222) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3424599)) (node (node (lf 10256777044238822162438) (lf 918821190502776862) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12322848423588385046542) (lf 138004279394312) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 15906709713) (lf 1153049061109858372) (lf 15906709713) (lf 15906709713)) (lf 79168327147536)) (node (node (lf 11068532865973856010252) (lf 918829986595848232) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 65426780905495) (lf 140754334302278) (lf 65426780905495) (lf 65426780905495)) (lf 2089211) (lf 123158389325864)) (node (node (lf 4094074925) (lf 95661807009838) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457315920) (lf 140750776483848) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408159) (lf 139646432993344)))) (node (node (node (node (lf 1597573) (lf 963886881576763476) (lf 1597573) (lf 1597573)) (node (lf 17114325167) (lf 1135002771931004974) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 9395961868) (lf 1925351) (lf 1925351)) (lf 3391797)) (node (node (lf 918828891648401540) (lf 954842291477315600) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 57729796874249) (lf 1144026463994478656) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 9076689887159191650340) (lf 16040943787) (lf 16040943787)) (lf 3228003)) (node (node (lf 303139) (lf 9297942726354516951070) (lf 303139) (lf 303139)) (node (lf 14027432081) (lf 130852286480406) (lf 14027432081) (lf 14027432081)) (lf 68727329169461) (lf 1134996725959720976)) (node (node (lf 1071961176664260774) (lf 1144026463994478632) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778315) (lf 1130537662861443182) (lf 778315) (lf 778315)) (lf 9445881521099733975230) (lf 95662008434734))) (node (node (node (lf 4630618117) (lf 1144037459110920227) (lf 4630618117) (lf 4630618117)) (node (lf 1613893) (lf 9298167915131978907694) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 114358739402766) (lf 15638241445) (lf 15638241445)) (lf 3473729)) (node (node (lf 711647915559436422) (lf 1008885487811166224) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 59928820162629) (lf 9298113886230101524552) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676941) (lf 13154058308) (lf 15906676941) (lf 15906676941)) (lf 3211639)) (node (node (lf 1026915284114751620) (lf 918821190502973470) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16309182611) (lf 15570526312) (lf 16309182611) (lf 16309182611)) (lf 69826975162423) (lf 918821190502735902)) (node (node (lf 65424633258007) (lf 1144008871808237612) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056395) (lf 180232) (lf 2056395) (lf 2056395)) (lf 3219847) (lf 139646432870435))) (node (node (node (lf 11208351879) (lf 774698303698042896) (lf 11208351879) (lf 11208351879)) (node (lf 1630279) (lf 954875276826345524) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 11006148630) (lf 6912794663) (lf 6912794663)) (lf 3408207)) (node (node (lf 1543675923) (lf 9298113855443775946768) (lf 1543675923) (lf 1543675923)) (node (lf 8707854109071898132620) (lf 9371954912317672259668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 2097240) (lf 17114718439) (lf 17114718439)) (lf 3408255)) (node (node (lf 11745468587) (lf 8265096195010743402526) (lf 11745468587) (lf 11745468587)) (node (lf 1098999269653364932) (lf 1130531062973005892) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2023669) (lf 94568939094056)) (node (node (lf 2056381) (lf 8265060173910305767468) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 15570108424) (lf 6376054815) (lf 6376054815)) (lf 3457297) (lf 112155286855744))) (node (node (node (lf 1155085) (lf 8264916043329066860560) (lf 1155085) (lf 1155085)) (node (lf 57729259987013) (lf 1008918473160097846) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621353597059530792) (lf 140751447654422) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3227993)) (node (node (lf 19059081228) (lf 774706000816341022) (lf 19059081228) (lf 19059081228)) (node (lf 12322920488879004368910) (lf 10403020812) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 140753462198504) (lf 1044943972181147718) (lf 140753462198504) (lf 140753462198504)) (lf 79169333936144)) (node (node (lf 1062952877763674276) (lf 112155286732840) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 135804116164807) (lf 1130533262801600592) (lf 135804116164807) (lf 135804116164807)) (lf 14020088513050675347516) (lf 878297596391964716)) (node (node (lf 8389107757) (lf 963865983540690990) (lf 8389107757) (lf 8389107757)) (node (lf 193520556769360) (lf 127550328864776) (lf 193520556769360) (lf 193520556769360)) (lf 3522847) (lf 954873085252239432)))) (node (node (node (node (lf 1597575) (lf 1008922877850550356) (lf 1597575) (lf 1597575)) (node (lf 175926223028284) (lf 8265042160611307880494) (lf 175926223028284) (lf 175926223028284)) (node (lf 1597603) (lf 8560172032700990390284) (lf 1597603) (lf 1597603)) (lf 3522869)) (node (node (lf 25840603766799) (lf 1143993478645448720) (lf 25840603766799) (lf 25840603766799)) (node (lf 128106595147973) (lf 1144030862041055296) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478765) (lf 114360350015526) (lf 68726792478765) (lf 68726792478765)) (lf 3211625)) (node (node (lf 1351843) (lf 918821190502875166) (lf 1351843) (lf 1351843)) (node (lf 15101206673) (lf 11141341222) (lf 15101206673) (lf 15101206673)) (lf 16980549875) (lf 89620801191966)) (node (node (lf 8781505959233624260750) (lf 783720896652492844) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827037) (lf 882782497342062600) (lf 1827037) (lf 1827037)) (lf 17249067261) (lf 1135002771931029550))) (node (node (node (lf 11074117765) (lf 1144052856904466556) (lf 11074117765) (lf 11074117765)) (node (lf 97926681115941660810297348) (lf 123151745204276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 891790797451083790) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 783713206178758790) (lf 7822320286348798918672) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12249124497688531386436) (lf 9298167929425630068808) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906480301) (lf 17181474884) (lf 15906480301) (lf 15906480301)) (lf 3449251)) (node (node (lf 95668720124038) (lf 1134993975837982750) (lf 95668720124038) (lf 95668720124038)) (node (lf 46734814781461) (lf 15973179502) (lf 46734814781461) (lf 46734814781461)) (lf 13798732086116386390070) (lf 954849988058832926)) (node (node (lf 11437512784544503578646) (lf 900814488306450476) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305037) (lf 882795691481792520) (lf 15101305037) (lf 15101305037)) (lf 3326211) (lf 116553870237750))) (node (node (node (lf 40133315338247) (lf 900799095143464976) (lf 40133315338247) (lf 40133315338247)) (node (lf 6912794631) (lf 1008923970718318644) (lf 6912794631) (lf 6912794631)) (node (lf 16577847527) (lf 11140382742) (lf 16577847527) (lf 16577847527)) (lf 3293523)) (node (node (lf 3556941843) (lf 9371909838938003128336) (lf 3556941843) (lf 3556941843)) (node (lf 7449747531) (lf 9372081019704308629600) (lf 7449747531) (lf 7449747531)) (node (lf 1144045712696983726) (lf 7674737355146901635140) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 89620801413150)) (node (node (lf 1417261) (lf 9298122870339612098590) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364932) (lf 936857584546742342) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17248985321) (lf 109962102112296)) (node (node (lf 1400987) (lf 9298113870836938735660) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 107758045659144) (lf 15101321431) (lf 15101321431)) (lf 3162391) (lf 116561319460928))) (node (node (node (lf 1140957189) (lf 783705503623921680) (lf 1140957189) (lf 1140957189)) (node (lf 44535120453641) (lf 1135030259721961526) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 7305658340891777351716) (lf 15638257865) (lf 15638257865)) (lf 3391835)) (node (node (lf 1302559) (lf 7822194193255813709854) (lf 1302559) (lf 1302559)) (node (lf 5436448785) (lf 1130531059214909452) (lf 5436448785) (lf 5436448785)) (node (lf 140753327947984) (lf 9076843028238220197958) (lf 140753327947984) (lf 140753327947984)) (lf 900799095143424016)) (node (node (lf 1062952877763625100) (lf 109955995140136) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135254830145746) (lf 138004279394392) (lf 135254830145746) (lf 135254830145746)) (lf 9445872513900345131228) (lf 900814488306475052)) (node (node (lf 1564735) (lf 95661807026222) (lf 1564735) (lf 1564735)) (node (lf 17248821469) (lf 140753058463752) (lf 17248821469) (lf 17248821469)) (lf 3457321) (lf 1135017070347386952))))) (node (node (node (node (node (lf 548871) (lf 1008918477656555596) (lf 548871) (lf 548871)) (node (lf 4228309039) (lf 1135002771930923054) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 882782497342144524) (lf 843843) (lf 843843)) (lf 3391789)) (node (node (lf 5167751181) (lf 7895990169053459496976) (lf 5167751181) (lf 5167751181)) (node (lf 57729796874309) (lf 1008916274136809536) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742795) (lf 11006574628) (lf 7315742795) (lf 7315742795)) (lf 3375457)) (node (node (lf 14966579343) (lf 783713200071098398) (lf 14966579343) (lf 14966579343)) (node (lf 44535388905489) (lf 140747891392526) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880275) (lf 1153056758496673872) (lf 16577880275) (lf 16577880275)) (lf 954852740864573456)) (node (node (lf 11142328850567594852390) (lf 138546787123240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53332287348809) (lf 17181139032) (lf 53332287348809) (lf 53332287348809)) (lf 2089087) (lf 1008900880973791267))) (node (node (node (lf 7158066364012550996100) (lf 1008923970718318659) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 581699) (lf 9298077843139431333934) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 140746884317196) (lf 7852630117) (lf 7852630117)) (lf 3391803)) (node (node (lf 2080497671) (lf 1008885487811084304) (lf 2080497671) (lf 2080497671)) (node (lf 127556839325892) (lf 1144037459110920256) (lf 127556839325892) (lf 127556839325892)) (node (lf 16980484331) (lf 8560181054193896308774) (lf 16980484331) (lf 16980484331)) (lf 3260781)) (node (node (lf 88255274378863047984037892) (lf 1144001175226843166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5839151123) (lf 16845930564) (lf 5839151123) (lf 5839151123)) (lf 16443547861) (lf 89620801306654)) (node (node (lf 64324987412517) (lf 8264925065921484406828) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827027) (lf 9529573384) (lf 1827027) (lf 1827027)) (lf 2105597) (lf 116561319460916))) (node (node (node (lf 1543577607) (lf 711647910256951312) (lf 1543577607) (lf 1543577607)) (node (lf 125908377247941) (lf 117653516058676) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986815079) (lf 13288128532) (lf 7986815079) (lf 7986815079)) (lf 3260743)) (node (node (lf 44531361882121) (lf 7822338300747308433424) (lf 44531361882121) (lf 44531361882121)) (node (lf 130306155323589) (lf 8265105227498765598796) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735147) (lf 17181491270) (lf 8523735147) (lf 8523735147)) (lf 3416479)) (node (node (lf 57727112241189) (lf 9298059819944828796958) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327135043605) (lf 2097403) (lf 64327135043605) (lf 64327135043605)) (lf 17114783959) (lf 1008893184392585246)) (node (node (lf 1007679) (lf 1135001672419377196) (lf 1007679) (lf 1007679)) (node (lf 1826911) (lf 891803990382395400) (lf 1826911) (lf 1826911)) (lf 3547567) (lf 138549404860470))) (node (node (node (lf 9740205152083120300038) (lf 6420241635954756255760) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 963880284776317062) (lf 112155286831158) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15503777959) (lf 720918) (lf 15503777959) (lf 15503777959)) (lf 3490133)) (node (node (lf 47832447049751) (lf 86865042800670) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449698319) (lf 138001997414408) (lf 7449698319) (lf 7449698319)) (node (lf 16040927441) (lf 1153035866970128452) (lf 16040927441) (lf 16040927441)) (lf 774708755769425936)) (node (node (lf 11068532865973856059428) (lf 918828887084204072) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48934106488855) (lf 1071965573368102982) (lf 48934106488855) (lf 48934106488855)) (lf 1024123) (lf 116561319460904)) (node (node (lf 4362575917) (lf 9371954890327439704108) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 1044943972181000200) (lf 17114587295) (lf 17114587295)) (lf 3490077) (lf 138549404860480)))) (node (node (node (node (lf 1138821) (lf 1144026463994478659) (lf 1138821) (lf 1138821)) (node (lf 8523341871) (lf 954858784151830574) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 91268860657676) (lf 1925349) (lf 1925349)) (lf 3457327)) (node (node (lf 774698310208405636) (lf 79169132593168) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 57729259970569) (lf 963882476215304256) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 17181212708) (lf 15906726091) (lf 15906726091)) (lf 3514795)) (node (node (lf 1843345) (lf 7822203200455068467230) (lf 1843345) (lf 1843345)) (node (lf 14027432137) (lf 138004547862548) (lf 14027432137) (lf 14027432137)) (lf 68727329415253) (lf 963859940119330832)) (node (node (lf 131403384971407) (lf 1144024264971190312) (lf 131403384971407) (lf 131403384971407)) (node (lf 1549291054346977352) (lf 140753058619496) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 115457101795695841518534718) (lf 1144008871808360492))) (node (node (node (lf 4630585349) (lf 1144031966183538774) (lf 4630585349) (lf 4630585349)) (node (lf 1630403) (lf 9371900848231422787630) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1107963581577740302) (lf 7852564517) (lf 7852564517)) (lf 3375425)) (node (node (lf 96217938927759) (lf 918813493921579024) (lf 96217938927759) (lf 96217938927759)) (node (lf 15772262603) (lf 9298077857433082495048) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 1153049059096592422) (lf 139104127639725) (lf 139104127639725)) (lf 3228021)) (node (node (lf 125355869642914) (lf 1134993975837900830) (lf 125355869642914) (lf 125355869642914)) (node (lf 14295916691) (lf 16846028880) (lf 14295916691) (lf 14295916691)) (lf 69826975260759) (lf 900809546275553310)) (node (node (lf 11363464594523139899412) (lf 918828887084269612) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1728715) (lf 5905743880) (lf 1728715) (lf 1728715)) (lf 3162371) (lf 123151745310772))) (node (node (node (lf 2617434119) (lf 7895918111459421437968) (lf 2617434119) (lf 2617434119)) (node (lf 8412634141899923931268) (lf 918844280247222324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 108857557303316) (lf 7449927751) (lf 7449927751)) (lf 3457357)) (node (node (lf 14026940559) (lf 9371864802941729341456) (lf 14026940559) (lf 14026940559)) (node (lf 8707854109071898132676) (lf 9372081008709192351820) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 15570108504) (lf 8523735087) (lf 8523735087)) (lf 3539325)) (node (node (lf 1400875) (lf 8265060166213724373022) (lf 1400875) (lf 1400875)) (node (lf 12544308434414017740820) (lf 1130517868833275972) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1144050111280365782) (lf 1135014319085289502)) (node (node (lf 1548467) (lf 9371846803936382615596) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 13288128520) (lf 6510338079) (lf 6510338079)) (lf 3326217) (lf 109955995164736))) (node (node (node (lf 2885804043) (lf 7527046280379342618640) (lf 2885804043) (lf 2885804043)) (node (lf 1646665) (lf 138546787123254) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760168) (lf 108857557303318) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3539287)) (node (node (lf 1302683) (lf 1008893184392364062) (lf 1302683) (lf 1302683)) (node (lf 12322920481182422974478) (lf 17180876808) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 17248919761) (lf 936857580050448454) (lf 17248919761) (lf 17248919761)) (lf 89619861766160)) (node (node (lf 103915460010125) (lf 1008901980485435432) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215151174) (lf 114359611883600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056435) (lf 138549404860456)) (node (node (lf 499765) (lf 900815587817979950) (lf 499765) (lf 499765)) (node (lf 1585320401457315920) (lf 114355115524104) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440927) (lf 918844280247222339)))) (node (node (node (node (lf 1138823) (lf 1008922871206674467) (lf 1138823) (lf 1138823)) (node (lf 17114325151) (lf 1144009971319963694) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 127552744914956) (lf 1990887) (lf 1990887)) (lf 3424565)) (node (node (lf 1171471) (lf 963849490866274320) (lf 1171471) (lf 1171471)) (node (lf 57730333745161) (lf 963886874261880896) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 1107975676206186532) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260771)) (node (node (lf 319523) (lf 9371729702649489375262) (lf 319523) (lf 319523)) (node (lf 15101206729) (lf 11007123492) (lf 15101206729) (lf 15101206729)) (lf 13724936101522781798484) (lf 1134986279256612880)) (node (node (lf 1071952929991475342) (lf 1008922871206674472) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 680011) (lf 140753863925876) (lf 680011) (lf 680011)) (lf 9445881521099197104318) (lf 918829986596020270))) (node (node (node (lf 2483200005) (lf 1144037459110920259) (lf 2483200005) (lf 2483200005)) (node (lf 46734412161093) (lf 9371954891426951331886) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 9530179598) (lf 16443613413) (lf 16443613413)) (lf 3506497)) (node (node (lf 783705509597364358) (lf 1134986279256588304) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 44535388872717) (lf 9371900862525073948744) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 127556503011396) (lf 15906676909) (lf 15906676909)) (lf 3252619)) (node (node (lf 1368103) (lf 954849988058808350) (lf 1368103) (lf 1368103)) (node (lf 8929188018558074372242) (lf 16846225512) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 69826975031351) (lf 918823944785068062)) (node (node (lf 65424633159703) (lf 94562295398444) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 108856348950536) (lf 1663131) (lf 1663131)) (lf 3227907) (lf 139646432993332))) (node (node (node (lf 13355835527) (lf 783705503087001616) (lf 13355835527) (lf 13355835527)) (node (lf 5839069255) (lf 1008918473160097844) (lf 5839069255) (lf 5839069255)) (node (lf 16577798375) (lf 891802890870751254) (lf 16577798375) (lf 16577798375)) (lf 3457359)) (node (node (lf 5570207763) (lf 9371900831738748370960) (lf 5570207763) (lf 5570207763)) (node (lf 8707854107422429315212) (lf 9372081013107238862932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 17181769832) (lf 16040911023) (lf 16040911023)) (lf 3441023)) (node (node (lf 15772000427) (lf 9298113863140357341214) (lf 15772000427) (lf 15772000427)) (node (lf 120960574963908) (lf 140750642962500) (lf 120960574963908) (lf 120960574963908)) (lf 17249001705) (lf 95668450738216)) (node (node (lf 1564851) (lf 9298077842039919706156) (lf 1564851) (lf 1564851)) (node (lf 1040479) (lf 2097160) (lf 1040479) (lf 1040479)) (lf 3522833) (lf 116553870213155))) (node (node (node (lf 1140957195) (lf 9297933711458680799248) (lf 1140957195) (lf 1140957195)) (node (lf 40136939708425) (lf 1008922871206674486) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353596925313064) (lf 127550328864790) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3277145)) (node (node (lf 19059408916) (lf 774706001621647390) (lf 19059408916) (lf 19059408916)) (node (lf 1712209) (lf 891797947766325260) (lf 1712209) (lf 1712209)) (node (lf 130857723298000) (lf 1098987168514900038) (lf 130857723298000) (lf 130857723298000)) (lf 79169132453904)) (node (node (lf 1062944631225090188) (lf 123151745187880) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804653068487) (lf 1130537660848177232) (lf 135804653068487) (lf 135804653068487)) (lf 1711436586065756220) (lf 94568939159596)) (node (node (lf 1024061) (lf 1008901980485484590) (lf 1024061) (lf 1024061)) (node (lf 15101321425) (lf 135247849783304) (lf 15101321425) (lf 15101321425)) (lf 3195173) (lf 963880284506996808)))) (node (node (node (node (lf 1204363) (lf 1135023662652096579) (lf 1204363) (lf 1204363)) (node (lf 175926223028284) (lf 9371846805035894243374) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 1153029266142167052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031)) (node (node (lf 2080514063) (lf 79169132609552) (lf 2080514063) (lf 2080514063)) (node (lf 128107132035271) (lf 1008923970718318656) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792429645) (lf 127554489745446) (lf 68726792429645) (lf 68726792429645)) (lf 3309929)) (node (node (lf 1368227) (lf 954849988058710046) (lf 1368227) (lf 1368227)) (node (lf 1008921229187940496) (lf 11141079078) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16443662549) (lf 774706001822973982)) (node (node (lf 3691421747) (lf 783720897457799212) (lf 3691421747) (lf 3691421747)) (node (lf 1810643) (lf 891789696731021320) (lf 1810643) (lf 1810643)) (lf 141304359002337) (lf 10939269172))) (node (node (node (lf 13221601413) (lf 711647908646338576) (lf 13221601413) (lf 13221601413)) (node (lf 117111747322053) (lf 139646432886836) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 9076689875064563744782) (lf 16443547813) (lf 16443547813)) (lf 3260741)) (node (node (lf 1187857) (lf 7896107262643771342864) (lf 1187857) (lf 1187857)) (node (lf 12248998395249496195084) (lf 9371954905720602493000) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 139104127590605) (lf 114362497499206) (lf 139104127590605) (lf 139104127590605)) (lf 3187075)) (node (node (lf 126455515504802) (lf 1144001175226941470) (lf 126455515504802) (lf 126455515504802)) (node (lf 64327135158293) (lf 16846274670) (lf 64327135158293) (lf 64327135158293)) (lf 13798700558169410289718) (lf 954870333990141982)) (node (node (lf 516157) (lf 918828887084367916) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 891802890870751240) (lf 16980386013) (lf 16980386013)) (lf 3416479) (lf 117653516083254))) (node (node (node (lf 40134926016521) (lf 918813493921382416) (lf 40134926016521) (lf 40134926016521)) (node (lf 98531217821732469624815622) (lf 1135030259721961524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 891803990382395414) (lf 16040911047) (lf 16040911047)) (lf 3342675)) (node (node (lf 5704425491) (lf 9298167898639304491024) (lf 5704425491) (lf 5704425491)) (node (lf 7449747527) (lf 1269768) (lf 7449747527) (lf 7449747527)) (node (lf 16040960233) (lf 891820484265033796) (lf 16040960233) (lf 16040960233)) (lf 10939293736)) (node (node (lf 24741897609229) (lf 9371909846634584522782) (lf 24741897609229) (lf 24741897609229)) (node (lf 134155184283844) (lf 1130517868967493702) (lf 134155184283844) (lf 134155184283844)) (lf 2105589) (lf 109964249595944)) (node (node (lf 2056363) (lf 9371900847131911159852) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 1044942872669356040) (lf 17114603743) (lf 17114603743)) (lf 3375389) (lf 117653516083264))) (node (node (node (lf 3020038157) (lf 783705504295010320) (lf 3020038157) (lf 3020038157)) (node (lf 57730333745223) (lf 1144037459110920246) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908965) (lf 1153012775078117412) (lf 1908965) (lf 1908965)) (lf 3473755)) (node (node (lf 1288063580368977934) (lf 7895981169550786134046) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 6510223433) (lf 1071941932861472780) (lf 6510223433) (lf 6510223433)) (node (lf 7986913395) (lf 1153049061244076102) (lf 7986913395) (lf 7986913395)) (lf 900799095143686160)) (node (node (lf 1433647) (lf 112155286831144) (lf 1433647) (lf 1433647)) (node (lf 135254360342726) (lf 138004547862616) (lf 135254360342726) (lf 135254360342726)) (lf 9445872513900345131196) (lf 900827139401121836)) (node (node (lf 4362592311) (lf 900815587817996334) (lf 4362592311) (lf 4362592311)) (node (lf 17248821457) (lf 78074720927756) (lf 17248821457) (lf 17248821457)) (lf 3244331) (lf 1144024264971190339))))) (node (node (node (node (node (lf 548883) (lf 1008918473160097859) (lf 548883) (lf 548883)) (node (lf 4228309023) (lf 1144009971319881774) (lf 4228309023) (lf 4228309023)) (node (lf 942147) (lf 76971719704588) (lf 942147) (lf 942147)) (lf 3457325)) (node (node (lf 81000834017446539126980612) (lf 9297942718657935556624) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 44535120437257) (lf 1135017065582231616) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 127554355527716) (lf 7315742763) (lf 7315742763)) (lf 3408225)) (node (node (lf 999903581552459918) (lf 783713200876404766) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 53331750395921) (lf 140754333843470) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 1108013059601662040) (lf 16577880243) (lf 16577880243)) (lf 954842291477438480)) (node (node (lf 11142328842320922066958) (lf 918844280247222312) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53332287332425) (lf 17180876888) (lf 53332287332425) (lf 53332287332425)) (lf 14093884496544902529118) (lf 1008900880973979692))) (node (node (node (lf 1089541) (lf 1135024762163740739) (lf 1089541) (lf 1089541)) (node (lf 614467) (lf 9371864819434403758126) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 9529638926) (lf 7315693637) (lf 7315693637)) (lf 3440955)) (node (node (lf 3154370575) (lf 1134986279256506384) (lf 3154370575) (lf 3154370575)) (node (lf 127557309112518) (lf 1144052852273938496) (lf 127557309112518) (lf 127557309112518)) (node (lf 15906726093) (lf 1153030367398641702) (lf 15906726093) (lf 15906726093)) (lf 3285391)) (node (node (lf 88255274414891845003001860) (lf 900806791724974110) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 102158438002440724053245970) (lf 13288824902) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 139104664461525) (lf 86865915330590)) (node (node (lf 64324987412501) (lf 9297942734051098345516) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827019) (lf 163848) (lf 1827019) (lf 1827019)) (lf 17249050849) (lf 117653516083252))) (node (node (node (lf 2617319431) (lf 7379409277394614468624) (lf 2617319431) (lf 2617319431)) (node (lf 117111747289221) (lf 123151745286196) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 720916) (lf 7047274567) (lf 7047274567)) (lf 3457353)) (node (node (lf 1225023080250851340) (lf 7896125277042280857616) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 114912724033677) (lf 9371909871923351961676) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 13959364688) (lf 8523735143) (lf 8523735143)) (lf 3441021)) (node (node (lf 57727112241161) (lf 9371846796239801221150) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544308436063486623812) (lf 891820488761327684) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16577781975) (lf 1008913529518686238)) (node (node (lf 417835) (lf 1144008871808335916) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 91265370996744) (lf 6510338135) (lf 6510338135)) (lf 3178761) (lf 138546787147830))) (node (node (node (lf 9740205152083120300036) (lf 774698304234946576) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1035937878814244998) (lf 116553870213174) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266164902) (lf 15570108438) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539285)) (node (node (lf 47832446984199) (lf 86865713889310) (lf 47832446984199) (lf 47832446984199)) (node (lf 7449665551) (lf 138002668584968) (lf 7449665551) (lf 7449665551)) (node (lf 17248936145) (lf 1044942872669519940) (lf 17248936145) (lf 17248936145)) (lf 774698305241579536)) (node (node (lf 11068532857727317475340) (lf 1008900880973791272) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 65426915254295) (lf 140750777180230) (lf 65426915254295) (lf 65426915254295)) (lf 1040507) (lf 117658683621416)) (node (node (lf 532541) (lf 9372080991117006307372) (lf 532541) (lf 532541)) (node (lf 1144037465621446814) (lf 1098987168514752520) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3522845) (lf 138546787147840)))) (node (node (node (node (lf 1204357) (lf 1144026468625399884) (lf 1204357) (lf 1204357)) (node (lf 8523341855) (lf 963865983540789294) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 107761535320076) (lf 1990885) (lf 1990885)) (lf 3506479)) (node (node (lf 918813498284261508) (lf 900799095143563280) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 57730333810761) (lf 1008918473160097856) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 891802892078989348) (lf 15906726059) (lf 15906726059)) (lf 3539297)) (node (node (lf 15033680016) (lf 7895990176750040891422) (lf 15033680016) (lf 15033680016)) (node (lf 114912724066449) (lf 1269782) (lf 114912724066449) (lf 114912724066449)) (lf 68727329415221) (lf 963849490866397200)) (node (node (lf 131403384938639) (lf 954875276826345512) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549291054346960968) (lf 1130537662727225452) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 9445881521099734106334) (lf 95661001654307))) (node (node (node (lf 1409392645) (lf 1135030259721961539) (lf 1409392645) (lf 1409392645)) (node (lf 1663171) (lf 8265105211006091182126) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 91268994875406) (lf 15906709733) (lf 15906709733)) (lf 3408193)) (node (node (lf 96217938911371) (lf 954842291477413904) (lf 96217938911371) (lf 96217938911371)) (node (lf 1053954476615417994) (lf 9371864833728054919240) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 108864805060676) (lf 130307900154029) (lf 130307900154029)) (lf 3277173)) (node (node (lf 1026915284114751620) (lf 1144001175226859550) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16309215443) (lf 1269848) (lf 16309215443) (lf 16309215443)) (lf 69826975260727) (lf 900806791725080606)) (node (node (lf 11363716799950764785700) (lf 1008900880973856812) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 2056403) (lf 127550328307720) (lf 2056403) (lf 2056403)) (lf 3187075) (lf 123158389325876))) (node (node (node (lf 4764917767) (lf 9297870661063897497616) (lf 4764917767) (lf 4764917767)) (node (lf 8412670170696942895236) (lf 1008916274136809524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 1044943972181000212) (lf 7986798663) (lf 7986798663)) (lf 3490125)) (node (node (lf 14026940557) (lf 7896161305839299887120) (lf 14026940557) (lf 14026940557)) (node (lf 8117504253868195217548) (lf 8265105231896812109908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718443) (lf 16375513176) (lf 17114718443) (lf 17114718443)) (lf 3359103)) (node (node (lf 3154485291) (lf 9298077834343338311710) (lf 3154485291) (lf 3154485291)) (node (lf 134704470319301) (lf 107762542116932) (lf 134704470319301) (lf 134704470319301)) (lf 17249001717) (lf 1144001175226966046)) (node (node (lf 1548459) (lf 7822338316140471222316) (lf 1548459) (lf 1548459)) (node (lf 778327) (lf 13959299080) (lf 778327) (lf 778327)) (lf 3178765) (lf 109964249595968))) (node (node (node (lf 9597722763) (lf 7822194185559232315408) (lf 9597722763) (lf 9597722763)) (node (lf 44535120453701) (lf 139646432968758) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282128667113555558440) (lf 1044943972181000214) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3178841)) (node (node (lf 1269907) (lf 1134993975837786142) (lf 1269907) (lf 1269907)) (node (lf 12322920488879407054862) (lf 17181925384) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17248886993) (lf 8560226107782356140102) (lf 17248886993) (lf 17248886993)) (lf 79169333919760)) (node (node (lf 130303739076749) (lf 4295393320) (lf 130303739076749) (lf 130303739076749)) (node (lf 103366625961301253300994070) (lf 138002668650576) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2056427) (lf 139648916504616)) (node (node (lf 8389107765) (lf 918829986595897390) (lf 8389107765) (lf 8389107765)) (node (lf 193520556818520) (lf 1044949469739221000) (lf 193520556818520) (lf 193520556818520)) (lf 3473695) (lf 918844288233209928)))) (node (node (node (node (lf 1204359) (lf 1008922875703066708) (lf 1204359) (lf 1204359)) (node (lf 175926223028284) (lf 7527172397661583638574) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892515) (lf 17181016076) (lf 1892515) (lf 1892515)) (lf 3473717)) (node (node (lf 17043571204107) (lf 1008885487811067920) (lf 17043571204107) (lf 17043571204107)) (node (lf 99135164195684672269221896) (lf 1008922871206674496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 1153049058962374692) (lf 1941613) (lf 1941613)) (lf 3309923)) (node (node (lf 352291) (lf 86865713987614) (lf 352291) (lf 352291)) (node (lf 123709085524113) (lf 16845668388) (lf 123709085524113) (lf 123709085524113)) (lf 13724936101522781798452) (lf 1143993478645571600)) (node (node (lf 1071961176664260750) (lf 1135030259721961512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1007699) (lf 140753998143606) (lf 1007699) (lf 1007699)) (lf 9408965512754617893054) (lf 1008901980485607470))) (node (node (node (lf 4630683653) (lf 1144037463741677664) (lf 4630683653) (lf 4630683653)) (node (lf 97926090784102505085681668) (lf 9372080992216517935150) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 127552879132686) (lf 15906676933) (lf 15906676933)) (lf 3522881)) (node (node (lf 783713206245908618) (lf 1143993478645547024) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 59928820162573) (lf 8265105225299742343240) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484301) (lf 134153572876356) (lf 16980484301) (lf 16980484301)) (lf 3277175)) (node (node (lf 30239724216359) (lf 963857187447767070) (lf 30239724216359) (lf 30239724216359)) (node (lf 1744981) (lf 15838961772) (lf 1744981) (lf 1744981)) (lf 65427854778423) (lf 918821190502998046)) (node (node (lf 11437260579116744491030) (lf 1008900880973873196) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9224371956932425629850) (lf 5905760264) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260675) (lf 10939269174))) (node (node (node (lf 13356032135) (lf 79168327188496) (lf 13356032135) (lf 13356032135)) (node (lf 6912925767) (lf 1144026463994478644) (lf 6912925767) (lf 6912925767)) (node (lf 15638257863) (lf 90165859352598) (lf 15638257863) (lf 15638257863)) (lf 3539279)) (node (node (lf 5570224147) (lf 8265105194513416765456) (lf 5570224147) (lf 5570224147)) (node (lf 8707854109071898083468) (lf 9298167937122211463254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 135255768875116) (lf 17114718383) (lf 17114718383)) (lf 3473791)) (node (node (lf 15772016811) (lf 9371900839435329765406) (lf 15772016811) (lf 15772016811)) (node (lf 134155184283858) (lf 140750642700356) (lf 134155184283858) (lf 134155184283858)) (lf 2105591) (lf 10939187240)) (node (node (lf 1564843) (lf 9371864818334892130348) (lf 1564843) (lf 1564843)) (node (lf 778271) (lf 891820483057057800) (lf 778271) (lf 778271)) (lf 3195157) (lf 116559171977280))) (node (node (node (lf 3020005387) (lf 9371720687753653223440) (lf 3020005387) (lf 3020005387)) (node (lf 48933703852103) (lf 1008923970718318646) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908967) (lf 1108013059601661974) (lf 1908967) (lf 1908967)) (lf 3293529)) (node (node (lf 19059408908) (lf 7379472335485979164702) (lf 19059408908) (lf 19059408908)) (node (lf 5436448841) (lf 85221547114508) (lf 5436448841) (lf 5436448841)) (node (lf 140753462198480) (lf 140750776631366) (lf 140753462198480) (lf 140753462198480)) (lf 89619861864464)) (node (node (lf 1062952877763674252) (lf 4295409704) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1108007568553951430) (lf 140751448006736) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1711436586065690684) (lf 94562295316515)) (node (node (lf 16980091053) (lf 1135002771930906670) (lf 16980091053) (lf 16980091053)) (node (lf 17248821471) (lf 17180590088) (lf 17248821471) (lf 17248821471)) (lf 3309861) (lf 1008916280780783688)))) (node (node (node (node (lf 1335435) (lf 1144030862041055299) (lf 1335435) (lf 1335435)) (node (lf 21475369022) (lf 7822338317239982850094) (lf 21475369022) (lf 21475369022)) (node (lf 7852597349) (lf 891789697939456012) (lf 7852597349) (lf 7852597349)) (lf 3424567)) (node (node (lf 3154255887) (lf 900799095143579664) (lf 3154255887) (lf 3154255887)) (node (lf 128107132035269) (lf 1135024762163740736) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792429613) (lf 17181229094) (lf 68726792429613) (lf 68726792429613)) (lf 3342697)) (node (node (lf 1400995) (lf 963857187447668766) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 16845684774) (lf 1728595) (lf 1728595)) (lf 139104664576213) (lf 783713201077731358)) (node (node (lf 16308920467) (lf 7527055302971760164908) (lf 16308920467) (lf 16308920467)) (node (lf 1810635) (lf 76971719622664) (lf 1810635) (lf 1810635)) (lf 2105599) (lf 4496818228))) (node (node (node (lf 13221798021) (lf 6346391609265000529936) (lf 13221798021) (lf 13221798021)) (node (lf 125907840344261) (lf 109955995140148) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 1107963581578280974) (lf 15369543845) (lf 15369543845)) (lf 3342661)) (node (node (lf 9346855575561) (lf 8265042144118633463824) (lf 9346855575561) (lf 9346855575561)) (node (lf 12249124497688531386380) (lf 9372081006510169096264) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104127590573) (lf 13288276038) (lf 139104127590573) (lf 139104127590573)) (lf 3219847)) (node (node (lf 126455045701766) (lf 7527172388865490616350) (lf 126455045701766) (lf 126455045701766)) (node (lf 64327403610181) (lf 16846323828) (lf 64327403610181) (lf 64327403610181)) (lf 17114783987) (lf 963857187447791646)) (node (node (lf 499755) (lf 954857684640202796) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 90165859352584) (lf 14832804045) (lf 14832804045)) (lf 3449251) (lf 123151745204259))) (node (node (node (lf 9740061023700435124228) (lf 954842291477217296) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127008023060679) (lf 1144037459110920244) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 13153894422) (lf 16040911015) (lf 16040911015)) (lf 3375445)) (node (node (lf 3556941829) (lf 9372080975723843518480) (lf 3556941829) (lf 3556941829)) (node (lf 5436399631) (lf 1007624) (lf 5436399631) (lf 5436399631)) (node (lf 17248936173) (lf 1153030369411907652) (lf 17248936173) (lf 17248936173)) (lf 734173610343907344)) (node (node (lf 59926403964941) (lf 9298167906335885885470) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761367) (lf 108862053744710) (lf 1761367) (lf 1761367)) (lf 2007273) (lf 112161125400616)) (node (node (lf 9224227824150015983770) (lf 8265105209906579554348) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 140750642249736) (lf 15101321375) (lf 15101321375)) (lf 3391773) (lf 123156241842240))) (node (node (node (lf 5167521805) (lf 7379481334988652527632) (lf 5167521805) (lf 5167521805)) (node (lf 48933166964745) (lf 918844280247222336) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241481) (lf 107763145932836) (lf 15638241481) (lf 15638241481)) (lf 3490139)) (node (node (lf 1288081174635470870) (lf 8264916051025648255006) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 5436416017) (lf 1130537656284774412) (lf 5436416017) (lf 5436416017)) (node (lf 7986896979) (lf 1044949469739286608) (lf 7986896979) (lf 7986896979)) (lf 900827137522073616)) (node (node (lf 61026049810447) (lf 116553870213160) (lf 61026049810447) (lf 61026049810447)) (node (lf 135254830145734) (lf 130852286480472) (lf 135254830145734) (lf 135254830145734)) (lf 9445872513900345000124) (lf 918828892922937388)) (node (node (lf 4362592303) (lf 918829986595913774) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 1152999579327774732) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309867) (lf 1144024269602144328))))))
set_option maxRecDepth 524288 in
private def p22633 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19fe35386b68bfb1ad42fe46278d7a189a2d6c6bd0b59102634c84088cfb1a5c204467b8d2a102233cc69308110e6634083988cbb19f41cc465b8cf20e6232cc67f073118a633d8398864f197419346278cb20c9a312c65b064d072631481c88c03189c0e445ff8c4a07220a8c5ff02a117f62fe81508b6f18040a840098b6e00222dac5b5001116b62d680088b7316e400445bb8b7600226cdc45d04c5099e11682668267046c09944298ada36a2092c429024936560768d9a8b0315a42c0459587ae3652164c22b05910166115805881b303bc06c45098ada14220acc11f02b1163e2b5858e8b2715ac2c9457f8ad6165209ec11d02790abe11782ae8263046c098412d823604b2097c11b025d04ee08e813a849708ac12542518456094224ac56f092915f62b4857e8af715a42be42698ad215ea0d0c22d04d1048609081a0866b08c419a412b823604aa083c0ed020d35a60fa8574849b08ac126424984560922049c56b0125015e02b8d689b0708ac6c14d3f878634fa6ecc2c70499367e194837682f70a246cf417582ea073c0bd4dbd806e36f26ebc45d1af91afe21b86be8bcb17940e4868d0c51016e1f0805a9b3f00dc6cf8d511b79190e2d88642827f047409f46618d8a19826dec223084236f2016c02d00c5375607d810e9ba734ec10b4dcf844a373a11dc2230475374601580629b9f0d9412e4dcd80aa09aa09fc463027d35ae02b8d6a9b5f35446d7469f8d3e17326e5c3bf06ad110e1e584428c471b4431181c89abf034c1a0803701c50d7608e8d5e86b30d641ce835c849f08ac1274dc7875a0e9c1bb45db8d7a176a35fc22b007a371a31dc63b06821afc338838e9b93120c25140eb81a603aa6e3c2cb0499019e29f841c80cb047409f400180ca00040334dc59a7217aa1bfc02d06fd04e608a8451036a04e26e1c69d08d537061d382cc8857116c2a684198832136a1bfc22308560cfc11d437d86fa0e941bf4d7180ae35c26dfc32906f536f61a0823a817308ac05c45cb8d06172a131c22d04c5099e02a82669b77347407f4d5f80ae357a6dcc3e306f536de0f481e303ca26c26dac11b007604aa6d9c201079a36626d8c09d013e2382303c6a90c0d36be2238470826710fc099469f8c561a7a092c113006205840924dad9a86077c28381a09b5708ac1dc83bb04a11b560dd86d50c3f1aec30f4da986561422355c6bf0d55369e00c841c8d5f1a9c3574641823a117c20e45c78c821af42e346638d76198a6d2c41d0ada14141db4da383fe08626d0c1e90ae715942b945038ada140a11cc22308420a1411c45038a060eda6cfc421051211c26cec2ab0579366e1f1810681270f9410a85948123024400680929b3331a41f74d97877e08f41674d958416029c0804d9389020c3427d4d8783fe361a6c8c5270a3e10726c7c1f3094215da6c6c1e9078e35de1f88c69843a319e345868d0c69318e1c383ea8b0715a41e085230b05316e1f7834301e916061e185808a0315a42bf85810a0210d420e45b38662008c00b837b06f2118413345b1801216cc2d84c278ad614fc2c983a50a11110e1f8858b06a31b3c342405b8426165a02cc4310491010e022804300923182021c0c5008a318c0238043008a316a021c059008a010c0208c2718d2063c6b44059808a011c02480411aee360414c8c6518be011402d805918ce110c620434f869e0d441db4d8b87d2043a6c4c3bf05a5361e0f4821c8b2f15ac2cb4d858456046c01f8024859310dc16482508baf1afc2eb4d83887e00fc12645f58d7e17d26c0c29d1aff115c6be4443868200140008421088611c46a8823a8ceb1a9c33a4265845a09926bec22d04cd35de630822d1aed35d605e810e9ae308b46ba45e99ae217a26bdc4c3032d35e617586d78b8217ba32ac6d70ca905062b5814108be118c2cb4d7798c2316c6bac46504cd35ce08e81408ca319446b8c6d10d0935be0a981969adb0efc1aa426b845a09aa6b5c22d08ca09aa6b4c11d08ca05026b3c3bb06160b3a6b2c5a10b322a8a6abc4b71aad1a8e36886508bb31a9c2ec461b8d6a1a8a2e2c5c50c35358e2b485809ac31afc31d4d5f88ca04fa6aec6850cd31b443344d5b9a721a1a2e0c5c10ca9181636286049ab31a141f8466b8d861a1a2dfc5bf0cd5355e1e182d49aab0e2c6a9c63b0d7e19c22efc6150d7617822dec5bd0bbe03d22c8c56b0b21354631d86bf0d35353e07680f101653536101820d1411352e30a86bb0d8d35260a981929a8f170c3654d4580e6125c6a04d43823e04840ef4d4182a605da69fc56903ee13042c145758aca15d2695c1fd1a5534f62e085d3018d34ee3178d398d8a177a69bcd2d043134d631786138d8a184a699c22f04620eda698c50b06ad34be04e83d71a4d34b6361862e93fb07fc0fe89fc9a5706740dd40b98876093a05bc0b7002a02e2348c62d043118de2e286368b5f16bc34884088daf1aa436b460d8d521832305c6d10c1534a619483568d871b143614d2784020874692c1011a4718b4690c6d10bd1347e0808d1d8db217c634685f08d9f1b443674d1b80e605da68cc21d1a2f1b3c368862c9a2b079c689c21d00fa18d407b85c38b861792688c07d01ee174606382218bbe1b142e8421f87920fc20dec221037a087a687c1e701e934361e6820101fd342e24a81db076d) (q (ReplayFast.packedGroup 6 0x9408d8111023a05c458a8b1b006205140268add161200043a986dd01a601de2e480770b61068659782b916662bcc1d583b10bee2c6c09f8b41161e0dec11d826d04fa0684593423b86ce111456e842301de03c40a48b151b0a2c8c584823b1aa6342a222c4230c7e11121dac26d05120a3c5918b2b086e0ed22fbc5f7052a2b722fbc5f70892108c579846f0c7f009c34e85cb00022b722fbc14715b911162228470884710842118b23007e2c521dac2c504990ae6092818189d22d0a092c181166e2bcc15c8b2315ba2cbc092826d04fe0a541da412595ba00fc58a8027024a05240a18b331636116403241258bee049215ccaf3166e0604013842705722b745848b2f051608ec31f85cd00fa01840228b0e876b39d459942b987460ed411982d515e62cdc15c81d103b605dc584823307460ec472b8b2e9ceb35fc5934e7390d601fc4e44e5786aa0d044e747738ee62d6c1488b5e8ee709ec13f8b6c8ee30f3472b41819ce639d40e881db02ee0ed407781d9074603c40768b3715e62cec58a877302c20b541158025023a064c58d8771030202ec5804e7583a2076c0bb83b501de0e8c0788b3715e639cc58a81610ee60b4c16a822b004a047458d8753028a13945994773962a058407780f10ee60ae4591822b004a047458d8add02861d4a739c1d103b605dc07780f1025e046c20880248f03080410d477381de03c43bf878100491dc607780f10ee61dc40124e71810a03da259c4a709661072737c231045a0de2736c437086a0d4a318c61f0c6139ae2b7849189220eda734c3cb0ace18a2733c22b045e0b32732c4b1094a1072731c3c707962a82730c3010792397e72a8e5d9ab60fc22eac3f3018e17543474e5b88f2097c1504e59875a0e9c1bd4e57820205ae2f483ee82cf05ac0df81669cab07c403e80f69ca70f2c1e6893c9ca30a1c1428bfa9c9f33945ef829319d505a60f281689c9b084c0ccc54507c2164a0cac19903ae06526f3c2ab1bcd392e25b82cc9c930c8432d4e478b46391626b8e43842615fa720c2191c7f345c2c44e3d88c604f206cc33101b138b61ce837a8d8f38b43634e3b841e0f642c54e318c2a06ba6bdc1f11bda144c2f386cd1c61183e04a8d7a8313183c0c44e39887204b271bc5670aca2afa307c5f10c1d38d630581889c6708242c44169829e05a2718c4a10ae5352e2898d4a857f0aac15f4e2f8986162a716c663069538ae25a84a9083938a610185889c4f07bc28985749c1f07dc7074e2584a60dda711c23306a538662918e189c430e9c1694e1f9a6e15d270ec2191a5a15da70dc357075a0b4a70cc1f70b4e0ef42be462b8c560aea70bc2ab0575352e0f78d4b0ae9385630f85ec9c1f0ef47074e138876093222fc45f0279384619680d8993b050c64e46678bce199a707c5a91c09040e1eb80a7020538360b884390261382e19483789c1304dc0dc4e0780a60092702c4b91ac5380e365866507d5380636b82ee9a3f083c68f85889bff11841314dfd9ac6125c15f4dfb899a162a6fcc3d701ca09546bc81029bef371407a4d4b9a9606c232ac58b0caa0bba6fac2331b060af403981749be7196436c4df18a6a16226f7c19d0c4537966f282bc9bdb07ac0428deb81c203e26f4c4590279379e15f8de58c9a178a315c62b0d95378e21e812c9bc30abc1db46c989421a0c04286c90c9a0afa62ec5c105d52ec6219812c80a3174c2f7404f98ba3784028804f1761378662e8bc5009a2ed262ec045008e012462e45c7808e09fc22980630b8e097232fc65f069917de2fb85cb000300040314ddf80aa375a0c7c053031d180e311860302d108ee015828b0475374621f8dd09bbb00ec0684ddb807a092a6ecc43f007e0942249c62f0435056624981588003010c0004dd1807e093a6e7c431053e1a2e01e868a9b7b193432e4d9d886236726d4c4571b5136be15684949b530a741334d9d853609326c7c5cf010d35ce21e81309aa30e6c1bd4c55881635f211dc34104751b4621f81308c87075c0bb45f5844a190c62a446d8bea1a6c23642d7808e051c6e842d185a20e7c16b4465897613d2019c4211b5e00ca0c7c18f08c91b1636283650da131560278dce8a9f0fbc31486868883153c26f84408a7b0d9c29e447588ea3152688cd5108d508e615982389a170d041c54c958cea1912649c3bd04d1316622e826a98af196c2ee463b8c7618e234bc3b906a900ce01986968da30dac64a46c598ae0d8c62c46bd877e1aee1aa86b7875a0b3a23ac36506ce324a239c5f30731100623a840108e51ad61f281068d530bf447646a78d32108401b869b1ac208ea34cc42108dd1a5e15a82388d2b10dc12645d9874a0d5a232c45f1ae500262ec8008834311940d0469383e234420a0c11d02811a362b78d0a8d1708ac6ec46838aca363a340c2f91b39049e0898126846f088c11b425d844a09722c6c5670b1916262b385888b0f159c2c345778aca15da2c5c5670b1518e61448dbc8be718e42f945e78c72179a2eac6390ba9196634686588ccb1a34345464f8d1a1992315c68d0c9d16de31585b68b7718ac2dd45cd8c561732312c6830c4916e634185b88cef1a0c33b464d8d521932323c6a90c8d17ee35485fa8ba71aa42e946158d761852314c6c50c5117fe36285fe8c931b14324465b8da2196a30ec6d10c39) (ReplayFast.packedGroup 6 0x3a540b14eeb8bce3baa77ec4d30b213bee1038ec89df30e6c1aa4ef7875e0e841aa4c9d85f631e604f80c6844308840654bc39786321c64e8bd297872f0c0a3814918f119561ea86549d9b15a4579809307ca116c7664ef597aa327c0a18c8c97872ee40a28bc29de709446ec803d02e103ce03f80f29de3130c71d4eef83ea03d2774c0731dd13aa60fa8ea89ddb04dc5e14eeb8d9a15ca619cba517fa03146194bc9974a2e640608bce97832f045e44dbb87a6083c58d80e51b753ba62e18b2e9c7b117c71e85909dcf0d0c2ba44d98422135c26c8e829dcb087431686cf1bf53b8e15b85769dc338f402b837c97832f040a28bfa9c370efc70d4edf877e34a2029c3e5042a014a76ec62f1b0d3b067608a7a9db716942c045bd8b7a18ba617c1e7185d3b6624082a69daf12ec0ba46418126133c3204ed59bf2027469e4ed3826e053c0c14ed183ce07fc6174ecf9b8a1a52766cd330a013b2e741846303253b266e28df889b3084c26c819308c637c2615cc2b03793b1e03f85d09d8b3a243164b2383ce2c8a2c0c4b70b013b0e0f386949d83265c09b8a329bf70f546fd4ebf9a423af61008df89d7707a46974eb986ba0df275bc62d1a4237e275acdd11d670e741d682d49d63054c10984d70d223a0c2318d489d5f07f46e94ead89ae024a755c2031a6d183e71d860f02293aa62bb8d47165d3a9e1cd8e209d4b130c27a4ea383d2108a750cdd301e934f669e85ee80a3017417f80508283142c0a04e9f81ca0f4c74ec2171a4603fa747c61d0c1604dc7474e9b80e6362274bc20b020102c60fa8e9701e902be05880ae9d33026c1058d0a9d2f351c6b4416982d23a5630385e29d270c3425d84f09d23025431f4e8f9c12071c0c14e8d877e381a745c23d05a1050624b857280a70504029863e9d1334842ca4e87847e0aa2057c0af0049016e2a2805a969f0efc11e8b4f06a506262ca820b031139c60f984a10aee1b2c2e18e709d0b002c13582a69d07064c73e81969d0308040fe892a9cef07fc73b4e7f83fa30ba73ec05300c939ee69d81bc9cf312042cf84f89cef07f45014e75842635ba72bc22b045a0a8207ec0e501f9387601e82508a0b141420e4e07847a0b326fcc09d07ae04026f8c3e5042a165a15fc2fb057d369e0aa8dae9b0b07f469b4d1f9ad2344628583589a170f4c0804c3784020402617c21b185718bc69c869496ff02746934b6582aa12525afc0e516b70f4c07f4b4f875a0b325a3cd391ca92d0e0a981729683134426a841c9677081c6fc44418aaa1102221c56708850b5e14a82d68c7707a470e403384f200ca216c2890c75049e2168126966f0f6468f462584521892313c2290c4d0c9e114832682a3045c0a845b7822e16da2fec1170bf92cce0f88e7096430f645904b1b84122c6a597c1f501ed0dfe145837e826700fc0994b2b8d9e2c9e1ec8b210a560dea591c21b1a7639c235fcd830d7e05c2590c20f0b112c6e1e88df0962b0eec18883fe9627079410b4b0f87960fba584c3c707dd2c0626b8af98b3e024a57bcaf915ee0eda028c10100a20322004c069005e002257ec3510b112bce1f282150b25216e155839880df064c0cb806f1c0d1b7610a8213141224c4455885b150a16542f58d3915e60eec1de86dc95e708544988213141216542f785d310b62a141ee88ab0b462bcc04d83ff05ea031a579c8ab10b62bcc5424af5897605da579c5a307ba0ffc188896892f70d8c615496980fe29fa42dc2151b151dce26085808dbb2a1c53f86b583ea1a5603f80f68d23084c26b859080cf150c0334641842a0f94049859309a6019a31fc2150d6917de0fe821685af1084688837e81e32e9461b8147185d03be07780f105ad049e0d581268b931bfc04e8730876b148c2be43ab87562d7c5ad8283168d0eae1d58b4f04ee2d2a1d5c27104de2db2173c01b1b4d0b5e08d803b0049076e14c82c51b0504be01d812e83432c6c58a814315b904be21c816f025d06064338085112104561ec810080530b9c08a81db03b203b4000805303260ed417381150002014c02a8add03022cac0d0802907562d945898b2105ae2dfa26fc1f50aed06060c085f487572cac16e8b2685cf0eac000800b022a13ac07684df021e0c5418882e689bf0eac000800b022a13ac189831905cf2b7434a8b3303b607640cb8b010b9203b426f82e700ae17d22e4c28d052a2d3a26fc969014e23a2173cb3b05ce2c9a1d5c11516022cac1708b3a822b045426f84e107560e8c07683ff01a2043a08ac11500021374270805500a62b742fa82a70ee625ec2e4885a8beb2c6c0a38b328b931374270800101da2b74068805501560a9c3b988e912d2171e0f38453840211162ca84239a421a421dac0cd016d002600480e2876315141bb42d786ca171a08ac00115e6045458080bf15b90ae604f890e822b010402a805315ba2c9c58d8b0f005204542298b2f04fe01d42fa80d3161108ee45c808510d5068657a82dd15f9049628d850880ef0214432405f8b92017a018c48b0c81000600082b91666049459781a1076a2c3c07780f115ba2c2402280d300620094115822d164e0a941b287f480632bcc56e80291666076c0e8811b022204740b88b151636051416b87530dba01da000caf305722ccc0928b2f03420ed458781db01de07441d580f11cde))) (q (ReplayFast.packedGroup 6 0x9b46bf8bd5198a09fc669501ba036407c67b827b1a01407e13f829119e1406e5fb8bf104ee2faa66fd01b19e2337c1418cf69e4b334c80f8cc49aff11546be42c38aaa0b0c8118cbb0516334a161c55519a609b423e824d0aaa4084811829105860b1466542c388fa093c12683bf0aaa332c27282c3198a11f422a8dff1afe15041b983751e49408e2aa8bd4a043334c13f8bd4a03f09c465d501ba03633a41378d00a037094c13b901aa03b0d941c5501b99ca09c4678501987022c2271fc20307a238fc7e74fe387963f8c714501787720d4a5ddcbbb04e22ef280ac3ad073e0d4a809c3db1c1540461d283fea01f0f2c57e500d877e0d4a363c32101c21b1a805c235070e33a2804cd5b07d9401e1dd8dc107fd40161dc8d28a0073bbc6e280fe8317062c0de5001879607a47ee4e31896e3fea255c5991e9e2bcc2558e309fff084c2c84ffd88ae098a720c2031c813fee2d28f4e9ff311ec1504daf895636ba7ecc0a71c011b1e71385130d8d3e660f680f4996b32d41468281195d04ae095812d0016102c0324f0f8c6e06f2199c1e71fb1049e0fb8f9881fb081c07e4035806a049a0cfc19f066501be787806e9fef08244fd4ff583ce374a503c20303fe07f4503428597b60a145f94ff383e203da7ecc1f11fb13fc67f887f507021fca7f8c385070e204a6e9cdd301ed3fbe5e7814319353efe7df88408137026c74b4fed95320e0454f4e1d8596387265accb504ea33027f5c3cb1aed3fa60f38d769fa32f6c7e88bf297a72f4c5e5827317993f9e1d6839f06ad3f960f880f49fc73ec436c4afd95fa0fc27f0c3cb1c513f7e1e58fdd840635da7edc20308853f660fa89c49faf0a346704fd5807a093a7e9c1e701ed3f461398be29f9f07a47804fcd9ba20b422e1c5c316653f2e7da84f4886310c41274d239a462c4a7e4ca9300fe22da7e3c2031c3d3f1625884b704a13f0e0f387809f8324cc59988f49f7f21ec5af88849f7b07542144fbb94da2d7c54f4fb99a722cca7dbcced19fe0a045f64fb5886e092270ec4371c3905ae1e6816b01fd34961008d249f670c245564fb18cca0fc27d7c3cd04023eb61f885e902013eae0fe81b89c1308147044eed80ba3bb27d4c1e503d221d21b6c3c706d93e9e79b8fa59b8a2d7a796c51d1e593d3e1e08f4e9f47080c10089609b6b04cc71c8db505a13e861e08d910af93e7e0708e151e6d3dde0fa8d390d862cbc2bb80731eed36b61948b2a80e301c46d64f9d9ae604c421c857a9e9b00347a64f9b801a002c05945059a6614141db4f99897e14842bd4e43981a2e640a38c148a0f0f8472141218a0e04820ddc19d040e06ea302c3d5013e18126f5c1ed1bd53e5e09189829f2b0f041a94435886a14a2696cd2d1b453d1e0728f469f27142c1344f91828e327a2efc50b0bbd3e3e0ce85de9f1b078c0d84f8b83c607944d7468d9cd61a327c4c1e90aed3e1e29585629f0b2f445e9827d17993e0e2a085471c5536962308da49f033df42f54f7f840e083c53e4f7d829e07ac2ff4605899a0bba20cc1ef0ae5069620a841882cb18142ff81a502c934be0f38d2e8ee707dc3b94631833a07f42fb863103713b3e7678df89ef7348c2fb4f399e7203d22efc1ed0bbe3cda00ec01d002e02d27bcc5451b7d3bee77d86949eef125c0ba4def840a37ba7baceb704353dce25c8f2b0af506be0ce81ae9e23080c7884333866614227b8cf670b15183e69086cf0c1d3dbe0f3821c9edb148c69f4f499e9235a269ac19d1a693dae69c8f369a8f3cdc6a38e269ed3002c1284f6783ea34621dac3c107690bbe15582fb05dd177e07085de9ecb02d40834f638d8217740f680f5034e35a20c5c18b0c593d8625b82689ebf0f8c6df4f5d83fa080c53e4f579a421b3c08a8e3b012a3d5a7adc15f0c4538c625e80668c0338c43004f59845608bc78f8d56897b0f0c25e4f578986066a25ec4bd1eab14841344f5388ae10727a8cf3713b13d3e29182689e9b002c05a4f4b8bd637e27a4c50b1a5106360ff8b1280e306340384f47841214d436a8b1a9e8b036c06f85ba9e87083c6fc4f4182e600ec79fc4330261062e6908114830f062c0e181869e7b10cc0ba4e8b861a3a2a79dcf13075a365a73ec4591cf93ce60d58d689e6f07b407080f49a9703846a54f358c5e17da799c1f51a721b0c799460f841e183a5afc20716bd3cce5978d450aed3cc6311814d02ed1b462618e82807f00fc3684e158bc218540d641bb81ca0f4c0dd8e1501fd34d610b8d35035d3cbe30a85ec9c3f07a470f45df8bbe06c2796c52508393bae03981f51dd62cba795c17702e63ca601d8d729e4f007c008808e9e4b1a341734f238b363ab2781cf030c593c860828d33015d3c7e010801301193c761ec820f01fd045610781149e370efc16a83ad06b53c6612f82a69e2f130c04a81949e2b0ca4789c23d1ad93c4668c858a9e1f047c08e81929e1b34742c44c3384120f5429a858c98231b3c7788567040e3484367811502b20254311814d032d2f2669081b3840e37e20acc20907b22c840d980fe80e301c40ac4809979230cc05f80c318212016402880900493c2e3248661057a0e541a34f098be20722783c15f0bfd3c1604084a102cd3c0e3678b209e03080c10e4dfb841a37ea689c1e70406344a77fc3bf05993a2674485dc9d2b) (q (ReplayFast.packedGroup 6 0x8ac13a827104fa2f72137c52305ad076e0ed826e867f08b41158fd085af08ac1188f94856b0f841d4427597ae0a245f24273845e08c416b426f845a08ac1398bdb17c609bc5f64273845a08ac139822d0456338413a8cec8163077405882b5045a08ac1d7833f07560bd41fe842704e22d9a1d7c2b5045a08ac21f82f507fa0ecc1388b6a867f08b4117822b04620cfc66f82d787f20fd41db42b5845a08bc115823105ae0bd466f83fb07ee10fc1d583b6816308ac11680b1075e0ad40ee8411050632ba208c22d19790ad60ee822b04ee09c465841db83b608b411582b4875f0ebc0ee841104de08b465f44118162331a1d7c22b19650ad615a8bd704ee2f6215ac28304e22f82139c28704f633720edc28b03b502c60fa822b0162104440d876b075e09cc08487470fc6080415a849284e7004c0118021003620140ee822d04561c44047807f00ba2e745d18b9b04e613bc5d043af882202c41d7881a882302c417a822b08d211bc3438d390d862cbc6b484df00e6142c24b8f1b0eca0bd4058846908de1a1c69c8b2f00e61b0c26f8497045635a42858f1b08661c240ee805d0026077469c86c31ad23bbc208822d04561e9409881ab17762efa237c1dd07e60fc41c283c507960ebc40983a9104111a621981dd04da0c7221cc37f0d6910ce05882f503ea08ac08483c907e21a1c347863708661e0415a87da886708ac15a873c816302c40ee822d045604bc2778cba86a718ac26f40b19a8e0bd41a980b10d0e0fcc3d7433b8676196a213cb6d07fa2e121d9d033171107760ee83b1845a08ac24082a4875f08ac1188d6c875308b411883b086ff01fc6f242d786fe0ff41fc82d686ff08ac6728b4d16960cfa1bbc3c907dd0d6e17a82d4867f0fdc1fd8d32859f07d469c86c31dc62cba15ac6c31a3d08e61f1837883bb0ad43fb82390dfe0c0415a87f7045a0b3c1f983f103ba0f141e387f31c161fd211cc2b50fee08e416783f1079a042439842cf84561a1c3618d690a160d6419f87f284730ad43fb822d04620bd41ad86d30d0e0f2417c83ef0fde0b3c11c839b06ee04242a28731164e1ffa1adc2f503ea08ac69c86c3165e137c0398ee3092e0b443f743539a721b0c77783451ad10ad6086822b04620d4c3f783bb059e0ff415a8d6d0fe50ad61dd82cf05ae02c45c28b8905690d4e37f81f5002608ac01082b100fe1a5404785e70d9a35a428583530fe616ac60e80b118490d4e1158231202d0cfe6a387a083bb0cdc0ee8ff10d0e0fc41e28e6e859f08bc1158e67059e125c173c0731d5102c619f834101610b5e1158b5516b20ad61fa8d32847308bc11582311fe20efc1a98eff059e142c24b8eea83bb1b0c69c822b1ad23bbc285834306b21fca0edc22d04560a4413f8cda83a733441b58c64831f0b9c032417b86523be4705412f996a2f4a01bc3551c260d5a019c03f00663d4c59a803303a62b841ae8b1f028e1a62019cb29025e00dc01984e3168900ce59a803700660b7c5814033831e2c7c019814715c100de16e8b3c80672c940ed81dd03a615bc2b6811b006600dc219817b05661d844c3417b806e10cc1bf81db03a6046c0bd8ef70ada15a4294417b8ade15b41d083af06b62dd457283450eca11ea097c1db165900de019842706fe00dc0ed81d3166a111c23786a70d360d046b0823916dd00ce1bf81db03a600cc5b98ae316e2111c353834116dd00ce1bf81db04a6074c2b7856d02363bdc15a843d006604bc1a089890eca0b5a097c56f0ada2dec23b84810eba1072019c3b307520e841d7844702f600cc5be812f15ed0ad61bf8ef703b6094c0e982b508d20a844c48341068a2e0a15ac37f1dee076c0ee81d3056a2b9c1a289890eca2ce42b7856d023604bc21c847b15f50ad615a898f068a2e3c31e84dd17152b9e5c7812f15fd1d863b0847a95cb262419f8b6e95c713a45bc463d85ba2e4a23dc47b08390dfe0ed81dd04a6074c585837f0546261a1bfc2b3056a2c340978af085af3fe420e42d58902395a0edc56d0ad20b5c0ed82d516a62bac59881d317160cfc1bf863d0cea407458842d5964a15b42b482d505af10f477b852885ab2cc42238b3f05ae2b820edc4ef1689074e13681db03a6360c81441dd87660e84167812f0599074e57281d303ba373c57141dd95ca074c09781db07660e8416684ef15dd074e1d983a103a604cc16784eb05a9074e0ee81d315e92b9657281db15d62d8c13f902a95cb076c572828120592b968188ae495c72b8c596827716612b8e0ed8b28887f10fc5718b6104de2dba571c28304e22d7221fcb49169a09dc5a841db83b610fc7a98b34887f0a54817803f16a1076e8178ae3087e09b40998f5315d607740e98ae915ce076c3458176a05f40bc1448b30a05f3d4c8178aea9ea7046c2198f5295d30a3c57446998892011c34c8b24a0670ff45b74f538ade15b41168f529b4b08b46d246998d321a742e5802ca06309f4574402d851a00b2817c28b16f540b614a8b60a0572dec1408ae895df2dac5ac827515dd40a68148ae916c209d45a85029a0522b8c13f8b48a05309c41458ae4855f0054157502786360c4404884e7182d11c622484708d6f0efc35b835aa04b08041e68d769f5f02741808faea04718bc31a90219a721b0c332901f98b635a26bfc3851a010b0e2aa82c30016) (ReplayFast.packedGroup 6 0x50c60540ad815a0642028c3db1b59013e362810d009e1bb438986df0dee1bc40ce8d4b0e0a01443168d2116be1c34088c3db0e9101460f78780809f042c028872903d2159420b811d022200643ce87210db61c940ce81fd1a96085c39c862d0c5e18cc3118d390ba63bbc5978e550d6a037c06d807300ea1cd43fb872d1afa0bfc02785b90e360174064863b013e121c0a8479d80a23aec394474987720ca4694855306f51ca602886c50f62042c0f187490f8a080410b8bc90c59014636287e50f3a07bc08587290eb21edc0ce82071a961f5c04e83d71bf23b3c2f587d11a722cbc03987f700a21f2a416cf771e691b7e08586de8e6b042c39a469b862a1a6a410c5a107ed1dd60ce8d4a8dcb0c2c1ff46c58eea169c085810d0e021b1439486df03da1c940fe82170c5e34e4761881b0e691b162d3810d0e021dd436288210dc91c06008801f011a1dcc79346e58e02383c37247018402169c40d8b230e0120863ba88210d8920a61008eb6904308040f18f7490370ef458a8311096e3882362c10d0dee07b43db820703663b3c2f587d11a7238c440d44758d8a11d4647481b9e6e1f5a3bac5a7021604343ce87210dda0804764810d0dda395476187748f47148c69447758eea1dcc3d1481387c23de2407cd25037920162a1853f09663fea24ac4a5100a15fc1cd83a71ac6073c24a48058396075c6b1839f0929165e26b85968fff115c6e64031832e00c40c847fb802a002c04747f7877208f46b383ad06a91fd62b28628872b0af41ca83488fe707fc591409b8402108c04d47ef879e0bfc12a82f08fc7311c620836518891f6e10081e71a311f3e0ab8dae8bd33d0c2a5c5e903b915262a5854908391ebe05b8bfc8f4b0f3404d45bd83ce16f438c43fb8d863d2215dc3fb05751e661f0858e8d3f148c80244718d8634c42ba442187ba0ef42c987990afd0d2e7ec8594808f03841a5402d8842011c0a3802d0d3e11c23d0ce7b1ca91e6622d8d63091610ca3bec05504c91dae245845d0839140e281834f0a511d76168813319051d4624085628e9b0ed47fd81cd0396309c2c884d3096512ae0f4878080133bbc0048b2e8027004c255474180263e8239ec0131e591bfe0098f82815f004c057464180261902037c01300dd019e00980668063004c018463d802638aa280c013168112ce0098e6488db004c259444980263642219c0130a011076009841c804b004c01243b19b02002c6ce42d587c215142c7426f957e29446a38ab4845f1124236422d8d9e37ea115cf7d0c5d00ce0198b1f162e050c57041dd8602087a0b3c12302cd03be00980ef0001008e79b894880373cdc47d401380260774011801a83b7079c6cc40b19bf634742ca401b816218b400d8719045502c60ed801b0456080c00981dd045e10cc1168d210d9e3f8429580b11a1a0df40f383b10fea0d9c6cc40b18162006c00981dd04561b3c7f0852b045a0df2058c01303ba08bc058874d04de1cf400d822b0e820e043b2423185ca196a115c01b03ce08c411787510026077400d822d04560a8c17a902484631ffc00d822f0ea2004c0ee82fd082108be31e822f01621dac1188828845f08bc1f4875d03b6006c05886ff078e1dac3fd871905aa18d417a8fb08ed709bc11746ff84de20ea325c1e705430c046bb422f8036042408581dd0c9608c437f822f04060a84333c68f0c6e3dba117c1dd105a20841c081dd045e356c584422f83ba006c0f3822f01ed192e085875c887f198c325442784060f2c213422f80e608bc1158023087e355c3334765961e1d8663387188ebb008c0ee47479ab62c3a398c3dd0b1d1c660f38f008e230c6434d4273879609ca384cbc10286052465646ff87960f1c41646a78c1e356234dc48109f11a667f78c828ccf203c03f87188c7b004c0ee45c98412110a2b7c123181515b609881728927080458943ed87920fb223dc07301a111be7288e4e88d33974599443f816220ea219c3cb079a1d42213c1e91b31106e0f18f7b16bd10460f39024856b07f46c64023856a167c1d881db01621fec13780231fe21fd43f987ef078e0be41f686871a723cdc3d043fb8c9a1a221d4c2130751008e01187731eb10fe617c83f087ef08540cc43b3968e17aa11cc3e5042a3c8c7b24231845a08c411c43af83ee12e42bd43ab83ee3812011c3130786008a0eec1dd0f5d0d2e79b8667069507760f681dd01ea34e431787e30756085c3f143ab83fe080c1008799106e2c043a34189829e029c0c443a989ae065a1adc4b9168507760ed835b03ba20c21adc26f103603843d7435183de34dc713433f890213ea16bc6870d86389a150c3ef07e20d6c7f84273860e0fc205ac2ab1cd102ce1a883ea8037076c1d887ce8027006c2408012804708bc1158e4a80430ef41ee859d07fd006e150801383b60cfc009801b05ae09ca00dc01b01da008c2e4401383b60cfc00983fd160a0082011c0cf0001008600983fd160e09ca009c3f90836008c00d80130042033405a8d4f01663c8416bc56905ad0cfe0ed833f03ba1fec70785a907fe0f7c08687310efa006c01086ff01663c7c04e807d17fd0cfe1de82d781621fea150c22d04560c5415041d383a632fa13ac3db07fd076e115822d04ea32d40ed84ef1e4909d60ed82d709de09d419f42d7845608b47924275845a)))) (q (q (ReplayFast.packedGroup 6 0xc2c08586e085831934160459d86160c5e085872a86170c543728657061600843f5430b8dca08941138b390042167417a830b062e2d3404e870307ae2c9437482131076108426181f705d21b9c7dc8652969b08045a1437f8446089c1bf8ec29687089411383d71af2040259cc2010cae2ce459ec10d0e2d2ce61eb8b3d0cae1b9404e8df90bd617bc69c85c1167220342d48b15096e206c1d38e8d00e61ed46f5881e967b195c112822705ea0c5c1eb8717013a35e46fc46578dca16a45a183d9044a089c59e82f506160c5c32b8702968b315c72a4b3d967a2d125a5cd231bf12d262958000968b043437283bd07fe0e9c5a183d90ace08a41138703096e3a34377870718ae3cda5a1c6e5167a0f642b38b418452089c0868e0f0dce2cfe62b8b32967b02741ec8567022a1dac2f54b39844a089c17d82ea8caf027417586570be60452593cdbd05791b965938b350aca08a4113810d0df22cf43f583dd16720f5c32d85dd0d6a1f4c1dd86e49673043437c8b39167b08a4113820f07b21fd47a54b398b461faa239c10d0df211cc6fc4b2787ae2c9a060c229044e0e642f985e70202030407b4b358452089c2b283d707322cc631b84aa965b317432e470d8e1a0e62594c3dd0b420ffa336c229044a03941b7866d0be62d7a593c10d0e2a1f9c0f38b7e964b0f5c0538225044e0bd417586570be6165258fc3e31c1506fe04f81ff06020f246bb81dd037e38d43424b17815e041a588c2f911952c1e7d98ac8902f2b4c56d8d4714bd2016139876f9ab605423b6c1531e551dae11382290c511aee1df8d690d963ba435d476989020c3415442c5858a3ed20afc1c302be374a3b3c20d06021d8e26684428ebf07fc6bb475b83ca3f7a3acc4b909ed14f62d08730885313f429e4001800210a23abc00110091d5600088168e9b00043a6475380021daa2a4c0010a9110860008420802700040094505800214123a0c0010e811cf6000873c8dff00046d2464180021bfa057c001015d18f6000864080cf00040334501800218f2259c0010a0111b600084b28893000423644338002112220ec001086504e6000841c804b0004012411d809a04e208dc1cd0af2142200cc4971d49000600c8001023604742b08bc28e37105c1d68f12831313340c446e387863d8200cc019000102b60f18fde809f057410b40018eb21c6c000876d009e1da437180ad0eaa07fc1e4875a8dc71d64000876d0dc62c440fe87568dc7013c3b48b070ea5000638d800102121b8a38dc7590e361d7c3b781e70402047410e862d1a421b3c38280b10ea91d7e3af81e70e36080408e821d0c5a348402785990ed2327c3ab8d0d036a2d7c66c85450ecd1d7e38d875904021db40278769079a1d6e58887531ce21d7c0f48e1f043a1d6c28590230ece3b7c3b14b1183d2046c10e8b0f9eee18ba06ac0d50c492c367628d8682d302140b48b3288df393c2378d03051a2fc2384c709178231f40a38c9696170f6c3964b079cc21b8a582c1ff0dbf1b7c10e422d9b0e08b43164b0387720c541ff4aff9c06389a2ffc19d0bfd20ee109883a95f70ca41ae837895ef04cc1ac4af589f2122c27d4af18b4e324a577c0d3009616b2356c61b0d5917662ec83fe88530f0429185a51ff612c4252857d0ac6073423b842908392bae10183cb1ee12ba60ba8ae7807e0b42572c0e10b7920162cc88050e9b148c3a6498f98ce2c4a318c1e30c6120b60f1898e8ddb1bb44164ae3840a3a3a20bc3bf082d1a6e2d5869a8ea316ac3a8481b8b52206a13ac3b904e912562cd84948f470f043d145978426165a257c4af1b4d05960f5816495c318d42fb498f83fa34d24c4c1ed1e7120b60768ecc8c83167c320481787c215242c947c18b320ed23d5c59b0b0110862ce84208f17022476b477983ce20b239ac7350f011c060ce8f468d27142c7c7435b833a3e3211cc3c91aed05e60f38fde823f079c046c0e11d41007e0fb835a8023079c7504001800207dc05e811f023612e40bc85a50e01000605e8011003e02340004019823a046c77a40018b4a00041e1804f003212dc1348e310a161eac40b8f8f0f81006618087791cc202f434981e70032007c7ef82390f15261e1e587df8406192a3bcc04f0fbe39843bc477f879a349a349c04f1ae905460f6869480030064000804f017a15a408e811f0efe043c0a887690eb21d4c3af83070d2602544c381cb03221fcc3aa49879a861bb40fd87690eb21d4c3b781e51fd520ee1ee857e866b0cd46f048379d8e3b0a3cec79d1bf120c63168f6e8fef13840ca47e5978a05145f247d7870205aa3adc3c703ea087470f8d991aee18bc811850b070a34e4361876306b21d6c597823d1dc61d7a3e8c5110a1e10223e5c38516111f1628590048f6f38b41ff477f80fa01fc3bf47b18b4206623cec1e70845011e19080468e9307f468a415d8c5a18bc3118d3902ba3fca392c3dd0e491ce61ee8e468e6b18b469086cf0e091cb62d58b148e5307a46c285748e4b168c58a472187023662389c6cd0e1b18dc7e746ed81da1bb2382c1151e2e38ea37bc3cd04363fd4316863500e63484332810107e2025417a80d0815b047408f821101591bc61e5858a8ddb15ac10a8d428dbf18d433281dc87db0c041f646db8c5a2c4a362cf030e31105e1868e0682a3047408d8c0d1732) (q (ReplayFast.packedGroup 6 0x18dc3ab8fc30fd5038e003816901c60e1407d86f9068e1ff42d286f90fd6071411183b516ae07dc11e878d164620321a3c523066e15c40608407000a000c2018599172a043c28a80bd0d6217340308aec81c71be43ab882a800f05a437c86f30f2e001c19b81690de60f341f786850cd215c437c84070452101420182250cda0db429d86b30d5614542918b80800f05a437981c1079a0fbc3438d3901ea198434286690ae21be42038229080a08943cc866d06da14ec35985d70d56001c79b8791103d001e2038223000e000c114840301c6145c1a347998df21e5e41587918b322e1a3c3c5eb0da61ba237cc1690452089c734862f0df21c640b483cb0452089c734868707e217ac36986e90e551be608481690452089c73486870f0e077437c478782d208a41138e690e8b18bc38c42c18446089c24b84b9058110ce1e0843304d1198e11382290cb617743d187d91e6e1e7a02ac26b00aa18fa32ec1fd0f9207f40ff82010e4e2c043c843499e6e03842f0866306910b063c6808516660b042f1448b8a8e150409c416981821f842458227045205a441a85670cb6080c418448b818205a41ea883482d303043f080c10f8603040b4882509161d143cb88191f4e1eb2245c0c10cba20bc2cc87c303fa122c403863d024e2c8c3c3448b8182197441787c30b32024c579879710320f0c25e80670f5a122c7c98f8e8f2f030432e8757105d164e0f38e9e82d305a4060865d0b3620ba0b4c54507c203042c981cb04261f843cb879901821974417857d0786201c2bd80c10cba20bc24b8169075e1e1a3ccc0c10f3220643e1850b1f1e1eb23ccc0c10a8a0f842c981d903961e6432e882f0ad60ca41e0857d1ac60edc293851f0ea6371a3cdc4cf092919762cf80c10f3608541f285930afe130c32e854510491e6e060874501822cd43f0465d8aca08a41128227079e19742e08e9105e51e561e88f10861f0c3c79d4793847a1da238fc71f00c11cbe4158381103d1c7e2e58dc28e0f1c3c1c087068e3b1cfc1c0873a8e2f1f741c087d88dcf1b9c2c54349844608a41a447038452089c1e687030a9d1b5e2a283e1018220bc11282270b3e391416a8af30f3620ec261874b0792029c17986d702011c0e0e08db28b2f15141f085970b3e2bcc38f46fd9a5a1a0a379c229044e0f342a746ef89a60b52329c2151b2911ce3d5874e861708a411383ef06161a140e0865a862f142c69f430b8452089c6cc81c50a9d0c16114822506da357458440c181820c5c060810d0df20c143f5830b0f9a0bfc32987390f250c16060810b0e56083c18280c10fba0f442b38229044e11ca21fc2bd087e0d22372c6d705d1194e1058652860b0304182810d02161be43958229044a089c3f8809d07ae0714596430581820c143f586e50e4a1f4a372c0c106160bdc3e6430581822c2c3e9856701820c2c3e6810d02161be4395830507b21b92374ce3b0dcf0b8408a46e5844608a4113807f164d10e61118227087118ae31586828dc31b0c3e28d6887770f6c6df40c1821a03021bfc4f7059b146c25940b9807a02e2060c6e7061616ac1bf83bb06221c9439683a7078a0f7c06084b71c6212f4166881a8183030438b870f0dca1bca060c30b0dd2080437786e10ff238dc0f480c08ddf080437782ff16891bbe10081e9167a159406046e986160894397873f05fe33c46808dff16490dfe1bf870306160dfc3f6810b0e6e0bfc59e46e786fe0f6c08586e90dce16ac39687030e6e202c1de83ff05ea2cf2374c10b07b60dfc18585ab0e5a1fb43818737101a0804722879505fe194a373c37f02160f6c396820303d21594381873707b2030459e42cd9faa0b32370cb3d0e5d195e13182650816002c126437f8216195c1ee85a31c8a0c2c086837e8d77168c1318dff0e390dfe35d837f10761b8437482f70ca51aee35d86fc8caf195c3778b3f0dce0c2c18d8b38967f0ee42d483ff074a1c3629183568dcf195c1dc86e70dde16a41ff83c50e192c96682836718e51c362b38229044e196c2ee8ec316811b9e08585670dde0c2c707831b07aa1c343738229044e2cfa386c37f16851bbe085830b021a2c9459c85650452089c37783d90e192ce659c87fc96871ff43978203013a0bec5a14b458fe21d2a59ec2010fe1099e2308266964b2c943fc4b3986fe1c5a592c37f0e29092e12582490016315232bc10b0cad1bbe59c872e8caf2c9432b86ef0e751fc604e8b428ddf0f6418587f10ace08a4113837f0cb618a438385dd0bd60c6c7e9811500e602540684657964a08a42b382270cae0f6432d85dd1d8604341148567044e196c2ee8f370ddd195e185872f06fe195a59cc37f0dc12c9618587fd06fe2cf241dc1ff04021c7a1bfc30506fd1c7626987308dcb159c114822707a237cc58d4657821a1b82329c0a7168510860ec81d10841167610984208617043418a8653061608a4113810b0dc21d2c1de80210e9e159c2ce87370b520ffc3b983c5168a1c722cec6bb0b39194e32985650b3a0c2c32b82031a2a1b94617810b0e6d1b962d584810b3a080c1858229044e1cb41e283df0c521c743698e2f1d25195e32986570b3a1b9435d880c8dcb1674185810b0e6e3b0c39c8d391dba1c7a35dc2fb06fd195e1dd8b290616042c3a742e7847a1aec2858b4f202a125c1738d968ca7) (ReplayFast.packedGroup 6 0x63c2858eb30a1107860b4884d10e222c40f088db060a231c3f983479d5a2212182c169109a078446d88b110e20c1446c889501262bcc22d8f23096e133c442843303fe047c46741e1916221c410181e11646231a0f0c8b1040621c418288d9112a07843678e290a5600440708001119d0c160b4884d060a236c0498e71118e07c426b8885116207fc6c38e1f0c7635dc811850b092e0bd417e88cf169e22f2182ce71118e22c43ad82fd117a080c7e380110c76109c1a184970e36233a0e2c20d1bf6133436986d9088634e4361866505ea0bf46b488bd18b607120b4c8b103ce0804182834703ee05a46ea859d088a22121a3c8d9068e235c0fa81690e72221410588b1084605a439c859511090d1e1f48dd4861719ac1fc4305916221c40b480fb058a221439c810e858b0804691859485832ccc114cd5b07f1089e2858dca82d3236c0b480b11109056610785671a421b3c0ac8622844b378c57b4223807e0d620f0c5dd1e6e38c44674169912a236c1ec820f0e1607b40b488d711620874316862f1a421b3c69c8f1d022a16242c58f370096112c46781e111b20f6410786cf0b16130c70785a910e22c8c46384b70b021f3c18884f10396073c21984591ead078600181ed043a18bc69c8e1f0c762cbc777848300d23d143e84169912a07b446d83d9041e22c410e862d1a421b3c08a81690b15071617388ce82d30b8420840e3841e3fd2046c10b10990156230805480270cbc09c40038df205a4114822700060f24009808d1072159432d868507f2088c406408d8026000c37c8e311ff60b04406401380061be43f5881f03ce197404687b48007000c00980c58b3e0fda009c01302d2038c29581e1018a1f640e287dc83c305a43dd81c50f7903160f380c50bed07161c0830481c7000c060c59f15e5004e06080e300261f9c0f380c50bee1f1a009c0c500061f0400981e10f7217dc3e940e382d20f241148227038a196c0e082250d0e34e43ab869501c508960b483f1060e1d5c071c0e30005071600181690d0a1d5c1f8830701c503060b48229044e15940fa8813044a071406083c70cb60a662ee86850d822cbc77183f08183030400181090e1d08960b483c9044707d42b281690452089c32d85dd0d0a1b0459783f11ad215dc03982f50a16125c70d41c58aca000c0b48229044e200c1e3854f0cb60e1436087ed1ad2142c1ac82410c79031631a86650c5e34e4316800302d208a41138223044a0a642cc83f7058a0f1c584865b07e2071438b87071fa6031457642c5800616641fb88111e6e1e9a14cc1690fce207480c86d7104d089631681690452089c11242238c5a05a4114822710261d5c11182258aca0f2432d42238c6a19943178d39000605a43f3882703ce3f4c1e387cb00e60fc43fc82f51e76202c34a80e382121c52001c0030df205a411482270e9e038c111873f0e3a0f1c1c282250c5a196c2b283470e950896001872b03ce17dc393422384461be4001874f0e56079c6d1859684471be4001874f02d208a411386350c6e19941e483f907321cdc2b2874b08e6166c0e5819881c7000c0b48229044e089439f82230e961594071422580061cac0b483c70615088e3d180030e760d2439140e38792153a060c169060e10e2001c16901821bcc2b280030fce05a438180c182d20f341148227044603042b281f5073219643b585e70d961a1c6b48c5b01c61f62060c2230182000c0b4881d07020a644134223844615941128003104e030414cc6d70fcd089611181c10aca000c0b483cd070a1fe414c85eb1a4234e434280f707e201cc17a8f3b04490a66111856500060b12111c00302d20f341148227073219642f986cb0446142c6b48299058b2d7c3e34299844e08a40b483cd0cb21b2c111850b1ad203040018813104d088e001822303ce07d43f3422386b2089c1148169079a196436580030446125c26f8299101608f46e587f906520e14413429982d20f343b5868707f1088e0b483cd044e08a41cc85e701ee01cc7f3876b0d0e0fc417a86590d96000c6c4822309be08961fc880a844705a41e6822704520e642f380f70ed61a1c1f882b70fa6038e113822902d20f341cc86370f0103060018169079a1be41148227107215940fa83990cb21dac2f386cb0d0e03dc6b4857707e201cc771850b18b6125c17a880d1c36207a030c3e1039607442bf8e6b0ea9001e1f08329078215a41348d630a4e072c0e88755092215fa001c0030f46001a001c5a502d2000c5c386f2800705a41e68003044e08a41cc8637000e3f0c331400583ee1dcc1248fb5087615ea001c169079a088c11281c116ae2da400183f116ee1a1c14c8d39058a374407b8b911632058400281f70ee615ec21d8248800b05a43c183870ef5000e00380c1017a08945b4822316ae1be40b48005000610142018061103e0e1c3fe829b15da1c7c5c6406186be1be42038005000610142a28b970a721ae42e68aed05220182060c0fb0182043a003c169000e038c38b800702d2038c28b851501f603040879025038b07142cc8aed017a0014001829100c2172c34e822516d2088c5ab8405080611ac5c684570536098a28bc51502d20f341148227073218dc3c08169000e038c38b4515800e05a407181e70e2d071637c872f02d1038e0b483cd0df208a411380e30732))) (q (ReplayFast.packedGroup 6 0xc2c2ba46ad85f21d8a355c2f9118919f61ce8d508cf3027c50a466b8406198e1068ff68cb312d4320837b065e140429484770ac516ee1088b168b6f0cbc1bd44ad9ebe12b42c145b59cd612ba25fc3290e7a122c122900c895b12fc256848a8b0f151c36885868b5335c46ef8d48849f1d9c127454b8ece28aa24ac4b91a81093e50989eb141a093c505443995222a2c7138a408573054c0b8424f9c4e19ac139405b89ae016a04dc09701360ae42d484b7062212f4718881b200e00f46c9824e8573125415c808d012e026c7078663087216ec2a585b5185e2d2c4a54439951a24dc21c8aa08573023404b809b1c1e198c0488739092a0ae43d745b593a210e447e454b958e25744f0808105f63b52284c1f707691256085809b8136025c24a8a5b096e0f0c2d28e3104d22b3c2858f8f14ed125604d8a9d012e023456282fb00fe3b0c2ee85e31a42174c63c8a2f092a2b647918508892b01fc76185e305f6174c63c8a2f040611cc59189de88e716940fb84b90eda0eba203c4d7092a39141cd86910a8614fc202846d1ea9100e09380668137043c04d8473011a100c18084068807026c2398097011a1b2c2cd8f230126130c73081bf1345026e04b809b08e6023423581f70f56100c28ac1e70dbd11ae69f801f03ee12dc7948d40880f16143ad8406813711cc04d89870119026e2398097011a026c23586cb1e46043a235c09708d6166c355446b958e100c59189e0880b019c7ff409b811a025c18084b903ee169409383af03ce1db404d863d0809026e23583071296026c5104473812e02342398a8d0a96145455084b703ee1d9c0ee8a0f0d0e350469c807301ee07b452245158b361dcc2a545099d7a2562239c08d03ba1a1c69c8151148911ae2398411185e252a203c17913c10b76231854c82db10942da4097812e2a7c04b808d02da34bc4ad416d821605b20bec1ed01ed05b604b8ad7011a2a7c180816c81370f340f3809a82db079c1e48d7703fa29e207fc4971d65025e0b6817d0e72023416e809703d2042c2dd863b043a125c3178d39165e01cc396809986223a9a04bc1e9011a042c2dd8c2f0c76387c10e8ac712962004212862d0c5e0f643ed8d211a722c842c5810101fe2cbc77784fd0896120c04c809700f619f216ecaa1080e16ac0858311126e083c04e8df90be21b6416e4407821624dc1078679151905f60b6808d02fa142420184070c5a3484367810b057211ac32c8dfb121d142604681e9021611cc39285151da2142228ac515144116c611a82bc82fb05f45508a0f02da042c058893682fb05b4392808d141e1974546416d811a05b436b817d1d7625620bec6d702da1ab404686b315b2080c41181e902fa15947e78a5b0c5a18bc1ea86cf1a721b0c2c584c7098a34545978eef1ad201d40d385b10b6e188a359c6b303fa29da359c6b301191bce12283588daf05b435c808c8d9739844f046b9868e0772356c16d0d5a28bc35c8b0d12b11ae6356808d02da28bc0ff86b915b23d9c6fd46b983fe1ace52d81e91c3e08746178d470c76142c3178ac5159e125c69c863d165e1ac612280731e35100e10184028d5b05b404686ad03fe07f450046778cee153a2dac5b51b911ab60f486de8d5702340488663182d19f606985278a4e153a2a5ce61138105b62a5867d011a2a740878b011cc60c040ee868702da397c4e0416d8d86084425d8f771e6629146b4816d039a351c2858a951e3638446e58245048e02bc19584b31add19f62a58a9d011a2a3433e8937079a19b6183866d07e119f65808aa10cf719b4139454b811a283c54e867b0a9624da33dc08d153a283c3b38aa115f2130c1678a69026e26022a5c54b0f4915ee2fe857a8573027415c467983ea3b3a336c6871a721ad2331c07f00fa274216ecccb187238ec16e84c3198a1ffc27c443985f6027421c465d813e0bec227c07f089d19666fc895c8b9b0f5478845bb840608044ae45b9894616d630d857a8007000c57745b180061f42004c003001116be0018f448b5b000c2da459d800616ea2cbc0030b5915ee00186788a9f000c33e44098006102229dc0030cf514e600185ae8a4f000c2dc4517800616c228acecf121d1426586894a89230c545944473840207fc487446b822a1654518444f8ba22cba21ccd3d02290596361856502ca3682203cd871f9e28c2202cfdf14620f243af440383fe28c21a4c4c70b0e113c17443479e1e1a3a182c19d1c110b3e0ee809f0d0a182c0c3418f9b921ab428c41698556165405384cd1c0102360b4884d021602341e488d6811b063c46b81690119078610181e51dc9063e0f085a5031d07860f088db059e231c1fc876111610b3e46d88d911621d841f882f505fa22f417388cf1a8e22520f0c59f031d07167b58686832f12cc0cb418f831e23640f08773118e0be40c788d903c20eac1e088cf07e21a1c69c8f371129063e0b4884d031e236c1a388b1059e071417c88c6838b22c416782f502d221340c788db15e6024c26782fd117a071476e42cf83fe07d46bb41c59a721b0c59784df00e6125c168823f00cd063e0fa88b11fbe22c40c788c7059e1d120c9c2f9099a3f6a0c7c1e1097607d40e2888502d2213410881531162364c45e82fd1fb60fc42618687095e13cc0c986c31e663ddc23b82c308fa35a40e6816d007e) (q (ReplayFast.packedGroup 6 0xccc07b402d851a00b22a5c55706f505160a28c8288cf151c23341739b061afc0b9445f877e09141aa40c3986a030c5e84459827a117c22c84f2828b326c0a28cc8898f081c36844bf885e3cf2256c25f08aa0df2244c39b1b8111be33e83568263103409844619e8205da220c73d0ac50fce2f58d211a721b0c342901e86933a2479b4345852a0a245ec430b8dde1e6c09c426783ea099a163c0a70da1099e36990210db1096e27c84f708ee14020e0c1fd03fe21ea079c1550271036617c88cc810f118422a82a680d7080c0fe892e800b0014043806b111a07b406c88af03821a143438d390d863e6407b8f15115a01e445682f90556223406d86a30d9e22bc1e486f506be1e8c45a830b0aca137c28785110cb6126431283270a9e16bc1a4825b116e03cc06280a5108907061e483f91e2a22b206cc3c91a8e3cdc45a8d390d0e0fe409488ac80d70fa408780d9058e01aa079c3c905560be4175406b81e6001406c8087068e0f241fc83f105ea01ac1a288ca80d70f241f783f903c60cdc136815b06be159478a88a103fa06740de80c51ece3fd431688cd0716188c5758dfb0ce601ac24485fc81e70fa40878087000a036416388991e2a224417c80c504cd03661f4810f068e03cc04380d907920fe40e0833b9cf63cda0e0c129118903ce002808701b2031438a84810ec2080c1e483f907e20bd408f88d3118a2bac261846481b3362c04380d911320fdc44d8473025221e40c9889081b3021c44983c903ce408c0628fcf1135021e00286b901b203cc04381dd0d0a1a1c6908d3902a23c5449981b314c9021e00280f30652036435c83010792077434286870d9e1a8c69c81511e2a36e4295808714ca38cc3a740f381b21ae407981dd0d0a1a1c6908d391e6e093c0d98a6681e71ae406c83c90602056c0f681dd0d0a1a1c3518d390d863e6479b875f01ee1f5403a8087025205e454c87670aea143c28881a714ce159c10485c90c461314263857a81b31ae418083c907e21a1c69c800501b203cc3a28a4881e73c5435a8a4081b31ae418083c907e21a146908a4301b2245c0d98a3881b31ae418083c907e21a143438d390c9203cc52086c30d4600140438a4b0ece27ac23583e31492137c597849700e60c346a0871f039a03642dd40f387921a5403f82ab01e6070419d8680868b12ec1f180ed06522d3c11e83bf0b6a396c39e42c783ee12b2139c50b0e51021e32980950a8a37c41be84c304a60bc2002c3e9000a021c455888d05fa0f241f886871a723cdc45786c303da1e8c45a89890aea0fec28583bf06b20c746c18c82810f001413982c3058e0f241a281bd0402056c316862f1a4234e468681011fa6343c025806901be036c17c82fd010e1bec2cb85ce868b0bf442342c7800a09cc16383318c5e06f2169c2fd113d0b1e69c82c70f460bf438e42c787c603b417c82fd0e1e22e419483bf0b6a023a161c2fd111d09ce1e4834707e1099e800889a849f24d479b891684730e6c7a4400587d20014087408f84723d7a002c00506520f8c07682671b722c7c2a38d7d002a002c12783e9063a023c404424f877e16d411cc547097d05e654d8f371495022e5308f3715a9001618083e9000a0c7404581298b4a1dca045c3e9000a0c7425d80c5011605e439b8723058604a43318443098613ca094c0c5000a0fa418e81790e460f2c1f886850d9e1cdc04584bb04e604a416383cb0cc61624295837d1ae2157411c8387199e311c1a28cb284731c9c5064179811612ec0628179049e0b0c11c408b89760f8c1088d9504ce16cc094808b0b750b0e23e8477058613946dc84af002508e650384f309863f6c669838715aa07a411c424f818a12ec1f18273066204a404585bb049d09ce2ab8db8849f01cc5038ff482533ad40ba4005818a04a42d28473000a1dcc1d583af073a36e4295855108de1c0a094c12904e604a4062872307960fc434286cf1b2a099c1ce83ad049e054c2d4837d0a56161a127c0950e460f2c1f886870d8634e439b824f09760b4c3958073070e1752139c0c50e4607ec1088443049e130c2b6846482530314094817904e636541f985a9203509ce1f181290cb203140bc8d01070e08442a5827282530f8c3838267065e0cc41f982110b7616a41be86410aaa13d438f84b302521d2c22043f3818a0fcc0bc4707818a05e46ca821107e71c1c25d83f30a971cbc800854a8adb12ec0eb81cb08fa1c7c2b6470784e60fce1c3834707e509ce38382731f9e152a1bcca811e6e28fa133c3e31b72099c1bc417982f209ba1fbc59907ed1d8e29485628ebf05447cc80e115151d3e549815114951d2e6ed81748e8b12e47fd473f96621a3a39dc1370c6112ae31684aa8e57290c54c8b2f13121caa39bca81147e351c543472395361c8c525472f84de0c2452c8a2d15aa07fc0088e1f03563fd4395cc8300e63f32393c97f1dda299a391cd47154d1c5638a88d484e70f2c1f486350cca0fc41398b07061207d48118aa88e3f022c574471d91763cdc44747179e6e223238ac89b1a8e237a387c8bb111e351c460470b83c63abc79b47038e062a2450e8ed1155d1c1e5618a9b1da228b2381c3cb1a9a2bf237cca5101c22ad236fc1e30ebd1b5e2ca887c8da30f347d642bb85560aea365c0730d011ace1018c68861722d444688ad03de) (ReplayFast.packedGroup 6 0x296452b8b4f14a1127e17388c2831f07a41e3821d1c3e18ec31686cf031d126e0ff83011b19063e2128e3f0b1614b40c742c383fe13047d4889910ce161c0c688911c3e18ec31a850b092e199424d889b018a025c1e490191aee224c17a8b4f0585126e0c6862d0d9e07fc31d849f0936387c37583cb0b163f8426484fd0a761abc2fe85188b030fb432887ee8a3f36641838381158513060f38b0488ab1d9c530441d8626022425d8ae70f15040e10581028833167c26b84f887570c6415443978aca1b6c31d8f5b1fe90d261898db4868b125c753430b892e3a6a0b2c1650c5d06c60d88285850a0d143a7428585060a3c1488bdc84d32fbc7db827d17c106c61428bec809f013c094804f097209a42d284730b5219ac0d88a11151e2a1415584cd05ee042432a830a8363013c2d284b904d216a41ea847302120c2c0d88a5513ea106452741b1809e11cc3a281b114460d24560430b927225340d8892084d3013c2b8826906163594201430b954a09a6084804f03ee09a404484c11a7e1dcc2c18d410a16166456989610f1a297a134c04f0b4a11cc20182688007000c6c7426994be06c45654119883a118c0ca40fd81622a92027c04f138603f4718837f075503f602789c30616274a027c04f01fa0dfc0ea89f514be062428f40fd948e0c2c52a404f8212013c000852b1ff6125c718875708aa16941da81cf03961e8c07e8939151e2a74535819d023228441cb84c31d9504660ce820f0ace07ac0a7811881fb0c2c4a68ac5037629ca027c10903d6169407e8567009e0f0c25b837f04d2142c335858114d628444c1819d029e048c30045818cd6159c2c08a031f1e28a22c0c22b023e29d2027c1eb009e2a5c5478a6b033a16c44c1404f81fa159c0f5830b0e0e29cc560819d009e3e7a07ec5a501fa0f0c25b82690a1619cc0eac3c30b4a12dc134851b0b02072c25e879b00ce3bf409c40fd8b4a11542038591152e24e45478a1114d6029c6f685dd1a4203f454e81258a8a066432c867d03aa072c0928d628b2307ac1858ac1129a288c0708df70b291156552830b159510ce25b859b0f361eac21981cb09a6164422a84f08b63048c3d245af9c3a034222dc59b0f362bcc049845b0865049625284b108da122c092437f8b4a0f0c25b8313097a0dfc13443ab935e26944ec81ff023d05a61ec8168872f083c07285350daa30ca08cc9c30232180a1a6c41b14f906c618581f70972169428485a908060eac1d7839d0736142c3aa8e7703620d340848952869b39dc070879107aa0aac266834d021224ac4a1835b05ee16bc308434d87aa0aac2b381e3069a06741ad87830c22185c55b86230c9a053468d85b0869b0aac5388a77046a197a0d8c1e314fa2b4c55e819d01c208d40d886110c2e1864326864f0b620d3403983971e61197e19087810cbd1d561eb87550f1a28a45588419899a0aac20c478d9f1e3cdc7448a028eab28d41a48ad28ce729f47c78ad286170c2c3398755135d19ce185879f0ce626dc20389e51eba1e323d2cded01c238523cfc30b0eab101c7ae8b22883b1e6c3488e4507361072185c30b0eaa28d44d2879984062c8a3cbc2ab0f011e360f18701042e277c31787a31a723d423aac30b0fe62794058878c8a3f0424490430b8616147c4d2430b8a3e26dc1858673821223fa185c9af0ce6277c185834913b10c2e3cd859b061519ce0dd8fa70a5619cc4ec451f9cee2c8a185c58d06161d542a4851f1f791e4608489108f1b04243f988fe8f07159c1908df31865017e28b805e8b1b0ca42c64119810a270a08bc1170232188a3c0c3cf1c9116c615582f70b611dee26b86910a863a0a32ac0a70ca90cbe1ec8567065e2caa3b6c3b906ad1cbe3978b5e8ed72b8c3168da28ebf11f425a84fa88e307d4238474d8be61a0220cc2f706950c963a6826286470bdc59d418b8bd617bc69c86c30c5217040be841906460c940418079056e127424c825705d505fe0428e95166505660c5817f02b108ae0ff819d045606323acce8916651d3e6718cff05162fba3a6c77d08ba35c40ca474b8552115c15145ff83de17fa004c0d300111cde2d08e4c8a7b151429e45278a56030212bc25704b2149a395cdfb1415100e3cd83ab075e049c201839b0e5517162e2835a8e5f17c436c8c328e57146c2c784d302711c9e2cf8eb0858f0be416341c79206063448a41ad838e06b238ecb3310d1057e10186db03d23aac0ac815f09bd1c3e101820112a11c1e0fe8201125116361e08e6d000d134626184d10b1a1cf47c3432f863e196a092c32f02491c0e042883e88f3135423c429983ea0a6237ec38715fd1bee17c90088ddf133417e844284530f24114447988f213e203bc07f00ed1afe1e483f88aab0c042aa4593840e164a340c56510b50c2e2cd830a8807166420146738b321d32035c20100d512560fb8494880f16642034663800a026a32cc59f0ddd05760f8815c8a0710ec281465383ca2b82312c2011d3917f60fa90228bab07fc100890a85c307fc10182011229036618080d8830b0be417e8a7e8307061417081828b9f2ccc4e345b59ad213f459784df010601e424c849d0a4d16ce2d28758858f082c16345af8d9e1a8c10684cd0b1a0ba42958e248b530c6419f458783d21bf2059c0b31bf515b60fe81ff1409155617c88ac8aa3))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac1e583f11fc61a1c69c8e5f0d6d0b0e12b81db0086042404d82ad06660f8c6df852b011e0b0c588855504063f8436782f910da22447b183968587095c0ed80430212026c15683e31b7e14ac0478fe3081222b2156c1db008604243d1809a811f042412b80d9011e39841e482c284af076c084804300f6026a047c10910ee023c06c83c904ad023e0ed81090086023403dc0ed077e0ca41f1808f094e0ab43464043808601ec169830102120be443642d39cc20b4c03d804305f2042445686f111410b4e03d81090086036203dc07b00860f1c08482c3078e04240ed82d303da0f0c7ef85fc878707b47ee886885a726b443389a90cf63f8c5a489b0858721dc4eb89b30ede0fc203dc3c700f5095e72f8469119901ee72f804302120fc43438d390c2e2ccc3ad88cc80870b4c18083c705a60fc434786370d12191c34386c31a721a1436782c303b60efc15883371c620ccc2a880f500e601d403d83c30aca137c2ba8471092e109418f8eb30e36196c119848509461a8435286af09fa036c287804316361c644da40438f1227342cb8257070a010c14b44fd936626a428c84fd1fc50f0e4f389b1015a2712161c2d306020b0c169c10905a621dc1e182f50212076c718887505ce0bf443543c3821221a443381ed078e3f72169c10903b6192c38e82f51c621c8417382d30de20f0c3e588aa8e4322d437888a68e3b192c08483c707e21a143678b1b0eb62272325c10903b6192c17a82fd11860b9c38d84b711bd192e1e383f1078622a224fc3f10f960bd424f45fd937a20144d443c38d0a1a3c367863716360c260de88b6854326f47be8a0a83b70f0c0ed89bf02120f0c32581db861203142fe81bf03c60f0c184810901360f1c0ed886f134207fc15041db9cc20f1c44181ff0fe6076c7f488c5070a0bd445d847f0c79192e73088ae8bfb2c0418443c38786031418443c38612042404d90190d0e34e479b8339960206fa184c30907860ce44c385fc87870424184886f11aa224c45788a30406159c0f8819d037a18bc0ae8b23072e184c0d788c511a6142c1e185a51ec117f673089be867339844ee430982120c2419c83cb0c963cdc6a38d390d0e0fbc1f8838705ea15542fe81dd116a169425b833e8c97223473089a886731c1c69c868703ba22da184c1090e3a080c08f82030796192c1e588670eca1c841f8801184060f2c2b381e70022087419c862d0cb61b3c18447218406263a38ece7b0e0f3cdc44d8e5513651bee18080ac8de32c6c68b81bc8dd70e0457f46e78d0e1a3c69c8637031a3f02339c67314cd1b5634286870d9e34e4599861915191ade4e288690d6a26f2359c3c70e411aa62cf8e448ce7081c6dd80e50fae2a6a08cc4d70b3604647ff45b9879a1acc1f882010b71197e0fa8d390d863b9c07a465589ae167c27b465180d60872327c07f00fa23e230cca93163629922e7c5cf1525185e38e88ac8c2312cc24944498656112213dc27b19e5180e5fa8bb706d62f8a061c0c3198d18065ea8f9119a917f618088aa82071d34081450d881e102c2a640b3870e02ca249c4f709f211dc2244409800a22d4738886887e707d41f942b58d5223a2004c9eb037e24141e68009092627dc15a89ef053234845af89e8856b102420e82b48927002415a85a50e8a04a420189f113de27e480c8321016a1a1a204c1bf120a3ebc43c4009881227dc0f381bf120a08041e6878f1d46343408084930c5e17f469c8008892706fc7e1890488130ad433185a50e8a12e4094812713e216a44f789ed0492402a15ac9eb133606fc48283cd0f1e08040f2840913ee3ebc73886db10f227bc69083131a1a040424989f30c0627c400482e71a720ad44f64493837e24144cd840913ee124c4f8881313f2057c4f44493837e24144cd8201081227dc1e686008813266c0df89050402102459189ee881306fc482820103aa124c4fc436d85ce21fa06ec3810642037428682570b3a0db429b84088c0707a41c08db28c0317f45894493892610442dc862c80970bf41f840098096002407a45b9879a34842d8c6cf0dcd16466338492828308f474581410d6d0b3e180887c837f0b3c0df89ea859f04240df888d0b2206fc57c8a3909860b3c4b74591837e16422ccc07f00fa26b22c8c767149511fe23f8e8681ff2cbc26f807301fd0b3e09b82ce8b07021c2a6453b87020e1454044c9877e0b9c1fd8a8289830c341734455884a16e20dfc109037d109e18c8ed887ef094c76c43ed892e3e22184c2db0de10b7e0ff81da856b1a1c3e541bf85be21e40df82b505be169409484031122064c44d42df856a198c0df82df0e8a169409489f1080627bc1c089f90e8e3b0a16fc6630e8a04a40ff83c71da2076c1c08a5285870f1c72f42b5856a21e415a81bf10ce078444d83f70eae075404d889311220f1c1c086fb16650ad6260899b037e395469c86871a2627e41fb8757013627c41c083ec837f06fc4fb88790586266c15a8662831f080c213900107020c1c0c742c3837e27dc43c8d1313f2031404b82b593d20c0415a41bf83fe0b0c3318005078e06fc44c81e90612226c2cf888b00a62bcc295805510ae35dc09b876b05be329a184c6631c7e14d444541bf86122be426181be86130f1c0ad81ff08aa07a46c68e1f0c76366417a8309060e142c24b8381031e) (q (ReplayFast.packedGroup 6 0x16540ce82a10bd5065654882c71425000e03880310126023c05e82b101ae1e4c409816b1382093c001416b862610cc3c9859f102604642b2819502d50cbe0ce8f0916bd06560c18a0914c6082c2ca819d1f01060e1a482fd1afe283a0b5c009069228fa08cca1306922a1a06bc08f080a00c2038c01d012623d4018808f079201c406b8313086624ec173818280e300741e488f509ae01c40ca893b1ce224cc189842f030500c6049801d02d600c411480d7082202c40ed8a0a81af23d448389330dce1afa018c4a5012605ac114820f0ace0074729808f006204643bb89bd138a1afc17c82ab05321a1c368900f0886196c6908d390d8602942258f1d01ae16d208cc20f02320fc436884430d0a1a1c36a82e51a721b0c1978b3307363d24548411985ea0ed42ee81188453173c1148a92894b05ac00e8093085723d40ed8932882302c44ce43e7942a0d245444215841a1bba0b5c01d0126394c047821502d6271c10783bf1c621e4c4e289bb05fa0fc436884430d0e0b94238831f1cd10ed669086cf0dd105ae189801d1ca61e4c0b5826b05871e4c718831305fa2a1c5318dbb09921e1a135c2fd15110856047801d0126394c00e88f506261e4c0c1c93105fa05ae10a83f08127023c0b5809304d6060c16985c7040200244cf8757144a07944ff418385a6060a157c1db11e1060e00e816b0126242c47c86e7003a23e4485818d0c5a182c0a785d507920fc40c188eb026e24a2135c093003a0b840b5808f07d20b0c18c826b055e0ed416386bf0e7e263c4d343b5837a18b469086cf082216543748a26855f0074169841884d70f0400085a51ff61e8c76c8087076a12c425283e704d6074415786fe8833242c47c81e112a10b0e049816b0856007428284f9058e0b0c20c44f989f20b0c28c45058a0a23e44788193120510ae049842b011d13e650b80b1155d10ae00087a3079210ac1a383f105ea1694000855909f1024e0478093080b0ea40ab80a189ae1aa42cf83a50736101423e8e6d09e5024e04983190141141e35f891a85830c6476c85a50f463164388409382d6023c28380310582024c169c3470d7d024e1e689c901262752160c3cd058208041e68579155a0b4c5574579879a16440254519879a024c5664507803a00c428288f912061d8435f4505879211a417e893f1ce22512234c3f108d21a1a27ec2f9094f0bf449f44699a722ccc3ad895088b723cc599891a80630f0400085a51ff6148c3d1850d076a072c0e7803106560d5a224c8f7128a27f40f28926885f08f478a8d6b054510661e68a3701262872204c313047a1d2c38d84491e250f9648781e111f9071e0e3895d12c60fec31743c387920b841e183e51212078447b43e583ce0f8e1c28d98878724544a3838505bd097e479800903c224920b5c313014339ec23d8fd280070f341f786871a721ddc4d4899d02fa3e64105802f0ee205ac0508002849f0e144dd41db84522cca049c73f0095023e0ed8065049e024c4df825f151608a4047425f937e097c506820b0b2a029c2f7860d12fe3b4c53343498416029c17e86d084bf0c4c52183cd04be2a54068807302fa177469c8d210d9e1a1c1f886e900b62a6a12fc313070a2a0424084190ce5024e12781db00ca0e1c1c0825f0126177469c8687069234841bbc5950d7e282a1a4c3cd0d0e0fc41308d470692135c2cf80710a0e2a7a1a4c6cf1a42099e35f86e91525098635f8a4084bf0c4c12f82611e6e351c2ee8d2104ce165450942678d9e34842ca84b7141212040ea85a5142a3bc42784261879a00242ca80b107e6292c0ea8a4884bf0f3412f8f371a8e177469c8d210d9e1a1c1f8837f153e016c3748aa684bf0c4c1e68a3f148a12041bf805b0ed203445248a4b1c3a099c77884f4849f076c03283cd07de1a1c69c824f148626fc047897f0692048c642424f83b601941e683ef0d0e34e404981db00ca0f341f786871a723cdc4d48ff300e60c4c0684065803a245c49a824f1a8e34e449d86870b4a406449b83c907e20fbc17a83871262120476c83ab04be098409988e700ca1c22049c08f0125076e0ed833b83ce080437b42d38db61cfc69085b107e10b0e0f381bd0b7218b2156c4d70832167c32a842f080907960f3819d072d076e00e81db055a0794169834705861afc47c42c3868e0ab416186bf12910b0e79b8d47070234e4161862f0d7e063448542d3803a0b4c47d89490f32255a169c33b03cb007448e88f312360e1c73889191246120418c85a5075616bc2d441db855a0c4c00e801103ca0d1c19d88fb07920fc417e894105a624340ed818c85a7135c73c42c38d5201c41f0895a83cb0ab400881e3062600740218ae511f6080c10e81db83b618ba008c01d123a23cc1c0838703ca247c48c84810ed204cc4718011124a016c2cf8ee10e1100460088fde855b0d1c1bb42158d0e076e69c811988f63fca076c08f137e024e79b89a8811f2ccc7f28a8b01c22902038c3a9039e0462021c9571e6e351c69c89630c5e0dfc0e3401d8212010c03881f9003901c602183e50ad6076c07683c10f36166c22d809315e61bb42bc84b109a63f9c282401d811e0ab431f801d042a15ac076807115f10ab6580804284af0efc1ab8359065a091c2dd408f8182010e0ed80430212026c1f18dbf04ae023c15682c30602) (ReplayFast.packedGroup 6 0x1a8c14c403180060024084841d002224cc17c847312760f244988031126a1bf448b40318006002420e8109002224cc239893b0d7e1a1c36180b28023000c00481090e4e0f2423980110152120418c8233006201ac6ec8f770d0e0fc40c98d470a0d064e17c894880d7000c00481090e4e11cc0088481063202a411980310792064c03582f90212246a035c33704da000c0848727079201ac1308f6707de01ac17c873312a224a42c585890de21ca4299852f098a0e2c28886768327000c393810907e24004492806b04c100c61e4803112c6253c1f88fdb0d0e130c32484f5092e385a008c00302121c9c1e484fd07e21a1c3478d390d8618dc6878193002235a410f89251236247419e80b4843f351c130820312ad004608483c909fa0fc434786370021064e3618003002202ce7bb8d691b063442008c00308e61c9c084871912c50026001841d0006002408481790b3e00440548481084e015c300803f11ce23bc3bc88e480230024001810902f2167c059893b122e24c40088935102624dc1c2825519ee35c413184570c02239a059c109068e13f410f40098006107405980090326042448389330d5a24f20c9c66b142a081453740098006281c00480a9007e04241e481e70cce0fc410d8b0f0061002608483c904ce00240c9892484cf13f4170826107e102ce00185a50e8a12e42d48109079213f41338931120e24f4059893484cf0b847f4426183da31a212fca15058e2a4a127c68704ce0fc20c9c1931235017e034805e847b0f2c35340a587820d5a051c0db05ca0294051865b0b3a0da427f832684531cac54941f19516299c54a82ab167507962a2837a83c30be435f86d10d0e025432486cb01a1076e0f18da280870c0c1c38c63046a010c3438f0b067a2c9a0e4c30318c608d415d4011879200420e3c1ed1f3d07161008b2282ff07c40bf41af86021aaa0d6c3d70695060e1dc85d88047080401141798b4a100a0b5c00913e9058e0ad8002826707dc7b9410185ce08f417a83f10d0e34e436180ff08e103b61838e5c81af0f2437540ab838a4062054c481075501c60f58123035d01961ae8bc2809706b40b1401d87960072021c303046a0e1c021868707d60e4c1c8843e80871924330839480630be44a7402585ae406200ec2031b31004617e86fc800700440018095003a0f2401280430062155436883f1040e1a1c69c86171cbe26d2021c04b003a0044012842b0086167c127821309ae1a44050854302ae3a0a025c01d002200942158043066e0f2400180950452159c1078115166e1b443b885eb1a4217c42f981851a721a1436c826d04c238ec7cc82db01b60e641b084ff0c4e19bc1c54043804a00441e48003012a019407685dd1a72179c69086870d9a04541f8822906ee101c17c8438804b00741f4810f009600441898025008601c42cf816b0f26204c0c189ba80e3024c021c0030022012c0128e3106260254021820f05861b42021caa705ce09ac2638a6e804b012c00883c90006025403883330152009402189bf153228342b2820b0b2a053c69085f11ec60722054c0110006025419980a901261c8a054c567041e04543b885eb1a4234e4361855101523cdc4df8a991ec63c1c2bb40a99486197c5244071812a0dfc0ea8023020217ac69c81790162006a025c011003a0f2448b88f5006201940f683131c6224ec173893105fa0fc43438d390d863fcc2bb898900e6125c3ae40439e6e351c2ee8a131a423a5a012c3cd1486292400483f31d2d008e107820b1429006e0048f371419004600e83e9021e079c00180950efe004400d801d0049006e0088003003601c400e804b004602a40ff87f3125207944a740238eae06f4021862f03fa34e4591802280e300740088003003601c2054c90b1ce2244a038c4190fe60aba025c8f312361fcc004401b803a02ac00d802585a623e200dc01d004a006a021c1db1251009626b859f0e220f240de862f0c6a34e43328b33094e0fc200dc01d00360f2423482fd05ea06f4316862f0d9e34e43618f37166625243878951127e162c24082c1098613d41f6894e8037116c6ad85068023009400d8011003a23c40ff88f303ce075448083c91a8e23ec3c9844910260f8c47e4011802200740ea804307921e4c22481bd0c6a199402540438662079c69c8d0f1e6e24344aa81ff00e2387a008c00903fe079c00e83c905be35dc17e80110812246200dc025003a010c481801d11e223cc6fd82150da623dc69c84090035010e00e83c9004a097c1f481bd0c5e18d469c86651e6e0fc402183bf081238c41e181c707ca0ad41fd8d29024624b4285882c8087010c0f0890c804b000c049801d0792009447980a90c5e18d469c86651fa63cdc1f8807311f60bf418788f68153007438c8902804b02ac05480d7003a0f2415086350cca18bc69c8fd300e60fc418983e906fe0d241df87930d7a04cc1238025056a0cb409183570aba32321a4cd391e6e343c36181e70086255410180711ad10a8600e81e70ca1035e00e83c903ce2494780862f0c6a34e43328fd307de0fc403982fd00220c3c48c40938b3e0c4c26b86910a7e124a001c01d07d2000c087408f83fa0792038c1a7072d00c647a8e611089000e03880310126023c00180d7049f1d5c0ca8565049e39c4163899c849f29045058a650416))) (q (ReplayFast.packedGroup 6 0x7600e801b016a2c241a38722804b1a1c69c817d00e6125200ec01d008611ac001401d830a01ac04b83c707de1a1c69c80250116078c00e408b80d6061404b83c707de1a1c69c8185012e02ac012c01b0116009406e40ab82fe02ac0d2406b80d6010e02180b580060024331404381ae02d400480ed0406046c02181870df606fa021c003078e010c0c381bf0e8a221c13083f10f960bd41b6411b830e06fc10181950086061c0df817b110103b606b8009008621f40ee86850d9e2c6c4fd40d78012010c00d8a150d72222205ac1870012010c0df80b501da000c08d81290df6035a08dc0ed0086061c0df811b02f2201450f41798406061c0df81e30d65046e4028a0a81af0b3c50980d7141903b60218187037e006c0558a2c816b010c0c381bf001202ac4414043816a1d9c02140b58086061c0df8179008602d40c381bf008606bc00480030cc603b408d87cb1c6206ce3c988c081db198c09480ec835f002400186630796046c05583f1035e1d1405a80b282f3083400480e7099a085422188ab05ea15541738178834b201454541798012000c45a8f6d01cd046e0f1820d18d103b605588d281cf00240018663015622ba021c0090006198c0738187037e010c07681ff093600240018663078e15c400d871504c2127a076c187037e010c00480030cc600941e3816301ce0ac40f78565003622dc3f48a9b077e12ec33c81dd0d0e1b0c23885750aee0c7c1d6850f0a2218a420b84851512128c08d86a1099614e2073c187037e010c0f785710012061404b83c701a22c140c381bf003600240218571030a025c1e380d103fe05ec46640d18036002406840dd803600242b88185012e0f1c561866d0e29010e06e8187037e000c004804301ce03b40c381bf03c62c12076c01b1eda237a073c1e30036368c3178d390252022a021c0430006006c7b68aa68087061c0df80090006198c00d8aa7062e010a06ec187037e006c00480030cc60f1c06e80e701da1b7c1838745159903b600d80090e8a237a073c1e303fe0f1c00d800901ce147c36f40e7803602ac46a40dd803600240018663078e061c0df80d1916e006c0048fc9152603b40be40b5899a2baa00dc01b0672061a029c3c907020c8406e825901ce0dba00dc18700060024002859f0c7a2c0457980310036014c35c80030cc600941e381c104c23fd470f863b07e21f2c15b850b05ea3b6445c86f31175014e295800302f20024029856d0a29014e44388a70e76218200dc63d00062c04029859f15e614ac0bc81ed096a11f457c84c30012198c1e380b5004a0344336801b0a4a0d6411182450e1225f200dc97f14ce2a2c00d81dc81a300240018663160205e457c84c30b3e2bcc2958053016a0094002803110fa227442c813701a20e1465540b5916a284c53680b51309065613081dc82df05bc425419382a229920c3c0091b150616002800282ff1c5c457417b84c21afa0b9c1b31d7a29ba021c043153505be04f890c824717440be411b870a1602009c2d5099e19641f0847d0026079208cc5631bc62f0a079c30d08fd006e206840b0d0a1a1c30e8d39060a006c07b873d0d61034631e847d115622bc12082a4816b0c1409b86210c1a027c0c340b386022c42052c1e30bed02266548ca1051a2f1a033c45f1b96147430840559646048c0e1817e808f0e9408d40438702011a018c05515e5008e18c8481084e1c44154875f1ed2316200cc31909021c443af806680230d6c7978b5e8013000c20e80190006008c0188009079a1c9c00880a9014a37647bb86d30bd6093a008c023000611cc393801902a600c400483cd030a0fc434380111e66072c11e8722802300c40c28023000611cc393801902a600241e68a99154e2a445438567047a072c00840198006010c00c8089061d006605980430006008c0188009079a1c9c18c80a90902109c1198253016a2a4c14c82f905561a8c1a9801905d102d621380a90006008c004803f06ba3ddc36985eb0e0902ce02180a58006008c01880090e4e11cc18c80a9154e2a44119820f03c1010e001841d000600c400483cd030a0fc434386c3016600241e68031030a0fc4342800300461b3c69081530e4e11cc553860f0e0a072c7dd8d7102e605ea011c003083a029401880090006008c021825f01e606540548dd90169010e01180a5006200240018585063202a40218dd9032a02d67bb85eb0d0e0dda011c0a50062002400180b50e8a065401182f501521204120825f0b3e39e4033caf509a6019c220402383ea00241e683f10d0e34e43618b2f0aee01cc24b8009063216a4068859f012a008c36840b5814a00c400480030b0a1d1418c8481032a02d408c82f90451046636c85f10cca0dda05ac003041e0f341f884430da21a1c26180951eee13d40b780d0814b00c400483cd030a0fc434286871a4234e405285950035029600483cd006206141f886870d8634e400180a5023207d46b48577165e142c24b807306b2360c0ba40a5879a06141f886850d9e1a1c0fb85230f8202941f38229063e02d2079c179000501ae2398002808707dc2d284b90b660ebc09384fb034a3cac23b80f280630cec00440118556000c0e48d45008500260018009021211cc1e4841d002224ec49982ab05f200c40548481084e0c64119825306a6125c27a84c305d2) (q (ReplayFast.packedGroup 6 0x63e0018aba8317000c5524187800625820c2c003159505fe0018ada82f7000c51a4179800627920b1c0031579046e0018aaa822b000c45f41038006293a080c003143503fe00189ca81fb1b843698b210a560eea076c07f1521039e1018ff481bb000c0868aa281a30ef42d383fe81732174429875910a902d67d286b4812701f403f896480f3072c32140538006205a00cc0030022042449c804f1546159452381ed153a284410580230032270c0a7832f14d5006e15580a707a615940c585948033000c5088a9d127229ac00180a7009e2a8c2cf841d151e0aac00d8321152e00641918a848047004408480528023000c086804f00f2004456b810912be000c100859f009e297453d81bb033a03945af852b0bda1a4430f8ec1036d0046086810900f20044001892114b6167c0118a3b16be17ac69c80930e4e006420e80b48127000c4d78b3314aa024c162816a8047000c52d859f017226bc393841d004602d60b58a55016a293a05cc00314762d7c2f886528023000c084810d00f23a042b2801112b229dc05c8ac51646277c3938a2f0b2a348431680a48173000c049841d145e08ac4ef401180060424086807900223a042cf80b901a2037439380190836000c50180b514e1037620d8003164626da068c0031d02159449583cf05562c8c47f8727122223b40ed813701a218b205cc0030aca037405c841b14e502e6049841d0836000c05c40dd800625344958093083a244411588fe8023000c086801101ce037456740e7800635ec076895913be1c9c07340ed8a26038419080ed07ae3cdc2f3868081db000c49583cf0b8a1a02008c003021a00444ac8ac5159e024c073cf371d1228ba008c003002203764a9841b14e9004600180e10a2603744a6801114e50376049841d00061dd449580b994060b144db407980060434027810900f22b5c56d80e712bd01e6001810900f2043406e8003021203b407e841d0172277c0478a768173000c08486f1136e02e449540fd80062b143788a7281db000c52d8a551242107405c89ae80f3000c086804f00f229740768ada81cf000c0738a5c81db000c027810912be2b5c073c70114f501e600181091f4601e406eca5f15b20d344b040798aca079c1ea8e7101ba3d9c7fa85bd04363c4431d8e1f1c5201e40d3862d0896133424e84990a1e188c08b857a81bb000c52d89211b7628ea068c19d0c3a196c1828369036d02e61e882030ace1b6c69086cf1e3a04545908e3b06d208c205ac3d30b2a0aac12a82f7014e35e2059c4b70dc6122405c8ea6815f000c4d789e31c4e2762056c3d7186d02ae00189af13c60d444ec408b83620a14045874f050e339a045c2931fad01be00189c31f2e291a035c0031f15018e0018a5d14f620a405240538006284407e893880872a0404e81f0805f000c75e892a803b09b4031401b87a6039408140098b7e0b8c1b8400583fe108c74c4003801202d40b1801d000a000c00d818f016a00740ee86850d9e2c6c51c401b800602d41e3801d00361a1414c90190f96224444980d1111d006e00e8005016a1b3c58d888a8007001400e800300d6261c5244003800600740218473113100160218003000a02d400e801b1136292c7d789250602077434286870d1234e436186471fa6343c7618073005e01d452b8495097629846a08d69039a142c0298a591d16384478d8a51064a08cc123838504aa0a5c05780bf1861014e36184df1ad210942b28669003a006c3d980b50f0212140298a3c803b002400e806b011602ac05680b5078e010c0018153000a02cc25d80dd04062bac7b382610b12130c1f8852b095e0bd427b871f08ca11dc23e855b08c23cfc09c81cb02ea067c03740dd8006010c00e806b016602d41c2815301ba0efc07685e9126208440ee86871a721b0c23880ff065a0cac08040dd800602d41c0853b09020c3423284c30602172453340d78a16095a059c0b5070a0f1c3ef8fed0f262a1a056c0b5070a0e0405a83c7000602b405982030de22bac13084c307e20bd42328481113d02ce07380ed115502b60d988d28157022c05586fb011602ac40280b5078e006c18083f10d0a1b3c30c40ab803a022c05a8385078e02ac45c88ab040609841fc40ab803a01ac04580ab0ace02d41e38481015a080c57590011ece162426182f506c213d424b84df0d820b6c32d40ad80d602d404580ab078e22b414c86cf16362272055c0ab100a2a4405980ac81571c8405a408b81ae02ac045801d016a0e1400d80dd01da1ae45444101848e0914057819681db0efc05a83c70201037606b80ab0116007405a8385000601ac00d826f09020c340ee86870552036601f8f7681af02ac045801d016a0e141e3806b00361c5446180d1877e0402055c08b003a02d41c2838100d6006c56a8793157d022e05a83c701161ae4068408b816a0f1c00d80d907e21a3c31b80aa804b22746dd8844803b002400e8025016a2c2434286cf01162c6c3438d390d86010c1f480d71ad21d94285889d01ba064a06bc0b516121a14367808b16361d94536408b816a2c24343868f0c6e1b0c1e3804307d2022c6b4850b01ae03766e583a504ae043a06bc1bd01a102ae00d83088117006c0de8aa6804b010c00180b5004a2c2200ec01d07960fbc34286870d1e1b3c69c8637016a3cdc58d871914cd) (ReplayFast.packedGroup 6 0x34e40038f371431010e086810b00420bd408281d5024a1d5c04d80a5147e24c44558fa7008502960ea8e0f0216029448c89ab0eb22932052c10d02160414052862f1a723cdc09488471176106c34f809a82530414052862f1a723cdc086810b168e04a420d8125013504a64a08e1911ed0416082812882570aac0d6412994c6227c0948d2f124d04a608582e2824f14845784105821a0b8a047ce0d00f1019e047830900ce0cbc118819d1a960b4c13982230ef1023e1848067065e0854047823081970d6c12f406b83d207cc0ee401f803e018e0f681e70455007e03380cb003e00ee0e481bb034e06dc1b78694803f019c03180cb017a01ac00f84b903ee05dc0aa8175007e125405e85a5024e0ebc7ce8f4d0abe146c40484f302720c7422e82a4803f1fec01d801f02762f0c2d2855f075d00ee0fb803b0b4a3e72035c0bd025201ac0828091018204b42b78bb10256390a096c1dd03e239fc0f041298382012c0d34105847a012c12340cb80ce018c6ba84b7017a041471885a502523b6c25e81d50dc601ac0e581cf025a0d2c285851b042e18bc69c8269029a12cc3e7813908ee13c417a830d019607240d78f8f0375032e05e806b042e18cc2fd85d30c5a18740c6834900ba032406580951b2a066c04d813508c614d40a58cd7037205840ce8246829b0dc422c855f17850416718822b05c2067416081c7025201ba035c06b03da08aa06bc09d013e0c9a060c0bd04f501c611982a880c7019c0d980c105be01c40c9806304bd01c6114819d160208440bf837f0412097c0f185f70c5a18bc08f86cf0c3a188c69c8613056a0534761830f00f60a6429a8c331f56130c09a8d49033607bc08280d700e1030603381b306460b7c102822904be047c39d82b50182018c0c940c18a563d7c14c8535018205fa033c30700ce167c0cf817f058a0c8c0bf82df04be07f40f381090432064c31683d902b23c42162c25f05be04240c981e70b261b1439a82990a563ae2033c307033e0e0414c82df0452097c0fe82c505e604d4033830f164607bc0c8815d023e096c15a419182a6033406787f700f2064212dc3290a821474237415d8ebe12cc12d40679c9a0dfc11481fd083a0c4c0f7815d056a0ca403342f385be08a408481931c9a05fc0f182f30a560df41ae873485e718c411442c584be0c8c17981ef02120b140c942f3864608a416f841d061e0aac1c2817f07aa133408481930b2a029c0d685ef05ea0bdc2e0818f07ee0bca1c2c8130026151415a86930ac50e06183825f033e0d7c008430780060cbc00183090b4a000c1188307075e14242858f8f05a50c1e001819d07020c1c0fe8b2304290e062d280031c621b8c2ef82d2851f027c0ca427b80fe0e040f0427995ea122a134c707055d07ae0a8822a82cf0aac17d82bc82b7097c0fa830906ee0efc12c807f0d2a178c2f3864d0d9a15d428582ab05f60af4119835881f309a4147827b04f22f8a040c229048e39c411e404b80961e84115404b8f42012c2e186088097056c03780810096038416081b702ce3c1424b8ffb04bd012e0f5804b01f10e0603e8085060d08ee0ad807d0475083602c8fca82f705ec0ca820d031505ee10181ff02f50dfe2b3856502fd0dee60a8c031826303c030c34100c103d60f38ec301ea08f407082ce86ef08ac1608d4704bd0dc60db81bb03921c2c0d7436f9a7602921a4c103023e0b5a0c6c2e7023e0b0a0b2c1ff029e05940c640d187b60342149c1ff0691051e0a38ca5028632420a3c149028e31ea13cc28f04f22fca147c26904f60a3c13b8be484f70a4c148827a84d309a47db829504fe33ba1b6c36306ca31da1a4c20111c1082e1a48195041609820aec19d038e05740de43699f0a0da465f829519810da613f828119990b6616c836e86c30c6c434404b8bc617843038615009506864c2896f1a8e25fa077c1a106c2002c077436183423cfc2fa8adc86b7096473881dc86af065409b82e082db19042db850080c30a246aa8638809f120c0b6400786520ef42b483db0842001c2c683b7091a01842a487410e6211746cf40038006013a1a9c0031f450d360018f7e8697000c7ae434980063a021a3c0031d810cee0018e768673000c216433380061efa198c0030f090cbe00188a4865b000c4d2432780062442191c00314650c5e0018832861f000c5644309800622ca183c00311910c0e00183888603000c1c642fd8006205217cc003071d0ba60018a0285cf000c51d42e5800629ca171c00314e10b860018a6a85bf000c53d42db800629f216bc00315610b4e00188d0859f000c56042c78006254a161c00314e90b060018a968577000c51442b580062b42157c00315a50a860018a9c8533000c56b429780061d0a142c003128509be001894c84d7000c495426780062482130c0031271097e0018aa284b3000c547425780062a12127c0030f51091e00189ae847b000c52a42318006225a115c003148d08a60018a5c843f000c52f4215800621ca0f8c003136d07be00189e283cb000c47f41e18006274a0eec0031385073600189d88393000c4ba41c3800625b20e0c00312cd06fe00188ec8377000c4bc41b78006260a0d9c003132d06c60018998835f000c4ca41a7800626420d2c0031315067e00188dc832f000c5114195800628420c9c00312bd)))) (q (q (ReplayFast.packedGroup 6 0xf7c0b0884482c7019c1fa83db011a0f7c4228c7102c3039444e415990b21b144314037877200da047c1d70396023a0aac26d0601053e1368236829b09b417c414b84da09720a0c26d080100161458004826f0a3400241358512001202ec05d000904be17f8004825b0bdc0024129850e0012093c291000904961c1800482370a04002411984fe001208ac27d0009041e13b8004820b09c40024103852a001207ccf4302e500562cf801481c303e407040ed9d8607aa06ec36103b902e6076806181ba22d202bc4d509a1005e1868140802b084c3bd4013802614f42d083e102060ffc2728105000a204c00985450b42158c1f0810307fe1ec40ec81d70396208439b853d06be15ac092810106fa39642818061086a015c6eb8b0b063610f400b87fb1e562f0c00a8129012602e2082c0130922040e2a2867c818b0a0c0024013818a004a02dc2f107260bb2009c10f00b6004a055c22b05c21dd416040138156204c2a2859f083a004c16a81990ac6072c0eb8f2b096a1384779808a81570424001820b020a02ac191816b06a2204c15d40ab800604146db810904163b841f085450156041c17381c9026e040a083c14f0212082c10c862d1dc2000c083834705be2c746f7410786a2041a055c0031b7e02aa083c58702ca125c2cf8813002613ec18982ce820b3b840db83570207167c64f41018a8216da07fc1d306ca0d8c63540f986da31d41b58d0681ef31840e98367198503866378cf306ce33ea02ac25f04b20a84160856500aa2cba045c08b05520012059cd730d31024608481e4811309540024051854e03e40024043825e0012016c235000900a61df81f51a721b0c23880f709be0eb41854005800a0224002825700862a240148a83017a1b743d84029820a0144158800500022a1c12b80b3005200b2028c00514fe095c02187251511010e00280e10086142c048800504ae014439683a51b9501461ea80430a16001412b809107720144455856714fe25a435a82ab0bc6179c1cc864d063e388c0b34043800a010c070c001150d02d603983448087001402888ab1ad21b0469080b30085024600282570122042c49840b3800a042c12b4091800a014445580fb06f21774690804280131cbc2f585ed001218a2044c02d04ad0146002810d04ad011e03f82be808700147a18930800b022402380050122042c021404781120144002804707b61cb455788c301223b4450e408589422ccc0428de68123001439c80510122251c6978051000a02cc08688c281671ce400240518166014410180050f3a30bc48c8a4d07be1cb2028c0b300a204141018d470112001437881bd185e026c31783db0dc21cb4554405180020144048894480a304140008089000a106c0de8ae5013618b40288ab2816702cc0448001118200146a388bb0216211c07e809b0de20412059c089111d0246085800481130434002c089022a1e840028001031d001600281fd0209001607f81050112040c0f181150122026c05987270b3e04040028217050a18b4579861d0a560c140d240b38de2058a048c08902061dd416b8115065230bc3948227023502260848103050a00441008003031e07a410d862d0c5e1b0c71382d710260ca40b1823916550186000876280ab1e5c2ee404782c6042c5448ab902c6251c1e9810d03ce2dfc461402d821a22aa014ca7f016a24c2010c39d2021001e1ed87b6800315c42d2801f077a000423b85590abe2bc42be84eb08da011c1ff4001816600842b8801f021a042c707809100020d7c34f8127000e005c0978d71002a04a401480e10b320602014c119118a22bc0e2886e802b00540148c1b05162e82014c061052a2e6a00acb9f184630640168088800f15c400f80210166000434f812706be04347078091026a0dea000c571003e04340598e0f01220084085809b002a041409a8001024e01540728c09180a301c19c8c00800315c400f810d0136042c01085a5002a001c0838e0f077a0004386822506560b745e140158b4a15c400f83bd021a02cc70780910052008400a80011bfe0da200ac3bd0ad2049c045812f07ea098c20a8413002900a60e880291ac5049e1248fb5024d02ce0108571003e1694718831101662c52094c64f0e062122010c571003e008434d411980fe01f44e74017802e046414a828b189504665d782891751005e6288bad051a312200ac265002a005c19a4107820a26344b8870111d100862b8801f021a04a425b8119020e16940688e0f098604b459f8d9b01f20ef41ff83df0042034404d81050fc61be4397805580aa24fa096c1290962046408385a501a20a9c1548c590ea6002c28d81831f8904a608c81070b4a13ea08cc4dd0abe2bc202ac8e9123224c402a88f6820f13842b8801f06220c6c7078315204e04d42d283bd1ac607440e58f4f025a1484124812909ca04bc6cd8d7108ba377c1ed812509b639ac08383730232052c03f80b91079052e4c9896b12ca06244754135847639ca096c4e10ae22bc400f41298a420b32052c5ab062a120434d84790ebe13ec26882a91d0a12ec12840438e4a168c0f3800713fa010c052893f108e197448440a58e4a079c052845310fd02964fe81e7014a111450b40a593fa079c7674043955a251476788c0800f0414085810d00861ce44f68909141206f420d862f0136) (q (ReplayFast.packedGroup 6 0x2140f2401186360c4c011804b05ea007c008807903b9004617a804b00460c4c18d801f005a01ac008834b011e024404cc2190c5e1b0c3418162805b00b40f8408f863600441a583130046007c035808f043218bc361868302be0612047c31b0046007c008800302f202bc0358eaa80f3023c12c402d85860b940168078811f030403cc4a1055618aa021c31b019a0ea40ab80a10021008e06780cd011e008c02184d70131010e0258313019e023c0ba8d8300f235c46f48042811f0334067807909c213b40118e751c7a04ec005808e80f30c6c0c8802300260062036c34d06a60982011c06d019a033c189804b004606446b880e88047008c084831b06260bd4079817b003e01e46a38f670169008e036831b0212033c18980f50322008c063804b01da03fc194835506b2154c33e40ff8762360c5e140ed809603b46c1817509d612d4254846704b604e2076c04b008613ac25f825b01d903d603680cd019e0c6c189804b1ae203a4770802281d3012c04c80e909d603d2036c04b0626033c27081751b0601b46b88dd708ba0644005813109b503d66c1804281e706540c5825902d20982076c47709ca04e45b283ad073e0d52037c5dd0d46181200ec06f003902d605a82ae8163057c172407980a6007c0f48011043e042413382e71d563e2424b80b102d6057c12380e300e601e460884aa80a7007c2b883770022019c076834b00a503b600f821f049e08ac173820301da3f3a029c01f0ae2019c00880531a8e3f3c17e82c301db30bc038406381b23cdc13340118022018c0874015802a123c15640118026018c00882e104c20b041508fa7045501b6272804280c7004c00f80ab0212026c033801f0c7a2c042b880630676085c3178d3901ea395459780f300e603b40368125039903b66ba84bb01fe0b44025859f002600c407640ff897600fc0ba4039978600e45e840f781fe03da076ccbb198a041466940c5818a33a4680812917ed03160628ce5024e2f7a062c0c5000a2fc2032c0651966331c0948bd0818f06fc0d880b103850306160802d04b102fe084806680ab01441fe80bf00aa046408d8d0880e30f54101862d0c5e1b3c69c86c31c52162c297844b098a01a66b484df1caa115202acbeb19fa040c67b403b80ce018c00f803b00aa096411e82e5037a18b43178d211a723af40be826f00d2065c116873b0a4e061202ac0670096120403182fb055601fc34a85e30c9a01c415e404b861a0c5418c804b037a0c6418a830d00aa027c02580670c5a18bc6908d391d7a09bc0348b2f003d01a669c80f500e6030424a830f00d206147e38f770a16088a04fc1a70096018c03381970282027c3168d210b2a0004137830f05ca08b43b581850a5604d202ac319062a0c34025806700c630aa025c06300ce0bd412c822b00961a54155807f018e17742f1812302a6193404a809d057a0ea413082330316084408e856707aa3654273865b02660c7c0ad835500a9012e0ee804b04b1031e03380c704560a3c09140c780c6019c0a185d3018e0cec10b862f1a7203b404f81968287178c31980ed028308f40ed8196826b2bcc2738df0823b08446b74107820e04741b3836b187504764bd8c28820f30f461f8365185903ae5fd813517bd03a615c81cb1add034e473898512ee25f40fa8efa817f2fdc5fd811517d501b612381cd0d8e07ba034c15309b1017e1a58c2f030901060c5853505c100e602f8ffd06be017c05f8da908ae00740898d7d001601040838431023a2f2c56f8ba5176600e45d3834101a60c0c338866f0bae145c2ed8d5f00d201b407580e9034606a40be82070bc9047622b8d7d001610c46b880050ab2317c64c8cb9028606d4228811d0bf219fc214855f196d041e2ac867d0abe34a205fc561008901960328127018a2f2a032cbcf000a32c202fc05f023215845ea405f8ac23312024c049179e046465e4049820e049c5e6404597aa049c665402b81a6011405f805e803b2ee4642801d0206321c093814a803b310c5dc802b00923204642801d05360a7463f8c83068205341598c8909d2323200ecbb9188600ac0248c8118a601146438065003a172c34e8140809301245dc414d829a354c0a7414b82ca320a024cc8502323214629836502ce31fc0248c8502aa0a7c0a58c8682ab32341298c8500a205bc322867502a9052e2238155192a052a0b7c14b089a138c645416784a608cc15282a302cb13bc6464163821209ba064c12f019103660b2894902c6212c06c895705f60b1c39c816f0002113c4aa40d98002036449a4165858e000449a80d90e4a255a06cc95503d2080c163816310963454617821d0c7623ec4a4862f092e0c4469c8b2f00e603641684163821a0b1a0b0c35d0e1102d66fd82ba814b36ac594409980f235ba00dc06707be21141ed808d02c20004030888d03ea019c05a88af07be21141ee88b7041e0f6c04683c5074a1bd478e85eb0be234e432486c30db21a5c3b68b2f0a1601cc2b98497013222b430b82ab00360adc43e80a51be902d603383db011a0c841ef884507ba22dc1e2800100c202d40b181651e3a17ac2f687f50b7e0b620b1c163016b019c1ed808d000201840fa83f506420f7c42283dd116e083c2b383c502ca3c7480185eb0be60d0c69c86c310b62cbc2b980b51159059603383db011a) (ReplayFast.packedGroup 6 0x2c126840b0a1a00640298011027a022400688e7107a23ac6d888368017158c6c1800b007a04fc044800d004e004c0818cf5191e3134651841f045e00d2009cbbd002a2e740098be6804f313c6488c2119f2004e0d5897300fe215a006c1470075001e32b8d830062154c21d868b049a00640138f9b020e038423a8007023604543014007822603840038be3189a307c63681490055001e009810306ce2ed2002c01d0089000e0038067000a003401c80031afa151c6df400d8652002c01b4003800600160338007000a0164006800700ce092c002404391a6047c44c4005800e007400240078096001c00e802e80771f945de4015975a2ebc08a8baa8027004c5f4811517f1004e08c810319f5003e03580771a1204dc6744007807601b40328019006200e400e805d1db20124080848102da005400381f91c720d7404583a107460b2421b800f0272048424781df03f6004c021870901263fd40d0403b807200ec045805d00923ed201dc03909d21374026803b041a0312021c52b0ab2155c021816100a101b62568f188007404c0014069814a000a01bc0370005019e585800280430084001406581a2000a003c0070005018e581800280bf060c001405d8e5a000a02ac69b0005014e39c8002809f1c94001404d84ea000a024c111000501063a8800280772c54001403987b6000a019c3b9000500c608680028053168c001401f87ba000a00ec5ab000500660858002802f0c44001401587fe000a006c05500070034009801700ce006400b80670006005432a800c802b005c0338003002a0036006801d0072007c0f4821b0c5a348405680950c5e34e400b8067000611ec597401d8062003400b830704d6061c14b8067003e00e41bf801d083a09bc15583d503d2086c7208f111c3e18ec2de862d0a6614bc29a84c5084a196c2a7833d01a90076018801700ce000c0f481e5013208643178d390052018a006c2e10062098400682a101ca00e45ad800d054201040c583d500723c32006c01f0156003400b8067083a000c6da801c801b096401d800d06520e6c1aa801700ce000c0db803f00660d741ba86990aba157c0968af51e321102019c01700ce000c2af8050801b005c03380030a3a00c40db8afb01de00cc024812d01661a64006800b1bc637742ae815d01750126054834f0aa6396201dc01700ce000c12c8d2906b20e6c01d8d83025a06dc57d8698807734a41cd835900060ca424082411b7e152c13c403980da00c600b80be805f012c19f40178076005c01782610002097c05e8053006200e417a807900fe096403d80970112012400b8001017a025c04481b7179a0c946b8877d051e03c2024cffd179900e6018803b002e013401c8e7d06ba01240614039836e019401f8038809b00c400b81b700a2022c6b8803f025e0512018c0bd0062014a01dc017036e02f4029805d00631e4c01d402f817a375200bc0bd1baa00bc00f81e90106085c31786c31a7218b430e8001002e0dfc05e805300620c5c0c382db00be3b0c7778b2f1caa137c6b4807b0bfe037c03a84250a1e025c243804d0a6e01a2018c01f03d2020c10b862f0d8634e400080bd0062025c3788e3f0f2a14c429683331d86395426f804f1ad100c600f81e90106085c000801706fe02f4029862f1a7218b40f480831d860fec08b83bf00e20b92017c01f03d2020c10b862f1a7218b43678017000202f4029821f05ce2c6c04b8ebf04ce01ec761823c802f004c2cf8083017a014c00f81e9042e18bc69c8017160218f4018852508fa3b0c1ac8051048a027a00bc001017a004c04b801f03d2020c10b862d1a42014c0178b5f037e18cc2e9862f0d8634e43a48ec3165e079413780730e4e005c06b805d0191020e1a5820103fe07f41748b0104d5013669c8eef01b617fc3188d2b090e0134251861b0b59020628e875280f30884597400599a632ec0028bd480ef040c0028cea80d703ac5fb4045808a334a02dc8571a8e217a021c159107900b6448802d0002232a016c02d1092019c02188cd041e22b46a38f67118a2c8407e809b0a6a2282021c02d1092004c450808d083622b2016c10b00cd008e053887a8023000c00887391ba9004600180130136012c0448023013a004435d80fb016e30c2011c05b00220f742d180430986163c0018311005a008a02dc01107ba168c02184c30b1e15fc0e580030622075c011805b1c1e03ec025887d110e0f5c155856500ee3f4c03981711b0601ac2f58629063e004c34b809b0642220a035c0fb00d501de2ee8d2100d7004c7df405b80220c442d1800305ea01ac02d807710ca0aac7e986c90bc6221c32683bd1bf901ae36b8dc50c2d016e001802d80960bd41eb80a7055616542f785c1005a0baa011c52b115a220401188a103ce1dac42e404385ea012c00180110622010c07d805b07ae0aac009809b1f7e0224372405b80220bd40258003062204ac021c881004616542f785c100b600b604480130119008e053888080233754001c00306360c4c00f801104b2065c5868162802339c401180bd01ba000c18d832d02122c340f2400380220cdc18d80030626008c17a810900860dfc00f806b010a032c01680791ce2038c1eb8331010602040de86c50b7a1734312880f014618b2042c1e104b209bc058818480f302140bc402d8326))) (q (q (ReplayFast.packedGroup 4 0x39429a8008801b000400c80050016001c025800d00ba003c039807d1d4e12ec480400f8002006449d800d009e039c4b1400d800a002c0038019000224ec240801d0096253c03f8fd30bba178c367864d001a258c2b383d10406003c48982ab008e1e0424b80d900ae13c2007c001003224ec00689630016001c4a7807f00de3f4a006c00b000e0064000893b129e01fc7e985e30ba6014c64e89128017000c018809a800f00c40008005000e018400c884f0402002c46f801f0052018c021400b800e000439040078016001c0028713090200740f4804b0aee125c27884c30f29001e00e8007001600345af88a907a630dc5af80530045003600c800510a2007c02980631082212c0ff811f1085001e00c800b03d23484316800710a2014c6d18840800f0074002804b0042002c0f485eb1a4218b4003802d001e003446a803308e1003600f805300c60032007c3d30be60c84340400d9b46220a005c007005a001400d800b116e00a400c8063108a22bc1e983210e9a211402986d68017006401240078032013c0008007109e237c44c8701114d001e00284c1000a0004001804b003a120476c82a91ad600fc384805b10c100160188003013600140018ffd0ab203da002c01d001e000c00280310002025c00e801705ea360c32b80070ac6) (ReplayFast.packedGroup 3 0x140258ed900060034034800f0f26004420a8dcd003a002c0038005009600bc165880880230014000804b000614a42c18040801f0034002804b1db20074128805f005e020402a400d800a1204000804b00063a141218415010e14a402040098012002c0038001001e02e400681e71d7a00341008422801f0024000800b000e003c54880110bd634e40a88a488023000400680031f75003e005800700220032004c005003a00bc004804f001a000400580070976003c4e280119d7a17ac69c8fd2801f0ecc07c4009800a01741d3804f001a00040058007009601cc7538d9709760f4c03e89e713b626e42b38f430642)) (q (ReplayFast.packedGroup 1 0x2c003804b00063b641ae803f001a103c205823f087610dc02084f10a9a130c029870901a636c40f48293042e0f3c3168d210d46342c17788ea801b) (ReplayFast.packedGroup 0 0x50902012c1548009000a1204000801d0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22633 : (runProg 6 (evenMask 217) (s22633,get4 s22633 0) p22633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h46 h60 h64 h76 h80 h88 h92 h103 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u76 Z1449 76) 92) 124)
  have u90 := (R u124 (R u92 (R u76 Z1455 76) 92) 124)
  have u96 := (R u124 (R u92 (R u76 Z1458 76) 92) 124)
  have u84 := (R u124 (R u92 (R u76 Z1459 76) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s22633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4597,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1556 29),(R Z5526 u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),(R (R Z6901 u74 74) u75 75),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3525⟩,⟨⟨Z263,Z4817,Z263,Z263⟩,⟨Z1828,(R Z5710 u96 96),Z1828,Z1828⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R Z7503 u24 24) u88 88),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,Z3741⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5220,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u39 Z2039 39),(R (R Z6122 u24 24) u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2921 113),(R (R Z7802 u64 64) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4014⟩,⟨⟨Z1167,(R (R Z5367 u84 84) u96 96),Z1167,Z1167⟩,⟨Z2243,(R Z6643 u108 108),Z2243,Z2243⟩,Z3208,Z4336⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5553,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z7003,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3577⟩,⟨⟨Z314,(R Z4840 u91 91),Z314,Z314⟩,⟨(R Z1865 u108 108),(R Z5742 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2754,(R Z7590 u108 108),Z2754,Z2754⟩,Z3810⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5242 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z2084 45),Z6434,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z2983 124),(R Z4202 u90 90)⟩,⟨⟨(R (R Z1304 u90 90) u91 91),Z5424,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u109 Z2316 109),(R Z6725 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3296 124),(R Z4432 u90 90)⟩⟩,⟨⟨⟨Z88,Z4770,Z88,Z88⟩,⟨Z1752,(R (R Z5599 u90 90) u96 96),Z1752,Z1752⟩,⟨Z2574,(R (R (R (R Z7176 u24 24) u74 74) u75 75) u88 88),Z2574,Z2574⟩,Z3642⟩,⟨⟨Z357,Z4866,Z357,Z357⟩,⟨(R Z1949 u46 46),Z5797,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2780,(R (R Z7654 u24 24) u88 88),Z2780,Z2780⟩,Z3873⟩,⟨⟨(R Z988 u91 91),Z5270,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2151,(R (R Z6486 u24 24) u88 88),Z2151,Z2151⟩,(R u124 Z3028 124),Z4232⟩,⟨⟨(R u29 Z1472 29),(R Z5458 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2361 109),(R (R Z6805 u64 64) u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3335,(R Z4494 u91 91)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4797 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1800,(R Z5652 u90 90),Z1800,Z1800⟩,⟨(R u113 Z2615 113),(R (R (R Z7334 u24 24) u75 75) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3708⟩,⟨⟨(R u14 Z478 14),(R Z5194 u84 84),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u39 Z1987 39),(R (R (R Z5984 u24 24) u68 68) u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2869 120),(R Z7741 u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z3983⟩,⟨⟨Z1114,Z5306,Z1114,Z1114⟩,⟨Z2192,(R Z6576 u108 108),Z2192,Z2192⟩,(R u124 (R u92 Z3096 92) 124),(R Z4280 u84 84)⟩,⟨⟨Z1500,Z5498,Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R Z6848 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3454,(R Z4535 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4604,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1566 29),(R Z5532 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),(R Z6926 u75 75),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3533⟩,⟨⟨Z289,Z4825,Z289,Z289⟩,⟨Z1832,(R Z5716 u96 96),Z1832,Z1832⟩,⟨(R u49 Z2694 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3761⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5225,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z2048,(R (R (R Z6186 u24 24) u74 74) u88 88),Z2048,Z2048⟩,⟨Z2942,(R (R Z7822 u64 64) u108 108),Z2942,Z2942⟩,Z4024⟩,⟨⟨(R Z1172 u24 24),(R Z5375 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z6652 u64 64) u108 108),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,(R Z3234 u64 64),Z4365⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5567,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7059 u75 75),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3595⟩,⟨⟨Z329,(R Z4848 u91 91),Z329,Z329⟩,⟨(R (R Z1870 u68 68) u108 108),Z5754,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u120 Z2764 120),(R Z7612 u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3830⟩,⟨⟨Z928,(R Z5249 u91 91),Z928,Z928⟩,⟨(R u109 Z2110 109),(R (R Z6460 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2997 u90 90),(R Z4210 u96 96)⟩,⟨⟨Z1324,(R (R Z5432 u90 90) u96 96),Z1324,Z1324⟩,⟨(R u109 Z2320 109),(R (R Z6754 u68 68) u74 74),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u120 Z3304 120),(R Z4449 u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4775,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1759,(R (R Z5606 u90 90) u96 96),Z1759,Z1759⟩,⟨(R u49 Z2579 49),(R (R Z7250 u74 74) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3672⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4871,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1967,Z5809,Z1967,Z1967⟩,⟨Z2805,(R (R Z7661 u24 24) u88 88),Z2805,Z2805⟩,Z3877⟩,⟨⟨Z1005,Z5278,Z1005,Z1005⟩,⟨(R Z2158 u46 46),Z6536,(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3037,Z4246⟩,⟨⟨(R u29 (R Z1483 u13 13) 29),Z5464,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6817 u64 64) u68 68),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3352,(R Z4511 u91 91)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4802 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1815,(R (R Z5657 u91 91) u96 96),Z1815,Z1815⟩,⟨Z2628,(R (R (R Z7339 u24 24) u75 75) u88 88),Z2628,Z2628⟩,Z3716⟩,⟨⟨(R Z534 u12 12),(R Z5198 u84 84),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u39 Z1998 39),(R (R Z6004 u68 68) u108 108),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2877 120),(R (R Z7753 u64 64) u108 108),(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z3995⟩,⟨⟨(R Z1119 u24 24),(R Z5330 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2205,(R Z6599 u64 64),Z2205,Z2205⟩,(R u109 (R u93 Z3141 93) 109),(R Z4294 u84 84)⟩,⟨⟨(R u29 Z1504 29),(R (R Z5509 u90 90) u91 91),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R Z6854 u68 68),Z2435,Z2435⟩,Z3460,(R Z4549 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1593 93),(R Z5537 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),(R (R Z6974 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3563⟩,⟨⟨(R Z297 u78 78),(R Z4829 u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1836,(R Z5723 u96 96),Z1836,Z1836⟩,⟨(R u113 Z2719 113),Z7533,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3765⟩,⟨⟨Z830,Z5230,Z830,Z830⟩,⟨(R u120 Z2070 120),(R Z6272 u75 75),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z2964,Z4032⟩,⟨⟨(R Z1195 u88 88),(R Z5385 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2302 45),(R Z6687 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3259,(R Z4375 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4704,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5576,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3616⟩,⟨⟨Z343,(R Z4853 u96 96),Z343,Z343⟩,⟨Z1924,Z5769,Z1924,Z1924⟩,⟨(R u120 Z2771 120),(R (R Z7644 u24 24) u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3849⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z5258 u96 96),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u109 Z2122 109),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3016,Z4216⟩,⟨⟨(R Z1330 u28 28),(R Z5441 u90 90),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2324 109),(R (R Z6766 u68 68) u75 75),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3319,(R Z4462 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4783,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1763,(R Z5616 u90 90),Z1763,Z1763⟩,⟨(R u49 Z2590 49),(R (R Z7272 u74 74) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3680⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4884,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1973,Z5845,Z1973,Z1973⟩,⟨(R u120 Z2817 120),(R (R (R Z7671 u24 24) u88 88) u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3881⟩,⟨⟨Z1065,Z5284,Z1065,Z1065⟩,⟨Z2179,(R Z6544 u108 108),Z2179,Z2179⟩,(R u124 Z3080 124),Z4252⟩,⟨⟨(R u93 Z1487 93),Z5475,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),(R (R (R (R Z6822 u24 24) u68 68) u88 88) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3393,(R Z4518 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4807,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1820,(R Z5667 u91 91),Z1820,Z1820⟩,⟨(R Z2652 u60 60),(R (R Z7370 u75 75) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3726⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5208,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u39 Z2002 39),(R Z6036 u74 74),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2887 120),(R Z7775 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩,(R Z4002 u91 91)⟩,⟨⟨(R Z1142 u88 88),(R (R Z5342 u84 84) u90 90),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2215,Z6608,Z2215,Z2215⟩,Z3158,Z4314⟩,⟨⟨(R u29 (R u14 Z1508 14) 29),(R Z5514 u90 90),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6862 u64 64) u68 68),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3465,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4655,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5544,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6994 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3569⟩,⟨⟨Z305,(R Z4836 u90 90),Z305,Z305⟩,⟨Z1845,(R Z5736 u96 96),Z1845,Z1845⟩,⟨Z2742,(R (R Z7568 u24 24) u88 88),Z2742,Z2742⟩,Z3774⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5237 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u120 Z2075 120),(R Z6399 u64 64),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R Z2970 u60 60),Z4048⟩,⟨⟨(R Z1199 u88 88),(R Z5411 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R (R Z6719 u24 24) u68 68) u88 88),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,(R u124 Z3291 124),Z4404⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4731,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1735,(R (R (R Z5587 u90 90) u91 91) u96 96),Z1735,Z1735⟩,⟨(R u113 Z2555 113),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3620⟩,⟨⟨(R Z351 u103 103),Z4859,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1943,Z5778,Z1943,Z1943⟩,⟨(R u120 Z2775 120),(R (R Z7650 u24 24) u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3857⟩,⟨⟨Z960,(R Z5263 u96 96),Z960,Z960⟩,⟨Z2140,(R (R Z6476 u24 24) u88 88),Z2140,Z2140⟩,(R Z3020 u60 60),Z4226⟩,⟨⟨(R Z1382 u28 28),(R Z5452 u91 91),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2356 109),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3325,(R Z4479 u91 91)⟩⟩,⟨⟨⟨Z147,(R (R Z4788 u84 84) u96 96),Z147,Z147⟩,⟨(R u39 Z1783 39),(R Z5637 u90 90),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2605 113),(R Z7318 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3697⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4892,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u39 Z1978 39),Z5856,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2831,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2831,Z2831⟩,Z3885⟩,⟨⟨Z1091,Z5298,Z1091,Z1091⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6568 u64 64),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,(R u124 (R u92 Z3087 92) 124),(R (R Z4270 u84 84) u96 96)⟩,⟨⟨(R u93 Z1491 93),Z5489,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),(R Z6840 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3417,(R Z4527 u96 96)⟩⟩,⟨⟨⟨(R u14 Z256 14),(R Z4813 u90 90),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1824,(R Z5696 u91 91),Z1824,Z1824⟩,⟨(R u120 Z2660 120),(R (R Z7489 u24 24) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3733⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z5213,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u39 Z2032 39),(R Z6076 u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7784,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,(R Z4007 u96 96)⟩,⟨⟨Z1146,(R (R Z5358 u84 84) u91 91),Z1146,Z1146⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6628 u64 64),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,Z3202,(R Z4326 u96 96)⟩,⟨⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5520 u90 90),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u80 Z2476 80),(R Z6872 u68 68),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3503,Z4583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4599,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1557 29),(R Z5527 u91 91),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2493 49),(R (R (R Z6905 u24 24) u74 74) u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3527⟩,⟨⟨(R u14 Z265 14),Z4819,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1829,(R Z5711 u96 96),Z1829,Z1829⟩,⟨(R u49 Z2682 49),(R (R Z7504 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩,⟨⟨(R Z750 u13 13),Z5221,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z2041,(R (R Z6124 u24 24) u88 88),Z2041,Z2041⟩,⟨(R u113 Z2927 113),(R Z7807 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4015⟩,⟨⟨(R Z1169 u24 24),(R (R Z5368 u84 84) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2244,(R Z6644 u108 108),Z2244,Z2244⟩,Z3209,Z4343⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4673,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5554,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),(R Z7016 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3589⟩,⟨⟨(R u39 Z315 39),(R Z4842 u91 91),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5745 u96 96),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2757 u56 56),(R Z7598 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3813⟩,⟨⟨Z894,(R Z5245 u90 90),Z894,Z894⟩,⟨(R u45 Z2095 45),(R (R Z6454 u24 24) u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u124 Z2984 124),(R Z4203 u90 90)⟩,⟨⟨Z1315,Z5425,Z1315,Z1315⟩,⟨(R u109 Z2317 109),(R (R Z6730 u64 64) u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u120 Z3298 120),(R Z4434 u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4771 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1753,(R (R Z5601 u90 90) u96 96),Z1753,Z1753⟩,⟨(R u49 Z2576 49),(R (R (R Z7203 u24 24) u74 74) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3644⟩,⟨⟨Z360,Z4867,Z360,Z360⟩,⟨Z1951,Z5801,Z1951,Z1951⟩,⟨Z2787,(R (R Z7658 u24 24) u88 88),Z2787,Z2787⟩,Z3874⟩,⟨⟨Z992,Z5272,Z992,Z992⟩,⟨Z2152,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2152,Z2152⟩,(R u124 Z3030 124),Z4233⟩,⟨⟨(R u29 Z1474 29),(R Z5459 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),(R (R (R Z6806 u24 24) u68 68) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3337,(R Z4495 u91 91)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4798 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1812 u103 103),(R (R Z5653 u91 91) u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2616 113),(R (R (R Z7335 u24 24) u75 75) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3710⟩,⟨⟨(R Z483 u12 12),(R (R Z5195 u84 84) u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u39 Z1989 39),(R Z5992 u68 68),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2871 120),Z7742,(R u120 Z2871 120),(R u120 Z2871 120)⟩,(R Z3986 u84 84)⟩,⟨⟨(R Z1116 u24 24),Z5312,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2197,Z6580,Z2197,Z2197⟩,(R u124 (R Z3099 u108 108) 124),(R Z4286 u84 84)⟩,⟨⟨(R u29 Z1501 29),Z5501,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R (R Z6849 u68 68) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3455,(R Z4536 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1567 29),(R Z5533 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3536⟩,⟨⟨Z292,(R (R Z4826 u90 90) u91 91),Z292,Z292⟩,⟨Z1833,(R Z5718 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2708 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3762⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5226,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z2067,(R Z6204 u74 74),Z2067,Z2067⟩,Z2946,Z4025⟩,⟨⟨(R Z1173 u24 24),(R Z5377 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6664,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R Z3235 u64 64),Z4366⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4691,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5570,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7061 u75 75) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3613⟩,⟨⟨Z332,(R Z4849 u96 96),Z332,Z332⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5756,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2768,(R (R Z7617 u64 64) u108 108),Z2768,Z2768⟩,Z3843⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R Z5253 u91 91),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u109 Z2115 109),(R (R Z6462 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2999,(R Z4211 u96 96)⟩,⟨⟨Z1327,(R Z5433 u90 90),Z1327,Z1327⟩,⟨(R u109 Z2321 109),(R (R Z6755 u68 68) u74 74),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 (R u120 Z3307 120) 124),(R Z4450 u90 90)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4777,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1760,(R (R Z5607 u90 90) u96 96),Z1760,Z1760⟩,⟨(R u49 Z2586 49),(R Z7251 u74 74),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3674⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4874,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1969,Z5810,Z1969,Z1969⟩,⟨(R u39 Z2806 39),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u39 Z2806 39),(R u39 Z2806 39)⟩,Z3878⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z5279,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R Z2159 u46 46),Z6538,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3042,Z4247⟩,⟨⟨(R u93 Z1484 93),Z5468,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),(R (R (R Z6819 u24 24) u68 68) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3357,(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4803,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1817 u103 103),(R (R Z5658 u91 91) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z7341 u24 24) u75 75) u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3719⟩,⟨⟨(R Z536 u12 12),(R Z5199 u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u39 Z1999 39),(R Z6008 u68 68),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2878 120),(R Z7758 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩,(R Z3997 u90 90)⟩,⟨⟨(R Z1121 u24 24),(R Z5331 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2209,(R Z6600 u64 64),Z2209,Z2209⟩,(R u109 (R u93 Z3147 93) 109),(R Z4296 u84 84)⟩,⟨⟨(R u29 Z1505 29),(R (R Z5510 u90 90) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6855 u64 64) u68 68),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3462,(R Z4551 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1594 93),(R Z5540 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3564⟩,⟨⟨(R Z299 u78 78),(R Z4831 u90 90),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1837,(R Z5724 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2720 113),Z7537,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3769⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5233,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u120 Z2072 120),(R Z6278 u75 75),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z2965,Z4042⟩,⟨⟨(R Z1196 u88 88),(R Z5389 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2303 45),Z6692,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3260,(R Z4379 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4705,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨(R u113 Z2552 113),(R (R Z7110 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3617⟩,⟨⟨(R Z348 u103 103),(R Z4854 u96 96),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1936,Z5772,Z1936,Z1936⟩,⟨(R u120 Z2772 120),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3852⟩,⟨⟨(R Z934 u90 90),(R Z5259 u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z2128 109),(R (R Z6470 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3017,Z4217⟩,⟨⟨Z1376,(R Z5442 u90 90),Z1376,Z1376⟩,⟨(R u109 Z2325 109),(R (R (R (R Z6767 u24 24) u68 68) u75 75) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3320,(R Z4465 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4784 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1765,(R Z5618 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R (R (R Z7308 u24 24) u75 75) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3682⟩,⟨⟨(R u1 Z408 1),Z4887,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1974,Z5846,Z1974,Z1974⟩,⟨(R u120 Z2818 120),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3882⟩,⟨⟨(R u93 Z1070 93),Z5293,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2183 u108 108),Z6548,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 (R u92 Z3082 92) 124),(R Z4254 u84 84)⟩,⟨⟨(R u93 Z1488 93),Z5476,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z6823 u24 24) u68 68) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3395,(R Z4519 u96 96)⟩⟩,⟨⟨⟨Z247,Z4808,Z247,Z247⟩,⟨Z1821,(R Z5675 u91 91),Z1821,Z1821⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7376 u64 64) u75 75),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3727⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z5209 u90 90),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u39 Z2003 39),(R (R Z6054 u24 24) u88 88),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7776 u108 108),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,(R Z4003 u91 91)⟩,⟨⟨(R Z1143 u88 88),(R (R Z5343 u84 84) u90 90),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2229,Z6612,Z2229,Z2229⟩,(R Z3180 u64 64),Z4316⟩,⟨⟨(R u29 Z1509 29),(R Z5515 u90 90),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6863 u68 68) u108 108),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3467,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4656,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5546,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2520 113),Z6995,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3570⟩,⟨⟨Z308,(R Z4837 u90 90),Z308,Z308⟩,⟨Z1847,(R Z5737 u96 96),Z1847,Z1847⟩,⟨Z2743,(R (R Z7570 u24 24) u88 88),Z2743,Z2743⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5238 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u120 Z2076 120),(R (R Z6402 u24 24) u88 88),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 Z2973 124),(R Z4190 u84 84)⟩,⟨⟨Z1200,(R Z5418 u90 90),Z1200,Z1200⟩,⟨(R u109 Z2313 109),(R Z6721 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u120 Z3292 120),Z4415⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4732,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1736,(R (R Z5593 u90 90) u91 91),Z1736,Z1736⟩,⟨(R u113 Z2556 113),(R Z7138 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3633⟩,⟨⟨(R Z352 u103 103),Z4861,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1945 u46 46),Z5781,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2776 120),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3861⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R Z5266 u96 96),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z2145,(R (R Z6478 u24 24) u88 88),Z2145,Z2145⟩,(R Z3021 u60 60),Z4227⟩,⟨⟨(R Z1383 u28 28),(R Z5454 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2357 109),(R Z6796 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3327,(R Z4487 u91 91)⟩⟩,⟨⟨⟨Z148,(R Z4789 u84 84),Z148,Z148⟩,⟨(R u39 Z1784 39),(R Z5638 u90 90),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2612 113),(R (R (R Z7320 u24 24) u75 75) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3704⟩,⟨⟨(R u14 Z465 14),Z4893,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u39 Z1980 39),Z5868,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R Z2839 u103 103),Z7733,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3907⟩,⟨⟨Z1095,Z5301,Z1095,Z1095⟩,⟨(R Z2187 u74 74),Z6570,(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u124 Z3089 124),(R Z4274 u84 84)⟩,⟨⟨(R u93 Z1496 93),Z5492,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),(R (R Z6841 u68 68) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3422,(R Z4528 u96 96)⟩⟩,⟨⟨⟨(R u14 Z258 14),(R Z4814 u91 91),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1825,(R Z5700 u91 91),Z1825,Z1825⟩,⟨(R u124 Z2662 124),Z7492,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3735⟩,⟨⟨Z724,Z5215,Z724,Z724⟩,⟨(R u39 Z2034 39),Z6080,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7785,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩,Z4009⟩,⟨⟨(R Z1147 u88 88),(R (R Z5363 u84 84) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6632 u108 108),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,Z3205,Z4331⟩,⟨⟨Z1553,(R (R Z5521 u91 91) u96 96),Z1553,Z1553⟩,⟨(R u80 Z2477 80),(R (R Z6873 u64 64) u68 68),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3512,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4602,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1564 29),(R Z5530 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),(R Z6922 u75 75),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3528⟩,⟨⟨(R u14 Z267 14),Z4820,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1830,(R Z5712 u96 96),Z1830,Z1830⟩,⟨(R u49 Z2687 49),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3758⟩,⟨⟨(R u80 Z759 80),(R Z5222 u90 90),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z2043,(R Z6166 u64 64),Z2043,Z2043⟩,⟨(R u113 Z2933 113),(R Z7817 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4022⟩,⟨⟨(R Z1170 u24 24),(R (R Z5371 u84 84) u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2247,(R (R Z6650 u64 64) u108 108),Z2247,Z2247⟩,Z3211,Z4349⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5557,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),(R (R Z7021 u64 64) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3591⟩,⟨⟨(R u39 Z318 39),(R Z4844 u91 91),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5746 u96 96),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u120 Z2762 120),Z7599,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3814⟩,⟨⟨Z906,(R Z5246 u90 90),Z906,Z906⟩,⟨(R u45 Z2096 45),(R (R Z6456 u24 24) u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u124 Z2986 124),(R Z4206 u91 91)⟩,⟨⟨Z1316,Z5426,Z1316,Z1316⟩,⟨(R u109 Z2318 109),(R (R (R Z6736 u24 24) u68 68) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 (R u120 Z3301 120) 124),(R Z4444 u90 90)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4773 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1755,(R (R Z5602 u90 90) u96 96),Z1755,Z1755⟩,⟨(R u49 Z2577 49),(R (R (R Z7229 u24 24) u74 74) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3647⟩,⟨⟨Z366,Z4869,Z366,Z366⟩,⟨Z1962,Z5802,Z1962,Z1962⟩,⟨(R u39 Z2801 39),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3875⟩,⟨⟨Z993,Z5275,Z993,Z993⟩,⟨Z2156,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2156,Z2156⟩,(R u124 Z3031 124),Z4235⟩,⟨⟨(R u29 Z1476 29),(R Z5462 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2382,(R Z6809 u68 68),Z2382,Z2382⟩,Z3339,(R Z4506 u91 91)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4799,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1813 u103 103),(R (R Z5654 u91 91) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2617 113),(R (R (R (R Z7336 u24 24) u75 75) u88 88) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3713⟩,⟨⟨Z531,(R (R Z5196 u84 84) u91 91),Z531,Z531⟩,⟨(R u39 Z1993 39),(R Z5996 u68 68),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 Z2872 120),(R Z7747 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z3990⟩,⟨⟨(R Z1117 u24 24),(R Z5318 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2198,Z6586,Z2198,Z2198⟩,(R u45 (R u29 Z3115 29) 45),(R Z4288 u84 84)⟩,⟨⟨(R u29 Z1502 29),Z5502,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),(R Z6850 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3456,(R Z4546 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1568 29),(R Z5535 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3540⟩,⟨⟨(R Z294 u78 78),(R (R Z4827 u90 90) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1834,(R Z5719 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2713 113),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3763⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5228,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u120 Z2068 120),(R Z6216 u74 74),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z2952,Z4026⟩,⟨⟨Z1190,(R Z5381 u84 84),Z1190,Z1190⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6671 u64 64),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3237,Z4367⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4692,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5571,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7066 u75 75),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3614⟩,⟨⟨Z334,(R Z4850 u96 96),Z334,Z334⟩,⟨(R u109 Z1905 109),Z5759,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R Z7622 u64 64),Z2769,Z2769⟩,Z3845⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R Z5256 u91 91),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u109 Z2116 109),(R (R Z6464 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3011,Z4214⟩,⟨⟨(R Z1328 u28 28),(R Z5434 u90 90),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2322 109),(R (R (R Z6757 u68 68) u74 74) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3317,(R Z4451 u90 90)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4778,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1761,(R Z5608 u90 90),Z1761,Z1761⟩,⟨(R u49 Z2587 49),(R (R Z7258 u74 74) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3675⟩,⟨⟨(R u80 Z388 80),Z4875,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1971,Z5816,Z1971,Z1971⟩,⟨(R u39 Z2807 39),(R (R (R Z7667 u24 24) u88 88) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3879⟩,⟨⟨Z1042,Z5280,Z1042,Z1042⟩,⟨(R Z2161 u46 46),Z6540,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3051 u91 91),Z4248⟩,⟨⟨(R u93 Z1485 93),Z5472,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z6820 u24 24) u68 68) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3359,(R Z4515 u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4804,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1818,(R (R Z5661 u91 91) u96 96),Z1818,Z1818⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7363 u75 75) u108 108),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3724⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5203 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u39 Z2000 39),(R (R Z6027 u64 64) u68 68),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u120 Z2880 120),(R Z7769 u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩,(R Z3998 u90 90)⟩,⟨⟨Z1138,(R Z5335 u84 84),Z1138,Z1138⟩,⟨Z2210,(R Z6602 u108 108),Z2210,Z2210⟩,(R u109 (R u93 Z3150 93) 109),(R Z4306 u84 84)⟩,⟨⟨(R u29 (R u14 Z1506 14) 29),(R Z5511 u90 90),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6856 u68 68) u108 108),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3463,Z4555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4653,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1595 93),(R Z5541 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3566⟩,⟨⟨Z300,(R Z4832 u90 90),Z300,Z300⟩,⟨Z1838,(R Z5732 u96 96),Z1838,Z1838⟩,⟨Z2731,(R Z7550 u108 108),Z2731,Z2731⟩,Z3771⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5234,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u120 Z2073 120),(R (R Z6354 u24 24) u88 88),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R Z2967 u60 60),Z4043⟩,⟨⟨(R Z1197 u88 88),(R Z5398 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2306 45),(R Z6707 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3261,Z4387⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1723,Z5580,Z1723,Z1723⟩,⟨(R u113 Z2553 113),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3618⟩,⟨⟨(R Z349 u103 103),(R Z4857 u96 96),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1937,Z5773,Z1937,Z1937⟩,⟨(R u120 Z2773 120),(R (R Z7646 u24 24) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3854⟩,⟨⟨Z936,(R Z5261 u96 96),Z936,Z936⟩,⟨Z2133,(R (R Z6472 u24 24) u88 88),Z2133,Z2133⟩,Z3018,Z4218⟩,⟨⟨Z1380,(R (R Z5443 u91 91) u96 96),Z1380,Z1380⟩,⟨(R u109 Z2326 109),(R (R Z6770 u68 68) u75 75),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3321,(R Z4467 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4785 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u39 Z1770 39),(R Z5620 u90 90),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2603 113),(R Z7311 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3684⟩,⟨⟨(R u1 Z415 1),Z4888,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1975,Z5852,Z1975,Z1975⟩,⟨(R u120 Z2820 120),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3883⟩,⟨⟨(R u93 Z1077 93),Z5296,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6566 u64 64),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,(R u124 Z3083 124),(R Z4258 u84 84)⟩,⟨⟨(R u93 Z1489 93),Z5479,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3399,(R Z4525 u96 96)⟩⟩,⟨⟨⟨(R u14 Z249 14),Z4811,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1822,(R Z5688 u91 91),Z1822,Z1822⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7377 u75 75) u108 108),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3729⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R Z5211 u96 96),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z2030,Z6066,Z2030,Z2030⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7779 u108 108),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,(R Z4005 u96 96)⟩,⟨⟨(R Z1144 u88 88),(R (R Z5347 u84 84) u90 90),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2232,Z6620,Z2232,Z2232⟩,(R (R Z3181 u46 46) u64 64),(R Z4318 u90 90)⟩,⟨⟨(R u29 (R u14 Z1510 14) 29),(R Z5516 u90 90),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u80 Z2470 80),(R (R Z6867 u68 68) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3489,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4667,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5550,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R Z7000 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3572⟩,⟨⟨(R u39 Z309 39),(R (R Z4838 u91 91) u96 96),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1850,(R Z5738 u96 96),Z1850,Z1850⟩,⟨Z2751,(R (R Z7572 u24 24) u88 88),Z2751,Z2751⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5240 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z2078 u103 103),(R (R Z6403 u24 24) u88 88),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u124 Z2975 124),Z4195⟩,⟨⟨(R u29 Z1255 29),(R Z5420 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2314 109),(R Z6722 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3293,(R (R Z4426 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4768 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1749,(R (R Z5597 u90 90) u91 91),Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z7143,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3637⟩,⟨⟨Z353,Z4862,Z353,Z353⟩,⟨(R Z1946 u46 46),Z5782,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2777,(R (R Z7652 u24 24) u88 88),Z2777,Z2777⟩,Z3866⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R Z5267 u96 96),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z2146,(R (R Z6480 u24 24) u88 88),Z2146,Z2146⟩,(R Z3023 u60 60),Z4228⟩,⟨⟨(R u29 Z1468 29),(R Z5455 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),(R Z6797 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3331,(R Z4491 u91 91)⟩⟩,⟨⟨⟨Z160,(R Z4790 u84 84),Z160,Z160⟩,⟨Z1789,(R Z5645 u90 90),Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R Z7323 u75 75),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3706⟩,⟨⟨(R u14 Z466 14),Z4896,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u39 Z1983 39),(R (R (R Z5982 u24 24) u68 68) u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2867 120),(R Z7734 u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z3911 u84 84)⟩,⟨⟨Z1101,Z5302,Z1101,Z1101⟩,⟨(R (R Z2188 u74 74) u108 108),Z6572,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,(R u124 (R u92 Z3091 92) 124),(R Z4276 u84 84)⟩,⟨⟨(R u93 Z1497 93),Z5493,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),(R Z6842 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3451,(R Z4531 u96 96)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4815 u96 96),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1826,(R Z5701 u91 91),Z1826,Z1826⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z7500 u64 64),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3738⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5216,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u39 Z2035 39),Z6086,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2895 49),(R Z7786 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4011⟩,⟨⟨Z1148,(R (R Z5364 u84 84) u96 96),Z1148,Z1148⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z6636 u108 108),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,Z3206,Z4332⟩,⟨⟨(R u29 Z1554 29),(R Z5522 u91 91),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2481 80),(R (R Z6889 u24 24) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3521,Z4587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4603,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u29 Z1565 29),(R Z5531 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2502 49),(R (R Z6925 u75 75) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3531⟩,⟨⟨Z270,Z4824,Z270,Z270⟩,⟨Z1831,(R Z5715 u96 96),Z1831,Z1831⟩,⟨(R u49 Z2688 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3759⟩,⟨⟨(R Z776 u75 75),(R Z5224 u96 96),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z2045,(R Z6168 u64 64),Z2045,Z2045⟩,⟨(R u113 Z2934 113),(R Z7821 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4023⟩,⟨⟨(R Z1171 u24 24),(R Z5373 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2253,(R (R Z6651 u64 64) u108 108),Z2253,Z2253⟩,(R Z3232 u64 64),Z4351⟩⟩,⟨⟨⟨Z35,Z4687,Z35,Z35⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5558,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),(R (R (R Z7056 u24 24) u75 75) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3593⟩,⟨⟨(R u39 Z320 39),(R Z4847 u91 91),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5752 u96 96),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u120 Z2763 120),(R Z7604 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3823⟩,⟨⟨Z907,(R Z5248 u91 91),Z907,Z907⟩,⟨Z2107,(R (R Z6458 u24 24) u88 88),Z2107,Z2107⟩,Z2989,(R Z4207 u91 91)⟩,⟨⟨Z1317,Z5429,Z1317,Z1317⟩,⟨(R u109 Z2319 109),(R (R (R (R Z6752 u24 24) u68 68) u74 74) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3302 124),(R Z4447 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1756,(R (R Z5603 u90 90) u96 96),Z1756,Z1756⟩,⟨(R u49 Z2578 49),(R (R (R (R Z7231 u24 24) u74 74) u88 88) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3656⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4870,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1963,Z5806,Z1963,Z1963⟩,⟨(R u39 Z2804 39),(R (R (R Z7660 u24 24) u88 88) u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩,Z3876⟩,⟨⟨Z999,Z5276,Z999,Z999⟩,⟨(R Z2157 u46 46),Z6534,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u124 Z3033 124),Z4236⟩,⟨⟨(R u29 Z1477 29),(R Z5463 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R (R Z6811 u68 68) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3351,(R Z4507 u91 91)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4800 u90 90),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1814 u103 103),(R (R Z5656 u91 91) u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2626,(R (R (R Z7337 u24 24) u75 75) u88 88),Z2626,Z2626⟩,Z3715⟩,⟨⟨Z532,(R (R Z5197 u84 84) u96 96),Z532,Z532⟩,⟨(R u39 Z1996 39),(R Z6000 u68 68),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2874 120),(R Z7748 u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z3991⟩,⟨⟨(R Z1118 u24 24),(R Z5322 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2199,(R Z6598 u64 64),Z2199,Z2199⟩,(R u45 (R u29 Z3121 29) 45),(R Z4290 u84 84)⟩,⟨⟨(R u29 (R u14 Z1503 14) 29),Z5508,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R Z2433 u103 103),(R Z6853 u68 68),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3458,(R Z4547 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1569 29),(R Z5536 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),(R (R Z6972 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3542⟩,⟨⟨(R Z295 u78 78),(R Z4828 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1835,(R Z5720 u96 96),Z1835,Z1835⟩,⟨(R u113 Z2714 113),(R Z7532 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3764⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),Z5229,(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨Z2069,(R (R (R Z6246 u24 24) u75 75) u88 88),Z2069,Z2069⟩,Z2953,Z4027⟩,⟨⟨Z1193,(R Z5383 u84 84),Z1193,Z1193⟩,⟨(R (R Z2268 u12 12) u60 60),Z6680,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3258,(R Z4369 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4703,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5572,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3615⟩,⟨⟨Z340,(R Z4852 u96 96),Z340,Z340⟩,⟨(R Z1920 u103 103),Z5760,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,(R (R Z7643 u24 24) u88 88),Z2770,Z2770⟩,Z3847⟩,⟨⟨(R Z932 u84 84),(R Z5257 u91 91),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z2121 109),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3012,Z4215⟩,⟨⟨(R Z1329 u28 28),(R Z5438 u90 90),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2323 109),(R (R Z6758 u68 68) u74 74),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3318,(R Z4452 u90 90)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4782,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1762,(R Z5612 u90 90),Z1762,Z1762⟩,⟨(R u49 Z2589 49),(R Z7259 u74 74),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3677⟩,⟨⟨(R u80 Z394 80),Z4883,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1972,Z5838,Z1972,Z1972⟩,⟨(R u120 Z2815 120),(R (R (R Z7670 u24 24) u88 88) u108 108),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3880⟩,⟨⟨(R u29 Z1044 29),Z5283,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2170,(R Z6542 u108 108),Z2170,Z2170⟩,(R u124 Z3079 124),Z4251⟩,⟨⟨(R u93 Z1486 93),Z5474,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R (R Z6821 u24 24) u68 68) u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3372,(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4806,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1819,(R (R Z5662 u91 91) u96 96),Z1819,Z1819⟩,⟨(R Z2651 u56 56),(R Z7364 u75 75),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3725⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5206 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u39 Z2001 39),(R (R Z6028 u64 64) u68 68),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2883 120),Z7770,(R u120 Z2883 120),(R u120 Z2883 120)⟩,(R Z3999 u90 90)⟩,⟨⟨Z1140,(R (R (R Z5341 u84 84) u90 90) u96 96),Z1140,Z1140⟩,⟨Z2211,(R Z6604 u108 108),Z2211,Z2211⟩,(R u109 (R u93 Z3151 93) 109),(R Z4310 u84 84)⟩,⟨⟨(R u29 Z1507 29),(R Z5512 u90 90),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6857 u68 68),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3464,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4654,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5542,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2514 113),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3568⟩,⟨⟨Z302,(R Z4833 u90 90),Z302,Z302⟩,⟨Z1840,(R Z5733 u96 96),Z1840,Z1840⟩,⟨Z2734,(R Z7556 u64 64),Z2734,Z2734⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5236 u90 90) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2074,(R (R Z6356 u24 24) u88 88),Z2074,Z2074⟩,(R Z2968 u60 60),Z4047⟩,⟨⟨(R Z1198 u88 88),(R Z5410 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2307 45),(R Z6711 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3263,Z4403⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1734,Z5586,Z1734,Z1734⟩,⟨(R u113 Z2554 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3619⟩,⟨⟨(R Z350 u103 103),(R Z4858 u96 96),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1940,Z5774,Z1940,Z1940⟩,⟨(R u120 Z2774 120),(R (R Z7649 u24 24) u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3855⟩,⟨⟨Z941,(R Z5262 u96 96),Z941,Z941⟩,⟨Z2136,(R (R Z6474 u24 24) u88 88),Z2136,Z2136⟩,Z3019,Z4219⟩,⟨⟨(R Z1381 u28 28),(R Z5449 u91 91),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2328 109),(R (R (R Z6772 u68 68) u75 75) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3323,(R (R Z4470 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4786 u84 84) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u39 Z1782 39),(R Z5624 u90 90),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2604 113),(R (R Z7313 u75 75) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3688⟩,⟨⟨(R u1 Z421 1),Z4889,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1976,Z5855,Z1976,Z1976⟩,⟨(R u120 Z2822 120),(R (R Z7680 u24 24) u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3884⟩,⟨⟨(R u93 Z1083 93),Z5297,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6567 u64 64),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,(R u124 (R u92 Z3085 92) 124),(R (R Z4266 u84 84) u91 91)⟩,⟨⟨(R u93 Z1490 93),Z5480,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6839 u68 68),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3413,(R Z4526 u96 96)⟩⟩,⟨⟨⟨(R u14 Z255 14),Z4812,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1823,(R Z5693 u91 91),Z1823,Z1823⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z7386 u75 75),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3730⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z5212,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u39 Z2031 39),(R Z6074 u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7781 u64 64) u108 108),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,(R Z4006 u96 96)⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z5352 u84 84) u91 91) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2236 u108 108),(R Z6627 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3182 u46 46) u64 64),(R Z4325 u96 96)⟩,⟨⟨(R u93 Z1535 93),(R Z5519 u90 90),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2471 80),(R (R (R Z6868 u64 64) u68 68) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3495,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4671,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5552,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2524 49),(R Z7002 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩,⟨⟨(R u39 Z310 39),(R Z4839 u91 91),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1856,(R Z5741 u96 96),Z1856,Z1856⟩,⟨Z2752,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2752,Z2752⟩,Z3800⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5241 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2083,(R (R Z6404 u24 24) u88 88),Z2083,Z2083⟩,Z2978,Z4199⟩,⟨⟨(R u93 Z1299 93),Z5422,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2315 109),(R (R Z6724 u68 68) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 (R u120 Z3295 120) 124),(R (R Z4427 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4769,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1750,(R (R Z5598 u90 90) u96 96),Z1750,Z1750⟩,⟨(R u113 Z2558 113),(R Z7156 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3641⟩,⟨⟨Z354,Z4863,Z354,Z354⟩,⟨(R Z1948 u46 46),Z5788,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2778,(R (R (R Z7653 u24 24) u88 88) u108 108),Z2778,Z2778⟩,Z3868⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5268,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2150,(R (R Z6484 u24 24) u88 88),Z2150,Z2150⟩,(R u124 Z3026 124),Z4231⟩,⟨⟨(R u29 Z1470 29),(R Z5457 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),(R (R Z6799 u68 68) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3333,(R Z4493 u91 91)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4792 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1799,(R Z5646 u90 90),Z1799,Z1799⟩,⟨(R u113 Z2614 113),(R (R (R Z7333 u24 24) u75 75) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3707⟩,⟨⟨(R u14 Z476 14),Z4903,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u39 Z1984 39),(R (R (R Z5983 u24 24) u68 68) u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2868 120),(R Z7740 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3982⟩,⟨⟨Z1105,Z5305,Z1105,Z1105⟩,⟨Z2189,(R Z6574 u108 108),Z2189,Z2189⟩,(R u124 (R u92 Z3093 92) 124),(R Z4278 u84 84)⟩,⟨⟨(R u93 Z1499 93),Z5494,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),(R (R Z6847 u64 64) u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3452,(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4816,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1827,(R Z5708 u96 96),Z1827,Z1827⟩,⟨(R u120 Z2666 120),(R (R Z7502 u24 24) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3739⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5217,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u39 Z2037 39),Z6092,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u49 Z2907 49),(R Z7797 u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z4012⟩,⟨⟨Z1164,(R (R Z5366 u84 84) u96 96),Z1164,Z1164⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z6638 u108 108),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,Z3207,Z4334⟩,⟨⟨(R u29 Z1555 29),(R Z5523 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2482 u108 108),(R Z6900 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3524,Z4588⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22633 ok22633)
