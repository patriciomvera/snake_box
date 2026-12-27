import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s22860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214061830190) (lf 57349) (lf 57349)) (node (lf 990895282651873428) (lf 101165002874900) (lf 990895282651873428) (lf 990895282651873428)) (lf 12685058205) (lf 7449944167)) (node (node (lf 9740061028098481635332) (lf 123157516566563) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727649128485) (lf 1098987168984891462) (lf 57727649128485) (lf 57727649128485)) (lf 118210990497927) (lf 16443662515)) (node (node (lf 711647915559436422) (lf 123155503185944) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403384971407) (lf 134150485868566) (lf 131403384971407) (lf 131403384971407)) (lf 134705007206549) (lf 3162371)) (node (node (lf 47830836387863) (lf 123158725509166) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 6494001601647080685604) (lf 1499191) (lf 1499191)) (lf 1810525) (lf 3506485))) (node (node (node (lf 7158066364012550996100) (lf 734173611149213724) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 13154607172) (lf 303139) (lf 303139)) (lf 12819292335) (lf 16577781927)) (node (node (lf 1006739467) (lf 15034056899) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 7969732104954111623176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 972888033719779464) (lf 1103514964915290292)) (node (node (lf 12013707411) (lf 1008905283046899740) (lf 12013707411) (lf 12013707411)) (node (lf 4362477613) (lf 96768163708966) (lf 4362477613) (lf 4362477613)) (lf 103367511405016791359471638) (lf 3326217)) (node (node (lf 100615985488019) (lf 1008923976489680950) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 1044936279760633894) (lf 135802102669479) (lf 135802102669479)) (lf 1843423) (lf 3178821))) (node (node (node (lf 10000375941) (lf 94568939094056) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 101166076878884) (lf 99517413499013) (lf 99517413499013)) (lf 141300197695665) (lf 1071986469458493610)) (node (node (lf 112711552835723) (lf 963857191340261406) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511141) (lf 91268994875406) (lf 103915728511141) (lf 103915728511141)) (lf 1062962225558880396) (lf 206716105818216)) (node (node (lf 46732801155093) (lf 123158725378078) (lf 46732801155093) (lf 46732801155093)) (node (lf 92487031301390908245950482) (lf 17181311024) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 5973401685) (lf 3440925)) (node (node (lf 48929945346057) (lf 101165472743432) (lf 48929945346057) (lf 48929945346057)) (lf 105565532897432) (lf 1925349) (lf 3424599))) (node (node (node (lf 4765048839) (lf 123156845396003) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 101166882185264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1459212463387459588) (lf 16040911023)) (node (node (lf 25840603750411) (lf 963870385479794742) (lf 25840603750411) (lf 25840603750411)) (node (lf 25841409253391) (lf 8559964871516177481748) (lf 25841409253391) (lf 25841409253391)) (lf 16309215443) (lf 140753327849660)) (node (node (lf 99516071190661) (lf 116561923440680) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025331) (lf 135253218738246) (lf 134702591025331) (lf 134702591025331)) (lf 761931) (lf 3326247)) (node (node (lf 7969822186296669536392) (lf 1044920335097200652) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1466539) (lf 7047258149) (lf 3277175)))) (node (node (node (node (lf 1138821) (lf 15033720976) (lf 1138821) (lf 1138821)) (node (lf 10551816850382935736334) (lf 10403102742) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1548445) (lf 7449927719)) (node (node (lf 110510650499207) (lf 112163273834560) (lf 110510650499207) (lf 110510650499207)) (node (lf 10920940892388331913224) (lf 5534689829625983565832) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 8486466154191170060422) (lf 7852679253)) (node (node (lf 783713206178758790) (lf 1008906382290108440) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781442908838841073806) (lf 140749837615126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9003002018649834406036) (lf 3260675)) (node (node (lf 47830836371475) (lf 1008923975952810030) (lf 47830836371475) (lf 47830836371475)) (node (lf 11437260579116744491030) (lf 7969786163542802956324) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15101304989) (lf 3424567))) (node (node (node (lf 2483101701) (lf 123155771580444) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 15570526312) (lf 1368227) (lf 1368227)) (lf 1564847) (lf 860201)) (node (node (lf 11476787339) (lf 123159664312355) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416805) (lf 8560081958509419560968) (lf 59926672416805) (lf 59926672416805)) (lf 1044953874296242312) (lf 7986667575)) (node (node (lf 7748434236364146507923) (lf 123158725361692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783057) (lf 127554489745446) (lf 106114751783057) (lf 106114751783057)) (lf 119311441649815) (lf 3162383)) (node (node (lf 118208171532423) (lf 1008922877649125440) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 8560262118987189125158) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1826975) (lf 3342661))) (node (node (node (lf 13221666949) (lf 13422321704) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682631049378) (lf 1071946879522947108) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1153027620231151792) (lf 15906726093)) (node (node (lf 95118293082253) (lf 13422952488) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884133) (lf 127552879132686) (lf 130304812884133) (lf 130304812884133)) (lf 909383) (lf 1007731)) (node (node (lf 46732801122309) (lf 109962705862696) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388627) (lf 15570763880) (lf 12282388627) (lf 12282388627)) (lf 123709622509781) (lf 3408159)) (node (node (lf 1261056275853262856) (lf 1044920334828765192) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 499755) (lf 1925351) (lf 3539291))) (node (node (node (lf 13355786375) (lf 819750800632234030) (lf 13355786375) (lf 13355786375)) (node (lf 819750800901554310) (lf 1044931880975925296) (lf 819750800901554310) (lf 819750800901554310)) (lf 125907840344261) (lf 7449976881)) (node (node (lf 2080497671) (lf 117661167124566) (lf 2080497671) (lf 2080497671)) (node (lf 91277957943850287122169894) (lf 118757188632596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 64327403610181) (lf 17248936159)) (node (node (lf 117108525670533) (lf 1008901985585709100) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447589) (lf 17181638744) (lf 103916265447589) (lf 103916265447589)) (lf 104576584825608356753915930) (lf 3440941)) (node (node (lf 253979) (lf 738675560569667598) (lf 253979) (lf 253979)) (lf 1548349) (lf 7852564517) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 89620398538776) (lf 1138823) (lf 1138823)) (node (lf 86441664369572064459407374) (lf 891797948437413910) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 4362592287) (lf 16040927463)) (node (node (lf 110511187370117) (lf 13691846691) (lf 110511187370117) (lf 110511187370117)) (node (lf 7181017131) (lf 108860778528776) (lf 7181017131) (lf 7181017131)) (lf 110514274869385) (lf 13724904574675183108148)) (node (node (lf 97316510998665) (lf 7896161310237346398232) (lf 97316510998665) (lf 97316510998665)) (node (lf 1450033) (lf 12349374500) (lf 1450033) (lf 1450033)) (lf 1761367) (lf 3449251)) (node (node (lf 100615582834835) (lf 954875283268862004) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503480342) (lf 140749837729828) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1810637) (lf 3473723))) (node (node (node (lf 4630618117) (lf 89620801191966) (lf 4630618117) (lf 4630618117)) (node (lf 29140078370853) (lf 16375832692) (lf 29140078370853) (lf 29140078370853)) (lf 1441187619047702576) (lf 15638249672)) (node (node (lf 24740957888523) (lf 83572547715096) (lf 24740957888523) (lf 24740957888523)) (node (lf 90673421184014633310388236) (lf 108861046964236) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1053954476615417994) (lf 16577781975)) (node (node (lf 46730922074131) (lf 109961766305822) (lf 46730922074131) (lf 46730922074131)) (node (lf 864788446912544912) (lf 135251071254566) (lf 864788446912544912) (lf 864788446912544912)) (lf 135804116066455) (lf 3277079)) (node (node (lf 7895918115861830975622) (lf 123159531061332) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 140753461772398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 140752589668572) (lf 3342663))) (node (node (node (lf 1006706695) (lf 15032713251) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 101166211096614) (lf 1368103) (lf 1368103)) (lf 581699) (lf 15906676909)) (node (node (lf 112710479093893) (lf 112161729937452) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 9076536752677232869390) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12322920488879004368910) (lf 17248985277)) (node (node (lf 99516071190675) (lf 123156979630120) (lf 99516071190675) (lf 99516071190675)) (node (lf 29140480991253) (lf 16510287990) (lf 29140480991253) (lf 29140480991253)) (lf 119311441666201) (lf 3178789)) (node (node (lf 101715094462601) (lf 698136016963354636) (lf 101715094462601) (lf 101715094462601)) (lf 94905178124558540946620442) (lf 1990891) (lf 3309923))) (node (node (node (lf 11208417415) (lf 123156979630115) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 127555698122856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111747289221) (lf 7315726385)) (node (node (lf 87420906365067) (lf 15034056848) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524510375) (lf 8781388850795878055956) (lf 97318524510375) (lf 97318524510375)) (lf 102762974726248130400632900) (lf 140753999085758)) (node (node (lf 7822122132367603810436) (lf 112163609215020) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025301) (lf 17181769832) (lf 134702591025301) (lf 134702591025301)) (lf 1810587) (lf 3457327)) (node (node (lf 1269899) (lf 882790748645785614) (lf 1269899) (lf 1269899)) (lf 4094074925) (lf 15638241477) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 123155503144984) (lf 1204363) (lf 1204363)) (node (lf 999886538786652302) (lf 11141341222) (lf 999886538786652302) (lf 999886538786652302)) (lf 12953575607) (lf 16577847527)) (node (node (lf 900803497552822404) (lf 15034024131) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11611234443) (lf 135249057988616) (lf 11611234443) (lf 11611234443)) (lf 128107668906181) (lf 16443547861)) (node (node (lf 96766755192968) (lf 112160655343644) (lf 96766755192968) (lf 96766755192968)) (node (lf 3288719401) (lf 130852890460196) (lf 3288719401) (lf 3288719401)) (lf 65426780905495) (lf 3383707)) (node (node (lf 118208171548823) (lf 1008911881861595190) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091751) (lf 7969786164642314584102) (lf 105015777091751) (lf 105015777091751)) (lf 778327) (lf 3440961))) (node (node (node (lf 9463472261) (lf 123155905798174) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 2097307) (lf 55528894341157) (lf 55528894341157)) (lf 175926223011888) (lf 15906726091)) (node (node (lf 86321394720907) (lf 963856091828633628) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304007577771) (lf 17181016076) (lf 130304007577771) (lf 130304007577771)) (lf 130306960629957) (lf 7986913385)) (node (node (lf 29139004497941) (lf 1008901984646184990) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 118759067680816) (lf 3691421747) (lf 3691421747)) (lf 9076770979996205891734) (lf 3490073)) (node (node (lf 7896026205551422750854) (lf 10402988040) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 8707908156658962727000) (lf 106115288703129) (lf 106115288703129)) (lf 827459) (lf 3424597))) (node (node (node (lf 1543626759) (lf 783720904101576748) (lf 1543626759) (lf 1543626759)) (node (lf 56628540203047) (lf 1044926383417786406) (lf 56628540203047) (lf 56628540203047)) (lf 1630403) (lf 7449960495)) (node (node (lf 7526974222789667537028) (lf 963865987433283630) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 1153052356020912142) (lf 1433647) (lf 1433647)) (lf 7718232147) (lf 16443613373)) (node (node (lf 117110136283283) (lf 123158187737128) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716799950764785700) (lf 127556637229126) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 1008925627905638552) (lf 3309861)) (node (node (lf 119307280490633) (lf 747682759690207244) (lf 119307280490633) (lf 119307280490633)) (lf 1548443) (lf 1990819) (lf 3482023))) (node (node (node (lf 1122313) (lf 123157382332451) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 1044942876092203076) (lf 26940786663433) (lf 26940786663433)) (lf 1630279) (lf 7852679219)) (node (node (lf 96217938927759) (lf 1008892088638734360) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221927) (lf 8781713109969049321492) (lf 131403519221927) (lf 131403519221927)) (lf 119311307530389) (lf 2105569)) (node (node (lf 1237015) (lf 1008923975818592300) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 17181818990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1728715) (lf 3375413)) (node (node (lf 10478164998020038606868) (lf 10403086356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12953559213) (lf 15906676901) (lf 89620802043934))))) (node (node (node (node (node (lf 548871) (lf 98966986424372) (lf 548871) (lf 548871)) (node (lf 990895282651873420) (lf 891797948303196180) (lf 990895282651873420) (lf 990895282651873420)) (lf 1548469) (lf 7047274567)) (node (node (lf 1188972293469052934) (lf 123157517459510) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 57727112224777) (lf 1071975468972752984) (lf 57727112224777) (lf 57727112224777)) (lf 1035945575462789314) (lf 16577880243)) (node (node (lf 783705509597364358) (lf 1008900884731887640) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403384938639) (lf 135249997512726) (lf 131403384938639) (lf 131403384938639)) (lf 134704470204565) (lf 3187075)) (node (node (lf 47830433718279) (lf 954875282866208814) (lf 47830433718279) (lf 47830433718279)) (node (lf 65424633258023) (lf 828753601907441700) (lf 65424633258023) (lf 65424633258023)) (lf 6241820701) (lf 3522869))) (node (node (node (lf 1089541) (lf 89620666974236) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 13288824902) (lf 319523) (lf 319523)) (lf 12819292319) (lf 15503777959)) (node (node (lf 9597722763) (lf 123159530078243) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 6494001586253917896712) (lf 1417261) (lf 1417261)) (lf 1044945627757707400) (lf 2023543)) (node (node (lf 14161191059) (lf 1008906382558543900) (lf 14161191059) (lf 14161191059)) (node (lf 4362477609) (lf 12349390886) (lf 4362477609) (lf 4362477609)) (lf 103367511432038939215052822) (lf 3178765)) (node (node (lf 118208171532435) (lf 963880284305670208) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 1071957877524906022) (lf 135802102669463) (lf 135802102669463)) (lf 15101321375) (lf 3195205))) (node (node (node (lf 11074117765) (lf 107213926793256) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 891802896575283236) (lf 125906229502117) (lf 125906229502117)) (lf 869299194305118384) (lf 1941613)) (node (node (lf 86321394720901) (lf 123155906691102) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390243469) (lf 96766553096206) (lf 97318390243469) (lf 97318390243469)) (lf 1062970472097464460) (lf 206716105818200)) (node (node (lf 29139004465157) (lf 123158993813534) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282405043) (lf 13154844740) (lf 12282405043) (lf 12282405043)) (lf 48934106603545) (lf 3490077)) (node (node (lf 48929945329673) (lf 882790748243132424) (lf 48929945329673) (lf 48929945329673)) (lf 105565532881048) (lf 1990885) (lf 3490135))) (node (node (node (lf 9597689991) (lf 123156846370860) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 882802294390292528) (lf 100617059360903) (lf 100617059360903)) (lf 1459221259480481796) (lf 131407344877742)) (node (node (lf 2080497675) (lf 123157517303862) (lf 2080497675) (lf 2080497675)) (node (lf 61027123585063) (lf 91269397528596) (lf 61027123585063) (lf 61027123585063)) (lf 14430134419) (lf 134156258083004)) (node (node (lf 117108257235077) (lf 15034056744) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 127557845188696) (lf 99517816152213) (lf 99517816152213)) (lf 1007709) (lf 3375401)) (node (node (lf 972878684850667656) (lf 1071941932861472780) (lf 972878684850667656) (lf 972878684850667656)) (lf 1466523) (lf 7315693637) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 15033565251) (lf 1204357) (lf 1204357)) (node (lf 10551960965571011592206) (lf 738675561106538518) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1564735) (lf 7986798663)) (node (node (lf 110511187370119) (lf 123158188548160) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 90169080578056) (lf 1400875) (lf 1400875)) (lf 1035945575395639430) (lf 7852679221)) (node (node (lf 79724190736521) (lf 1008911879848329240) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959783715651726) (lf 1153040261929697302) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9002984002601856041108) (lf 3293443)) (node (node (lf 47832447049751) (lf 1008906384169156660) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 8560081973902582349860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14832804045) (lf 3506487))) (node (node (node (lf 4630585349) (lf 123156242333724) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 15838961772) (lf 1400995) (lf 1400995)) (lf 1564831) (lf 128108541542600)) (node (node (lf 13624270987) (lf 123159664943190) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 1044936277747367944) (lf 59926403915789) (lf 59926403915789)) (lf 1663051) (lf 13798700558169410289718)) (node (node (lf 1220629) (lf 123158993797148) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 129753513033766) (lf 106114751766673) (lf 106114751766673)) (lf 135804250415255) (lf 3178773)) (node (node (lf 118209782210711) (lf 1008923977160769600) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 8560262124484747264048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1153045214564942040) (lf 3162439))) (node (node (node (lf 13221798021) (lf 13691805736) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 1107975678689460260) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1153027620231119024) (lf 15906726061)) (node (node (lf 112710479126669) (lf 13691387944) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 130851414065166) (lf 130303739076749) (lf 130303739076749)) (lf 581647) (lf 1007723)) (node (node (lf 83417800140907063963435012) (lf 112161729118248) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16308953267) (lf 15839199340) (lf 16308953267) (lf 16308953267)) (lf 119311441764553) (lf 3440927)) (node (node (lf 1261056275853246472) (lf 1071941932593037320) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 516147) (lf 1990887) (lf 3318163))) (node (node (node (lf 10134610055) (lf 864786796906020910) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981531652258) (lf 1071953478740197424) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 112713432342661) (lf 909417)) (node (node (lf 3154239495) (lf 15034024080) (lf 3154239495) (lf 3154239495)) (node (lf 91277957880799342247591950) (lf 127553281785876) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 48933972254741) (lf 17248936127)) (node (node (lf 117110136348821) (lf 1008905284120641580) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702859493557) (lf 129757942218856) (lf 134702859493557) (lf 134702859493557)) (lf 1827037) (lf 3457325)) (node (node (lf 1286299) (lf 747682759824424974) (lf 1286299) (lf 1286299)) (lf 4362575925) (lf 6778560549) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 783715955561054232) (lf 1204359) (lf 1204359)) (node (lf 105014031999119) (lf 1044920335768289302) (lf 105014031999119) (lf 105014031999119)) (lf 4228309039) (lf 16577798375)) (node (node (lf 110511187435657) (lf 13691846851) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154468875) (lf 118756383326216) (lf 3154468875) (lf 3154468875)) (lf 128107668906183) (lf 16443662549)) (node (node (lf 792713258540826760) (lf 1008922874964770840) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35737416622125) (lf 108862657576996) (lf 35737416622125) (lf 35737416622125)) (lf 65426915254343) (lf 3482023)) (node (node (lf 118207768879251) (lf 123158993993780) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 8560262117887677497380) (lf 101717107957927) (lf 101717107957927)) (lf 14832738461) (lf 3350935))) (node (node (node (lf 2483200005) (lf 86865915215902) (lf 2483200005) (lf 2483200005)) (node (lf 24741763391493) (lf 16509747227) (lf 24741763391493) (lf 24741763391493)) (lf 175926223028284) (lf 15638233288)) (node (node (lf 24740957888517) (lf 109961364504600) (lf 24740957888517) (lf 24740957888517)) (node (lf 90673421238059478307651596) (lf 118756651761676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 130305886871749) (lf 16577781943)) (node (node (lf 29139004465171) (lf 123155905839134) (lf 29139004465171) (lf 29139004465171)) (node (lf 105564995960976) (lf 17181229094) (lf 105564995960976) (lf 105564995960976)) (lf 9076798002144061571270) (lf 3375385)) (node (node (lf 7896026205551489900690) (lf 123159665279062) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 7969885260326791331908) (lf 106115288719541) (lf 106115288719541)) (lf 140752589668568) (lf 3359055))) (node (node (node (lf 1543577607) (lf 15033720872) (lf 1543577607) (lf 1543577607)) (node (lf 30239724216359) (lf 882796796832153638) (lf 30239724216359) (lf 30239724216359)) (lf 614467) (lf 15906480301)) (node (node (lf 112711552835717) (lf 963864887921655852) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 8560081961807954444302) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1728595) (lf 17248919773)) (node (node (lf 117108257235091) (lf 112162266054696) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987412517) (lf 2097336) (lf 64324987412517) (lf 64324987412517)) (lf 123709622493385) (lf 3195173)) (node (node (lf 119307280507017) (lf 698139315498287116) (lf 119307280507017) (lf 119307280507017)) (lf 1564861) (lf 1925315) (lf 3342691))) (node (node (node (lf 13355901063) (lf 123156980588590) (lf 13355901063) (lf 13355901063)) (node (lf 26940786663461) (lf 130854233006190) (lf 26940786663461) (lf 26940786663461)) (lf 8412634141899923931268) (lf 860209)) (node (node (lf 96216999387275) (lf 963886878154211412) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510351) (lf 828753600833699860) (lf 97318524510351) (lf 97318524510351)) (lf 102762089264516544363790356) (lf 140753998954686)) (node (node (lf 7822230220957885309074) (lf 123158725492780) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322458773) (lf 135255768875116) (lf 134702322458773) (lf 134702322458773)) (lf 1827027) (lf 3506479)) (node (node (lf 1286173) (lf 891797947900542990) (lf 1286173) (lf 1286173)) (lf 4094074909) (lf 15638241445) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 123156242300952) (lf 1335435) (lf 1335435)) (node (lf 999903581552459926) (lf 11812429872) (lf 999903581552459926) (lf 999903581552459926)) (lf 12953575599) (lf 16040911047)) (node (node (lf 900803498022609030) (lf 116561924350036) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15772000427) (lf 17180983304) (lf 15772000427) (lf 15772000427)) (lf 119310502109321) (lf 16443547829)) (node (node (lf 96766755176584) (lf 123155771621404) (lf 96766755176584) (lf 96766755176584)) (node (lf 4362477615) (lf 134151425392676) (lf 4362477615) (lf 4362477615)) (lf 103367511432038939215151174) (lf 3178761)) (node (node (lf 100615582834823) (lf 123158725574710) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015777091735) (lf 8560081975002093977638) (lf 105015777091735) (lf 105015777091735)) (lf 6376054815) (lf 3473729))) (node (node (node (lf 10000343173) (lf 123156242350110) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 2097275) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197744817) (lf 15906726059)) (node (node (lf 95117487743115) (lf 123155772473372) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 828743704826249230) (lf 95119232770189) (lf 95119232770189)) (lf 130305886822541) (lf 7986913369)) (node (node (lf 46731190542357) (lf 1008905283181117470) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187603) (lf 127555160834096) (lf 3557187603) (lf 3557187603)) (lf 9076798002144061472918) (lf 3522841)) (node (node (lf 1253401) (lf 738675560167014408) (lf 1253401) (lf 1253401)) (lf 105565532897460) (lf 843843) (lf 3539285))) (node (node (node (lf 2617368583) (lf 864785697394393132) (lf 2617368583) (lf 2617368583)) (node (lf 88858040197222780681601030) (lf 1044926381270302758) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1663171) (lf 7449927727)) (node (node (lf 7527046280383705464964) (lf 123156980432942) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 6124994653782087483412) (lf 26941189316623) (lf 26941189316623)) (lf 14430150867) (lf 140753864851676)) (node (node (lf 86321931657349) (lf 13691846696) (lf 86321931657349) (lf 86321931657349)) (node (lf 11363716799950764785684) (lf 129755660517446) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1008925627771322520) (lf 3326245)) (node (node (lf 119309428007061) (lf 101165472776204) (lf 119309428007061) (lf 119309428007061)) (lf 1564851) (lf 8929278100447367282850) (lf 3391859))) (node (node (node (lf 9740061028098481635332) (lf 123157383241780) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727649128487) (lf 1071964473856475204) (lf 57727649128487) (lf 57727649128487)) (lf 6912925767) (lf 111830139851395719213236274)) (node (node (lf 96217938911371) (lf 1008893188150378520) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221903) (lf 12349259798) (lf 131403519221903) (lf 131403519221903)) (lf 121510599237781) (lf 2105537)) (node (node (lf 17044108140563) (lf 1008905284254859310) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002839869819446395028) (lf 135256305746036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1728667) (lf 3391797)) (node (node (lf 10478164998020038606860) (lf 747682760227078164) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12953559197) (lf 16443547845) (lf 13087408168))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 100066498052150) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 1044920335634071572) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12684992669) (lf 7047274535)) (node (node (lf 1188972293469052932) (lf 123157516673078) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 57727649128457) (lf 1071984265065775208) (lf 57727649128457) (lf 57727649128457)) (lf 963880284776317062) (lf 1108019665060905138)) (node (node (lf 783713206245908618) (lf 1008901984243531800) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7010555477762724118670) (lf 1153018271696814102) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9003002018649834406084) (lf 3195139)) (node (node (lf 47832447000599) (lf 123158993944622) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633258007) (lf 7969741127546529169444) (lf 65424633258007) (lf 65424633258007)) (lf 15101305045) (lf 3359031))) (node (node (node (lf 872488965) (lf 774708756574732316) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 13288562758) (lf 417827) (lf 417827)) (lf 1564855) (lf 1908841)) (node (node (lf 11476770955) (lf 123159530078275) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 828753600028393480) (lf 24741897609229) (lf 24741897609229)) (lf 8560262138234951729288) (lf 7986896951)) (node (node (lf 12013723795) (lf 1008911880116764700) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 108862791794726) (lf 106114751783085) (lf 106114751783085)) (lf 103367511432038389123694614) (lf 3195149)) (node (node (lf 118209782145171) (lf 123158725656640) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418983) (lf 1107986674543935526) (lf 135801968418983) (lf 135801968418983)) (lf 1827031) (lf 3227973))) (node (node (node (lf 13221601413) (lf 95668450738216) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 1044925283906158628) (lf 125905692565637) (lf 125905692565637)) (lf 9445602264933595545776) (lf 7315742765)) (node (node (lf 95117487743109) (lf 94567664025640) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577765) (lf 108861181181966) (lf 130304007577765) (lf 130304007577765)) (lf 8707854107422429315212) (lf 206716105719896)) (node (node (lf 46731190509573) (lf 1008922875367424030) (lf 46731190509573) (lf 46731190509573)) (node (lf 12148170899) (lf 13289062470) (lf 12148170899) (lf 12148170899)) (lf 5973401625) (lf 3522845)) (node (node (lf 1261021641035644936) (lf 891797947497889800) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 516157) (lf 1876163) (lf 3539287))) (node (node (node (lf 10134560903) (lf 123156845584428) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 891809493645049904) (lf 127005875364007) (lf 127005875364007)) (lf 11953940565910645915652) (lf 7449976937)) (node (node (lf 3154239499) (lf 963875883037933632) (lf 3154239499) (lf 3154239499)) (node (lf 61026049777679) (lf 12349243412) (lf 61026049777679) (lf 61026049777679)) (lf 8929188018558074372242) (lf 17249001711)) (node (node (lf 117110136316053) (lf 123159530078248) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 129756868477016) (lf 134702322573477) (lf 134702322573477)) (lf 1007711) (lf 3457321)) (node (node (lf 972878684850651272) (lf 698140415144149006) (lf 972878684850651272) (lf 972878684850651272)) (lf 1400987) (lf 7315693605) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 15033983120) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399830) (lf 747682760361295894) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4362592311) (lf 7986798631)) (node (node (lf 84122371432581) (lf 123158187761728) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154485291) (lf 91268592222216) (lf 3154485291) (lf 3154485291)) (lf 119310502125765) (lf 7852564533)) (node (node (lf 97316511015053) (lf 123158725328920) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715618958) (lf 91270471270436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9003002017000365523092) (lf 3326211)) (node (node (lf 84023517546404981246148614) (lf 1008911881727377460) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512784544503578646) (lf 1153018272636338212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1810645) (lf 3359035))) (node (node (node (lf 1409392645) (lf 123155771842588) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 15973179502) (lf 1466531) (lf 1466531)) (lf 1581121) (lf 15638249700)) (node (node (lf 7453250302387237781643) (lf 123159664312387) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 8560262102494514708488) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 15772262603) (lf 16577880279)) (node (node (lf 15944596496403) (lf 1008922875233206300) (lf 15944596496403) (lf 15944596496403)) (node (lf 105564995961004) (lf 130853024677926) (lf 105564995961004) (lf 105564995961004)) (lf 118211661586583) (lf 3195157)) (node (node (lf 118209782145159) (lf 123159531028564) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 1153056756349190192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123709958095064) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 116559171977256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026919682161262724) (lf 140748495478820) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1153027620096901296) (lf 130307900154029)) (node (node (lf 112711552868493) (lf 117657408553000) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 135249460641806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 909327) (lf 17248985325)) (node (node (lf 83418980840614172431630340) (lf 123156845396008) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8929043885775664726162) (lf 15973417070) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 119311441764505) (lf 3473695)) (node (node (lf 84122774184073) (lf 1098963530357309448) (lf 84122774184073) (lf 84122774184073)) (lf 516139) (lf 1892547) (lf 3514795))) (node (node (node (lf 11208351879) (lf 109962841055278) (lf 11208351879) (lf 11208351879)) (node (lf 1035923583015338118) (lf 1107982273611743280) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 117111478853765) (lf 909361)) (node (node (lf 3154370575) (lf 116561923932244) (lf 3154370575) (lf 3154370575)) (node (lf 91277957943850287122169870) (lf 135249863294996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 64327403610133) (lf 16577847487)) (node (node (lf 117110136283269) (lf 1008906383632285740) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 130857453863016) (lf 101716973625493) (lf 101716973625493)) (lf 1810643) (lf 3359023)) (node (node (lf 1302683) (lf 792718756098211854) (lf 1302683) (lf 1302683)) (lf 4362575917) (lf 15906709733) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 954852741401444376) (lf 1335431) (lf 1335431)) (node (lf 122606218043535) (lf 1071941933532561430) (lf 122606218043535) (lf 122606218043535)) (lf 4228309023) (lf 15638257863)) (node (node (lf 684626317392527492) (lf 15034024099) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7181033515) (lf 127552476479496) (lf 7181033515) (lf 7181033515)) (lf 119310502125705) (lf 16443662517)) (node (node (lf 79724123619464) (lf 1008923974476415000) (lf 79724123619464) (lf 79724123619464)) (node (lf 3288719405) (lf 118758262374436) (lf 3288719405) (lf 3288719405)) (lf 48934106488855) (lf 3514795)) (node (node (lf 87421443301511) (lf 1008922876843819060) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107957911) (lf 1153049058962374692) (lf 101717107957911) (lf 101717107957911)) (lf 1810589) (lf 3375425))) (node (node (node (lf 4630683653) (lf 783715955963707422) (lf 4630683653) (lf 4630683653)) (node (lf 55528357437477) (lf 16510050422) (lf 55528357437477) (lf 55528357437477)) (lf 1441187619047702576) (lf 7449976939)) (node (node (lf 1206980094170578948) (lf 963853892805378072) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 90673421238059478307602444) (lf 127552744914956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 112713566560397) (lf 16577650871)) (node (node (lf 46731190509587) (lf 1008900885134540830) (lf 46731190509587) (lf 46731190509587)) (node (lf 105564995944592) (lf 12349472816) (lf 105564995944592) (lf 105564995944592)) (lf 8191327264458147414166) (lf 3408153)) (node (node (lf 7896026202252887867526) (lf 1008923978502946900) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 8560181070686570725444) (lf 101717107974297) (lf 101717107974297)) (lf 140752589652184) (lf 3375445))) (node (node (node (lf 2617319431) (lf 15032934440) (lf 2617319431) (lf 2617319431)) (node (lf 56628540153895) (lf 891803996086911014) (lf 56628540153895) (lf 56628540153895)) (lf 680003) (lf 1067481769849749676)) (node (node (lf 112711552966797) (lf 123156846215212) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 8781442890692871716878) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5839167571) (lf 17248919741)) (node (node (lf 99516339626131) (lf 123157382332456) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987297813) (lf 135253084520516) (lf 64324987297813) (lf 64324987297813)) (lf 123709622493337) (lf 3227941)) (node (node (lf 119309428007063) (lf 10403020812) (lf 119309428007063) (lf 119309428007063)) (lf 1548467) (lf 1925283) (lf 3285391))) (node (node (node (lf 13356032135) (lf 123156979802158) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 17181376667) (lf 22542605918217) (lf 22542605918217)) (lf 8412670170696942895236) (lf 1657385143260479536)) (node (node (lf 87420906365063) (lf 123159530569812) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015240155303) (lf 8560081965106489327636) (lf 105015240155303) (lf 105015240155303)) (lf 102762974726248130400632852) (lf 140753462083774)) (node (node (lf 7822230218758660702340) (lf 123158993928236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 17181802604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1827019) (lf 3522863)) (node (node (lf 33537050976269) (lf 1044920335231418382) (lf 33537050976269) (lf 33537050976269)) (lf 4094009373) (lf 16443613413) (lf 89620399390744)))) (node (node (node (node (lf 1335443) (lf 123155503407128) (lf 1335443) (lf 1335443)) (node (lf 999903581552459918) (lf 1507483) (lf 999903581552459918) (lf 999903581552459918)) (lf 12953575583) (lf 16040911015)) (node (node (lf 900803498022609028) (lf 15034056739) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11745452171) (lf 6493992579054663139336) (lf 11745452171) (lf 11745452171)) (lf 128106595131529) (lf 16443416757)) (node (node (lf 1543675923) (lf 1008900885000323100) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 135250937036836) (lf 35737416605737) (lf 35737416605737)) (lf 103366625961301253300994070) (lf 3211529)) (node (node (lf 118207768879239) (lf 123158994010166) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802505339063) (lf 1153018272770555942) (lf 135802505339063) (lf 135802505339063)) (lf 778271) (lf 3522881))) (node (node (node (lf 11074084997) (lf 123155906060318) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 747687708499165220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 106115557171377) (lf 16040943819)) (node (node (lf 112709673787531) (lf 86871082598430) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125925) (lf 6051207674188580175886) (lf 130303739125925) (lf 130303739125925)) (lf 1062970472097464516) (lf 7986815065)) (node (node (lf 29138736029701) (lf 1008906382692761630) (lf 29138736029701) (lf 29138736029701)) (node (lf 7717953587) (lf 130853695766576) (lf 7717953587) (lf 7717953587)) (lf 9076798001593970114710) (lf 3375389)) (node (node (lf 13745439023113) (lf 747682759421771784) (lf 13745439023113) (lf 13745439023113)) (lf 864792845495992472) (lf 106994141370981130044981282) (lf 3359063))) (node (node (node (lf 2617434119) (lf 112161730093100) (lf 2617434119) (lf 2617434119)) (node (lf 88859811084653856798556166) (lf 1071947981182058534) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1728707) (lf 909359)) (node (node (lf 7527046286980775231620) (lf 963869285968166964) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060967) (lf 6493929535256949604372) (lf 61026184060967) (lf 61026184060967)) (lf 16309199059) (lf 140753864851644)) (node (node (lf 99516339658901) (lf 117661166649384) (lf 99516339658901) (lf 99516339658901)) (node (lf 11363716799950764670996) (lf 130855172161606) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 778333) (lf 3162407)) (node (node (lf 119309428007049) (lf 882790748511567884) (lf 119309428007049) (lf 119309428007049)) (lf 1564843) (lf 1876069) (lf 3277173))) (node (node (node (lf 1188963496369373188) (lf 123157382455348) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 57727112241161) (lf 1044943975603830854) (lf 57727112241161) (lf 57727112241161)) (lf 12027736550504384708614) (lf 16577896691)) (node (node (lf 96217938911367) (lf 109961363652632) (lf 96217938911367) (lf 96217938911367)) (node (lf 96218744414351) (lf 108861718052886) (lf 96218744414351) (lf 96218744414351)) (lf 134704738771141) (lf 17248821441)) (node (node (lf 47830433718291) (lf 1008906383766503470) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002857884217955877012) (lf 17181868148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1663131) (lf 3424565)) (node (node (lf 846763051944411276) (lf 792718756500865044) (lf 846763051944411276) (lf 846763051944411276)) (lf 1581245) (lf 16443547813) (lf 94568939913260))))) (node (node (node (node (node (lf 1106053) (lf 105564056191040) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 1071941933398343700) (lf 1302559) (lf 1302559)) (lf 1548461) (lf 7449927751)) (node (node (lf 84122371432583) (lf 123158390030390) (lf 84122371432583) (lf 84122371432583)) (node (lf 10920940892388331929636) (lf 1099009161364930670) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1035937878814244998) (lf 2007157)) (node (node (lf 783713206245908614) (lf 1008905282778464280) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781505959783715651750) (lf 972878684648833046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8117540287063797563540) (lf 3219847)) (node (node (lf 30238650327059) (lf 1008922876441165870) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 828759099465662500) (lf 65424633159703) (lf 65424633159703)) (lf 1843421) (lf 3408183))) (node (node (node (lf 1409359877) (lf 783715955829489692) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 14496784472) (lf 1351843) (lf 1351843)) (lf 12819226783) (lf 860261)) (node (node (lf 13624254603) (lf 123159530987604) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 7969741112153366380552) (lf 26941055082509) (lf 26941055082509)) (lf 1044953874296258696) (lf 7986798647)) (node (node (lf 14161207443) (lf 112163609083932) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526737) (lf 118758396592166) (lf 97318524526737) (lf 97318524526737)) (lf 135804250415303) (lf 3244301)) (node (node (lf 100615985488007) (lf 123158994092096) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 140749837746214) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967038111) (lf 3293509))) (node (node (node (lf 11074183301) (lf 105564055535656) (lf 11074183301) (lf 11074183301)) (node (lf 810742502000967812) (lf 1071946881670430756) (lf 810742502000967812) (lf 810742502000967812)) (lf 1153027620231151800) (lf 7315693613)) (node (node (lf 112709673787525) (lf 95667175669800) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577741) (lf 118756785979406) (lf 130304007577741) (lf 130304007577741)) (lf 1062970472097415308) (lf 206715971502168)) (node (node (lf 46732801187861) (lf 1008923974879068190) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308936883) (lf 14497022040) (lf 16308936883) (lf 16308936883)) (lf 5973385241) (lf 3359007)) (node (node (lf 1261056275853262868) (lf 972862740790706184) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 499763) (lf 1876131) (lf 3391835))) (node (node (node (lf 11208302727) (lf 123158389948460) (lf 11208302727) (lf 11208302727)) (node (lf 127005875298439) (lf 972874286937866288) (lf 127005875298439) (lf 127005875298439)) (lf 117111747322053) (lf 909421)) (node (node (lf 25840603750407) (lf 123158188392512) (lf 25840603750407) (lf 25840603750407)) (node (lf 91276186993368266130636814) (lf 108861583835156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1744981) (lf 17249001695)) (node (node (lf 99516339626117) (lf 123159664312360) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 135254426697816) (lf 134702322573461) (lf 134702322573461)) (lf 1007699) (lf 3391789)) (node (node (lf 237595) (lf 10403037198) (lf 237595) (lf 237595)) (lf 855787295240175770) (lf 7852564549) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 734173610880778264) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777399822) (lf 792718756635082774) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 4362592303) (lf 6912794663)) (node (node (lf 110510650499205) (lf 123158390112320) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020251147) (lf 12349145096) (lf 3020251147) (lf 3020251147)) (lf 128106595147973) (lf 7852433461)) (node (node (lf 97316511015049) (lf 123158993764376) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959233624260750) (lf 96768029491236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9003002018649834291348) (lf 3350935)) (node (node (lf 87421443301523) (lf 112163609280564) (lf 87421443301523) (lf 87421443301523)) (node (lf 11437512780695877238806) (lf 1044936279626416164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 14832803997) (lf 3391803))) (node (node (node (lf 2483134469) (lf 123158389817372) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 15972917358) (lf 1351717) (lf 1351717)) (lf 1441187619047702576) (lf 128108541542600)) (node (node (lf 1155085) (lf 123159665205334) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 12349177868) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13758980235) (lf 16577880247)) (node (node (lf 29138736029715) (lf 1008923974744850460) (lf 29138736029715) (lf 29138736029715)) (node (lf 97318457409680) (lf 134151559610406) (lf 97318457409680) (lf 97318457409680)) (lf 135804116164759) (lf 3162391)) (node (node (lf 6715326495144419672198) (lf 123159665246294) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 1071984267011932264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1153045214564942040) (lf 3260743))) (node (node (node (lf 1105927) (lf 117658683621416) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 792724804284579878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 565315) (lf 15906676941)) (node (node (lf 95118293049477) (lf 15033565224) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 17181032462) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7449665551) (lf 17248985309)) (node (node (lf 86321931657363) (lf 109962840096808) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482805) (lf 16376070260) (lf 1482805) (lf 1482805)) (lf 123709622509721) (lf 3490079)) (node (node (lf 101715094462613) (lf 140747891343368) (lf 101715094462613) (lf 101715094462613)) (lf 417835) (lf 1892515) (lf 3162467))) (node (node (node (lf 13355835527) (lf 112161864310830) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981061849222) (lf 108864000450630) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 125908377247941) (lf 893033)) (node (node (lf 9961448981879698046982) (lf 117661435560022) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 91277957943850287122137102) (lf 6493992585651732906004) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 64327135043605) (lf 140753999085790)) (node (node (lf 6641530511650192507012) (lf 1008911881190506540) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 135255500439656) (lf 134702591025317) (lf 134702591025317)) (lf 1810635) (lf 3440943)) (node (node (lf 1269907) (lf 101165472792590) (lf 1269907) (lf 1269907)) (lf 4362575901) (lf 16443580645) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 954870333587488792) (lf 1597575) (lf 1597575)) (node (lf 855771350710796430) (lf 11007123492) (lf 855771350710796430) (lf 855771350710796430)) (lf 4228243487) (lf 15638257831)) (node (node (lf 900799099506311300) (lf 15034024003) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 134149546344456) (lf 11745468587) (lf 11745468587)) (lf 128106595147913) (lf 134706483601589)) (node (node (lf 792713258540826760) (lf 1008893188418813980) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35737416622121) (lf 127554355527716) (lf 35737416622121) (lf 35737416622121)) (lf 65426915254295) (lf 3547567)) (node (node (lf 100615985504407) (lf 1008923976355463220) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669491) (lf 828759099599880230) (lf 135802102669491) (lf 135802102669491)) (lf 1826911) (lf 3408193))) (node (node (node (lf 4630814725) (lf 864780749256523806) (lf 4630814725) (lf 4630814725)) (node (lf 29139809902597) (lf 16509788278) (lf 29139809902597) (lf 29139809902597)) (lf 175926223028272) (lf 16040960235)) (node (node (lf 1206988890263601156) (lf 123155504037912) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318390292645) (lf 135249326424076) (lf 97318390292645) (lf 97318390292645)) (lf 130305886871693) (lf 1112522164304265398)) (node (node (lf 15944596496389) (lf 918829992098775070) (lf 15944596496389) (lf 15944596496389)) (node (lf 1466419) (lf 108863462883376) (lf 1466419) (lf 1466419)) (lf 9076798002144061571222) (lf 3424537)) (node (node (lf 7896026205551489900678) (lf 698139315229851656) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719513) (lf 9002902928456405270596) (lf 106115288719513) (lf 106115288719513)) (lf 843877) (lf 3391829))) (node (node (node (lf 4764803079) (lf 15033983016) (lf 4764803079) (lf 4764803079)) (node (lf 30239724199943) (lf 972868789379727398) (lf 30239724199943) (lf 30239724199943)) (lf 1614019) (lf 1957999)) (node (node (lf 6346382602072256233604) (lf 109962840899630) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 140749837549582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 7718215763) (lf 17248788669)) (node (node (lf 117108525670547) (lf 123157516566568) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363464594523139899412) (lf 118760544075846) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 119311307448473) (lf 3260709)) (node (node (lf 101715094446217) (lf 738675560435449868) (lf 101715094446217) (lf 101715094446217)) (lf 1548459) (lf 1990851) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 123158389964846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 891820488761327684) (lf 57727112241189) (lf 57727112241189)) (lf 8412670172895966150788) (lf 7986913395)) (node (node (lf 96216999387271) (lf 123159664787542) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524477583) (lf 1044936278552674324) (lf 97318524477583) (lf 97318524477583)) (lf 102762974726246480931749908) (lf 135255903944894)) (node (node (lf 7822230220957885309060) (lf 1008922876306948140) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 135255903092846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1826971) (lf 3309875)) (node (node (lf 10478020865789331144716) (lf 1071941932995690510) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12953559221) (lf 15906676933) (lf 89620667826204)))) (node (node (node (node (lf 1597587) (lf 123158389784600) (lf 1597587) (lf 1597587)) (node (lf 8191210140077751713934) (lf 1507451) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1581247) (lf 16577781959)) (node (node (lf 1138699) (lf 15034056771) (lf 1138699) (lf 1138699)) (node (lf 15772016811) (lf 828752500516749320) (lf 15772016811) (lf 15772016811)) (lf 128107668906121) (lf 134705544077493)) (node (node (lf 10134659219) (lf 1008901984511967260) (lf 10134659219) (lf 10134659219)) (node (lf 3288703017) (lf 17181212708) (lf 3288703017) (lf 3288703017)) (lf 103367511432038939215151126) (lf 3293449)) (node (node (lf 118209782161559) (lf 1008922876978036790) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 972878685722574886) (lf 101717107859607) (lf 101717107859607)) (lf 15101321431) (lf 3547567))) (node (node (node (lf 13221568645) (lf 123158389833758) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 792723704772952100) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 141300197728433) (lf 16040943787)) (node (node (lf 112710479093899) (lf 109961767157790) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739125901) (lf 90169483231246) (lf 130303739125901) (lf 130303739125901)) (lf 990904631520952460) (lf 7852597337)) (node (node (lf 46730922074117) (lf 1008911880250982430) (lf 46730922074117) (lf 46730922074117)) (node (lf 7717969971) (lf 135251742343216) (lf 7717969971) (lf 7717969971)) (lf 1777753) (lf 3391773)) (node (node (lf 48929945346069) (lf 792718755695558664) (lf 48929945346069) (lf 48929945346069)) (lf 101717040857240) (lf 1892581) (lf 3408215))) (node (node (node (lf 4764917767) (lf 112163273670700) (lf 4764917767) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 140748629696550) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1613893) (lf 16040943791)) (node (node (lf 1171471) (lf 123157383086132) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 7969669061156398088212) (lf 61026184060943) (lf 61026184060943)) (lf 14295916691) (lf 140753864720572)) (node (node (lf 117108525703317) (lf 15034023976) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973740197) (lf 134153707094086) (lf 101716973740197) (lf 101716973740197)) (lf 761939) (lf 3211559)) (node (node (lf 972861642219094152) (lf 891797947766325260) (lf 972861642219094152) (lf 972861642219094152)) (lf 1564827) (lf 7047258181) (lf 3252619))) (node (node (node (lf 1188972292462395396) (lf 123158390014004) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26940786647049) (lf 1071965573368102982) (lf 26940786647049) (lf 26940786647049)) (lf 127008023060679) (lf 16443662547)) (node (node (lf 6420178585566483398790) (lf 112160386908184) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971431) (lf 127553416003606) (lf 131403384971431) (lf 131403384971431)) (lf 119311307415701) (lf 17248821441)) (node (node (lf 30238650343447) (lf 1008911881324724270) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 17181884534) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 999920077649821850) (lf 3473717)) (node (node (lf 990878240020267148) (lf 101165002088468) (lf 990878240020267148) (lf 990878240020267148)) (lf 12685058221) (lf 15369543845) (lf 95668451541038))))))
set_option maxRecDepth 524288 in
private def p22860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x339608e81bf0319336e0eb8cda891301cc24444f989f215fa671c6150c5533862c58508890f185422c8069090d1ca63f6872899bf00640844cdd83b2336e01d8098993b17c427f8c9c8f1b1fcc3c683d099b317243164c9b844609e464d4cd788820cca66ac49f0c6102162f680848adb1744331450f88b2185424b84868a17142c2b6850e99a717bc630447588ae11d2668c5c10cc5333e30b849d19291cbe01a84eb023a11940c687a10fda1cba660c457008a3302666c68307cd332e08e818c8913185422c84930911332617b8c28998f17342e78020998b0b640814cc388b217b4022848f198312ec23942f385e60ae405482a0997f18542478c94997b12643184cbb8bda18b2042c6370ca9020e21483e68003020c000808499730e841374cb7889e00ac2324cb58c6e198a64ec457193932ce309862c996317b46534c6b8e7e1d223d1cc6b0f4532be015853a995b1854655c4590926121a64ec049193932a62f78ca78c2e18b2652c2230c1e097a651c61718593286114826e993f10ac2d486f2993b126423a4c9b85b6097204dc1dd013532662158c978b52086a2b9c2dd04b914ee22785e709d2119229cc5390ae614ea0b4c07502d1318e2a687cf89b614da38fc5fb09fa318a305c4570f9d0f6e305851908f90ebe3e5871e83a7074c0328098875b0eb41ed83ae891314a42444c078016001c0d74731800e06c21bfc7d50e610dee1bf83d506f5149e03a8c068907149c2414c958be218aa5a3c56b084a1bca0dbcae503862d1a0d9c1b7002606ca649c2270086091a648c11f02dd323e1e98c8d8df21bd23b5c7d90ed5322e14682ec873b17fc1274397873a0e5c1f34c8988420e9a643c11f036108ee110802f055608ea2dac11f02e916ce2da856b0b651e263f48788840707ac1014c8583e207ac06c4c8389ba1a12080c0a3020132061158299004131fe372868498fb0b643314c6f805231ba3eec71d00fd1d5e228806108f91a462f4823f0d221d5c3ea87dc98f70d0c1f34c798b0613c263bc04902e131d6114861d0bb531ce3ae871a98e312743154c6f844209d402a823b18db01fc3a9c75318d71fbc38e47ab8f561fb438d4c69820a01da633ca970d722a62632c2970cc51ee63f487b898c7115c24d803f08e93186308862c98bf00143a887ed0e013176207843098b7103c21947e787de10ca388c7110fcd316631486c688c7113c2314c578fda1eaa62acc5518ae2ca41398b1698af0a0413d8b0c98ab2c3c59d82771641314e2b8857d097d3146110823a989f18443154c4d86c20f9a625ca35144e1af451445df889e177c23147558e4e1d52624c673167d19fe33f857e988f1a7436f4c45823e05c2621c5a908561bd25e4c423179131062c58467097d30fe2d286b50de530f60f4841502fe083261dc1e9082e03b41074c398d321a4c2ed421b83da086a61bc41f0b421bf4379861907fa161c370863702ed30d62d086fd0e0f107c37a467d8a3e1f043a5444d8b221b820bbc6df0dc219f42fa85da82e705cc00581768897089c01e85fd06de093204ec44d07a6112a04dc09d000e026a382c0050e0e1c12619c63d0961122e039848a97db0c945f647378fd21cda245c4590a62187c2454c3188521bda617c5e1047530b6114839f04dd30ae21286f0985308a430b826c984f0d2c1f34ba58b16130a5cfcb9f0d7a2e92612c3430751308e02481749843115c113804b0041307e26d857e983b123c6084c1b8bee12e423b472d8fde1cb260cc9f70afd305e2ff804b08e51e9e3e587a6982b1fbc3a94c138cfa1ada608c615181d1d6e09083e68e1f1c3c3ad40ad83e202b2178c2f505e20f9a242c4590909303e22c848682d311640b4427184e2187431086f682d3188c243415782d2055c010416382a6058c010415f8b1e057a606c58b0a0d302e22c848a98031164311848a8fbf07ac60047b389b61432393c7df0e4d1e0e3f987b28e2f1c5c3c14c098fde1e8a603c62304dd1ef63f987bc8ecf1fc43b34c05980614923e1c7cd0f851f0638887c098071f0c3e6878a97ef07ac5fb4c018b260fec1014bff8f4e1f2c3ac4bfd8b22131238ac5930e292fee3be87e90e812fde2ca8bf697f307b40f8810097ef10241014bf58c5208c45c54bf3852e0c1a5f8c6130c5518ce5a486bf168d18c631885bf0c652fbe1188b108faf05b4238850e8e271c4c3eb4bed87f2110a5f5c3b9177d2fa61d883e1061d2f9e068820297cb08ac11683e697c70a5c1694be1880e194c3714bdf881a2f2a5eec7970e7f1fc439f4bdb86b62f663cb877b8fe21dea5ebc45b08ba15fa5eac33906b52f4e2a084d509e92f4635485410b32135428f4bcf86862f3614b83ff07cd22fe09581c682bb10040ae84368edb03b445f47198d5210c43ca87190eda1e1417683cf07192f2e19c838c83cb05940f24bc983da065c10d4acb8bde18aa3e7c5fb08e91d763f6875c820f03b432e8aca820b041400881068f3b1c5c3ce47758e2e1dd2381c7030f9e16f23b8c7d90ee12f1e3f9876c978b047c010421d83da08725e1c4db0a112f063ca87478fe61d1a3a7c7cd0e9d2efe1fb84428e870ffc167471583d60354202820284031c543a1415f83d6057c10044398ba217240f6821b0332065c35b443783d608021e2c439078a10da5dec40d086d2eee32083e50afd) (ReplayFast.packedGroup 6 0x1e743f54daf864610c26d6c59d01da08426d5c41f07f21bec2248bf70b2a0b1c3704da98d9a0b3a6d3c0c917ed369634786c29b47094c1c54da182ca0de26cfc06d00410f4619c825307a21dc41744d9d87fa365a6c8c4271b21366e09c81f88dfb1bf42244d9982d610da6cbc3291b2b106c2244d93830a0e322a4c59f0a91364607c87d68a9315242d74d8f81f20c2a6c6c61704d5362e2fe82489b1312c42bf4bbf88320ecc5df4247808e091a6c3c1790d460eaa6c2c5f30491360e2c48202890b01cc2424d8188320edc2234d7f80aa183c04087ab08f934fe2f58d3e9afb07346434bc580d62f126bdc60f04b933c6350834319e1337e6368d3e869b04841a641b980d6337c0dc4d798bc200a438e871b182a1d743e4823d1a2e0fc4146860500aa345c12f8339082635de176877107a12f9e0378cfc8a77339c29d477589de2f9a2b4c7750ad113ee03684fa98fb31f412e456d8b9615b2696c0271a5935d63ca84349ae717fc025824a9abf17fc6af4d7184fe17a41aa807b0ea608f26aec0471ab933ee2f58cfa9adf169c10e46818d020d326b6c5f318c1349e2ff804b1a4d1efe3df851a9ad7178469f4d698bfe012c23b4c33814e30ca6b3c2b71acb18fc1504d638ba217043504373808e0dcc69e4d6186de09326afc04b08e934a60258d288c17012430544738be211ca2b9c6090ae535762f9836d86da09326adc075183935662f584629aaf17cc3164641895a19026aac3430755354e304825c9aa3182402a82e518e701fc639825c8c5f1854249862e9a9f353413785bf049a092c1af82b705e20f9c1cc82689a9b0b041b4824688e7123c2394d4b8c4609b26a4c2b707cd351e3d5807c9a8b1c046a1c723016d3506031810b01461f4a69fc02f054e314269ec5fd049934ee1a18421075534e61ff8be29a6f03342604bc382ca2f0a094c193025134d603281d1013134ce01e80671a5134c62f9824a9a5f1ea4387823c9a5b13ac2324d2b8bd631445ff84649a53185c2f98d27994209b41268bcf049534962ff824c9a47185c64a4d2180ca074404a4cf788a233dc6744d1f807e025a68ec069092e025a68dc0690a1d346601f849d012d33ee01b8465047a139c67d4d178c0a09f412e4d0b8e3a1c6c60a875d047a314412e825f07e20d4414684130e121e1c1c644c780aa09f467544c1898215bc2634cc5806a342a3e9c60f00c21d74662825c85af047c16b8c8689f70c0c3e944f989f613e2674c05f19d12c661f3863b857e18ec58c44458832111268ac34306e9344e310826c9a230d2c6414d0f853e176a686c50308ed2c6605282a09627184465a47db8bda318235ecabf09961f6c35e849716251af626587db0d7a125458946bd962a2c5c35e8b1d163e1b943358b189a1713ac2304d05884a0f9a680c44106690e561ca81b499370dc42824c378c36302a61ac42b185f16a410e4be982b204a2018c0310bbd2f9e2f38464926323f44ae818112611fce03380968fe315e425f47ef8b5208623f6c0670fa91f6e55f87ed0fb5182e281860a8fdb01a424240ad895e02b23f4ca430afd1f862108be88fb7132c58947d98bda18aa05cc0b900411f5e2d1821c8fab0be43e9c61d04d91cbe0df872e824f2f5c093469184421a42138c22904e118ce3198b4e8fa300e468247cd80c634023e5c05519350f6e22883da8f93088461747c7986e30d23cfc58b0fad07e60f381f8841307a4104420f83d2083a3c9c59317cd08fe110823e847b088411e41fb83ce07ea0fbc1e703ed11862278460842307a4108420d83d20832105c1e904150986111826084b7088c12d447d88a211f212ec22304b91d163cf87448e771e7c39d47398f9a1ce2386c7930e191c863c987208e171f2c38547658fb21d923bec7e90ef919ee3f8867a8eef1fc43bb47098fe21c223c2c7f30f091e463ea87e08e4b1fbc39247018fda1c0233dc7db0cf516f63e985bc8f1f1f442de45698f9215a23bbc7c70ad10f463c883d08e131e3c1e843418eee0d02002c70900091c0638080048e171c2c002470d8e1a0012652c06119490e76113839c8477179411d4c8f8b42323a619c45b186530ee2ce8c3a97db106c5f64c1b88ae306a616c071185904a60f78128854308ac150426d845209b2135c22904d512c622d84b083fb07ac0fe41ff83d607fa102c1eb0409093e113824e849b089c1264249844e0922125c227049509a6114826888ef115c23b434d845a0d32272c45d09c9091e1138246843307b410c421f83da087a10bc1ed042d11ce22b8472994701c465142f384560bca664c06d199130fe2128c3e982f115c60b4be18b222f82684c3e107ba0ea2683c18f00413416088809485af03c401042d185a20f5c16b4d038922303a680c10f012933fe087809a99fb186c6074cc18bee3302199c333179a0cd25e7c421179d33ee1a781748ec31e4c3b0439387260f9a0e9c03f0936074a67cc6190c6e176a67bc7050f5909be114826f04da0e4c1784cb9845232e2241c61f09051ede3f887b699eb0d3c0a64cf397ba10ba674c45119d1049e33f857f024e1392600c07518011196227846484bf088c12f42f38c760bca678c40307cd33be1cf83c099db186465a45278452149a675c02703860202674c51508f915ce11185728a4f0e7c2934cb98c4232e2673c7a30101)) (q (ReplayFast.packedGroup 6 0x256c48c884b0942008402382411406254c09c814711fe155c4b0448984f2329c52a44619436393c00082dd0cd232c426484cb0fb615f41f2857707be15c42bd81f103da0c1c71843db804a286c3348e4f00020b742f6857d03de15c40f882a3054e122438e871b1812315c1ed8c21097e02140f881ef184219b453d846114e61dd470e8a8687b715f42bb85710af61fa452080571122328c65c8a0b07b6292a448c0571c4628f4265860f18e627a23e5c4570c2207bc0f88229004211ac31544899436393c00082dd0912015c02a805314aa28446518a6e8913009403f831f143511865238a731aba281a16ec57d03de07ac2b881f103da27844e48a7d004a114402b82dd054e29141138c21097e128c53c89271122224c0588021008e2814230871d00fe01f413c81bb037a29647198a7088c33024382813508c10b764f089c914fa015c012857d03de07ac2b881f105ba29141138c21097e128c53c892712e2224c0108047048228144c78139028e01f43d1846085bb015c01281f103da09fc264807f19be2a1438e85b70e4a38e44fa8c7302120c0c52c40019c9e28a433485ed0002188c316400185ba00043e5861508b215f40f785710af607c447682271842008425f89c3008e12244db84931c7e271a476c6690f9623b431b85ed0afa0f941ec8571059a32fc72148ed8002286c462c66d13950b7600089bd0f9619a42f68a1b0afa0f940f783df0ae215ec0f88e23138230846ae862f097e270c4db8507138e13ac3ed830713960b744c140018cd21f2c2f68a1b0afa07bc2b8857b03e2000413c8e2314a230846ae862f097e294c28389fb14ae13ac08d88ec8003286c3e586690002276402a88c51cae01fc38d875d0ae61f6c4f144898fb219a2000ca1b0f9619a446287db004a11640f781f11cba089c01080470002015403f871d0e3630243ae857314f6281c6628cad1505000672e81f103de11641138021008e009430a8a5313f6000438e8c09198a32ac52b4001800238ec0e18a0d0912295a72ec0251cba294c51e8d3f9a7e2ffc6ac4e5d804a015403f871d0e3630543ae8573148e34fc53d4e4d947a0a9c4b848c5983a1f2e7278a1b07ca07bc1ec81f113c2272452c802504f201543e58a7918420b3452282a7118a045c66f85b718e51f2e02a8279004a01fc38e871b18121d7423185b70f96097472689f49cb715dc1ef8cb90ded38ce7198a129cb3184c37b4e2d860e38b272bc0250056277272ac5ed19b3336432a47558eaa02da729c029004a275a63fcc7f0dbd01ee38e807a9ca304240894e4f8ce6286a726c2d91c5935ae1408d6a9c9711ac0104e498092324223ec05708f927f631b8c74902f09dc51f48158a7e07bc2b8857b03e2298c64d89fd0a0e13ac0df8817102a008264dc1ef03d615c42bd8171193605ba6a3cd4707b5391e2e486549c8b32ec3344e43897e1952663c1ef03e2331a720c3e507be07c40f686110c2e0c1c0844e3f8a0e13ac4b04e3d8bfa3872334ca1b0cd228aa71dc053037a01ea71cc0a1016d23464b8808f11a119c602b81f103da042418189d904f2183c63946698cd219c45144e3788c638d63d1807e8cd319a466983d90ae21b8a719c39f180d332e02981bd199538c60848c188cd319a45164e2f9c5e0b7c16d8a5c9c5f15f42bb85710af627ac16e8c189c5b07c40f681089c57294c16d89f09c5307bc0f88e2898e707c40f6810905b231ca714c24b044e1714010485f882210ca42ec1ef03e2217442f80209c4f07bc0f8884110860082712ce21093a388e711827304fe26f2711ca3d04f226ea710ce21050209ec51e4e21948a09cc52c4e1f8302082a623c58d0806311a693c62300ea349a70ec36f049117d62fb85f50a09386e2068389086638663c487989c2f18f42bf4e15845608a41824e1397ee01042cf4e11834606a40104e0f8a7214f426d855a9c1b1a5434d85da9c17108c2d381ab043538262e585bf0d41381e25484a10c2a302a0cbc423032e085a702c5a70332086a15ac5790aea14da158c2b507920ac2701c3c30755380620486de9b9316546e4459f8b2a167a159c3ed06260aca1eec59502b90c362d286f286130c341ee830885670a341594de98d6a37a26ffc4290de937f61f68321086137ee2c4815c9bf3032c5fb45b18b0e168437c85b08b3f102421b454f8b3e153c2d64ddb8b0e376a135c62104d537de1fe841f0df611226fac2310c522fd42208b8e9be70ff43704df187ee0ee42234def80da09a26f6c315051a094c1744deb851a03b41764de9833e0eaa38bc7170d8d379e20f8de58df6111a6f1c6fb0dbd37861f8823106b9377e20d8329088537762fc824a97d7106c5f54ddb8dfe1b825fac31f17e91a0e341834c9bb33754176476987e20ce411883570ed20ad26ebc5f9049137563a787728a9316142a44dd3863e08c41578dd1879e0d626e7c2491b9b17f42fc86e28fbf032c3ef4d9787fa1bec6cb4dcb8c522eaa5f5c32917d5372620486e08efb10240af47698efa1da26e3c4d50a82147a6e2c5f50d421fae2e886548e2f1c5c3f54dc384c632223c7c70b0f1d2ebe1c08253174236dc5d74dc1818a02ec0104dbf8bee11d26dec6a917bd36ee1ad87170f7536e63c4874a9b6f187413545b38df216ca5cdc275173536d63dd871706b936ce3a287ba9b63) (q (ReplayFast.packedGroup 6 0x187465a489194a209d45204843942e0a0c514481794e20a0c5204815902a296413a8a44902b09f41418a3c8fa329c413e8a50830f26f413b89ba812317e4165824a8063287401881dd030e024465c8cb118951f2e5fc83db8216043c0004091830e00c41ed86310122331c65d41878062022c033818707b7210c44d803d142d061e2f687db17e20f7c2bb86f6806300c43e5818700c6019c0348065141a283c4f28a1104f6284c3ed84cf1429061e3e5803103de07b400080390132331c1ed87d1141206c40d783a3030d1f4640b8c2d1416283c1408a1287b70b2c1ed47cb807a00c40f781ed141201940d881af07460e7c50b87cb113500f601e89608f9718c40c3c5770af6125c24f8532806300c401c803b007a00fc2be8571097e0f641f1857b142e28844fc8a390d9a0df4286818714611af62f68ce2806305e42be857112e220543e6889101321f4404a8cc713221af425f80310caa0c9c3168cc704da2442018c1ef03e200c235ec5770af6127424d87cb092214d411486bc932307bc0f885d30baa0082448c06712e224443ed80691121244644d8a168d7b1af444dca1904ee28a240ac97111362054031806700d2205c4c88cd502f215dc2bd85351936244413986bc93231f6c0348063136d205644d897102f215dc2bd8099012a00040858991102e125c24f85351936244435e8273102a299a4c8ccc702f20f940f7857707be15ec0f88229197209b4010830b08b214f435e8a1b05021f6c514489b92e2226c04c87cb0452264244dc5f702f215dc2bd806300ce01a44c888170fb62fc429e86bd136e09cc44d89ea936f226c4f648179c42205a4c8c49d1c4a205e5348817149d25c62fc896112e2092a425c84b13d9263e30c866293071274318497185960004031806912e223163ed88c492e30004033884292c30b146ee49118af615c4283857702f214d452b8a5514a627ec28a84eb037e24424adc7a319d5254e2fe8d6092971e8416c875d04b9249e0f781f1045201d4010472998da31422ddc2fb02090bde17b892684b709d403f418786aa13bc4c840ef84461ca43ae825d04b603bc2dd81870e0125266638c0e924f07c40f6891980da042247fca6b04f22972476cc3b11a32f0421948cb82360412462c85911371334449c4cb14fd224651184c91459222603a8d4a90df1dac3cd486d948e0a0c542485d87be15dc37a48598afa15dc2b8857b183213244f9484b93ea09ec4f54843943628a413d8a188fd31fa4527828514b11fa613c827d14d11f660f688bd0afa0f942bb83df0ae215ec18588c701da27b460c8e2f099201d44f947a78dca05da334c61b19690b760e085151afd021601b8d3e806317142e380208003286c3398669006215f42b8800104521f2c25f80850fb613ec50d82dd07ca07bc1ec81f10f4e1164010803d059a224452247a793ea132c53e42dd810a19a472787db13c1021650d8001006208a43e5866903de07c404285f9007a0934663802119422efc2be8571097e212c1918888810b286c0008031010a0b742be857104521f2c25f866907ca0f6416687a70afa15c425f88d08f4f07bc0f880210b8a174c32a42dd85460b741edc03d1c510b7616e89e10cd6278a16ec2a70cda291a047c6170fb1021601886171c8900c604283d907ca0f6c1668001143619a41ef8305011e0b747178b131c42118415387e91ad61d643d38843006238aa421c03f1c4d1fa64fa82db14b1118651e82db13d10b7650d808f07be0f94182846107b20f6c166800105ba173c42c82a7148621bc6818c5285bb000416e87cb83de07c422b803f00410b7650d808f07be0f94182846107b20f6c16680010afa07bc2bb85710af607c425f82dd00421f2c7108843092e1fa452a48439c4215f42bb85710af6304472687e984e61fa23e5c843129d023e1ef83e5060a11841ed80011436277c4ec89d113ae09cc16d845903de07c404788450041023e463808f129d1186042846109962742230c3e5010a15f423083d907b60b340008a1b0ae21f2c25f885d10da224615388d090bb224442e47cb87be0f9418281ef03e200fc66380210baa1f2c3318e2e91230a9c436c4cb13d11f2e4368e25108919c626589f0810b0f641f283db059a000450d857d0ae2275424480850f9612fc710867112b6210e04788ca8ce3388433847cb9c4200fc338ca17054e389a042c66907b20f941ed82cd000217b4720808518e2314a244c3e507be38b2230c3d907ca0f6c16686690afa15c422b85c50ba6390a1edc1f103de30842be8571097e000450d81f103de089c01e8021184228842b8857b1126212c50c827b1452287424f8d5d0a0e289c4fc84eb11350b7622c8a22800319a450d8e4f00020b741ed87db11890f6e50d86691c9e000416e85ed07b6277c2308279194e2762230ca1b03de07c423089d71842395c33689e3099619c44e8446180ae19a42f68a1b07ca0f641178029059a01fc38e8c091ab2277433689e3010a1f2c4ec84cb0c1e31cc4e843db87b6286c230827f07b20f9411782cd03de07c4420894b108625247258c5288c3286c727800105ba19a42be83e507b215dc2b8857b08c20b343f480250bda1324523808518a61f2c448446187b6286c3348e4f00020b742f6857d03de15c40f88c21097e11840f881ef1842089c0f584891296) (ReplayFast.packedGroup 6 0x38ea465c3f31b350e560178d58868300dc6954125824a0e52112c225068119ee364867a918f00dc6ac48c580c235ea45ec3fd1bcd1dd601a8774916301946be48938b1e3662241c4590905224620e87d68f2707ac3c9446387f6057a1b3c36708c50f6e2fd83da90db0ff46ed48598b2a38021cec04b0739205e0f584090dc6193c324857f09c2176a400c41f0e0e33e437947fb8b52310c64f8bc90c321ada3f4c41d1c091f6e6e882ac81b7080c70980da8fb3100c0b2869d06f119f633e820c8f97166c0c0820c8ce30cac2244669860e0c2c0518d9e8973164c10144878ca611321c8c4b3097215fa1c7c39107960e3a231c1210d01118602a8d1687bf302460a8cfa87b7012468642cb893a121a08bc065023e07340da41018a8a26ba045c3550479022603581088047008c4dc808b0112018c1ed40898116045c01880890fd207bc0f8810100421164231410187be08a470a88451432279c16d8a1a81130f942bb83df0af607b4034808900ce019404383050a6a253c49887ca81171fa401881ef03e2022c08082290ff60082080c08b000207b4080808b00021fa451582cb190a12ec3ec81f107ca07bc1ef83050cd211843ff8801004119a601887db14561fa404580010596321425d81f103d6035c15187d90ce219a424b867314f1022e3ed8117006215dc2bd806900ce022c03180650a6a0f7c1f2830503da231c45888bd119a06043e5c7cb141d1f6e01888c88f97283416d89e48ce307c40f580d7054600c433886698bd61f6a2dbc5eb006e16da08bc669022e01a424a87e912911db63b688d6822f045c3348e4f14fa205c26587cb13e9205e03184cb13e91fa6003803900010b2e0f581f10596035a338c67114ed1f6e01b87e88fb328fc5318037102d19a601189b88b6f1dd41aa8d2e88c7288c26589e6822f008c318849f08c6045a244c60f00c21d7463e44638c221f620c3c0370bd6314208bc9c50992272a011c0230912288a011c11700461f440188a2b08b2249c6618859030e19a45108459124e07c40f78021044e1f6c015807f0e3a302463985b708c5061e22c8023124e061c02a805113d5061e1ef84590046249c1f28305143607c40f788590042089c4c881170fa228ac66186150062198c0c34859822e1f445158cc308b2008c4938a1b00620f941ef804f00de0c1442c8091030d216630a8cb4830f19b4523818714f51f6e51e8a53030f00a471a8d58822f045c0188a1b091200040278015002e28ac3e885ed13be009403f871b0eba23140368a550ae629fc31b8611030d12263e88489004a009c3ed8e5313a635744ed47db891200a43ed8a16830f061c2ed47db812228aa244c7db14361f44018848900ae01fc38d875d10b11f6e51587db0fa1061e31b818690b328b42b98a18902f00c451581eb03e2035c15182cb147e17ac3f4c46317fe3142011ca1b0fa2008c244c6170fb1008e01187e9001a003c51587d10bda205c0038a5514ba122426789ea908715dc1ef8c8c80471fa4006800f14561f442f680310046205e31b86110bb618dc006800f030f0f642b881868047094401180070912216402a807f0e361d742b988928fd31f4430a87d9997628aa3e8ce4f14511e9e60484628cd3015450c41878f4e15dc1ef83e30af61a1436686f2822f000403780790062045c3ec83df000201bc1f28075060a19a451540319456061c01889110fd2205c048800100ea00c448888170bf2024400080070fa209341b787e900da005c436828513ea29f42fc83d90ae20f8c2bd84cf10862a12436c03112221fa440b8091000201b42fc80070fa209341b7801707b215c41f1857b14ca27b42678a6b108718dc63f8c74902f205c5348283147d205e142827f14891f46538828514c100c640b80310fa202444dc800100e201cc03587db11fe210c2678a6504f22952421c9ed04f227aa40bc7d10122000401883e507be07b465d86150c2e184403b83071195024602180908fa300c465882f79c46293c51f8275137d061e51581870bda32cc2bb83df1375061e515818700620bdc3e885f9058a387440b88431392271c35f89cc908728a413e8a18902f28ac3e882f712c2001c4de47d1806221b217bc03105ee205c4e042f78bf22584162804704920f641f183790d9a29d20c3c0310afa15c40c388430bf225841628043009612fc66c87d105ee22423e8c7d1138122464218961000e061c3ea8a73099a27ba421c187006227040188187108632c440b4843912227020c3c0310aee0f7c0c38971102a210a4ddc7db0ded25c61ec85710bf20b1470e8d010dbd061e2bb83df030e20562f687db19661bda0c3c971058e20540038961006226ec0c34971902a001c4b08031138621b60c38971139e274443649cf939219ac4e549c3938620540038961006215f41f283df0ae217b43ed86310c5a126430b84bf021a0c3c1968441139e293413a8a5e938720540038961006207ac0f880dd137639540c349bb80da045240ac1ef03e220544e18961058a30844dd8cd90caa18dc51689d18cd628a24e1c815006207c40f689c30c6218b424c85c9198e26ec32a8327058e042408a49c38062061c4dec7d51cb5205601885ed0bf2210a0c3c815030e27224ddc57d0ae2031c25f49b78d6a0ec2421c843137125c630e82f91969244601889b89137)))) (q (q (ReplayFast.packedGroup 6 0x33463478cd0941715140c083a597fe1f2a1c4c7470f0a1e3410482e1071107f6649824703f90bc61d282f082bf057c35045d18ba2282a700c4151c011d4e040875318a128462c782028ba3174450840cf819e056e0ad81fc9a0f10346834e3583a2086a719c5f314cd019666380649c6304ec4ca4c1983da3062717c5a51bfd38b61188629171d38ae4ca89070a86265a66fc41519bd386e2cf814f1c36065a714c1e703d2245a70ec59302b638724fcc40513f134be0bf8d2e828304e40a04c85848e3212713cd8b1bae1b72712c0af17ed2c3e1188b0e9c471a1c1ac4e2187d60d6a70fc6050c1219d270ec0d103fd386e70980fc9c330b1c1984e15866e35da700c74b0f12298a6f4c28d07e21c22531c33914c5379e3bd835a9bbb167c709817486a71d9c3848353055d376e4ab89b912cd121e20384869bb327b44654dd18672103467d8e19071536e620383e6815702ac5d24da39a02261a668c3f319a234026cfcbe10ca61b9435889c1187103fe00d801501fd366e35485410d85366632586511385295621581ed17ca1b843258a54942b151450a4d938d6a318a6beccc50db9301e5728c07192135ee09583569ae30ce41ac4d6b8672386a6b2c0a905a5336619c8cd8828305044964cd1828e33426b0c6431ab31a1c3714c1997ca306252fc42514bd1a2e345868d0b79352e68089769a9315046d24b8188462e021a8c351055934fe4dc892e9a5f10543c287470712082412880df060934ae5fc8740985f0bec1984301860230ba692c545038d345e6218c9f0872263a39cc7390f01343e09981430e1934361a483e685df17cc12642eb85de0f341754c0d981a15e46204d0797be38642174d0187e6160c0a381f899f7103421949b9882a26e267cc26b1b6e1bda671c04b1a49337e0c5859b071a36e41064cd9885e2f641ac4cd197f60d6a663c00b00260252662c2d3059e010c69e4cc38036003406c4aa388062a8c2234cbb877222f2659c3ed055d271632f89c4960b05fc5824cad800e05c23c7c4030f1e1b8a655cc451735326e1bc804706ed3236201869d0b1a1b8a642c58b098a15e42864c7f921a151c4d645cb8b9618b263ec29d017e02b22e8c18502fe251a2e4c5d10b921ada639c54b09b630362338c0c860f08ac114830697370dd45cd824a98e3136c2a5858b08ce1412636c1a703420082629cc5300e20c12629c30b060a18746504c4b8df6107c60fc32f08912a362c58c1e95172a54546827715152a8e5518858985f02a46b24c2d8a8e26d2159c2b3181d30662c8844d0c922952608c6a91b25303e1f68434929f09444a74bff8e962fe639b81c697370dd42fe837893770d0c4dd4b8b851a2d32504c12b0b3d1e3e1bb85f91411095e12c82570f1d2e062d381ab043d2d3632e89fa967b1aa426a85410316147a590ca8f164609f45a44aa98c223962551c3710b3d2a765ee8432950f19945a64a838d52135433ec59b0cf929ee2c18a7a94ff16542cf83710dc529de53b8b8b17362aa253bca7704fa0a0c5c044ed8d8213b43624a7d8b060fbc53dc13b03f129e60cd8dc294df0f841b282ce94ab327c62185a90c3229524e7c3ff139e0b3c2b8836f0dc50d7e1ff835f14dd29de54e8277154529d620e844694e70ffc34d86510db929c61a183a694df0af41f34a6b843601ac10e4a6996422b0c1728b3c94cf18b463086130de1019603281b494cb019c650486f885221ba531c17f0719271e2c789c694c30d1408f837494bf1ad437b4a5d87de0fb448e4a59815e07da52bc58303f125261ff894906e9280e3308c3090df198432f8a02856721bc1594a5597ae05da529c69d13a109c621585a904e10a5614a865905d9294635189c8949f075410d4a4d833a120429c4a4b8f3610ba523c29b07cd06560ca8d0693f303544fc4a458856037c6174a4382f2318a520cbc104190b9e3c28bc704a60b9a506c1ef068a2f3207ec0fd14190b9e6d183cf05cd28fe48f8253123528f610e80a3020528b605784c2945701c41364a238b522f220aac15502ce0082510c59d187927662c589d89437104446887ca94332f04107436387fe0f841b182cc84e309c40368c2e942f16fc6684a15830a071a509c3e70536198a508c915031623ea507c3e107ae0dda506c0fb0041282e48489a1030224f21a3c3470d0928261bb8379008e092a503c86310ce176a502c3450041280e1ff8bcd17ca0d1c2ed49718b16119c4b8850493f730ec20b8dd893f3164c102409181220df24e1c6b3138527d625684af054127ce5f28d0f07cd27c6208840d127927be0218d3093d7103c4f549ed97ba0f124f5c40d12f927a61a383e693cf0f9c5f2829b0bb5273e1ff89ce93cb234461e410384360874035810293c72f0421749e187fe0d7c6a449df808a11da4eec01903691cee39d87c493b7019c13449d988ce12f24ebc0a9054127562ce820e93a7090416849d188ce155c28549cf859e27361af83e69397195c4e4c5a908561bda4e3c16b0409271633085da93871abc2ed49c1853619024dfc59b041d26f632f86409377108c1f348938802224a4dcc18b1323166c10649718af212f24a7c65705d125261f082d492630d8c16a4927880210da488c27f19bd1fee0198d708fd31fa43fd45e9883a19c2045c5e9011523fe2128de891af166c70f48cd804e) (q (ReplayFast.packedGroup 6 0xc2e14b8327061520be2138d8e85bf037c16f481f949e29d2406c5a90de11d4e35186fb0b99175e20c85d68e0f2cc45bb82e515990b7e16f8a688de31bec38346b787ea29ea2ebc3b31aa9174e54d8b1e824b04941f345cd883e1bc2222c3f70889003e2d8800e8b8b10446fe45938b2219522c0c6fb090d13d61fd844288b703e461a44578766111a224c139038d0f462c1868f17a509be1e1826d84620c745c3401f9a0236cc27a401781da27ea007c01f105e003c44786fb1b9209b4406400f803e20bc00785d30b9a17142eb83ed002e2032136c5d30b8a1f7c6d38654801f203400f882f001e1f7c2e985c51b4e19540a4c6fb1b91003e447800f10fe007c4178bd70b2a057440f85a5115e286c723400f901a007c41785d30b9a17142eb800f002f369c503400f911e0f443ca880d003e20bc2e985c505462f5c204800f1b9237e432a400f8b2e0d3c00785c50546093c3a3888f003e20bc0f585cd002e16a437485a50dce20fc4578e71082208341078e7710ee05e406f88870fc2329c42b875304de2fd200fc01f111e09b400f888f078a007c44783ef0292116c22b87970e7e07e40fb8581015e12fc45043d1878a09b61918856803f0f4435b844910ee164c0f9801f0b8a17340a488570c5a0c643148af4803f17142e68877003e005c007816f03ae215c126826d0c5a0c6453b43d18d6e110421e8311089221dc2c9887f07e607cc0f381490ba617342e283d08d6f1bec35b47538b8a173442b862d1c591ade2e285cd0ba6027418883fd089221dc2c9887f07e607cc0f3814907a3007c0078663101a19741958857049a219c118828d14922bc41e8816f1b02221a04ec6fb0139112637d841b0d6e0ff422446b7865220322c9c85709de07cc00f800f101a32ec0b885930766221c35b887704a6173400b8ca102922b8a35bc01f002e0ca420d86b701f2085c6b781b48d6f173400b8ca1110e229c40f85470292007c41f81af02fe2b6c56e8adf04f609e42ad8ae1093e2a222c9c3f70292173400b8593110e328457982531bbe21da2c9c3f7001e0d0c5cd8bfd114113be37d8c4688bb164c065820483ab36c436341498292207c0958a09105e2ea409c81d510fd11161d9844488b310ac70241d588ae117434e858d0a190526406814903aa06ec22c845716862d14547803500ae01f438e8c090ea6177c5a441d5812622620a4c8990b9a052443f8017076a328444388571cea077400785d708ae15442ab88af0d6e229c3548b3115322d5413a84ef163a254c5bd41499cea07740ea81bb0b8a116400b800f0bae0d3c44c8557114e1a843478149152e2d7c5808857049a351c58d8b7b04ea32e45974e7786721aa466f4bfd88b6115c32980cd17f939d644c85cd0b8a116422b880d012618b42524bd783d616545eb4ba9914e04ec40f4a9b953609d45994281850209cc5d44d6f883a35ba628c5e518a139ce2d2857e9ce31d1c61d8e478b5220fa3dcc7410f7213ca3a9c5cd0b8a18b21ccc5e50ea50e4e1cc83928b7f16fc7234e6f80ce336a6d0c05100fd1ca602b80290e51351e0298d4698bf1a746d045138a262bf428b8b608a2714542898b028b5b047462f45858b0a16b2736c83b01da21ca735c62912bd39a601b84649ccf0db46704e6583ba026208bc3810a22045a1b6c04706d909861118677070e16f43b0826099cf05a41d84cb799ce32da731c02500fd14a6294848498a30aa46284e618be60b1412447f18fe21432586ca8b050609f45864e5f827634ac53d4e5d87920bb25c5c0ed1715273621089cc979b168c20e821a942705fc5ff8c3c8ea70aa413f875293df0ffc5e68a1284b700a412d42c3858627ba3abc60f0ead36466c8866294230fec508456f8af215bc2824e5b8b161412656c013195939661fe86dc8dfb0ff437e4da186860ed46d04e57884e16a461a821b031e03f2320c6490c81394e32786990dc5393e1f584329c9b1bec61f4b4d81da2d32721c06d18512cf62cd8b3c94a7059452949bd882a390a2f4c29f1379022e019808a87f30fe42f44d7987ca008c32183d905a5342e0198d0a902f09f46bc46698b2a205a1e8c41307a10c1e18386688fb70fc43ed40ef80b203ba5d7c2d9175d374e1f88dd299ef017c67b42d780d60b5a397c44f0e5d34161f78d049c970fd40fd4d05953a07ea094c1510251326e20887ca990f01c464347e788221f9a4efc4bb13bd2fa620186e297431a1c64d4123824605c2167c227059d2a9e2ca86e2938f10044e344df89be2a9a4ddc1ed13752e3e1f781fa859f08ac167412989c604a253fc40314fd29be1ff8a6e9707100c70686e2897b164425e4aab82e22e6a063c0c700410e9e1a18425074d2a9e1a28be882530d1409449e787fe279a4efc5f713bd28662088a18939b270c37b436986d22732552c3431a092a7e5538a9f04ee0a0c5524a9f953e09f45c14aa7971e2e8413a8aaa9543392c550827705062a9a550caa104fa2e12725cb93155a09d45d44a0597ca28141f342df85be0b6c59644b9819612e2722c40d0715277600889dc8713105c0f483889c87166c0c58210983310ac60c4671883e19c21d2c1390302151420b83a49c832c446c28b488ce30fe43384aef84620c7c5774b8d84620c7c5c64e3f8b1a30e436f4e3b8a8e071c39987350f0a1cfc1c683c714f5) (ReplayFast.packedGroup 6 0x2dd41a986d916f903fe0af87f70772201c1f780d903ce08a42058429085610943ff80ff100a10d43ca82e507071be440442e588162ccc51d8acf05c20b943c68b7907061bb45bf43b987fa107c37d8a3917c9057e53b841f10120ee43fc880717ee102453b8015003a1be42a18429084a209c0af87ff1c3220140d787f506362c1241ac3391c41209e6e48a7a887708a45d38bb115ae2c24172883502fe21a20afc5c70bb237ec0af40dd8b421bd206cc00d00360c4421d80dd15060362410c3ef138510ee1158227062210ec06e8407059910ee115822707fa0b34000410788562a4419386eb0876102c1888da70b62208454a886b020e20da410c827020e208254ac3ef086a1e543a38873187620ea548c327002a006c2158108951711045994a4b8c520bda4f9c5450d521b0a221c1ed088527660c58a4a909705fc2bd47d18a8a27ca2bdc5471cbd150e37c88588a6b0ad426144bd8d8636c41e2444388562f921dcc42b14ed07fe2ca81fe85ef10cc6d886c481bb201c19087fc8003107c114800d04560054116801b07fa29dc1f3802300022a2c32180dd10da1f446468a9105ee110c08583b3060a12f41dc8098897b0054000810b0046190c2be85770af607b4114801d097a024c248849b035e14d451385431cda212a17bc229044e0bdc42947d194ee003400d8015045608b41fe83e7000203742b880230c861b8c2be85cf0b8e176435087d113b22b2a3e8c22b045a0ff43e883e69523173c2e3862c84f72e1413d8b92951f173c2e38229044e18b462a4a8b801a005400d81eb01ae0002541c653080e0b3a377c5d50b9e1bcc54186ee95132c345458b2904ea2c5a541c4290cc527ce2cd818113e529ee006801b01ae121c6614a7783d610245f24a75884a2f9250cc41909e9224650c83c48dfb176c61544478d3a2f0a179c41d0b4629ac5e6889103da0ff443686ff0dfa111c179812494d3062c35484151795292e2a08a8291a32344106437986860ed41bc4641853e190210bc42701f2085a524cbc1187528261898c5c940b05dc37949fd81e2003a4fdc6b10d5a06da43fc29710fd0c2e14b830b064e21fe1828be310fe0b32282c5091c9214124f9c41113cf2ffc10649cd8b42161c37981770de90b261f78a9d14f5007e2c18147003d0af615e82c907cd15ce13c85728faf00ac02a8e368083028c020800e8437161c2d18409086e360c70987d70436028c00741778c321b8431b81768aab15542d949c587862cd24e1c13913da07da275c5eb09d639a24d6c191033602f24adc04513be11dc2fd86e2801f003c5e248b3801e2732457c00f1cad229e00789e69143003c5c14899801e2812437c00f1c7d055600781549067003c6cc4817801e367a400c00f18d9065600781948f8f003c70d476d801e271207ec00f01f919a6007886e8c67003c4f945db801e270a183c00f060d161600789fc8a53003c33444df801e200225ac00f1c21058e0078162890b003c7064157801e055a241c00f1b810b5e00782d685eb003c64042db801e31d210cc00f1871079600787c682ef003c0bb41b7801e176a010c00f004104a602a881704b503be3b88a4a805b305c25784b50aea35cc1518d5f19c604a427f8483036e074c26f8c21009e019c0348063164a2ac45738afd04322b14111802d023a028405b872301de1c0416d82e1169a20ca0dbc1290906305c25986311142357c60b84af096a338c29484df184201bc17a41298af2305c6af8ce3090a04a40f2816506de3382094c5ff036e32fc5ab84851522161460b84b511fa22cc094811b022a3324592458583862b9c1b68b44836f121460b84af1abe338c2ff81b706da05646108b45182e12d42be8d2700de2c8417ac115119106de24285751abe305c2c284b50afa15e40258d7319c633841b781e5036e349c590895e836f2a4417a81b711f912160078c17095e15e46af8ce3009617fc11388ae8907305c25784b30af2357c671848303a6137c610806916b6199c5ae86310c65120e0078d5f09fa305c25684af096612d42be85750af235cc671804b0bfe089c31882f50906349c294834709be176c610861b00de12146338a94890b121413e8b6d0cce2daa242cb2d099a2b0217aca9116b20a1413e8b37168a2c946a789e100da01c417a8219158a04543b6412984a2305c25785790096357c67185ff12b604a44538cbf168a35744a98ce08253089c44c800f0132008426f8129090a18c45ac495b801e09442578579044e189445388af9132026401084df025207442428b44914f2c844a98e66913301a45a2844b1ccd18ce3198c17095e12cc25a8d731abe338c0e984ff09be3084027806900c62264450cb590cde2d6a44cc223054611443148aff15922bac55a811d005a02846a24633982e12bc2598d5f19c618cc0e984df1842019c595866f165118ce60b84ad1abe338c2ff88990c160db43194899801e089c670844b0d2e176c63a8619173e2ca2447c0691a05221e4ad8d2c8f47344c1d5826887bf047c0e6803b07bd0dd61ca87a31cc5096e02a825a8137044404d42b19bd21e5a063c3e107ae0dd2061c231056102f600780bd018d02e600780c30171150e48089650a86259a43fc00f0bf227f2398c00b0e6121de4d785411359219e1da8d3a90af0fac6d7483f87de33ea0cbc0f9032d))) (q (ReplayFast.packedGroup 6 0x9e111804b163a00b45b78277007e2a64576802701172dec0458759075e096a013c02d16de009c2fd84fd08ea12345b0809782520b0a01fcaed0066009c2398b3f007e126c38f8cff03ba074c04c809b10922dec5668b03009e2adc04580a10b59012e2398b3f009617fc1258a35049a27844b08b73005a2dbc5bf86650dd62dda013c02d16de2d9c5a880d7005a2dbc2398b3f013e2d845a8814b16ce025c54c8aed004e28cc51b85e105060e7c5988055098e342c38e871b02f230543ae81df047a097c1a78381077a11045bf439f805a2dbc2398b3f013e2d8403a82218faa06fe3358b76829718143008b3116ee01d43ea409f96a200b45b78aed16ce025c54c8473167e027c06bcb1d0096254c247409f80ae180c23c81c3004e28cc51b85e10506020438e871b16fe305462b8441047a11f4674834f0a26342c598839f0775025e5b38473167e00b45b78aed007e112c58e85e1012e2d843018b5116fe127422087ad0f5e1ec43968c1506fe1d842f8809f1606074467783c116620e0413b8ca4813f00cc110811d00be06fc28a8ce519ee0e0404f83c10776024c1a7823f02960a8c05881f301ae2ada2f8cb6708962c7404b8b6108e62cfc0168b6f16a212743d7837f0f5a1cb45bf84410d7e2dec2fd8aed006600fc69a84751606144c29c84e7023a017c0df8ce5134625740a6827710d512760168b6f0c0600fc2398b3f19d22c0c6908499821e0b0a04bc473167e00fc2488069012e223c087861b159a13345bb444b805a2dbc5b38b510896123e35f8b7a88e700b41ef42ef8d9a2dfa16ec9e316fd046e181889a805b2bb40168b3f02362d8424782cb1532009c6ad8b3100c209e458e804b183a357c03984e7160606f408e88cd0e3a1cb467a82ee8237046c161c4cb15990b066518b50805b32f408d802d15320aee56682cb16c217c424e8c4f099e2dda03bc66716e500b608d802d159a132c502402d82362b340168b0300e606e2016caed16ce070c08d807902f2077c03c802d163a0aa4598807704ea123c47e42a9959a01d40dcc4cb16c100b6003807916ce0b0c01685390a26045445a402d8586258423c848f08e6357c0168ba482372bb408d806b00c601bc0368b0315322d8459881bd004e32f45b389d903721eac3ab411b823632f45b3411b946a0aa458e8c1d16c234a4598804b15da260c54c80270386046c59f82c31a620bbc55b82a305820adc0dc871d0e361c9462b87570a2613245bb80b705f6027c0848213113106e602a807c82370aa458e8983153228d46948b3104f22bb40e1802700aa0b746bf8b030a22020438d875d0ae62ddc13c805501021c6c3ae8ca50702231416c81b9042a084c589831100961d7446282d91a620bbc1ff811b0fa628f46b2411b87fe046c07882bb11310e666548b7a85532bb435e8b310552332459f83990932347c54c449984fe23221ccc48f16c2132427d8b768553332459f8617045200cc1548b671a4612742478a9902362d840e1805709920e643fd8b7716e62dec31b821913bd0aa659f8499199e2a6408d827f1982356c5b98b610bca0aa439446bd8fae2d842478be716ee199c35e8b728faf018459f860f153209d43eb810d04b6132455b871d16ee305417d8b1304762dca502cc1d16c11f5e0948b6f0fae123c5b0812916de17c44fec4c918c22dda3ebc12916de018459f860f153209d4464460f80c6043c68c42738cde2dca094c0df00c228cc51b8273153219ac094427380c22cfc087866b16ee0bec0308b3f16a2335c5bf406184e62a640308b6100d219cc2878b6e84e7183c5aa85eb04e61f5a307c3df00c2021665f8b6080c301840428a9880c300a41ef860f00c209cc2648b7704b6184438e871b182a1d74628825d16e60b6465a49e38d9a2dea042c08507bf19cc5b7408584e6132c5668063010a2adc6a0810b0f42231c68c8b54810b09cc2648b77010a2d5424e867316de18441398085192a2d5208bc60f00c20f7c3af87ad04be045c3ab49d980d601bc28949c18b1a27024e6c409154d27062f785ed0db514ee0158cb6836b00ac29d400b8016001c0da430b83de120c6bc426388420a5c1828263080e0c2c24181ef1a190c2e2038421052e35e4613830a908316944204911866a0c8459a486b87d63742412c3eb10490ace18982b285cf104c17344478a9a111a434c41513b1216e1f58a1a87a3051c1e84845862a2e2a420c19f1b2515ce02a8572843729dc10d48378806317a413c5911ca5193632689c086a70fc41a942578446095a40bc817090d20962068cd88567103c15942e7862e0b9a404c3eb1a0d201e1f58d6a900b00bc4884803882a298a3ffc40714a91ff62d28c310c8227ea3fcc5a513f61bca3fbc5a50feb0ff420f86d98df628143784543992e27f461a440b8df227320afc22b045a057a167c40b045608b4188815f880e0b3c321802302be0f9a205c3110002216c19188408707167446842e587da0fbc412415f8856057c5478229002a006c21486eb02120b9416f884485cb2a3c1dc8ac3108e0c6c422415f951e0ee45a08847063610a442240ff8822278c4dc40d982be0ee406c880701fe0b942218407070630d46218c2f16810b963fb83ef03ce08ac11682270ff2104421a8797070629ec58f8ab9147628e41f3840708061ff440182a50556) (q (ReplayFast.packedGroup 6 0x12c5b7866b0cde2ddc5b98b7f088200ac38e871b182a1d7401b8045065900ae013803516aa2a64015802d00fd00d601f802916de09cc01e8b1d006a2ddc3f68b3100522dbc0138b55005a00441778b7b0d7e16dc5b38aed092a2d842658117159a043c64c85ba806b00a43358b6e805b00a43148b6e802300a45b7802716aa00b454c802b006a004201bc02916de009c5aa82a3058a2c741418186802300b454c802916de28d43af8039167e00dc13e828316a22cc458e816916c213245bb808b008a00440038db71a9a359c1c9404b80aa014c5988527160501160148b6f05b20be42308b30806f1c740148b6f006e2d840df802716aa00b454c802b17ce368456640378e3a009c5aa802d153200ac02b807e805b00a45b78c49005a2cc4014804516dd00b60168b1d006e2dcc01e803f967e00e601483de806f00a43378b6e805b00a45b7827300522dbc13b802d16c201a416e802716aa00a45b786bf0b6e2d9c66e8aec806b30242ef402d80c22cfc0148b6f04ee1264464402980522cc40168a99006a2c740308b3f006e2bb401d8b5103ae1f34566803919b601a40dc403980522cc401a8b1d00c22cfc0168a99006e2bb401d8b5103ae1f345668497037100de5a88029166200d458e8061167e00b454c802716aa00dc5b384eb0f42315c318849716c2132c3ab8acd0a22144c2648063021e07445bb8d21198e01940d882fb00120e6c10a8102806f00b466a8a98806b355c3088b77005a2a6468d803e805b00a4598802716aa00dc016803515da00e46b68b1c807301542f58275110d00d6016803716a200a45988d5d163a334c0138b5516f632bc3d4872104b500b601b8b5100522cc402a802716aa00b45b985e300be2cfc01c804b1aba171c2f78b1d16f609d42748caf036a0d043d081c105561d745818ab7008200d202fc03716a200a45988055004e2d5413c8061110e2c746ae8aec80972ddc0168b730c6a009c5aa85e300522cc4304803716a201540158223089e28cc51b80391aba2c7413a804b16f613a465781b506821e843d481c10eba1c0c387825d04be19e411e82e31bd21e1c5e5404b80522cc45a880391aba2c7413a802d16e6009c5aa85e300aa172c1b886a109ce140429d81bb078611046f9403980522cc401b802716aa00b45b985e315da34b402a802b038600e2016c03716a200a45988055004e2d54015802d04ea09e458e8b3f1aba3984576836f03862dec3ba80398f521c8403e402d96ee00dc5a88029166201540138b55005a2c746ae8aed110e33ac2f3871b16f61d741b785731cc22cfa016cb7700522cc402a802716aa018459f860900560dd46a88ab7159a0b1c086802d12960cba01bcb67006e2ddc01c862f007f13245b040398bda01da01bcb6700522cc401b8b1d04ea009c5aa861118c218c42e088c709261e842448b60806f2d9c2f9862f16c217cc4fe403596622ddc3838d52805b009c4638b5480532d440168a9919462c0c029802716aa00dc0148aed006a01f438e8c090eea0e6201bc02d153200a457681bd16a2328c581402d804e2d540148aed006a28d46998b1d006e2adc0168acd014200fc59f87ed16ee00e405b82ab16e6023c24b84cf16c100fe5668ab7004e2d541538e3900731c9c3d28394806f009c5aa8a351a662c742f580671852185c5328421070200a45768039007e332427d82fd02160c1c68e87f3012a2d8424f819116ce2c0c02f8036807f2b3401c8067058200fc2878b60807f2c0c02c802716aa28d46998b1d0bd6185c532838100ce00a45768479006e2d9c24f8e6516a100de289872e805300a47218889007d00a65a88029153239bc24b8b61058600b666484fb167e19b45bb4029804e2d545a88d5d163a17ac01b8ca31606014c0148acd19922cfc13f8e368053009c5aa85eb006e00a459f827f1b421e9c38e402985f22ddc3338cb116e5009e0148a99005a2dbc0138ccf1661009e0168b6f00522a640138b3f0c1e0aea013c027005a2dbc030806c805b012c5b082c3005a2c740148a990ce62cfc0948b31008b1fb40df402d804e00b41b98b7a805b00b40148a9909360112025c02915320b2c248802d16dd00a6013804b16de00a4036cb1d1aba2d42014c04b16de02140258b6f005209fc13a8b3f166233241614029804e012c5b78c9d16ce015c014806d166201d458181c101021c7438d8c1518ae33a43038b77058633241818b3f162631445b9407580da2cc402582c116dd01b60258b6f09961f5c566404b80ea2cc40258b6109962b340368221189101d6016809708d22d44013807506da2c7203ac09700ea1c6c3ae846105b21c7460a8b5104fa01e403080290f9204a459f82a30cde2dfc5b98441097604541984097805a009c1ed8b7b0d7e2d9c27f848d1ad22d8404b8b1c80eb026412d8b1c809701d40254099804e17fc1b68b50809706fc016848d16ce009c0258503091d022e14287d5167d012e016848d16ce123c3118027009228d42fd83db0cde2dcc2c28c1b096619fc2d28c0a805b009c3058b7b005a011635f8b66805b009c02484ff1b7e09ca013cb51004e2cc42398b3f005a2dbc110806d055100fe0dc8acc804f00b45b78aed0446012c58e8277007e2a640458027008a2adc111804b163a00b45b78277007e2a6402a8e630e3a305411d82ef16e5) (ReplayFast.packedGroup 6 0x16c416086fb111a0fbc033885f0f2a1e5c3a3873f05de2294680887d05f6227c014864f00ee30ec43a42fb89c20d1a177c5b1112e31c444f402d8b620b0437d888d0476100c203887d10ca00b441e85c50f2e227c39f8d01114a31c444b402d8b62100c43e82c10dae1bec4468067047607cc17788a509b6097c0bc81ab0332221440e8505081a393c09c802c85df16c416086fb111a101c4328321080621f41ea86eb00ce08ec2c182e51bb2221440e819f170213ec1d842d785821bac11d85b10df622341f785a50c6e197c43a840f18b61e543cb87470f6e30ec41e81ed05ae0bbc36b84031c2e21f426d88a50b061a3c14142ef847616c4371858d059d0b5e2d8823b05821bec446865f10ea0fbc62d87950e8e30ec41e81ed081e1bac2d286cf1c2e136c167c8a50592381440e42c18b62019c2d286f3083e223464f883d085221d4114c59d01da0c6c44840678b621ad444286a3058205e4033887d0b4a0b944528229111a2f7c3c48799055320fc11d4067858214ac29785a50b62100c03382cf114a163464682790bea0aa406e883d0c7207b42bf40678b62100c35686b10b4a08ec1f783f5111a219408b841f0df615c45398067114e1b74537832b10150b3e2d88403058214c429586b105ae037403082cf05bb00a444f42d7858205e42d886b5110a169411d82d70de2223420682dd107a0664164881c85bb10341c142d78b621b9431b82dc859f113c22885f70bda2edc5d986bf17690b062d886b5110a0b0445282cf05ca21f420182d704f10b9611d858307e60ce434781471b760a0a171c33919a10b76226889e859f16c416782d78b22227a167c5b10b4a1bc444682c1114a1ad444286b10d460b3c06e823b0b6220fc3cb873f1a0221f415d809a859f16c411d883f0f2e1cfc680887d08060b3c34386e30c92227a167c5b105971e6438886c1058718a442a42c18b6216942c684db0d62326441e82a904f21b941ec8e170072037436d82bb8c9e227a154c5b10b4a1a8c35a88850452223411d83ef10be1e543a3840d0b1a167461d8c3d041e21d440e80df0852111c43e886b04a2227c187810907ae209a153c03918e1097e4e484db0b521fbc12f8536850b197420b8dea850708ec2278455028e13da102c13917a9032620280c90409087e2d38065043d0a065ec883484ff09d4316427b833a2fdc068c0bf01a2003213cc6e501b109d62f785ed139909ce233856f097d041e215810684c7152c44b425f8a7a152c5f3423b8b6208ec416425d849a30d211dc23b0b62227a11dcdf90475093607a80f1001908ee2d8880a845b021464c422b8ca62f842818d368453163409442278b52052a110c2a706ad0126204859512b607fc02483db08ee17dc4e6421982f23262101c253071d010664c8bf70b3e010461a418788aa11440c341e586562efa0f0c5870dfe16ba0eec69d17c1061e0c387be83a7190c34389cc83a30fbc67988ca838710a406b41c1830a202200fc68f003d06fe22784550b0604ec3dc8a7c837b0d0c1da88fe80030c9c00041b78b36326c2a2874b0f8206da0dcc09303c106de22a8451030214720dac42907aa0f5c1d886e5061d06c6140827a835f01dc05b407580ea087a048cc8d0d3a02420cac3230789061e22984550eed05de1f5813902df2a740fb414b883e0ff42c8814a82c71014101415f88520c9c5f941579b4e37e42df8dc880030004131415580020c2a0a5c0010db104a600087f4822f00043fb410b80021fe2084c0010ff9041e00085428083000402040ff80021bf207ec0011359037600089fa81b300040bb40d78002102a05cc001017102f600080bc801f000400740b7800222ca04fc001115d026e00088a08133000443740978002055204ac0011065023e000881681170004400408580020652040c0010f8d01de000876c80eb000407e406d8002176a034c0010a51019e00084de80cb000425a40638002058a030c0010909017e000815680af0004241404580020b5a01cc0010431008600081e4803b00040db400d80420006000800d151d005633b86908003003400a884702be000200ac01d002a1be4429401d86420b3a00acb41001b0ee400685cf0b8e211c44586f90c5a00e2006c00d00ae007400a401b987a2f045de401581b217542e7822b002a08b400d881b1076017c331810910e639b432e884513ee2b64022886280bf167420880d90baa173c2e382290bb208b41938429140e0fb450d88d1115605e40bf89b71105007606c85d50b9e171c2d086f90dde007433186ed064e29dc31682e500722044418882314361044164884f0a92213200ec6f9062200d41e287950e8e00744098c3b101d00764218c8f14ea1be400a801d035e006c01a8109078210ea006c0d90baa173c221800d1b22323a006c4430806015c006801d081205bc215822b045a07b46dc83e901b20c442ea85cf0b8e1764415881b140e21ec4e1813908b6110c2ea85cf044e198c4398c430cba1b5457c82ab15e1015e2d8885301b2173c2e38229044e18b454480931129012e61d8b4d0e8e0f246ba4045820e36e201fc3eb01fd00f62c986de807308a41138b1f16e209dc599403787fe2a9201ac42901b900b63cc853f17f100ae2138db8805316443714027823a0164380401196a200d454c80290022009c2518039167e))))) (q (q (q (ReplayFast.packedGroup 6 0x192c328866901ba30c21c9c1ad034a0e4a21dc6e50875112e0328c98888b185429c44438b22026a21dc64d01b91076349840b80ee04221f4c6b50759067629b8533033a33f21f0c47101a61302015c29700550f7e23684a487270e4c060800c81070a5c04143db8dee36e430e8c6487b301e40e543d38cd20c1a1e4c1ad034a00321dcc4fb073d0ebe1f08930873f0d0c1d84393872600321cdc3651b710e661e0837a80eb109c03a439588de396a1c9c2f501590e3e2708684803300642718d8886eb06741ba4383869236e21bfc55114990dd60c9800c85cb094c31482e486cf031c6d4837a869b0d9c1a689cd0b861faa1a8cc2d12290d1e4f68a7c86831d1c1f58d7486631d9c1f5840f051a0d446f4432f8bfa0b52195c135043a086434484d70d4a19ea0c6c18d062f0dfc002430b8cba322a181c6510c96007217ec5d115f5033e04f8405019d0bce11d838a85df387404f42e5964636345a442dd8b3a2792013c21b0ea1000e001802684c3000c13042c180061a2a12bc0031a1d08ee0018256800b000c002421d80061c3210dc0030e01086600185bc842b000c385421380061c120f0c6871bc1070e21581ed07fa203437d87e90602333464f415b8c521c5c6f040d79c0230f2035c4030c861b340ad40358ab22da200dc01b118223dc2c381c311ca10ac03586f901ae086c45a87ff080622e446988dd064237642c1803511e5070e2d1841d07fa1bfc179881f03c106fe1e183ac837318644c789ef0686172200dc01b0df223da0dbca490869006e00d848711dd008612183768037006c204802111ca234c47b86f90386372446c86431c4a0aca01ac5a10b56154c474401b8b3a008447284111172234c1908dfd0f2e23bc39f81b711b223dc37c81c3006a100c32f866111ba3404479803904c6238400d8555116906de42288d28043008447b415b86fa08bc659406b804223942d48bc911c230d464c8215042601ac0ad88f680d70854109806b02b716cc37c8a4f16a501ae109806b031e093407c815b0f2a2f1c06f8989036e0c5c4b341b78cba0bac129896682b720fc67d83e902b6035c497415b8172056a016c61f0059061e2d284db0b1a1b6c370869907a60f640858e170de9046e2ab81b880df163401c86da805b302c245806f0fdd000e2d88003114a00b445685410b62046c44686fb083e08ec00188a50b0600b4456844f08aa061c43e880b1be2207409d84f30f6a1eec3de874505ba1adc44288650656111208dc23b0b62000c4528583005a22b4227845507de046c41e84110a8206dc434881d110a10940c3887d08060d0c1da81bf0e7a1ed40fc84f102561a1c1bc41bf8b36115422887470f7a08346c3851a830f08ec22a801e823716c400188a5047600b44568541037e20741f7858303ce113c22a84510b320b0439e87b51a0207e4278887d02561a1c2018379110a1aa464c8011030e122c5124003800616c42c686870252223410c883d023622142d4842b0b6200b4456845508a2326410e8bc902f220742a282e50f8a166428e42e584760fbc2d8879d0866103c43a80f91015046e2d8858d00061a1c094811b11190b76354845508a215140c28520843316c42c680030d0e04a4446802d115a08ec20882190506221210cc5b1005a22b42c680030d0e04a444681b7103a086441b887c858706d441342198b62163400186870252223411d83f3043205e42128411005a22b42cd84330f2a1e6c3a387651876083c43a880b01be00044328321113e098c16181b50dc6209c324806d0fc20b5e1d882cb869601da161c5b104a22154154c62904620a1a131c58d0dbe1b6c1ea864f0c9201b407f8c8300ed08662d8802d115a1044131412987fa378a001c5b10b1a00b4456823b08aa11442cc8003111a0ff409486fb0b52311c41e887d043222146c0881d0302151409c851d0e76071a10cc45508a21aa40c58c0514d1000e2d88003110a046e20685b1005a22b4354823b050620f415487950b6200b4456859908aa11443de82190a49000e2d8823b07de00b44568599023621f4001881d0586288c41e841111a2217c28b82ca858716c408d887d0006207401688ad05860b0441e880b04760fbc2d8885f0f32227c38886c7112e1894167c5570126119c25442c38b621f8c16186c6800716c401688ad036e151441e80030583166422a845108a61e0c3de851d02f21fbc28d80df0d460aee4e584d0800708ec09c83ef000616e4399873d0ef21e540e581f706ba20141e2411b8b6200b44568599191a20dc1a1881d036e151441e811b0f8a1e740ca88548237109422a84510a361474351817913920ec408d87ee85070fbc0c582638b362342033c4250d5e1bda016c5b10476169403382c10df622341f7802d139230c441e88750333292462d402d8b6208ec016868703321a6434d8282833300b415d868705ae08ec2d882c10df622341f780670b4a01dc00e88750c36103c62d87950f2e1d1c3db8c3b107a066445284db04c614ca0ccc23b0b62113c22a8583059213c440e853f033214e215dc6870b6208ec34986950507229443e858305061eec3a28d00805b16c4033802d059e138417d868510fa0d2c44282e505de2292016c5b1005a0b742d882ba859f16c417e883d05821bac11d86fb111a01dc43a840f05de0b3a17ec02d0476) (q (ReplayFast.packedGroup 6 0xbe40df41fd881207f2021cdcd00850bc6524851a8583266c0c589ae842f245c491892d10d224ba0f0c4b5187505564d384f702aa250c0f08da712560fbc10b89850636103c22c8c351932288c4d980df02f2267412bc65d0e3107864ba832107da116c61a8a23130a037c4f5828d0cba0bb43b8879b18b505564d384f703c2369c4958257133a0554139819913660f4c4c2415584ae26746d3892b07de33ec139879513661e142d282c1060e264c2ce82e30672112c4d8815514850b0612b899d1b4e24ac1f78cfb0f2a1d1c61d898484af369c49583ef08220004476898483330fbc0cc41e189ee0b044ba81e1133a269c19083ed082222746fe87950f2e1e6c3cc87470e7e1dec3b287130e2214dc49589b904ae26ca0f0c429134e07844b1862916e22d4c71983b5163e08c44c941e186420fb420885c50f2e1e6c3cc877b0eca1c4c38889630c521674225889102f2037c266864303c224ac2c3899308060ed469d83a7166a287417841e18b3e0f744e6812b03c2264a29bc59f0efa0f7409589b10a76264a160c985108a25d212bc9630c521674107820d01d2038c266864504aa264c22389b10b0607ec0fc82ab0a6d09563cd87650f2e1dec1f6823106720a1c412835704aa095c160458782f213fc11889b1050e16344208251136606d46ac8512899b18a4266867480f702cc03d435984ae0864160833d06b10bce20881e905620ce409982570d920bcc3538218842f0c9c14b82168ae70c8c190894c89ff0fbc27f456f81be03b461a893e848b329c5d142038d52062c59e8c03040500861a184070d6601b40308020842f065c213821682bf16a42158d1682ab1a8c3728e4504a2057a000c429064e0a5c203800101ee05541c18c27048a0994330815e8a6f14dc27642e592aa262c1dd82e48aab051c29d45538aa224a2169c425184a355416986f68a9318a4276407b842601ea2a1c15102c2003229dc68f106914e62ca815d0efa37246e288588a6f0e1c14340978a9a136c04b452f908206f44bb852f12d514ce191831b12a114c649c898712f614be6808bdd0fcd14b668089648a5325f413989388a4f24d4139896c8a4b0dec36689488a43087416043c7922e24bc491859b03161aa466f83c70895146e42f8433081e24e228acaa909d618b200fc4d50a82007a289c6c70a2e1b02287c9b51a02265a283c925122e24bc48e892d123610442a083ed14951416168850384820032259c6fb096514061eb829d01b513fe6798d008563103c19c82b108f113f6434891483731aa440440bb8856310c64f81ed14e619a405d81b889f70c9c5f1403f807e241a27bc5b1121d13ce5378cc489d7101c32885ef0dc50e0e14b84210705075631481d489d3116c47d408383d6101404144a5894a232a1ccc2c50731138634386990d261b0c03b8a5089bf0fac17b86c30cde0d4a26bc4250dee253c1d8447d880626ec37d880d0766327c31f86b300da018423e85f9141d133e2c6869d0f1d132663586b6898f1054354867c89770fac21744b5978211e2259c41f1546055a252c1391a550e5e1f382a113ae0e5a24fc3bd15f512760c286a91795126e0458074872f27743f74091868605ac04889c686030fdc0d9873106860ecc655415787f6107c0f586fb1b92167c5fb8d9d117a055c65a863b0b9a0f9c1cb8682824b16a42158a6b193230d40f683fd101a22f41808124818f0adc06344999826272224bc3c115f512565e7832702aa03dc000449386861a741be816d02b2022c12687ee84870ffc4dd8299084a0d0c0f68a4704860904036808b13920ee43f7444f889e01fa1fcc6fb07f1123e14e848e863b0c4c146806a83ff0fac18e823119660f3c1ab4035988e00d2061c3f1063e08c406182af015e0f3c0ff40c3863e030a10bc0f918a6085a0c3ce130b6a167a002c791000902e618f8b0e812f16342fa81868033165420481eb0852169435a8451154a197c14e82ff00320e7c0d680b9012d12462c680390a9614143e7448f884231ea0ffcd7b03fd113e10d871a87a710a42d28dff0de61ab43308297064e101c18383031af90c1e2038429064e0a5c50683d30ae2008c6bc8643018a1d0c371830704861a5403b43d388520c9c14b844f1a721d0c062824307a512361e18b52877f107c2d283fd0df622f437886710de633b418083bf189a3962245c4131bd912260bf89e6890b0efc45e44838d76071a1d7c595022d0b4e30e8a2a848b015c18182d305a20a6c17a824500390a0e37d867081ab101406a4273882a0a0a130c58b04e50246201809080bb0174130420587e6081213dc3ff075d064e0c9827a8897104446842618c1a09821b2c40f082224da186c299053612c205dcc9f0d5a1ac4621842b03da101c05d87ff06061b74186858d0c7e358c523836505a902ee06280bb089511f6201869b0db911e61f68a08849f169c23f852d0a6215fc4e4863d0cc5025e04b81fe8087093c023804303fd11de2a587ce84bf06ac35a825e88af106422b435f86be0dbc36e42cd84ea18aa06ac9f901aa0b3223ac58b08de141a239c4530c590c364c7830c88d31694372853c88c31b4c3258d8888ab0efc5f6445388fe184c29c44518b4a297a13bc46f098106c60d88b89173209dc5d5436d83de1d6a166c2cd06da0b4c2fc82cc888f1634223444f8b4a) (ReplayFast.packedGroup 6 0x1aaa099c0ed0cba26f46ea8c8a82331a541d68077184a190413280608133098c0bc81b50a0e209c3f08d1100ed01ee0ef853f0d8a1b1c351868707620f540144053884a04ac0a88de107aa0f5c343830f0db61b940da81cf075100fe103801914ba01ec029803f078e16742018411085a05542c88321085e1e543cb879b0f321d1c39f87650e261c444ea820d013204642c181f903f6376c31484cd09da190c15586e3050e1a1c1c385131341026610385d114a60b0201fc321007e10442168155085e1e543cb87470e7e062c1548d0102321674225817907760b3c08d807d8c622d2202cc8270b22197c330827900ee026401c84dd19061ba4014850d07c60e42029c07b085a055400c8a5d00a6100c2088591064210bc3ca879b0f321d1c389871100b216744ea820d02f201f41bc88670d360eb203ec321122a145c48040598f2a1d1c20885a1076a01640bc859d041901661a18403084a2e6c53880070f45014e2ce84110642006452e842f14821044216815500fa0c8400c8a5d085e1e543a389d501be1e64388879b0e261d943cb873f00f616440bc805900a604cc490899710f225540c480e3099a18a432185130d0e1b6c0da8251050e08cc155821b1c9607dc3958583029904ce06f83d502f210b40aa8425064204cc165892f0a1e259c16784cd04620a1c32182510bd206d41d886b300dd0b2e06f83d502f210b40aa84250b220c8409982cb0c5208c428982870d0e09440da83b10b5a1b6a165c91b003e164a099c901078618a41188c8904a20a1a029c411085a0554190801914ba10bc3ca874713aa037c3cc87110f361c4c2c8852d08220c8400c8a5d085e1e64388879b0e261d943cb877b0ece1cfc3ca8747085a055403e838100f616441d582cb125e22a42878967059e16740a882310512083c0a1813300a6332c07183168597104416589be875b164413c864100d90b2e2c88179084a0c841d6801f0a0e164c31482310a260a1c343825100521f841d8864f0595164e4b282cf0a261a1c4e8895e859f18941678e6a8a0f164435982790b5a190437186870072144c3148964875b145c48d43ab91f224541e1801f0492209c4894249920209245f74153908a247a03ec5a700320c842088a5d085e1e543a3807d041a166c2da407d80320c842088a5d085e1e543a385b5137e10b400c83210822297421780e300b2074c0a9879b0eca01ec1d5814300061c6c03e43ab865a05943148aef1b0a2bd203ec1650c5208c403e828883a721144384165908a25420a9c01903c2247a03dc4110032297403d81531bfa081c1e3812b08221e543cb87470e7e074c0fc820d0b0617440b2811882a701ec00c8152855334fc491415388220c8452e842f0f2a1d1c0c5812b0f2e1cfc0e9820d085a0eec0a98231048f091c588418b931626e44cb415392ce062c4ab415183fe35846f0403f922a00fc4844119933e09cc4da40878b6a26e41f6407b882237f4043801914ba04ac216815502a2100c3cb873f0f2a1d1c20881d3041e08341eb80df048e04640bc879b0eca0f54212820702a6076c0eb807b124207dc057811480f705e406f83d5084a0c841d583b100220944154807a87571acc2d683a10bd206d42e9806f16d2259c2a0896482a704ac52e8c890756370c12886a302a616bc190842d0a0e34041548964823310b4483890104620f0c588408782a2100c1eb842d02aa10442d085a71bfa10442da859b0f2a1d1c106820f01be1e643888321085a16cc3518d4905be054c043832d0231054e0a98063017a02b216fc845130d05462088dfd003210b40aa812b08220c8452e87950f2e1e6c3a3873f0e26074c107820d02f20b7c0a888f903f2160c4898c8d0c8613344804151884a16440b28151076a29c46aa86210d5e09e42d684e50dc2026c37384ad17750b7e00c8a5d085a05543cb877b0f321c443ca8747082204ac39f81d3041e083416f879b0e2616441908593048e0eb4296c99712aa145e31484cd1ac2144a1d6c77b0e7e04ac103852d00220eb40ed81d700f608c458a86bb1bc101ee02c896710a2246c0c4851701c607dc03d8a92875b00440bc8b11075a08c428c89668a5b1dec39f85910d461acc13c85ad0c821b8c343803906ba141c118852c8b271dec0958591120e164c37186871bc2240216fc5a70b4216d40958321085a0b7c2d945b5908a26222d9c01102f2146428b83ad03b60cb459c43ad968a30041d642df8b2210b413c85ad0dc61a1c29b8de10a2616cc1d0832d05be25422d9ca87169516be4908a57132916b6324864f00d9074e2ae859b03f224ba00cc409003212e44ba40c3818608c40e94019881212e400c45a3927a28544a343ed908a25f200cc041003227c419083ed0b4616ae4a1899d085e1e543a38a208033102425c801885ff0f9c17f83b08b4f21144bd426f8d4609e4320806d104e26d41a88da4803301041f685a3037610b44a18411108a26142e2879514361d1c4d984510d6a00644c981fd0b3a08340bc81bf04de258a2d1c409085a12e40aa45a1908a24122c9c77b0ece190c0ff890083a7074c1ae458b97b612ea0e0c921125e070449142f98822248417c892e85bb104416e89228b0f104416e898a8a77081c178897c8a6f081c1788988896b09e437943d39442255a1a0ca2113410be61a087ca837f))) (q (ReplayFast.packedGroup 6 0x46a029c03f085a055402d801909d2116c48b832100a6026c420893b128a33441e584fe80a700fc02d801914ba13a422d89170642251c0298837128a150441b89450b06100c1e287970f321cfc38881f902560de434381df0d8d014e02d801914ba00fc274845b128e10b40aa89170b220c8449d801f078a25143cb879b0f321d9c3bd87650e261c4402980f301ee018c02a80fd032200340468471009a375c0ce405581ee03cc031845b107210a41908933059e08c4143828904a201e402a80590c8601ea02cc2310642387c6598dd303fe0a44147868d06b1014e01f842d02aa016c00c84e908b60c8449d83c50f361c4c3b287970ef61d9c4a38917003e25142c88933059e08c4143805301fa06440cd819d0c86375c2668abe80a7094416c859100ba014c03781b5104e01641d687e080df17a4131806f0d32198407f405d84620c8432185ad1bae32cc2668dd305222af4568868d00b902162d486490c9e16b405b8c9f00ee1b34688405b807e10b40aa83210032297404280ef08b2245c41c8939081e0a34070834f037a111c49e894519f619742c18d050f2a02c45e381350616016c17440e1807e00640428a5d085a05540778459122e067c4f5803f085a0554190801914ba0382077c321103223e448288fb081e303c3ca8797178e03bc1a7865d0616037c07580e51702242409a89130d3a31c44864135881e0c846078795178e0a34174825909161e6c38987970ece1cfc2c18d0503f202cc09a821b0ea20534322864704760cfc195414d864232cc33a8627047903be39f81e7085a241c680891304be05341de8a1e810b00fc21681550642006452e815101de06e44f582190b5210ac61a8c9901be03c40bc8c0f010a1e545e387bd04461a743cf8a4f065a2cd2111c9eb044626244be8bd1130d088e190830a843b0c2c48f421993d6251c49e81fb8d52250452989450a820bdc0efc629126506e62c884030642297441b83b51446245c49c8947128a0a342c184d50a8211e43cb873f0ece1edc0fc81fb025602bc1bc8d150d0e08bc2788cb308be190c262857d13ea2a92033c56d00cd054601f842d02aa006452e815101de067c4f58321085e1e545e381df13d60c8461a8c9901be05e40dc8209861625ea0dcc9eb06420c2c4c481b912f907a63cb873f0f2a2f1c1858da312f5077e4f5832101c30384217419f81de00fc5118939003229740a8842d02aa11e4070c7970f361c4c39f81e7064224e449d80e11a0219744a280af033e190c26084671281067e167867481df006452e803f11f62414207832101dd067626084c308e212bc00641518642247c48b840f01df30d432e80df01de322a070c73f1c9607dc2b1833080c331c40ce403f807e10b40aa801901c2018404dc09b0c92193c20580dd0d2a0bea04dc59117d217a4221869b0cc20422030ca5d00c2144420881e9064210b421787950f2e1d1c39f809b033e050c0a889d4828716942a684db031a04ac0fc855d041a05e40a1418d89b616442848475083905462088321085e038c074879b0e2605444ca899f1146259431484cd0c8a09520a8c411064210bc3ca87470b3a083407180e90f321c443cd87130f2e1cfc6808583031a21e40fc814502a225520cfc5911212241c1de82e306720924489811d0d3211bc09587b2813710441908061085e1e543a385a511f2248c490859d041a05e404d892d0a9a136c0a1cc630d5a102c073c6990729026e2088321085e1e5c3bd868f1ae208c448d40618b22114435a865f0cc2039c1a1806101360e3c327840a81cf10441908c0f0f2a1d1c4ea80e708220c8461f8c0f0f2e1cfc3ca87470d6a144406f81431082067c2ce80e901c608341908c0f0f361c4c3b287970ef61cfc1c0818d132a25940e9c23101be10a431484cd050e190c12883b1036a0cdc7118028831b34042c188791a0a07e405981350319050e22886610cbe1ad461f85a5120e34042ce8913041a136c01c8179092214f468881690586102a073c4110642303c3cd87130f2e1dec3b387950e8e1ad42c888f9037a21040cf859d124224b4107868f1236154c11884cd056a1f6c3218a2c81c300fc216815500322974070815308220c840738c0f0f2a1d1c4ea40e78286168422382df0b0610441908c0f0f2e1cfc0fc81450f321c443cd87130eca1e5407181d30a76039c2ce80e9089625440a8c629099a13b432286470d4e0e1419540e78b42111c16f85830e7e07e409a8145178e1d1c07181d301ce08740a8820d0aca0e2419f81650c52122c12986590cb60a1c11a821882a3160c39f81f9028a2f1c0e981650c52122c12984ed0cb2196c1438385046a0caa0a1c411064210bc3ca8747028627520a6c909120a0ac4483414388220c8421787970ef61cfc3ca878503d216442d081d30b4e038c680853b05be0ce42a684db023a04ac0a18c730a121a1c6b889810472039c15886cb05e504763bd873f03f207dc1ab835b0ac60aac152835281c300fc00c8a5d02a603840de85a081c310441908c0f0f2a2f1c3a384510cae1ad42d2820701c208246458179120a318c29840e188220c8460787970e7e1e545e384510cae1ad41c085a50a2207a4103842d0b4221040cf8531051a0ba407080e709ae088c19b878d0aca158c364832d089607e40fd8a6d023a02cc002c60d000a) (q (ReplayFast.packedGroup 6 0xc8400c8a5d085e1e545e38005148a087203dc0050b5201644f581ed007e0c8400c8a5d125626744c281e7051a01ec23c87950f2e1e645e387850e7e1d9c39b803514fa1fbc4d8858d191a311c2df806b1366136c2bf8cb50c72272432a852b0be901ae50a8c1102560cdc0354059800a116c00285a9003200fc03f832114ba016403383c5080616442d481ed154a27d42bf8c99035606842728c8d0d3a069c05e828b18320d0c3cb876700d613e413089af0f321cdc3cb87670b2216a40f68403154a27d42bf828b18320d0c0bc81a109ca3234035812b1a49016619080b500b20f2c207887112f60d1c09c8821078a261c05880b30f2e1e6412f877b0e6e26241ab8545046211240e5818302fa113a02cc321085e01645c0825f01be07a202cc321085e1e6439b87950f7a2f1c3cb81e70702016443c897b132e0a342a285990616039406f80eb0fde05e40e38137025a0854265851d0ace1364112870880b30c8421787970e7e1e6439b87950f062f1c0f38139023a0f3c07789890a1e0c2c06f87ef02f2069c22481c50a7e040403c805881df0c840e885630aba15840f380ef0a8a1122077c1790fde037c2a280ef0d46146415d40b5864220a448f8921081e0a3423c87950f2e1e645e387670e6e087432e80e501be03ac1748b810fde24bc0bc8545038e072409e812f0426086c38e8723016a096c156407f94ba24ac03f898501f22e044d981ed06421fbc0bc83470a8a0f144d887970f3216343b387370e2211240e384e1132604ac5f4840306862a94623828b00d501fe495840f06420d1c62d89b10f2a1e5c3cc825f178e1d9c39b89b30a8a00d43f781790892071c4c9812b0686323418e8c46806b037c1854005807e0064002803500fd02de09c8339023901fe0dd842d0642297403f80b7013603662e881b3092d02de4f885aa80ff27c40dd842d064229741de842f0f2a1d1c03f80d9127602dc49940d9837610b41de83d30b0e02de09c8231048e2b9203fca5d05ba245a03dc92b1326267409c84bb0672036201ac005007e006421081bb0642297403f8403068602dc04d807b122e251c1a38545078a251401a87970f32323434e88270ece1cdc32186490b5a344400e893304ca00c41cf8aa502f20a2c0e3812b00d501ee04d841100f637f420883210f2a1e5c3cd87470e7e1c4c3e589d514fa26d464689670c86133205bc92b128610441a38a1b085e26c44d9879b191a114438986430cae19d4314896280ff38a40dd832114ba02dc48b883912760d1c4a2807f128e169422886b509b6197c3308491128101fe19083c50f321cdc3cb877b1bb2158c41080b3016204e40dd85450892072c0bc818302fa086c38d80f707960d5c118807e81ef0c841e28797084210b408e83cf066e03bc3518e0281df0c841e287990e22137c3cb40b794ba0c8407b8e290376104408c842f016e1e543cb85a508a21ad43a3873f0cbe198453e80ef132a167426d820f041a124406f81791c1e05a402a40ef882210bc3ca87470f2e10840dd842d0272074408e855d066e08340bc8e02816f297419080f70b3a10b408c8411037610bc07787950f2e1e6c3cc80b101661d1c39f877b0eca1c4c38887cb041e083453e850f115203a40bc817b04361e8424680df132e0c8405b81d312cd02de2c885ad04de1b9437385e9036a02dc1d085dd08de11945a1411988220c8452e892105f212ec2ce8c3f0d6a1e5c3cd889108961dec3b2871302f2074c48d40f7884238a44958943132604e420884bb03a21e543cb855d0b061d1c08e820d13621f2c19b81791366169461f84510d6a136c234847719cd001601f80190642297400289eb01ee10bc3ca87970f362f1c39f87130232245c49c8a7d128a3234321830b099a24ca08cc9eb064210bc3ca8747144214ea07bc9eb1c520c8407080f7122e24e449e81d10ac60ac207bc9eb064212ec3ca874702a607442ae8c3d07d9036608e8796800b00fc00c832114ba00141a1851b0f361c4c06c845100c603dc08c8917068e251208cc32102a60d1c16f40f78cae323434e864318e239ac33a40d98a361e6439b87970ece1e545e3832101b20d1c08c8939128e2514207828d0616323462380df0c8601ac159812b015e03da08cca1b0b69036648b807b943624ba002c03f0032038421283811c520c8452e807b0a22169422886b50cae004428d87950f2e1d1c5e380d90272376441083470aba158c05880b3023220e449c840f051a37a418580eb05d20cf419d800482330c84208820d05be04740bc84db066e0ec407ec53d01e711dc0b440d9923e078448b407b80320c8401f807b14ba0362070c5a712750366190851b01b203843ca8799027202bc5e3873701e624e44a3840f0616037c07bc54507b20452079c85b0b6903be52e807b01c3208406cc93b1436265a03dc2f9122d018e4a188451309017620180d90dc21614612405b8b220ed41a1878f080610a434d811880b3119c7034055885201541ea81b5076216b403740558852209c1d682d71861014e4f583211bfa1e545e38785061626244be8dbd12f500fe01f842d02aa006452e805b09d2116c714891700a627c449e8055013607ec4a3405588b60c844f88c0f0f2e24f449d833905c604744a2812b00aa251c2a6818c80ab24ec49e842d0d5220240bc89410776) (ReplayFast.packedGroup 6 0x25ac3ef814b025224742cb8687003e25b40378c3c803f1f7c48e813907e616440948687022e25e437d894d00a625a400c801f12ed014e61d8319169a1d241e78de6807f00d42c88005007e014c4c6893b120e262c08b8129132e062c343874b0e2227ca029c59100a61f7c08b81290d0e015447d8917127a04e410287390b4501562c881290d0e052c2cb81170fbe015402f806b06822684037c7490ef6081202fc9151cee242202ac92311f224bc35480d680a7242c49f899902fe014c4928139077a301c24f40538672242c1f8840908ba04ac2ce8c3d01ae284c3a4877b0d760d6a01fc0350b22001401f898d1276241c02986fb022e0fd40708997003206044ca8e2b1cbd00fe01a8591000a0fc401f805507fa1bec6f981290c861a1c713805f11f624cc09c831f04620d743bf87810ed6080415786b7051a251400c893880bf164409486870df637cc321811703e6017c09c806f065200640b98aef00d6259a037c13907e216d40b2831f04620d743bc877f0e8e1dac3e583cd055d017e37d85a100be240202ac1f307e2242c49f884512fe01ac4d585a508a21ad432f866100de01540bc8e5f1352136c24889a480ab114435a81bf00aa2712035c59d027206042a284a5038e157c028c7330e8e1ef446b84cb0a3900fe01a800500a200fc3ef83fd0df6054c48d8e2700bf0ca45c6403f800a01441f88035121624940f5840901961174422859d12fe00fc228865f0cc201bc035812b02f206b44f381c707961ccc39a87470ef6082c1ad80df0d1e31f402f89a880df151c4d282a7135101ae35a8451084a0bfc1a583490816193c4138c23098100fe204845d02560fc44d581810a8a071c39a87670ef6030c4ac403592ea13dc01f899300d6250c09c83f5133a167420a8339187a1d2439f877b006a08840fb406b9326109400289a71c9a0ff437d8e2700c60ca44d98963003e2fd44d880599382299a01fc005007e014202ac31f12b100fe002803f00a726340ab892080a324fc0ab8916807f0014028803f124a0ca41fe86fb1c4e2e3448d403f800a00fa028c153007f12cc4d34027881a279200cc06f04c61924327869300ee03fa002c02708b6001401f802712ea006448e8a5d126a25b420685270b3a33ec4bc89e50f2a1e5c04d89030e8e1cfc4b581431a9500fe013800512ea006448e8a5d007e164407c8b8112f2065c48187ef02f2069c0d08545017a397c4bb8085033900fe0028935004e25d400c8a5d007e25ac02d809b1206286c4bc403f800a25d401389350b3a104400c891d14ba10cc22587950f2e05e43a3873f041e340406f8977007e240c50d89790b4a1ad426d80fd00a900fe0028019123a25d40138a5d126a104421987970e7e34044bb859d0f2a1d1c10780e301d2037c3cc87110f361d9422588610a5e25e42b9894d059e0624289868701320944143823706aa086c6a1816e804f0014013896d12d20c6c2078019123a25d452e803f120610bc3ca8797178e1e143de873f0ef629f44bb805312d61a74028890312da25e40c286a9182215141e7865d0b320bb4265852280a7103c19c820518221a1c4bc805198e225ca01fc027007e00144b689690636103c00c8a5d08b230d464c897901be05e412b403f800a006452e893505e225a2013c00512d20c6c4ba801912d2103c2c8891d14ba009c481803f12d6100c21883470f2a25dc3a38c8d187624d44b989bb08ce27d431d84be807f103c430813903a212ec2c187950f2e1e6c3cc89770e8e2f1c39f87130e6e07dc0578c3b126a097c4bc85450cba11240e5897302f2060c0be802508ce1fbc26080df0c860bb414a82eb079e0a4c70f85210b15009e4b4840f14ba288c0db8934800b001422d8026806b079c05b402780f6001421585a900b227ac01f83210032297401a842f0f2a1e645e38737004e01441648053080607b406f80f101ea01ac6468a8d13ea12dc027889880d70c2c4c34053885616a40f687ef0352068c05e8053151a12bc027821e80a727ac1648321085e1e545e3899f130e1974245896480a327ac1908829123e248c10e865d01be0394075848b0fde05e44948051125a1a7463840518a8e071c0e4813f0262113a013c9eb064229742c8842f0f321c4439b87970ece1e543c284031832014c0138c98809f164434e816d08e21fc2013c403183210ac0f681bb13ba002c0bc89eb0592079c190842f0f321c4439b879b0e261e5c3b387950f0a2f1c201834f0b220144646869d0c86192415083e711320cdc0278073004e26244d0828d0cba322c1c6878d0cea1ae42658a80804f27ac19085451822071c4be8881026e04b4146865d191613340a680e5004d01464f5899f130e01444da405393d6247c491892f00a30a3403589f30d0e2fa201ac07b0b2201644f58005007e0c8400c8a5d085e1e545e3807f006a014c06f82090642014464c405393d60c842178795178e16443f7805112f6262c32e848b12a901460bc89eb085e1e5c39f8a7d03ce1e6439b81ed0272112408e81c50a7e0ce403c899b133e119c12784a0806b079c4f58321085e1e5c01a89a1016e265a01ac32113d610bc3ca8bc700a205e40c287ef006a25f2028c9eb064210bc3ca87990e6e2f1c2a280530892071c0e4805110f225ec4c58137025a1974072821309161f7203fc05913d6)))) (q (q (ReplayFast.packedGroup 6 0x34f2025c3d10a821edc3f286c6806b001414181548007000c02a804f00960fbc02f8005186a32640c7824d011a11642038653019a13ec4f58be10d0e00d4646824102c20b44026831108d610c473587990e2221dc36340359932063c2d48005085629ac22c84070ca6033427d859117c207b43408a4700c200d470440618cc6126202fc04b07de001424385a917c21a1c2038653019a13ec2c889051212316c3cb87990ef61c444868d37098617ec23584670af212bc25689131b36155448a89070876019429e847f0885012e00284070ca6033427d89eb17c21a1c6d388f91246247c32e831b08b224bc61a86a900c2037c361805f0fc6316c5e38e5c800701540278005080e033432984fb090e2f84343859100960fbc00188fb127a24e462d87990e22250469b84c30bf611ac23384af128a366c4a3855108760dd415a40038096001420380cd0ca613ec03583ef000a101c066865309f627c4151822910e225f4294859d107e14dc22587950f2e05e43a3873f041e038c03389870b062e3c0fc81450006350a033c5a5011e318a025c005080e033432984fb009637e448b404b9bf2012a02ac055009e00146d38a23000223e448283ef18b600145118001120a0c6c20785910ca603342d4806717c2108c0f68795178e243469b84c30bf6119c23584af095a1a84678808b00da0d0c14584d680ab0154002806f009e2f84002800100c601ac47d406388a206f4420806280df0154037804e80ef119c69b406f800a00045f086870ca60fbc037894712720c6c20784350f2e1edc4a08d3708be119c4a2854109aa31e2037c00500022f84343806b045226240378837130e01dc4a8406f931216741f785310a3601bc22540778a8207540ca406f8f321c44167851280d710441f788ed1209018e7048d630cc5018600280cd0a7e1504494892d0456303202fc7990e221b1c314891a80ab001402989170002012e208891f0636012a029cda70009013e2168154808f2e741358bac807f05cc0a08ae4806b02f40ce401f92aa0ce44ab4019828e1a3c6da83d08027011c01d8a9f12b100160028013003225bc01a8019002600144b781ed08b6049461a8e0b077d0066009801f006a007c00c801303da116c092847d077e30d200fc0050032004c00f83dd124a0fd40f381bb02aa100c0f684590b5210ac22d8a23186a30644d5897f1332037c32e86a9062a0a34209801108721b944eb8a2f1c2a0f9a00fc0051216006400980410b5210ac49283f508b630d464c8a6b12fe03c40bc828d134e007c01f857b034601944d480bd009d00fe4bf89990826010449281e70856242c20181ed135615140c285991cbe26a46468649007e0cdc1cb403f8d5206142a28c110f0e1e2c38487c30ace147a00fc0050b2210ac2d4890b080607b44dd834313ea3264033857f0356068427289ab0d3a323441385450c9216b400e82a113922aa4004861d12b20cb4125837d09f206c200cc0130032007c01ac1c31869007e0098019000a263422d800507e2004c4bf8315051a06ec0aa8df9124a079c4bf8459186a288c0af89ab01be266432e83390d52104c0088d770dca28ba00cc019090a004c00c8e0b02490066002898d078600fc4ac4013803200144b78013197600644b58013000a25bc49a801f0b2222f41db896d1cee045c4bc401f92ea006600f80190026001465d893e803f0064009801f17d600140dd815500b6026c4cc89ab10d226a452989a4803f00640098cbb003d00660098005003224fc49d803512720ca40298932806b24ec18a89330c5208c401f83b7127a0ce41298413050e1d8c5e3878509160e2c32b87528033004c01a8d970031014e18f862900aa02e200cc1bb000a05544c68df9124a00644cc8e7705c626ac4d4854d09b6039c2d2810908161ab43498060803300140dd81551bf224944c689590462014c00c89a880ab361459d4019800a256431481bb02aa006402a86d50da226942ab897080ab16446e78827162e18b431886150126155c23384a080a71a3c0a38d0117f6378201fc2310c52390201ac01f07fa1bec20f80e100c60594713844d0c5208c458b864f14cd007e002884512fd004e002801f002625bc49a890309661bec20f891d188e25dc09d803512da10540bf886912f2169437986a31c7500d637d8c470966240c49a83b31c9a15644bc83010a8a06045834013803e004c01a84b30df6311c01f88fb122e251435b813b0e821cdc2d185a50296250a01fc01f006a1bec62384b3002600fc02985a5029624ac1fa899d109626c2029c01f002600d401f86fb188e12cc10b8d9d010e132416f40518a8a0d4201fc6fb188e13dc48489130b22045c27e40358026007c002890b127e266420a817f006a25fc4d38591013626ac2a288691416131c4d4812b09a61a742868467134900d60028845127d004e00f8403068600d41d984b31c9a133c04e830106520e9c2eb8d130026001c5554035803e0d0c2128403000a242c49f8035108a25fc04d89ab0302151401f892507ea256472f89a90d3a209c64683ad0c92320c03b801d0dee09942ba839f0e62092c1be812b1162071c54487350c621cfc52c8c40807f242c49f884512fe026c4d5854503021674201809108ba26a409584d500a2071a01ac005134d007e00280350b2200fc4b789351206) (q (ReplayFast.packedGroup 6 0x114400a4017800a00040668653080e0b5414c84fb17c2000c0dd82a301120054228839319a634dc2358e6b0ab631fc5b14015837615640048b1516ca2acc5748ac7006617940508755047d003e20384fb001e031c50e8036801f1094203837305aa0a6c01082d31aaa34242d28c86800f000c0dd83c3000a00043298003080e12e400b80771cd601f2000c005080e000400381ed001e0a5c193882f01f2109c01589e910fe0c1450680c500ae1874038830300ea13cc2b58be8801f001c00283f9001d004e06289d2801f003c00c8000801f000c0dd8005000e369c000800b0026007c1e08271172e003434e80030376002c00f83c10026001c21580051b4e09c45cb800d0002003c1a2802304820972006c015001a094c51f8959068e2592011c0030376001c00f8013078216a421580050002101c1b38377141e0db41b18a6b00ad004e003800303760014000801f00261a74646839902da041a009c007005e007c138800303760f0464c85a9085600146d381ed000200540068413004a1b3c28a8013056e0e6a009c1bb0a4a3114009803b004500be0868c34804b001c64c842b03da0004002802504820adc6dc834504b9009600385a90856000c0dd80051b4e00042038a6106ee0dec0b8803b018a09ec36985150026008e54f891b0592259200fc007193216a4215800503da000400181bb080e0d0c4dd8243034206ac0d38a4705320bd424985590012007c1be8377007633bc1d189c90cc62aa45508962803f1b3c18681268033001405d8006802b25fc48f898713d60b22006c99913d60062003c00705060012003c001000e003400181bb000a0c1c06c400d800606ec00383c1003e00041a780050546002c59a800d09ce1a746468b4f0c96194416282c701ba2c445578011005e005200fc1b305f9003600180530019006649182c9133d001e0008005092a0794003400f880e1a7464683770c86008c15e400b8a66002a006c0191255002e4bf831912b1001e000834300060014203842500a6001c5398c47187e24ac0068db9148e03fc036856d13de0b6c5a3861100ba1b841af82b918aa002c499400d8ae215dc25a885c800f000c0dd842500020d0c0028407001e00fc1f28299000e1a746468095057e0af4688837d060605b40ac800d04ce0e7c0d688b1008a044a003c00300a624ac0038035127d001e0018001084a0014029800f007e0f9414c829b12560d0c003800b0b4a1ad41ed839f035a069402b8504801706ec0058559001204ec0128b38800f0014186829907ca000c0dd892b0002101c15f82bd0da61b3400f837d1ce6048c003803b1ca100fe2128005006e008c32189cf143900d601a8938804b14cc4d4400f8006014c00080050622009449f8917068e003c4a282b91919009600180050622014c000892b001e0a2c15c8c8d004a0d1c5a6897e804b2d344c3401f837626cc00585590b3a00240c0813b156626a40fa844a801f00140008425000600dc2b88577143a14545148e6b001e1a746468a31012a1ae4008400f806e15dc21285710a2a28a40f78407001e1ad400886b914621b341b782d50222256c02b8481094500664d383650031003e0dd85590012289a005c9b30fa2282c20b897e801306ec0284001800a0a0c4d38009000226744c98009085200141938297001603e43f7830502f20944403400b8672103400484290006001419382971c9e250c6978794800300040024009934e009400482e512f500260128053000627ac4c2803f1286012c2c683eb063631743cc87370f2a07b40dd83bd000a09c400584db1ce60c340048139125500260f6842b000a36e419b87ff0b52000c1f581bb080e162c34386e308c2326400480f102f2324400f400b87d6000c18d8c5d0f321cdc3ca89eb001604e4491892f0d520702005c2710b5210ac00181bb1932013400589dd001e2b92026c1790f0a000c0dd800b1922007c09c8923093a24ba00fc003000a27fc0e28a0115762bcc17085150f1a2bdc13e801e8097000c0dd83bd002d00964d380030096014c44e892b132626144a1831b0cba04e42078821078a37641a387950f3215842ae89b1178e1e0c39b825f1366151422481cb02f2060c0be80250fde037c26882ed052a11ec28c82930a4212f2025c9a7007f081c4c9898507d60bc201ac945081e0b2200cc2c91361005e0dd8173007e2b947188920800700d4001800517c21a1c2c880cd0ca6101c27d84870df6242c4bf8df90cba24940f3801713320064646869b135225642c1831904a618a4025893f03da10ac2d4827108b232642b785151356049c1758a5b0b32135425585688097094c18c84130cba1674076820305d626ac3b7877308761c443a78c59042214fc0bc8534803300142038653019a13ec24386fb12fe005c2c8865d133200141dd895904a618a45d784eb18c2091200bc005090e1bec2038653019a13ec4bf85910cba2f845118425127e006441b83b50d2a1a6c4ac83190c52012c678828b002d012e21285770a2a0b4c3728a84803300142038653019a13ec24386fb14462f8403189ab1bf224944c6804b05a208bc00c804d135100661f980188097263400284070ca6033427d897f127e105c076859d135619745f0868706222564314804b1352013416a828b05da1dbc3b987110e9e144c108404d87c2) (ReplayFast.packedGroup 6 0x22dc00b88f10136016c026801a802f005c026801c8027237c4738013003b006c04d88f08027237c20883ef08661e543a38c9b137222dc41b88e280171bec00288c311ce104445d83ef08661e5c3bd873f03ce340447a800b11c609cc19c801b0332236c4788013106a07e40fb83570d0e158c5f08709054a2352009c12b027206342a688b6801722ec37d80051186239c20883ef0016004647688da801722ec37d88e7000a230c20883ef08661e5c39f8d0111ea1e6438887950e8e0044005801b1322233c19a86290a261a1c5f088f0802322ec37d80051186239c20883ef08661e5c39f8d0111ea1e6438887950e8e002c00d8c9b132226fc45b80df119e0c8c3148b3b166a144c318855716721aec00883a10dca0c22005c4510d6a169402588410cbe007445b817711e202bc32782768013236c0148d94800b002c46a801303da001414b85a9186a00dc07d802b11e1001646d804511ce0c6c02288e711b6103c00588d50026108c45d83ef085e1e5c39f85a9001223d44788653000900261f7858314fa34040fc88b711be04ac004400b808a002c47382a31221004e02288e711c6103400588bb07de32640bc8013116e15ec47a883f0f2a1e5c3cc87850ef61cdc029805511be2f2c10286bb089101560ee88f080a7239c48888d48027002c45d804511c6116400d86a9193205e461a842b11ce10340f680550f2a1e643c287111b7a0e3446f833708061f641f388f50152366c5d0822c8017011402983c10776233c47188e7117601543ca845900361aa461a80df1932073c0bc842b0b5238d452781ed0f7a0b9c46d809f001616646e388eb11ea11b41ef850b15520dac0094055919e239c471840d07de36ba029ca23119e108c45d804511ce0fbc0f688b707860d0c2d48c9902f215ec47a8c8d0666205431483231675004e34b8012808b089c4784005800a040a01dc3c91aa900ae14b802b080e194c5f0834b007617a402280d3065e1a82022c8270d2606ba01eca1718c10076022801c8063136c271817480530154194832511aa233c018802900a6237c118803d087e2e42029c03100ad00f602e80318652110421e80310c861134029403186521104467841b0c522dc453385ed16e900a619483250836017c220843d1c7a233c01480311cb2375c2fc8369053e00f2014c6430051017e19280571b16375c194802980a60ff4014405d8836379202bc41b07ee379202ac00111b5014e43688f0804b237c2cf8bf7025602bc02988db119e015446a802508a90156471831f0ed2190c0a440539b56235402088c311c610546fb8311075e04cc00d404f939a102458c8bf680971ac450140498a8e122201ac5b1006a012400f801b0b3e07640e6827508e6012a024c0490b3e053c01a827517ee009400f801b189e013c4e682cd17e211642d286150c2e16fc618819318d20342027c03500921df470482cc8093007c00d85510b3e053c3be803504ea2fdc2ca80250092273402781cf08e501464e684b700d1013e00f801b0aa2078c0c98e54809316940f58d630d42037433f837f014e0344258403591d6007c00d85510b3e053c3be8bf7006a075c253848101a201242544035804a07f419a804f11be00d446a404f92de26345fa895880970b345f884448067239c46a831311b500960128589003e153c00d40258e2a23c2010c3eb0041007e1ee85b111be007c231802511d5007e019804b019e007a025c8e7118610443be88f50d1e15040258857119d00ce2d8803307ba237a026c8c310d2238a01ac26d119d00ce01985b111b500ce2d880330efa23d401a868f0a82012e3cc871118b2233a019c03300961c541fd8c4a809700cc3be87150b62167c4d4896f02561504347815b12b100ce0258dab0065012e2d889a680671bec29c40178066005a022c0391a21006645f89f8802f0ffc1da801700320d0c68a8a790a05001600280a3015500fe21486b505fe114201dc349093500661da8018806b0fac62d403383de0e0a015c1ed005500160608004805b18a4016402f873a38f46eb8c93190900b61188df5172900965fb859f0b2a1bec45e81291b92076c0eb8e0913be09fc2544023875e006a010c281081a10c200fc2ef084e07b42cf85950102102406d829d069a0f9a00cc34314f2150c00bc1f1091d005614b80d480271a7c1b08632801701cc005400f87ee115a006c58d022d002e0168c37139100261ff83b504863452003c42b1702114435a81ab0771001614c80ac8007105c6d64001800a00042c08005001e369c0008407019a194c27d8be1000600241688007191a090c1b7800b001a09c45cb4009801e16a421580050002369c0f686530b2203345f0800303760a8c64c8515000e323461a80f1021e34dc009801507820dbc677808b035611ac2ac80091cd62c9c5dc8b93155a179463740159292031c1cd4013823e31da007c005080e0004066865309f62f84003800b001e004c16889531669003e00181bb000a00040668653000e101c27d800b191a164400783c1002a03240068b231bde276c08a4015800606ec0028001019a194c003800f0782101c27d800b191a12e40068cad04d22c8a007c0030376001400080cd0ca6001c5f0869b0d2a32341a7840709f60a8c1a18425001e0dc41b782d507ca0a6c14c88a700da005c1cf861d1232))) (q (ReplayFast.packedGroup 5 0xc008816b11ea151c00783710012233c212800b11ce0d0c0f585a9000e15642ca8be9066620541918dca8023167c002400f800a167c0028041000a000c0b3812b001210940f58401154a22dc00588e7118610445058bf70036029435a803a801b0f74002400b800a0104461800300120ecc20081eb154a0a2c04e8311169a00a2004c00511c6000c004804109de0ebc46188f510d2006a004c003000a1654004815d116d002600288e30b2a0024473840d00060014449892711ea04ac2ce80488007003c0018005006a00440058ddd0b3e0484041800d11b50046002858f0016101400188e711be00d445b83eb03d6003c461871510b6217c0b1843700361e543cb879902561e143bd87370022238c26d8e7318661142008c17f1006120c41a400b91aa000c473800b001e230c46f8005006a22dc42d801b07d60c842d2804b082207ac2ca840917ee167c709812b006239cc05380db00a212b434380390b1600840c38337007e238a007c0410009002e46a800311b600cc005400d8006239c20788df07d623b4461400b8006239c00284790f2a2f1c14280098082230a001c0050006008c47a80050082230c288801f0a82156445b81810df6061c585400391e2237c0028463116e010446180090016006c0c0854500061c5446a800d005e233c37d8b8c801b106427a8004800722dc002804111860c44014841701da1974001874d0e961dc439b8c8b00322352005c0050012106402088c307f6003401482d901da041400584410e2a307a005c3fb15ae28443c9800f0015003600280411186003446d810501da236c32e88cf063218a456a803d15a50036002858f00120fec46f800d119e005446a8043005a18c413f8bf71c26152c229800f817e0f22006c00514320022005c6b508a2169426d846901e60fa2004c025000b004400480050016169400788db083e1bcc35188e3119e33e418c8253174e2a2c0234009802200341fb800b05b20022006c00f11c6001400888bb11be0b8c00688f4801f00140058c3e800b006c00580050026237c007804d188e23d2009c0130035003e008800b001d004e45d80051186004400583fd1cee238c6c08009074a22da008c00b000a230c45d88e70022006c1f7841116a610cc50d82730f2e22dc471873f076a109446f88cf1a0223d4314805916e1004645d88e707de00144618411001610cc3ca87970f321d1c39f8711187e238c2d283ef0b3a30ec01388db116e38bc214865f02161bcc04b86a311ea160c0fc8549119d002e00288c311761bec473841107de004400588df0df6001446188e7082222ec1f784330f2e1cfc00988f514fa) (q (ReplayFast.packedGroup 1 0xc00688b70016239c00180090686001420081eb154a1094007801102560dc400388c30822282c00d859517ee29fc02782bf01361402003c8b7000a) (ReplayFast.packedGroup 0 0x5b10002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22860 : (runProg 6 (evenMask 217) (s22860,get4 s22860 0) p22860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h28 h39 h40 h56 h60 h64 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u38 := (R u56 (R u40 (R u39 Z2033 39) 40) 56)
  have u36 := (R u56 (R u40 (R u39 Z2036 39) 40) 56)
  have u48 := (R u56 (R u40 (R u39 Z2038 39) 40) 56)
  have u8 := (R u56 (R u40 (R u39 Z2040 39) 40) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s22860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3996 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z720 u80 80),(R Z6191 u28 28),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u93 Z1532 93),(R u49 Z2576 49)⟩,⟨⟨(R Z165 u36 36),(R Z4493 u48 48),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1002,Z6591,Z1002,Z1002⟩,Z1800,(R u113 Z2928 113)⟩,⟨⟨(R Z348 u103 103),(R (R Z4947 u48 48) u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1190,(R (R Z7304 u16 16) u80 80),Z1190,Z1190⟩,Z2181,Z3317⟩,⟨⟨Z519,(R (R Z5546 u36 36) u48 48),Z519,Z519⟩,⟨Z1360,Z7489,Z1360,Z1360⟩,Z2329,Z3569⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4122,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z6310 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u93 Z1590 93),(R u113 Z2616 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4604 u38 38) u48 48),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,Z6799,Z1091,Z1091⟩,(R Z1866 u104 104),(R Z2996 u124 124)⟩,⟨⟨(R u65 Z440 65),(R Z5122 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1216 56),(R (R Z7411 u16 16) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2213,Z3359⟩,⟨⟨Z550,(R Z5693 u48 48),Z550,Z550⟩,⟨Z1395,(R Z7582 u28 28),Z1395,Z1395⟩,(R u127 (R u109 Z2411 109) 127),Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4254 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R Z6358 u28 28),Z926,Z926⟩,Z1650,(R Z2731 u125 125)⟩,⟨⟨Z283,(R Z4778 u8 8),Z283,Z283⟩,⟨Z1132,(R (R Z7069 u16 16) u80 80),Z1132,Z1132⟩,(R Z1973 u104 104),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z475,(R (R Z5272 u36 36) u48 48),Z475,Z475⟩,⟨Z1278,(R (R (R Z7433 u16 16) u64 64) u80 80),Z1278,Z1278⟩,(R u60 Z2245 60),Z3454⟩,⟨⟨Z574,(R Z5986 u28 28),Z574,Z574⟩,(R (R Z1464 u84 84) u124 124),(R u113 Z2507 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4349 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z962,(R Z6450 u28 28),Z962,Z962⟩,(R (R Z1734 u36 36) u38 38),(R u127 Z2831 127)⟩,⟨⟨Z314,(R Z4843 u8 8),Z314,Z314⟩,⟨Z1160,Z7182,Z1160,Z1160⟩,(R u109 Z2121 109),(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z499,(R (R Z5383 u38 38) u84 84),Z499,Z499⟩,⟨Z1337,(R (R Z7459 u16 16) u80 80),Z1337,Z1337⟩,(R u45 Z2299 45),Z3506⟩,⟨⟨Z615,Z6078,Z615,Z615⟩,(R u93 Z1493 93),(R u49 Z2526 49),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4030 u8 8) u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z745 u16 16),(R (R Z6234 u16 16) u80 80),(R Z745 u16 16),(R Z745 u16 16)⟩,(R u126 (R u93 Z1536 93) 126),(R u49 Z2588 49)⟩,⟨⟨Z174,(R Z4520 u38 38),Z174,Z174⟩,⟨(R Z1015 u28 28),Z6748,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1815,(R u60 Z2949 60)⟩,⟨⟨(R Z352 u103 103),(R Z4997 u48 48),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1197,(R (R Z7352 u28 28) u64 64),Z1197,Z1197⟩,Z2185,Z3323⟩,⟨⟨Z525,(R Z5572 u48 48),Z525,Z525⟩,⟨(R Z1381 u28 28),Z7505,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u109 Z2359 109),Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4169 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z6326 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u127 (R u93 Z1594 93) 127),(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨(R u65 Z232 65),(R Z4673 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1108,Z6823,Z1108,Z1108⟩,(R Z1870 u104 104),(R u60 Z3009 60)⟩,⟨⟨Z455,(R (R Z5152 u36 36) u48 48),Z455,Z455⟩,⟨Z1235,(R (R Z7417 u16 16) u80 80),Z1235,Z1235⟩,Z2224,Z3382⟩,⟨⟨Z556,(R Z5733 u48 48),Z556,Z556⟩,⟨Z1408,Z7612,Z1408,Z1408⟩,(R u127 (R u109 Z2424 109) 127),Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4275 u36 36) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z931 u84 84),Z6387,(R Z931 u84 84),(R Z931 u84 84)⟩,(R Z1656 u80 80),(R u126 Z2768 126)⟩,⟨⟨Z287,(R (R (R Z4789 u8 8) u36 36) u84 84),Z287,Z287⟩,⟨Z1139,(R (R Z7076 u16 16) u80 80),Z1139,Z1139⟩,(R u40 (R u39 Z1983 39) 40),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z479,(R (R Z5317 u36 36) u84 84),Z479,Z479⟩,⟨(R u93 Z1292 93),(R (R (R Z7438 u16 16) u28 28) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2269,Z3462⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z6006,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,(R u29 Z1470 29),(R u113 Z2511 113),Z3741⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4374,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z983 u84 84),Z6470,(R Z983 u84 84),(R Z983 u84 84)⟩,Z1750,(R u56 Z2844 56)⟩,⟨⟨(R u39 Z318 39),(R (R Z4862 u8 8) u36 36),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1170,(R (R Z7195 u16 16) u80 80),Z1170,Z1170⟩,Z2150,(R u127 Z3245 127)⟩,⟨⟨Z503,(R Z5426 u48 48),Z503,Z503⟩,⟨Z1344,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1344,Z1344⟩,(R u45 Z2312 45),Z3530⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6114,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1500,(R u49 Z2531 49),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4058 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z750,Z6258,Z750,Z750⟩,(R u29 Z1556 29),(R u113 Z2602 113)⟩,⟨⟨Z182,(R (R Z4553 u36 36) u38 38),Z182,Z182⟩,⟨(R u29 Z1051 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1051 29),(R u29 Z1051 29)⟩,Z1848,(R Z2971 u62 62)⟩,⟨⟨Z391,Z5036,Z391,Z391⟩,⟨Z1201,(R (R (R Z7400 u16 16) u28 28) u80 80),Z1201,Z1201⟩,Z2189,Z3333⟩,⟨⟨Z541,(R Z5618 u38 38),Z541,Z541⟩,⟨(R Z1385 u28 28),(R (R Z7521 u28 28) u64 64),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u126 (R u109 Z2363 109) 126),Z3594⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4190 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z894,(R (R Z6338 u16 16) u80 80),Z894,Z894⟩,(R (R Z1628 u28 28) u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨Z255,(R (R Z4735 u8 8) u84 84),Z255,Z255⟩,⟨Z1118,(R (R Z6937 u16 16) u80 80),Z1118,Z1118⟩,(R Z1920 u103 103),(R u127 Z3042 127)⟩,⟨⟨Z463,(R (R Z5198 u36 36) u84 84),Z463,Z463⟩,⟨(R Z1251 u120 120),(R (R Z7421 u16 16) u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2235,Z3427⟩,⟨⟨Z560,(R (R Z5797 u38 38) u48 48),Z560,Z560⟩,⟨Z1412,(R (R Z7729 u28 28) u64 64),Z1412,Z1412⟩,(R (R Z2485 u80 80) u104 104),Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4293 u48 48) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R Z6406 u28 28),Z936,Z936⟩,(R u49 (R u1 Z1675 1) 49),(R u126 Z2778 126)⟩,⟨⟨Z291,(R (R Z4804 u8 8) u38 38),Z291,Z291⟩,⟨Z1144,Z7093,Z1144,Z1144⟩,(R u39 Z2003 39),(R u126 Z3197 126)⟩,⟨⟨Z488,(R (R Z5335 u48 48) u84 84),Z488,Z488⟩,⟨Z1315,(R (R (R Z7442 u16 16) u28 28) u80 80),Z1315,Z1315⟩,Z2277,Z3488⟩,⟨⟨Z599,Z6030,Z599,Z599⟩,(R u29 Z1483 29),(R u113 Z2515 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4401 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z988,(R Z6510 u28 28),Z988,Z988⟩,Z1756,(R u56 Z2853 56)⟩,⟨⟨Z328,(R (R (R Z4871 u8 8) u38 38) u48 48),Z328,Z328⟩,⟨Z1175,Z7211,Z1175,Z1175⟩,Z2157,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z507,(R (R Z5464 u36 36) u38 38),Z507,Z507⟩,⟨Z1349,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1349,Z1349⟩,(R u109 Z2317 109),Z3540⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6130,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u29 Z1505 29),(R u113 Z2551 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4101 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z772 u80 80),(R (R Z6298 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u93 Z1580 93),(R u113 Z2612 113)⟩,⟨⟨(R Z191 u84 84),(R (R Z4572 u36 36) u48 48),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1076 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1858,(R u126 Z2989 126)⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z5079 u38 38) u84 84),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u56 Z1208 56),(R (R Z7407 u16 16) u80 80),(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2209,Z3341⟩,⟨⟨Z545,(R Z5658 u48 48),Z545,Z545⟩,⟨Z1391,Z7571,Z1391,Z1391⟩,(R u45 (R u39 Z2393 39) 45),Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4233 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z901,(R (R (R Z6346 u16 16) u64 64) u80 80),Z901,Z901⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u113 Z2713 113)⟩,⟨⟨Z275,(R Z4762 u8 8),Z275,Z275⟩,⟨Z1125,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1125,Z1125⟩,Z1967,(R u60 Z3054 60)⟩,⟨⟨Z471,(R Z5230 u48 48),Z471,Z471⟩,⟨(R u29 Z1255 29),(R (R Z7427 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2239,Z3437⟩,⟨⟨Z564,(R (R Z5970 u16 16) u80 80),Z564,Z564⟩,⟨Z1451,Z7818,Z1451,Z1451⟩,(R u49 Z2493 49),Z3710⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4314,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z954,Z6426,Z954,Z954⟩,(R u113 (R u65 Z1701 65) 113),(R u56 Z2791 56)⟩,⟨⟨Z295,(R Z4820 u8 8),Z295,Z295⟩,⟨Z1148,(R Z7169 u64 64),Z1148,Z1148⟩,(R u45 Z2095 45),(R u126 Z3202 126)⟩,⟨⟨Z495,(R (R Z5368 u48 48) u84 84),Z495,Z495⟩,⟨(R Z1329 u28 28),(R (R Z7455 u16 16) u80 80),(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R Z2291 u124 124),Z3495⟩,⟨⟨Z606,Z6050,Z606,Z606⟩,(R u93 Z1487 93),(R u113 Z2519 113),Z3830⟩⟩,⟨⟨⟨Z141,(R Z4449 u48 48),Z141,Z141⟩,⟨Z995,Z6546,Z995,Z995⟩,Z1765,(R u49 Z2902 49)⟩,⟨⟨Z334,(R Z4916 u48 48),Z334,Z334⟩,⟨Z1181,Z7283,Z1181,Z1181⟩,Z2166,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z512,(R Z5494 u48 48),Z512,Z512⟩,⟨Z1356,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1356,Z1356⟩,(R u109 Z2322 109),Z3563⟩,⟨⟨(R Z694 u16 16),(R (R Z6174 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u93 Z1528 93),(R u113 Z2555 113),(R Z3982 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3998 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z721 u80 80),Z6198,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u126 (R u93 Z1533 93) 126),(R u49 Z2578 49)⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R Z4494 u48 48),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1005,Z6638,Z1005,Z1005⟩,(R Z1812 u103 103),(R u113 Z2934 113)⟩,⟨⟨(R Z349 u103 103),(R Z4961 u48 48),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1193,(R (R Z7305 u16 16) u80 80),Z1193,Z1193⟩,Z2182,Z3318⟩,⟨⟨Z521,(R Z5552 u38 38),Z521,Z521⟩,⟨Z1375,(R Z7490 u28 28),Z1375,Z1375⟩,(R u45 Z2336 45),Z3570⟩⟩,⟨⟨⟨Z35,(R Z4126 u84 84),Z35,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z6314 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u93 Z1591 93),(R u113 Z2617 113)⟩,⟨⟨(R u65 Z221 65),(R Z4653 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,Z6806,Z1095,Z1095⟩,(R Z1867 u104 104),Z2999⟩,⟨⟨(R u65 Z441 65),(R Z5133 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u56 Z1219 56),(R (R (R Z7412 u16 16) u28 28) u80 80),(R u56 Z1219 56),(R u56 Z1219 56)⟩,Z2214,Z3372⟩,⟨⟨Z551,(R Z5711 u36 36),Z551,Z551⟩,⟨Z1396,(R Z7584 u28 28),Z1396,Z1396⟩,(R u109 Z2412 109),Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4256 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,Z6366,Z927,Z927⟩,(R Z1653 u80 80),Z2734⟩,⟨⟨Z284,(R (R Z4779 u8 8) u48 48),Z284,Z284⟩,⟨Z1133,(R (R Z7070 u16 16) u80 80),Z1133,Z1133⟩,(R Z1974 u104 104),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z476,(R (R Z5280 u38 38) u48 48),Z476,Z476⟩,⟨(R u93 Z1281 93),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2246,Z3456⟩,⟨⟨Z580,Z5990,Z580,Z580⟩,(R (R Z1465 u84 84) u124 124),(R u113 Z2508 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4350 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z979,Z6454,Z979,Z979⟩,(R (R Z1735 u36 36) u38 38),(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u39 Z315 39),(R (R Z4844 u8 8) u48 48),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1166,(R (R Z7189 u16 16) u80 80),Z1166,Z1166⟩,(R u109 Z2122 109),(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z500,(R (R (R Z5385 u38 38) u48 48) u84 84),Z500,Z500⟩,⟨Z1341,(R (R Z7468 u16 16) u80 80),Z1341,Z1341⟩,(R u45 Z2300 45),Z3508⟩,⟨⟨(R Z616 u80 80),Z6086,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u93 Z1494 93),(R u49 Z2528 49),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4031 u8 8) u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z746 u16 16),Z6238,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1553,(R u49 Z2589 49)⟩,⟨⟨Z176,(R Z4534 u48 48),Z176,Z176⟩,⟨Z1042,(R (R Z6779 u16 16) u80 80),Z1042,Z1042⟩,(R Z1817 u103 103),(R u60 Z2950 60)⟩,⟨⟨Z380,(R Z5007 u48 48),Z380,Z380⟩,⟨Z1198,(R Z7382 u64 64),Z1198,Z1198⟩,Z2186,Z3325⟩,⟨⟨Z531,(R Z5593 u48 48),Z531,Z531⟩,⟨(R Z1382 u28 28),Z7506,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u109 Z2360 109),Z3578⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4170 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z6330 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u127 (R u93 Z1595 93) 127),(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u65 Z233 65),(R Z4674 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R Z6833 u28 28),Z1114,Z1114⟩,Z1871,(R Z3025 u63 63)⟩,⟨⟨Z459,(R (R Z5160 u38 38) u48 48),Z459,Z459⟩,⟨Z1241,(R (R Z7418 u16 16) u80 80),Z1241,Z1241⟩,Z2225,Z3412⟩,⟨⟨Z557,(R Z5738 u48 48),Z557,Z557⟩,⟨Z1409,Z7667,Z1409,Z1409⟩,(R Z2482 u104 104),Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4280 u38 38) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z932 u84 84),Z6394,(R Z932 u84 84),(R Z932 u84 84)⟩,(R Z1657 u80 80),(R u126 Z2769 126)⟩,⟨⟨Z288,(R (R (R Z4790 u8 8) u38 38) u84 84),Z288,Z288⟩,⟨Z1140,(R (R Z7078 u16 16) u80 80),Z1140,Z1140⟩,(R u40 (R u39 Z1984 39) 40),(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z480,(R (R Z5318 u38 38) u84 84),Z480,Z480⟩,⟨(R u93 Z1293 93),(R (R (R Z7439 u16 16) u28 28) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2270,Z3463⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z6014,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,(R u29 Z1473 29),(R u113 Z2512 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4378,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z984 u84 84),Z6478,(R Z984 u84 84),(R Z984 u84 84)⟩,Z1751,(R u56 (R u40 Z2846 40) 56)⟩,⟨⟨(R u39 Z319 39),(R (R (R Z4863 u8 8) u36 36) u48 48),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1171,(R (R Z7196 u16 16) u80 80),Z1171,Z1171⟩,Z2151,(R u127 Z3246 127)⟩,⟨⟨Z504,(R Z5438 u48 48),Z504,Z504⟩,⟨Z1346,(R (R Z7474 u16 16) u80 80),Z1346,Z1346⟩,(R u109 Z2313 109),Z3531⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6118,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u29 Z1501 29),(R u49 Z2532 49),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z767,Z6270,Z767,Z767⟩,(R u29 Z1564 29),(R u113 Z2603 113)⟩,⟨⟨Z185,(R (R Z4556 u36 36) u38 38),Z185,Z185⟩,⟨(R u29 Z1056 29),(R (R Z6786 u16 16) u80 80),(R u29 Z1056 29),(R u29 Z1056 29)⟩,Z1852,(R u126 Z2978 126)⟩,⟨⟨(R Z400 u80 80),(R Z5037 u48 48),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1203,(R (R Z7402 u16 16) u80 80),Z1203,Z1203⟩,Z2197,Z3335⟩,⟨⟨Z542,(R (R Z5620 u38 38) u48 48),Z542,Z542⟩,⟨Z1388,Z7546,Z1388,Z1388⟩,(R u109 Z2364 109),Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4191 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z895,(R (R Z6341 u16 16) u80 80),Z895,Z895⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z264,(R (R Z4741 u8 8) u36 36),Z264,Z264⟩,⟨Z1119,(R (R Z6939 u16 16) u80 80),Z1119,Z1119⟩,Z1956,(R u127 Z3043 127)⟩,⟨⟨Z465,(R (R Z5203 u48 48) u84 84),Z465,Z465⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,Z2236,Z3432⟩,⟨⟨Z561,(R (R Z5802 u38 38) u48 48),Z561,Z561⟩,⟨Z1440,Z7734,Z1440,Z1440⟩,(R (R Z2486 u80 80) u104 104),Z3680⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4294 u48 48) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z941,Z6410,Z941,Z941⟩,(R u49 (R u1 Z1678 1) 49),(R u126 Z2780 126)⟩,⟨⟨Z292,(R Z4807 u8 8),Z292,Z292⟩,⟨Z1145,Z7112,Z1145,Z1145⟩,Z2083,(R u126 Z3198 126)⟩,⟨⟨Z489,(R (R Z5343 u38 38) u84 84),Z489,Z489⟩,⟨Z1316,(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),Z1316,Z1316⟩,Z2279,Z3489⟩,⟨⟨Z600,Z6034,Z600,Z600⟩,(R u93 Z1484 93),(R u113 Z2516 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4402 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z990,(R Z6518 u28 28),Z990,Z990⟩,Z1761,(R u56 (R u40 Z2859 40) 56)⟩,⟨⟨Z329,(R Z4883 u8 8),Z329,Z329⟩,⟨Z1177,(R Z7216 u28 28),Z1177,Z1177⟩,Z2158,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z508,(R (R Z5468 u36 36) u48 48),Z508,Z508⟩,⟨Z1353,(R (R Z7481 u16 16) u80 80),Z1353,Z1353⟩,(R u109 Z2318 109),Z3542⟩,⟨⟨Z671,Z6134,Z671,Z671⟩,(R u29 Z1506 29),(R u113 Z2552 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4102 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z773 u80 80),(R (R Z6302 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u93 Z1581 93),(R u113 Z2613 113)⟩,⟨⟨(R Z192 u84 84),(R Z4596 u38 38),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1077 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1859,(R u126 Z2990 126)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z5083 u48 48) u84 84),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u56 Z1210 56),(R (R Z7408 u16 16) u80 80),(R u56 Z1210 56),(R u56 Z1210 56)⟩,Z2210,Z3351⟩,⟨⟨Z546,(R (R Z5667 u36 36) u48 48),Z546,Z546⟩,⟨Z1392,Z7572,Z1392,Z1392⟩,(R u45 Z2395 45),Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4234 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,(R (R (R Z6347 u16 16) u64 64) u80 80),Z906,Z906⟩,Z1641,(R u113 Z2714 113)⟩,⟨⟨Z276,(R (R Z4763 u8 8) u48 48),Z276,Z276⟩,⟨Z1127,(R Z7042 u28 28),Z1127,Z1127⟩,Z1969,(R u60 Z3055 60)⟩,⟨⟨Z472,(R Z5242 u48 48),Z472,Z472⟩,⟨(R u29 Z1260 29),(R (R Z7428 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2240,Z3439⟩,⟨⟨Z565,Z5974,Z565,Z565⟩,(R (R Z1461 u84 84) u124 124),(R u49 Z2497 49),Z3715⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4326,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z957,Z6427,Z957,Z957⟩,(R u113 (R u65 Z1704 65) 113),(R u56 Z2794 56)⟩,⟨⟨Z296,(R (R Z4821 u8 8) u48 48),Z296,Z296⟩,⟨Z1154,Z7175,Z1154,Z1154⟩,(R u109 Z2110 109),(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z496,(R (R (R Z5373 u36 36) u38 38) u84 84),Z496,Z496⟩,⟨(R Z1330 u28 28),(R (R Z7456 u16 16) u80 80),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R Z2294 u124 124),Z3496⟩,⟨⟨Z607,(R Z6058 u28 28),Z607,Z607⟩,(R u93 Z1489 93),(R u113 Z2521 113),Z3835⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4450 u48 48),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z996,Z6554,Z996,Z996⟩,(R u39 Z1782 39),Z2916⟩,⟨⟨Z340,(R Z4932 u48 48),Z340,Z340⟩,⟨Z1184,(R (R (R Z7296 u16 16) u28 28) u80 80),Z1184,Z1184⟩,Z2175,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z513,(R Z5516 u48 48),Z513,Z513⟩,⟨Z1357,(R (R Z7486 u16 16) u80 80),Z1357,Z1357⟩,(R u109 Z2324 109),Z3564⟩,⟨⟨(R Z695 u16 16),Z6182,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u93 Z1529 93),(R u113 Z2556 113),(R (R Z3988 u8 8) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4002 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z722,Z6210,Z722,Z722⟩,(R u93 Z1534 93),(R u49 Z2579 49)⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R Z4495 u48 48),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1008,Z6658,Z1008,Z1008⟩,(R Z1813 u103 103),(R Z2942 u125 125)⟩,⟨⟨(R Z350 u103 103),(R Z4974 u48 48),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1195,(R Z7342 u64 64),Z1195,Z1195⟩,Z2183,Z3319⟩,⟨⟨Z522,(R (R Z5554 u38 38) u48 48),Z522,Z522⟩,⟨Z1376,Z7494,Z1376,Z1376⟩,(R u109 Z2356 109),Z3572⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4130,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z6315 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u127 (R u93 Z1592 93) 127),Z2628⟩,⟨⟨(R u65 Z226 65),(R Z4655 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1101,(R Z6807 u28 28),Z1101,Z1101⟩,Z1868,(R u60 Z3003 60)⟩,⟨⟨(R u65 Z446 65),(R Z5143 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1229,(R (R Z7414 u16 16) u80 80),Z1229,Z1229⟩,Z2215,Z3373⟩,⟨⟨Z554,(R (R Z5712 u36 36) u48 48),Z554,Z554⟩,⟨Z1401,(R Z7586 u28 28),Z1401,Z1401⟩,(R u127 (R u109 Z2420 109) 127),Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4258 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,Z6378,Z928,Z928⟩,Z1654,(R u56 Z2738 56)⟩,⟨⟨Z285,(R (R Z4784 u8 8) u84 84),Z285,Z285⟩,⟨Z1134,(R (R Z7073 u16 16) u80 80),Z1134,Z1134⟩,Z1975,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨Z477,(R Z5293 u48 48),Z477,Z477⟩,⟨(R u93 Z1286 93),(R (R (R Z7435 u16 16) u28 28) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u60 Z2252 60),Z3458⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5994,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u29 Z1468 29),(R u113 Z2509 113),Z3724⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4351 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z980,Z6458,Z980,Z980⟩,(R Z1736 u36 36),(R u56 Z2841 56)⟩,⟨⟨(R u39 Z316 39),(R Z4853 u8 8),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1167,(R (R (R Z7191 u16 16) u28 28) u80 80),Z1167,Z1167⟩,Z2133,(R u127 Z3242 127)⟩,⟨⟨Z501,(R (R Z5398 u48 48) u84 84),Z501,Z501⟩,⟨Z1342,(R (R Z7469 u16 16) u80 80),Z1342,Z1342⟩,(R u45 Z2304 45),Z3512⟩,⟨⟨(R Z617 u80 80),Z6106,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u93 Z1496 93),(R u49 Z2529 49),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4032 u8 8) u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z747 u16 16),Z6242,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u29 Z1554 29),(R u49 Z2590 49)⟩,⟨⟨Z178,(R Z4535 u48 48),Z178,Z178⟩,⟨(R u29 Z1044 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1846,(R u60 Z2961 60)⟩,⟨⟨Z382,(R (R Z5016 u36 36) u48 48),Z382,Z382⟩,⟨Z1199,(R (R Z7398 u16 16) u80 80),Z1199,Z1199⟩,Z2187,Z3327⟩,⟨⟨Z536,(R Z5603 u48 48),Z536,Z536⟩,⟨(R Z1383 u28 28),(R Z7511 u64 64),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u126 (R u109 Z2361 109) 126),Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4171 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z6334 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1606,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨Z244,(R Z4675 u48 48),Z244,Z244⟩,⟨Z1116,Z6863,Z1116,Z1116⟩,(R u109 Z1905 109),(R u127 Z3037 127)⟩,⟨⟨Z460,(R Z5173 u48 48),Z460,Z460⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z7419 u16 16) u80 80),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,Z2230,Z3413⟩,⟨⟨Z558,(R (R Z5769 u36 36) u48 48),Z558,Z558⟩,⟨Z1410,(R Z7687 u64 64),Z1410,Z1410⟩,(R (R Z2483 u80 80) u104 104),Z3644⟩⟩,⟨⟨⟨Z87,(R Z4286 u84 84),Z87,Z87⟩,⟨(R Z933 u84 84),(R Z6398 u64 64),(R Z933 u84 84),(R Z933 u84 84)⟩,(R Z1658 u80 80),Z2770⟩,⟨⟨Z289,(R (R Z4793 u8 8) u84 84),Z289,Z289⟩,⟨Z1142,(R (R Z7080 u16 16) u80 80),Z1142,Z1142⟩,(R u40 (R u39 Z1987 39) 40),(R u126 Z3195 126)⟩,⟨⟨Z483,(R (R Z5322 u48 48) u84 84),Z483,Z483⟩,⟨Z1304,(R (R (R Z7440 u16 16) u28 28) u80 80),Z1304,Z1304⟩,Z2272,Z3464⟩,⟨⟨Z593,Z6018,Z593,Z593⟩,(R u29 Z1474 29),(R u113 Z2513 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4382 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z985 u84 84),Z6487,(R Z985 u84 84),(R Z985 u84 84)⟩,Z1753,(R u56 (R u40 Z2850 40) 56)⟩,⟨⟨(R u39 Z320 39),(R (R Z4869 u8 8) u38 38),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1172,(R (R Z7200 u16 16) u80 80),Z1172,Z1172⟩,Z2152,(R u127 Z3255 127)⟩,⟨⟨Z505,(R Z5449 u48 48),Z505,Z505⟩,⟨Z1347,(R (R Z7475 u16 16) u80 80),Z1347,Z1347⟩,(R u109 Z2314 109),Z3536⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6122,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u29 Z1502 29),(R u113 Z2549 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z768,Z6278,Z768,Z768⟩,(R u29 Z1565 29),(R u113 Z2604 113)⟩,⟨⟨(R Z188 u84 84),(R (R Z4570 u36 36) u48 48),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u29 Z1057 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z1853,(R u126 Z2979 126)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5042 u48 48),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u56 Z1205 56),(R (R Z7404 u16 16) u80 80),(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2198,Z3337⟩,⟨⟨Z543,(R Z5633 u48 48),Z543,Z543⟩,⟨Z1389,(R Z7556 u64 64),Z1389,Z1389⟩,(R u126 (R u109 Z2365 109) 126),Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4198,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z896,(R (R Z6342 u16 16) u80 80),Z896,Z896⟩,(R (R Z1630 u16 16) u64 64),(R u49 Z2682 49)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4745 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1121,(R (R Z6940 u16 16) u80 80),Z1121,Z1121⟩,Z1957,(R u127 Z3044 127)⟩,⟨⟨Z466,(R Z5217 u48 48),Z466,Z466⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R (R Z7423 u16 16) u28 28) u80 80),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,Z2237,Z3433⟩,⟨⟨Z562,(R Z5838 u48 48),Z562,Z562⟩,⟨Z1442,Z7735,Z1442,Z1442⟩,(R (R Z2487 u80 80) u104 104),Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4295 u48 48) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z945,Z6414,Z945,Z945⟩,(R u49 (R u1 Z1679 1) 49),(R Z2783 u120 120)⟩,⟨⟨Z293,(R (R Z4808 u8 8) u48 48),Z293,Z293⟩,⟨Z1146,Z7114,Z1146,Z1146⟩,(R u45 Z2084 45),(R u126 Z3199 126)⟩,⟨⟨Z491,(R (R Z5347 u48 48) u84 84),Z491,Z491⟩,⟨Z1327,(R (R Z7451 u16 16) u80 80),Z1327,Z1327⟩,Z2281,Z3491⟩,⟨⟨Z601,(R (R Z6042 u16 16) u80 80),Z601,Z601⟩,(R u93 Z1485 93),(R u113 Z2517 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4403 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,(R (R Z6530 u28 28) u64 64),Z992,Z992⟩,Z1762,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z331,(R (R Z4884 u8 8) u48 48),Z331,Z331⟩,⟨Z1179,Z7232,Z1179,Z1179⟩,Z2159,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z509,(R (R Z5476 u38 38) u48 48),Z509,Z509⟩,⟨Z1354,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1354,Z1354⟩,(R u109 Z2319 109),Z3543⟩,⟨⟨Z688,Z6146,Z688,Z688⟩,(R u29 Z1508 29),(R u113 Z2553 113),(R Z3974 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4103 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z774 u80 80),(R (R (R Z6306 u16 16) u28 28) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u93 Z1582 93),(R u113 Z2614 113)⟩,⟨⟨(R Z193 u84 84),(R (R Z4601 u38 38) u48 48),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1082 93),Z6794,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1860,(R u126 Z2991 126)⟩,⟨⟨(R u1 Z408 1),(R Z5097 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1212,(R (R Z7409 u16 16) u80 80),Z1212,Z1212⟩,Z2211,Z3352⟩,⟨⟨Z547,(R (R Z5675 u38 38) u48 48),Z547,Z547⟩,⟨Z1393,(R Z7577 u64 64),Z1393,Z1393⟩,(R u45 (R u39 Z2397 39) 45),Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4235 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,Z6350,Z907,Z907⟩,Z1643,(R u113 Z2719 113)⟩,⟨⟨Z277,(R (R Z4768 u8 8) u84 84),Z277,Z277⟩,⟨Z1128,Z7054,Z1128,Z1128⟩,(R Z1971 u104 104),(R u60 Z3060 60)⟩,⟨⟨Z473,(R Z5253 u48 48),Z473,Z473⟩,⟨(R u29 Z1261 29),(R (R Z7430 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2241,Z3451⟩,⟨⟨Z567,Z5978,Z567,Z567⟩,(R Z1462 u124 124),(R u49 Z2505 49),Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4334 u38 38),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z959,Z6434,Z959,Z959⟩,(R u113 (R u65 Z1705 65) 113),(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨Z298,(R Z4832 u8 8),Z298,Z298⟩,⟨Z1155,Z7176,Z1155,Z1155⟩,(R u109 Z2115 109),(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z497,(R (R Z5376 u36 36) u84 84),Z497,Z497⟩,⟨(R Z1333 u28 28),(R (R Z7457 u16 16) u80 80),(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u45 Z2297 45),Z3498⟩,⟨⟨Z611,Z6062,Z611,Z611⟩,(R u93 Z1490 93),Z2522,Z3847⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4451 u48 48),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z999,Z6578,Z999,Z999⟩,(R Z1789 u36 36),(R u113 Z2921 113)⟩,⟨⟨Z343,(R (R Z4942 u36 36) u84 84),Z343,Z343⟩,⟨Z1186,(R (R Z7298 u16 16) u80 80),Z1186,Z1186⟩,Z2176,(R u127 Z3300 127)⟩,⟨⟨Z516,(R Z5527 u48 48),Z516,Z516⟩,⟨Z1358,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1358,Z1358⟩,(R u109 Z2326 109),Z3566⟩,⟨⟨(R Z718 u80 80),Z6186,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u126 (R u93 Z1530 93) 126),(R u113 Z2557 113),(R Z3990 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4006 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,Z6218,Z724,Z724⟩,(R u126 (R u93 Z1535 93) 126),(R u49 Z2587 49)⟩,⟨⟨Z172,(R Z4496 u48 48),Z172,Z172⟩,⟨(R Z1011 u28 28),Z6690,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R Z1814 u103 103),Z2946⟩,⟨⟨(R Z351 u103 103),(R Z4986 u48 48),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1196,(R Z7346 u28 28),Z1196,Z1196⟩,Z2184,Z3320⟩,⟨⟨Z524,(R Z5567 u48 48),Z524,Z524⟩,⟨Z1380,(R Z7501 u28 28),Z1380,Z1380⟩,(R u126 (R u109 Z2358 109) 126),Z3574⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4134,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z6322 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u93 Z1593 93),(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨(R u65 Z227 65),(R Z4656 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1107,Z6811,Z1107,Z1107⟩,(R Z1869 u104 104),(R u60 Z3008 60)⟩,⟨⟨(R u65 Z447 65),(R (R Z5148 u36 36) u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1230,(R (R Z7416 u16 16) u80 80),Z1230,Z1230⟩,Z2223,Z3375⟩,⟨⟨Z555,(R (R Z5720 u38 38) u48 48),Z555,Z555⟩,⟨Z1407,(R (R Z7587 u28 28) u64 64),Z1407,Z1407⟩,(R u109 Z2421 109),Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4270 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z930 u84 84),Z6386,(R Z930 u84 84),(R Z930 u84 84)⟩,(R Z1655 u80 80),(R u56 Z2747 56)⟩,⟨⟨Z286,(R (R Z4785 u8 8) u84 84),Z286,Z286⟩,⟨Z1137,(R (R Z7075 u16 16) u80 80),Z1137,Z1137⟩,(R Z1976 u104 104),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z478,(R Z5298 u48 48),Z478,Z478⟩,⟨(R u93 Z1287 93),(R (R (R Z7437 u16 16) u28 28) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u60 Z2258 60),Z3460⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z6002,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R u29 Z1469 29),(R u113 Z2510 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4352 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z982,Z6466,Z982,Z982⟩,Z1749,(R u56 (R u40 Z2843 40) 56)⟩,⟨⟨Z317,(R (R Z4854 u8 8) u48 48),Z317,Z317⟩,⟨Z1169,(R (R Z7193 u16 16) u80 80),Z1169,Z1169⟩,Z2136,(R u127 Z3243 127)⟩,⟨⟨Z502,(R (R Z5403 u48 48) u84 84),Z502,Z502⟩,⟨Z1343,(R (R Z7472 u16 16) u80 80),Z1343,Z1343⟩,(R u45 Z2307 45),Z3528⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6110 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R (R u93 Z1499 93) u125 125),(R u49 Z2530 49),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4054,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z748 u16 16),Z6246,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u29 Z1555 29),(R u49 Z2591 49)⟩,⟨⟨Z180,(R Z4536 u48 48),Z180,Z180⟩,⟨(R u29 Z1050 29),(R (R (R Z6782 u16 16) u28 28) u80 80),(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z1847,(R u60 Z2962 60)⟩,⟨⟨Z385,(R (R Z5024 u38 38) u48 48),Z385,Z385⟩,⟨Z1200,(R (R Z7399 u16 16) u80 80),Z1200,Z1200⟩,Z2188,Z3328⟩,⟨⟨Z539,(R (R Z5608 u36 36) u38 38),Z539,Z539⟩,⟨(R Z1384 u28 28),(R Z7516 u28 28),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u109 Z2362 109),Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4172 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,(R (R Z6335 u16 16) u80 80),Z883,Z883⟩,(R (R Z1627 u16 16) u28 28),(R (R Z2678 u84 84) u124 124)⟩,⟨⟨Z247,(R Z4676 u48 48),Z247,Z247⟩,⟨Z1117,(R (R (R Z6935 u16 16) u28 28) u80 80),Z1117,Z1117⟩,(R u109 Z1906 109),(R u127 Z3038 127)⟩,⟨⟨Z462,(R Z5178 u48 48),Z462,Z462⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z7420 u16 16) u80 80),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,Z2231,Z3422⟩,⟨⟨Z559,(R (R Z5774 u36 36) u48 48),Z559,Z559⟩,⟨Z1411,(R Z7719 u28 28),Z1411,Z1411⟩,(R Z2484 u80 80),Z3647⟩⟩,⟨⟨⟨Z88,(R Z4290 u84 84),Z88,Z88⟩,⟨Z934,Z6402,Z934,Z934⟩,(R u49 (R u1 Z1669 1) 49),(R u126 Z2777 126)⟩,⟨⟨Z290,(R (R (R Z4794 u8 8) u48 48) u84 84),Z290,Z290⟩,⟨Z1143,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1143,Z1143⟩,(R u39 Z1996 39),(R u126 Z3196 126)⟩,⟨⟨Z486,(R (R Z5330 u36 36) u84 84),Z486,Z486⟩,⟨Z1307,(R (R (R Z7441 u16 16) u28 28) u80 80),Z1307,Z1307⟩,Z2275,Z3465⟩,⟨⟨Z594,(R Z6026 u64 64),Z594,Z594⟩,(R u29 Z1477 29),(R u113 Z2514 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4386 u38 38),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z986 u84 84),(R Z6498 u28 28),(R Z986 u84 84),(R Z986 u84 84)⟩,Z1755,(R u56 (R u40 Z2852 40) 56)⟩,⟨⟨(R Z321 u8 8),(R (R Z4870 u8 8) u38 38),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1173,Z7203,Z1173,Z1173⟩,Z2156,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z506,(R Z5459 u48 48),Z506,Z506⟩,⟨Z1348,(R (R Z7477 u16 16) u80 80),Z1348,Z1348⟩,(R u109 Z2315 109),Z3539⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6126 u28 28),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u29 Z1503 29),(R u113 Z2550 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4096,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z771 u80 80),(R (R Z6294 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u29 Z1567 29),(R u113 Z2605 113)⟩,⟨⟨(R Z190 u84 84),(R (R Z4571 u36 36) u48 48),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1070 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1854,Z2982⟩,⟨⟨(R Z402 u104 104),(R Z5068 u48 48),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1206,(R (R Z7405 u16 16) u80 80),Z1206,Z1206⟩,Z2199,Z3339⟩,⟨⟨Z544,(R Z5638 u48 48),Z544,Z544⟩,⟨Z1390,(R Z7567 u28 28),Z1390,Z1390⟩,Z2382,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4210,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,(R (R Z6343 u16 16) u80 80),Z897,Z897⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u113 Z2708 113)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4746 u8 8) u48 48),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1122,(R (R Z6944 u16 16) u80 80),Z1122,Z1122⟩,Z1960,(R Z3049 u124 124)⟩,⟨⟨Z470,(R Z5226 u38 38),Z470,Z470⟩,⟨Z1254,(R (R Z7425 u16 16) u80 80),Z1254,Z1254⟩,Z2238,Z3434⟩,⟨⟨Z563,Z5962,Z563,Z563⟩,⟨Z1445,Z7738,Z1445,Z1445⟩,(R u49 Z2490 49),Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4296 u48 48) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z953,Z6422,Z953,Z953⟩,(R u113 (R u65 Z1695 65) 113),Z2787⟩,⟨⟨Z294,(R (R Z4816 u8 8) u36 36),Z294,Z294⟩,⟨Z1147,(R (R Z7127 u28 28) u64 64),Z1147,Z1147⟩,(R u45 Z2089 45),(R u126 Z3200 126)⟩,⟨⟨Z492,(R (R Z5358 u48 48) u84 84),Z492,Z492⟩,⟨(R Z1328 u28 28),(R (R Z7454 u16 16) u80 80),(R Z1328 u28 28),(R Z1328 u28 28)⟩,Z2283,Z3493⟩,⟨⟨Z605,Z6046,Z605,Z605⟩,(R u93 Z1486 93),(R u113 Z2518 113),Z3829⟩⟩,⟨⟨⟨Z139,(R Z4404 u48 48),Z139,Z139⟩,⟨Z993,Z6534,Z993,Z993⟩,Z1763,(R u49 Z2895 49)⟩,⟨⟨Z332,(R (R Z4889 u8 8) u48 48),Z332,Z332⟩,⟨Z1180,(R Z7242 u28 28),Z1180,Z1180⟩,Z2161,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z511,(R Z5489 u48 48),Z511,Z511⟩,⟨Z1355,(R (R Z7484 u16 16) u80 80),Z1355,Z1355⟩,(R u109 Z2321 109),Z3560⟩,⟨⟨(R Z692 u16 16),Z6154,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u93 Z1527 93),(R u113 Z2554 113),(R Z3978 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4104 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z776,(R (R (R Z6307 u16 16) u28 28) u80 80),Z776,Z776⟩,(R u127 (R u93 Z1583 93) 127),(R u113 Z2615 113)⟩,⟨⟨Z194,(R (R Z4603 u38 38) u48 48),Z194,Z194⟩,⟨(R u93 Z1083 93),(R Z6795 u28 28),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1864,Z2992⟩,⟨⟨(R u65 Z434 65),(R Z5110 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1214 56),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u56 Z1214 56),(R u56 Z1214 56)⟩,Z2212,Z3357⟩,⟨⟨Z548,(R Z5688 u48 48),Z548,Z548⟩,⟨Z1394,(R Z7581 u28 28),Z1394,Z1394⟩,(R u109 Z2409 109),Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4236 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z6354,Z908,Z908⟩,Z1647,(R u113 Z2720 113)⟩,⟨⟨Z282,(R (R Z4774 u8 8) u36 36),Z282,Z282⟩,⟨Z1131,(R (R Z7068 u16 16) u80 80),Z1131,Z1131⟩,(R Z1972 u104 104),(R u60 Z3066 60)⟩,⟨⟨Z474,(R Z5263 u48 48),Z474,Z474⟩,⟨(R u29 Z1267 29),(R (R Z7432 u16 16) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2242,Z3452⟩,⟨⟨Z569,Z5982,Z569,Z569⟩,(R (R Z1463 u84 84) u124 124),(R u113 Z2506 113),Z3718⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4336 u38 38),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z960,(R Z6446 u64 64),Z960,Z960⟩,Z1712,(R u127 Z2828 127)⟩,⟨⟨Z300,(R (R Z4833 u8 8) u48 48),Z300,Z300⟩,⟨Z1158,Z7181,Z1158,Z1158⟩,(R u109 Z2116 109),(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z498,(R (R (R Z5377 u36 36) u48 48) u84 84),Z498,Z498⟩,⟨Z1335,(R (R Z7458 u16 16) u80 80),Z1335,Z1335⟩,(R u45 Z2298 45),Z3500⟩,⟨⟨(R Z613 u80 80),Z6066,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u93 Z1491 93),(R u49 Z2525 49),Z3854⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4452 u48 48),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1001,Z6586,Z1001,Z1001⟩,Z1799,(R u113 Z2927 113)⟩,⟨⟨Z347,(R (R Z4943 u38 38) u84 84),Z347,Z347⟩,⟨Z1187,(R (R Z7301 u16 16) u80 80),Z1187,Z1187⟩,Z2177,(R u126 Z3306 126)⟩,⟨⟨Z518,(R Z5537 u48 48),Z518,Z518⟩,⟨Z1359,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1359,Z1359⟩,(R (R u109 Z2328 109) u125 125),Z3568⟩,⟨⟨(R Z719 u80 80),(R Z6189 u28 28),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u93 Z1531 93),(R u113 Z2558 113),(R Z3994 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22860 ok22860)
