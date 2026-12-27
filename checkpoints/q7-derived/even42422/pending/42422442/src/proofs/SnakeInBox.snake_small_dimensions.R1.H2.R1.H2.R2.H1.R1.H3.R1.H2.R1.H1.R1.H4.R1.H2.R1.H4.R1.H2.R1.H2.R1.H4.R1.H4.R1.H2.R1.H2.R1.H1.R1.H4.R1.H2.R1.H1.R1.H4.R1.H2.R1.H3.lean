import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s31119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 8560181064089500958776) (lf 57349)) (node (lf 125905692598437) (lf 918833285130903604) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 7084360458003596869660) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 882790749048438804) (lf 1925349) (lf 1925349))) (node (node (lf 40133852274697) (lf 3178869) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154485291) (lf 1144030862041055299) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 8265096200508301541416) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315497005) (lf 936857584546742342) (lf 7315497005) (lf 7315497005))) (node (node (lf 385039) (lf 878296495538143256) (lf 385039) (lf 385039)) (node (lf 12282388627) (lf 7527082309176361648144) (lf 12282388627) (lf 12282388627)) (node (lf 794705) (lf 9371810776238875213870) (lf 794705) (lf 794705)) (node (lf 13798732086116386258998) (lf 7674584201973245181964) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 3691175955) (lf 878296496611885096) (lf 3691175955) (lf 3691175955)) (node (lf 12416639157) (lf 6715398552731947221016) (lf 12416639157) (lf 12416639157)) (node (lf 1843413) (lf 9371864829330008408128) (lf 1843413) (lf 1843413)) (node (lf 2105537) (lf 1153049058022850582) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597579) (lf 3293511) (lf 1153051260133146692) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 954863187500105782) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 680003) (lf 8265006121918684200988) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 140747891458070) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460010125) (lf 7379382255796850196496) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 7822230229749414133804) (lf 13758980235) (lf 13758980235)) (node (lf 140203773452463) (lf 81372987424776) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957261) (lf 900827138058944536) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447589) (lf 8265006115321614434320) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734800) (lf 7822239241346715402292) (lf 123159329734800) (lf 123159329734800)) (node (lf 17249001717) (lf 82473304375316) (lf 17249001717) (lf 17249001717))) (node (node (lf 13745439023113) (lf 1008898681950724136) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416524441) (lf 7379517368183718068248) (lf 12416524441) (lf 12416524441)) (node (lf 1810635) (lf 9371909871923351961676) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 108863999754296) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 1153051262549065832) (lf 10000343173)) (node (lf 2751782949) (lf 963877535526600768) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 6420241649148895789096) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 16510050422) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932939) (lf 783715955024183312) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384971431) (lf 8264843985735028801552) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 7896107278036934131756) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 108860778528776) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 774704902311346204) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 6346382606463792283672) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262509764628) (lf 7896161325630509187124) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2105529) (lf 7305793440084505690132) (lf 2105529) (lf 2105529))) (node (node (lf 1269907) (lf 954857684640227372) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 8265060162915189489688) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 936833943771676680) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 134153707094086) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (node (lf 7046766601) (lf 1144024269602144328) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874309) (lf 7822239234749645635624) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 1071947981182058534) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479126669) (lf 954842291477438480) (lf 112710479126669) (lf 112710479126669)) (node (lf 532527) (lf 7822194185559232315408) (lf 532527) (lf 532527)) (node (lf 5436399631) (lf 7527082325669036064814) (lf 5436399631) (lf 5436399631)) (node (lf 16443662549) (lf 8707754990291166740488) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516071190661) (lf 900805692213452828) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 7379454317788934766616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1540295949585891350) (lf 7822338321638029361206) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1720444884832075838) (lf 130851950936086) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 157234323701774) (lf 1008901984982138926) (lf 157234323701774) (lf 157234323701774)) (node (lf 1548469) (lf 6641602571436743295004) (lf 1548469) (lf 1548469)) (node (lf 193520556802128) (lf 698139315632504846) (lf 193520556802128) (lf 193520556802128)) (node (lf 3211559) (lf 135255903092846) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 1153049060304551992) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 963869282075697204) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 8264952078723155656732) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 1071941933398343700) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869320014209030) (lf 3342709) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745452171) (lf 1144031961552699459) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 9371954888128416448552) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676941) (lf 1107994370387132486) (lf 15906676941) (lf 15906676941))) (node (node (lf 79174434898054) (lf 810737553325326360) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339638579221) (lf 9371756716550672252944) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436448841) (lf 7896125293534955274286) (lf 5436448841) (lf 5436448841)) (node (lf 16577880279) (lf 81373390077966) (lf 16577880279) (lf 16577880279))) (node (node (lf 84023517546404981246148614) (lf 819747494782369827) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107875993) (lf 7822203197156533583896) (lf 101717107875993) (lf 101717107875993)) (node (lf 1745049) (lf 8265105220901695832128) (lf 1745049) (lf 1745049)) (node (lf 3187075) (lf 114360215797796) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3375437) (lf 1153035867104346182) (lf 1089541)) (node (lf 100616656707719) (lf 1008906378532118582) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728707) (lf 8265042150715703230492) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 11141341222) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793297612932) (lf 3506559) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062952877763674276) (lf 8264825971336519286800) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162629) (lf 7527091331768779194412) (lf 59928820162629) (lf 59928820162629)) (node (lf 139654017663150) (lf 7305577260705321746440) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 114908697059465) (lf 954870333587488792) (lf 114908697059465) (lf 114908697059465)) (node (lf 103915996881045) (lf 8265042144118633463824) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 7379562419573154644020) (lf 14430150867) (lf 14430150867)) (node (lf 17249001657) (lf 91269397528596) (lf 17249001657) (lf 17249001657))) (node (node (lf 10330428896601853558792) (lf 810742494416699427) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1007677) (lf 8264961083723387158552) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 9371954913417183887446) (lf 1826971) (lf 1826971)) (node (lf 3178765) (lf 135252279214136) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 1144019869408149568) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575462789314) (lf 7527046293573482151976) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 747687708499165220) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932933) (lf 810727102260609040) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176664260774) (lf 7379454313390888255504) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724033677) (lf 7896125292435443646508) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880243) (lf 134149546344456) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 878297595318222876) (lf 29139004497941) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 7084252369413516525592) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443416773) (lf 9371909858729212428340) (lf 16443416773) (lf 16443416773)) (node (lf 1007731) (lf 8560181044298291658772) (lf 1007731) (lf 1007731))) (node (node (lf 1279072873654419468) (lf 1008913530458210348) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362575925) (lf 8265105198911463276568) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 698140415009931276) (lf 14832803997) (lf 14832803997)) (node (lf 3408159) (lf 129756331606096) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335497) (lf 963882476215304259) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101424440460528091144) (lf 7379562412976084877352) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1908841) (lf 891813891691561016) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 1008885487811190800) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362444817) (lf 6641611572038928285712) (lf 4362444817) (lf 4362444817)) (node (lf 7449665551) (lf 9371756733043346669614) (lf 7449665551) (lf 7449665551)) (node (lf 2007221) (lf 1153035862943596552) (lf 2007221) (lf 2007221))) (node (node (lf 6641530511650192507012) (lf 954852741669879836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 9371702677753190219800) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577650887) (lf 8265096208204882935862) (lf 16577650887) (lf 16577650887)) (node (lf 1153061708850118878) (lf 7231952421693516349462) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 417827) (lf 1144009973803499566) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 7822194192156302082076) (lf 1564735) (lf 1564735)) (node (lf 15101305041) (lf 747682759824424974) (lf 15101305041) (lf 15101305041)) (node (lf 3326247) (lf 17181884534) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 9076689904751377694788) (lf 1335429)) (node (lf 8412526040113757855906) (lf 1008913530995081268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231151800) (lf 7822239228152575868956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 828747553654112278) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325703) (lf 3277175) (lf 92919001325703) (lf 92919001325703)) (node (lf 3020251173) (lf 1144037463741677664) (lf 3020251173) (lf 3020251173)) (node (lf 15638012041) (lf 7379481350381815316524) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 1071971070926241872) (lf 1957999) (lf 1957999))) (node (node (lf 95667109314694) (lf 819744752580083736) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864341) (lf 7822239221555506102288) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 8265096203806836424750) (lf 6510223433) (lf 6510223433)) (node (lf 17114783927) (lf 135249460641806) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782145171) (lf 900812295390167080) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288703129) (lf 6715425574329711493144) (lf 106115288703129) (lf 106115288703129)) (node (lf 1646745) (lf 9371864833728054919240) (lf 1646745) (lf 1646745)) (node (lf 3293443) (lf 17181212708) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 1153052359779008582) (lf 4630585349)) (node (lf 127005875364007) (lf 1144021519950659638) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 8265060165114212745244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 13288824902) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033287691) (lf 878285499884830736) (lf 5033287691) (lf 5033287691)) (node (lf 1062952877763625100) (lf 6420169578360718196752) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947140) (lf 7379562415175108132908) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909421) (lf 82472499068936) (lf 909421) (lf 909421))) (node (node (lf 114358941237388) (lf 1008889885857701912) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002857885867424759956) (lf 8265060158517142978576) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 9371810779537410097204) (lf 1744981) (lf 1744981)) (node (lf 17248985321) (lf 114359142055956) (lf 17248985321) (lf 17248985321))) (node (node (lf 84122774184073) (lf 864785697394393132) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 7822284261949826400280) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 135250333098102) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 127556503011396) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3539287) (lf 13221798021) (lf 13221798021)) (node (lf 3825541157) (lf 954873083104755784) (lf 3825541157) (lf 3825541157)) (node (lf 1035945575395639430) (lf 7379481348182792060968) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 1044925283906158628) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 864770297789153296) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 8264898028930557345808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 8265096202707324796972) (lf 121509793800333) (lf 121509793800333)) (node (lf 64328208916533) (lf 8560036922513145774088) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 46732801187861) (lf 819744752848519196) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 7895909108658213191704) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002017000365523092) (lf 7822284278442500816950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753864851676) (lf 8707908119275567382548) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 846763051944411276) (lf 810743601377476654) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 6420223628153316507676) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 747682759690207244) (lf 15101321431) (lf 15101321431)) (node (lf 3522847) (lf 17181573200) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 1144026468625399884) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 9371810772940340330536) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638012073) (lf 891820488761327684) (lf 15638012073) (lf 15638012073))) (node (node (lf 7527046286980976582794) (lf 1143993478645571600) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 532521) (lf 7527055287578597376016) (lf 532521) (lf 532521)) (node (lf 1712209) (lf 7822239238048180518958) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 1153052355618258952) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957683957892) (lf 963877533110681628) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953542185) (lf 7084324427007554584600) (lf 35737953542185) (lf 35737953542185)) (node (lf 14430150857) (lf 7527172407557188288576) (lf 14430150857) (lf 14430150857)) (node (lf 1148553160883421374) (lf 8560172038198548529174) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1466531) (lf 878301994975412276) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 6641611578635998052380) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 936833944174329870) (lf 843877) (lf 843877)) (node (lf 3506485) (lf 8560118003799113007142) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 8781587035567761784900) (lf 1335431)) (node (lf 1368103) (lf 864791188510081078) (lf 1368103) (lf 1368103)) (node (lf 140750441906360) (lf 7379562406379015110684) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990819) (lf 1044920335768289302) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315234853) (lf 6420151563962208682000) (lf 7315234853) (lf 7315234853)) (node (lf 5167996939) (lf 9371729710346070769708) (lf 5167996939) (lf 5167996939)) (node (lf 8523735087) (lf 1099005862830047336) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973577) (lf 864774695835664408) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025198314593337364) (lf 7379562399781945344016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085524113) (lf 9371954891426951331886) (lf 123709085524113) (lf 123709085524113)) (node (lf 140204310421687) (lf 1153035863346249742) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870386017198226) (lf 954855490918711336) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416622745) (lf 7896017195049270280216) (lf 12416622745) (lf 12416622745)) (node (lf 680011) (lf 7896161338824648720460) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 130853024677926) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 8781713142954398154832) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 918841539252813888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7822338331541218279556) (lf 9371900838335818137628) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 15838961772) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 878294295977984016) (lf 13624254603) (lf 13624254603)) (node (lf 7449468967) (lf 7379400270195359711248) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939109294114897932) (lf 8265006130714777223212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893033) (lf 90169080578056) (lf 893033) (lf 893033))) (node (node (lf 1543675923) (lf 756694358065217564) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 8265105194513416765456) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 7822338320538517733428) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443580601) (lf 134150351650836) (lf 16443580601) (lf 16443580601))) (node (node (lf 12416393365) (lf 900827139401121836) (lf 12416393365) (lf 12416393365)) (node (lf 1564851) (lf 7822320290746845429784) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 738675560167014408) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 17181474884) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999397) (lf 963880277192015939) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 9371729708147047514152) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 882796796832153638) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720901) (lf 900827137522073616) (lf 86321394720901) (lf 86321394720901)) (node (lf 385069) (lf 6715389541134645952528) (lf 385069) (lf 385069)) (node (lf 8707854109071898132620) (lf 9371954890327439704108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13724904574675183108148) (lf 7674728314962298044424) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339626131) (lf 864780749122306076) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 6420223625954293252120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 7527172402059630149686) (lf 65426781003799) (lf 65426781003799)) (node (lf 134156258083004) (lf 108861718052886) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 8117414155484147122316) (lf 878307492130979886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 7822176177757792567324) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1044920335097200652) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 17181769832) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3260777) (lf 13356032135) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 1008922875703066708) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614601) (lf 7896125290236420390952) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 1098986071620747332) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154255887) (lf 878287699444989976) (lf 3154255887) (lf 3154255887)) (node (lf 3691421747) (lf 9371729694952907980816) (lf 3691421747) (lf 3691421747)) (node (lf 5436448785) (lf 7527136368864564609070) (lf 5436448785) (lf 5436448785)) (node (lf 69826975162455) (lf 90169349013516) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1677910023) (lf 1144003926019784732) (lf 1677910023) (lf 1677910023)) (node (lf 11511025036863824265240) (lf 7895981166252251250712) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101255833) (lf 9371846814931498893376) (lf 15101255833) (lf 15101255833)) (node (lf 17249067233) (lf 8560226081394077073430) (lf 17249067233) (lf 17249067233))) (node (node (lf 88255274378863047984037892) (lf 900818892459933748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516143) (lf 7822203199355556839452) (lf 516143) (lf 516143)) (node (lf 843843) (lf 1071934784895041550) (lf 843843) (lf 843843)) (node (lf 3277113) (lf 7305793459875714990136) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 1153030368606601272) (lf 548869)) (node (lf 125906229469349) (lf 918841538447507508) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 7379508363183486566428) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 891797948303196180) (lf 1990885) (lf 1990885))) (node (node (lf 79790579942186610048679940) (lf 3195253) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745468587) (lf 1144030866671910996) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 9371900844932887904296) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726093) (lf 1044943975603830854) (lf 15906726093) (lf 15906726093))) (node (node (lf 96216999387275) (lf 783709901133471768) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308953267) (lf 7822230214356251344912) (lf 16308953267) (lf 16308953267)) (node (lf 6510223377) (lf 7896107279136445759534) (lf 6510223377) (lf 6510223377)) (node (lf 13798700558169410289718) (lf 8781587004781436207116) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5838659603) (lf 783718705078321192) (lf 5838659603) (lf 5838659603)) (node (lf 106115288719529) (lf 7084333434206809341976) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101239449) (lf 7896161332227578953792) (lf 15101239449) (lf 15101239449)) (node (lf 17248821441) (lf 9003083047152732979222) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1153052359644790852) (lf 1335443)) (node (lf 100617059377319) (lf 954863182198366262) (lf 100617059377319) (lf 100617059377319)) (node (lf 1614019) (lf 9371810766343270563868) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 140747555692566) (lf 7047258149) (lf 7047258149))) (node (node (lf 6198790635083801870468) (lf 3408255) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304812884133) (lf 7526956208386795044880) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053954476615417994) (lf 8264952087519248678956) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017663206) (lf 6051198663690790535176) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5435957257) (lf 918817891968114712) (lf 5435957257) (lf 5435957257)) (node (lf 101716973625493) (lf 9371810759746200797200) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329702032) (lf 7896026217641687826484) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023669) (lf 6789077440436839301140) (lf 2023669) (lf 2023669))) (node (node (lf 31337759301653) (lf 1008913530189774888) (lf 31337759301653) (lf 31337759301653)) (node (lf 7084382990303170461848) (lf 7527091320773662916632) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1810587) (lf 9371954907919625748556) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 114361557975096) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 1153052362060709992) (lf 11074084997)) (node (lf 22542605918217) (lf 1008911880586788928) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839069255) (lf 6641602578033813061672) (lf 5839069255) (lf 5839069255)) (node (lf 1892455) (lf 16509788278) (lf 1892455) (lf 1892455))) (node (node (lf 24740957921293) (lf 783705504496336912) (lf 24740957921293) (lf 24740957921293)) (node (lf 131404458746023) (lf 9371648630159615164432) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 8265042159511796252716) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662547) (lf 114358336749576) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 878296495806578716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 6420169582758764707864) (lf 65424633258007) (lf 65424633258007)) (node (lf 14295916741) (lf 8265096207105371308084) (lf 14295916741) (lf 14295916741)) (node (lf 1908921) (lf 7674728321559367811092) (lf 1908921) (lf 1908921))) (node (node (lf 1269899) (lf 963864884029186092) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 9371864807339775852568) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 698136016963354636) (lf 1843421) (lf 1843421)) (node (lf 3490077) (lf 135253218738246) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999369) (lf 954875282128011340) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 7896026211044618059816) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1098969578946330662) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 954870333050617872) (lf 112711552868493) (lf 112711552868493)) (node (lf 385041) (lf 7895981161854204739600) (lf 385041) (lf 385041)) (node (lf 7449747471) (lf 7822230230848925761582) (lf 7449747471) (lf 7449747471)) (node (lf 16443662517) (lf 1153030365385375752) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136316053) (lf 900827138327379996) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 7527028270378879615000) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 7896125297933001785398) (lf 14430134471) (lf 14430134471)) (node (lf 14093884496544902529086) (lf 134150485868566) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 303139) (lf 1008901980485607470) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 6715389547731715719196) (lf 12684992669) (lf 12684992669)) (node (lf 23623114832) (lf 698140415144149006) (lf 23623114832) (lf 23623114832)) (node (lf 3227943) (lf 17181818990) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 7674737355146901635140) (lf 1106053)) (node (lf 125905692565637) (lf 963877534721294388) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581121) (lf 9371756723147742019612) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 10403102742) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869320014209028) (lf 3162487) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15772016811) (lf 1144031966183538774) (lf 15772016811) (lf 15772016811)) (node (lf 15638077641) (lf 6641611587432091074604) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 140750777180230) (lf 15906676909) (lf 15906676909))) (node (node (lf 783705509597364358) (lf 810731500307120152) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64324987412517) (lf 7084369458605781860368) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223437) (lf 8265060175009817395246) (lf 6510223437) (lf 6510223437)) (node (lf 16577880247) (lf 91268994875406) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615582834835) (lf 819747502097350696) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639145) (lf 7895990173451506008088) (lf 12416639145) (lf 12416639145)) (node (lf 1843401) (lf 9371909865326282195008) (lf 1843401) (lf 1843401)) (node (lf 3195139) (lf 127554355527716) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3391821) (lf 8707908146763358076998) (lf 872488965)) (node (lf 127005875314855) (lf 1008913531129298998) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734412161093) (lf 9371846795140289593372) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 12349300792) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793767399558) (lf 3539327) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1062944631225090188) (lf 9371630615761105649680) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 7822239236948668891180) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017630382) (lf 7674512142180183867400) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 114908697043081) (lf 963859940656201752) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322458773) (lf 9371846788543219826704) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 7527136372163099492404) (lf 16309215443) (lf 16309215443)) (node (lf 2023657) (lf 101165002326036) (lf 2023657) (lf 2023657))) (node (node (lf 1261038683667218452) (lf 810742501865848876) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 516147) (lf 9371765728147973521432) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 85221547401228) (lf 1728667) (lf 1728667)) (node (lf 3195149) (lf 17181376568) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 7046766631) (lf 1144019866924638272) (lf 7046766631) (lf 7046766631)) (node (lf 963880284776317062) (lf 7822194198753371848744) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 828752501791981604) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 819734301515366416) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071952929991475342) (lf 7527028265980833103888) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510062301325) (lf 8265060173910305767468) (lf 121510062301325) (lf 121510062301325)) (node (lf 1108019665060905138) (lf 135249057988616) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 46731190542357) (lf 810737553593761820) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 7379400274593406222360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295802005) (lf 9371954894725486215220) (lf 14295802005) (lf 14295802005)) (node (lf 1007723) (lf 8560226080294565445652) (lf 1007723) (lf 1007723))) (node (node (lf 1279072875734867988) (lf 1144008874291871788) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4362575917) (lf 9371909843336049639448) (lf 4362575917) (lf 4362575917)) (node (lf 1810637) (lf 10403020812) (lf 1810637) (lf 1810637)) (node (lf 3440927) (lf 130855843250256) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 1008918473160097859) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101532530700077023240) (lf 7527136365566029725736) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047028777) (lf 936849887965347896) (lf 7047028777) (lf 7047028777))) (node (node (lf 6346382602072256233604) (lf 1008913528579162128) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 532525) (lf 6715398548333900709904) (lf 532525) (lf 532525)) (node (lf 1504262754050588742) (lf 7084369475098456277038) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16443547829) (lf 8707908112678497615880) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822122132367603810436) (lf 954848888547205148) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558569) (lf 6420241640352802766872) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430036119) (lf 8265105215404137693238) (lf 14430036119) (lf 14430036119)) (node (lf 1153061708850118846) (lf 9076626829067826954262) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1351843) (lf 1144021519413788718) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 7895981168451274506268) (lf 4362592311) (lf 4362592311)) (node (lf 17248821469) (lf 828747553117241358) (lf 17248821469) (lf 17248821469)) (node (lf 3375413) (lf 8560181053094384680996) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1153030369411907652) (lf 1597573)) (node (lf 8412490009117514285188) (lf 1144013272338382900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151800) (lf 7896026204447548293148) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 882790749182656534) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 3309943) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020251149) (lf 5756068777307456864272) (lf 3020251149) (lf 3020251149)) (node (lf 8560226109437932765320) (lf 7822203208151649861676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8523735147) (lf 1098992668690514000) (lf 8523735147) (lf 8523735147))) (node (node (lf 1187857) (lf 819738699561877528) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 7896026197850478526480) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223377) (lf 9371900848231422787630) (lf 6510223377) (lf 6510223377)) (node (lf 16577781975) (lf 17181032462) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145159) (lf 900827139132686376) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526453) (lf 7084360455804573614104) (lf 12953526453) (lf 12953526453)) (node (lf 1008923978503880856) (lf 9371900862525073948744) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3318163) (lf 101166210285606) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3539277) (lf 8707908152260916215888) (lf 1409392645)) (node (lf 127005875298439) (lf 900825483422752832) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 9371864809538799108124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 13288562758) (lf 15638241477) (lf 15638241477))) (node (node (lf 9814001136676590682123) (lf 734172510832263184) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 1433647) (lf 6641530507245635469328) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 7527136367765052981292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909417) (lf 7231799291609604079624) (lf 909417) (lf 909417))) (node (node (lf 114358941237384) (lf 1008913529116033048) (lf 114358941237384) (lf 114358941237384)) (node (lf 9002839869819446395028) (lf 9371864802941729341456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135158341) (lf 7527172400960118521908) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105589) (lf 127553281785876) (lf 2105589) (lf 2105589))) (node (node (lf 10268893321) (lf 864785690951942188) (lf 10268893321) (lf 10268893321)) (node (lf 1548467) (lf 7896071238244798824472) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 698134917183275016) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 129755526299716) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 2751766537) (lf 954873077803057219) (lf 2751766537) (lf 2751766537)) (node (lf 1646665) (lf 7527055300772736909352) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1071946881670430756) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 878307490117713936) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154485289) (lf 9371702673355143708688) (lf 3154485289) (lf 3154485289)) (node (lf 130305886822541) (lf 9371900847131911159852) (lf 130305886822541) (lf 130305886822541)) (node (lf 1675403390463279188) (lf 7231952413996934955016) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 83418980840614172431630340) (lf 819740898585133084) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505339063) (lf 8264843990133075312664) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 7896071254737473241142) (lf 1761367) (lf 1761367)) (node (lf 140753864851644) (lf 1153049057888632852) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 990878240020267148) (lf 819750800632234030) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 6641584557038233780252) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 882790748511567884) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 129757942218856) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 828755251310133384) (lf 963886879429279828) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 7527172394363048755240) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 936856485035114564) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7527046286980775231620) (lf 1144021517400522768) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 335889) (lf 7822203192758487072784) (lf 335889) (lf 335889)) (node (lf 5436448841) (lf 8264961095818015064110) (lf 5436448841) (lf 5436448841)) (node (lf 16443416757) (lf 78074720927756) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309060) (lf 1008895937198424092) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953542169) (lf 7379472332187444281368) (lf 35737953542169) (lf 35737953542169)) (node (lf 1761493) (lf 7822320312737077985344) (lf 1761493) (lf 1761493)) (node (lf 2105599) (lf 8781532967083465801750) (lf 2105599) (lf 2105599))) (node (node (lf 1351717) (lf 864790095440904244) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 6715398554930970476572) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 936826796073680910) (lf 942181) (lf 942181)) (node (lf 3424567) (lf 7305793449980110340134) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1153035866970128452) (lf 1597575)) (node (lf 30239724216359) (lf 878307492667850806) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 7527136358968959959068) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1071941933532561430) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261111941) (lf 3219847) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315234829) (lf 6641512492847125954576) (lf 7315234829) (lf 7315234829)) (node (lf 876619) (lf 7084360466799689891884) (lf 876619) (lf 876619)) (node (lf 909359) (lf 1108013062084804712) (lf 909359) (lf 909359))) (node (node (lf 44531361898505) (lf 878307490654584856) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973740197) (lf 7527136352371890192400) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734856) (lf 7084369478396991160372) (lf 123159329734856) (lf 123159329734856)) (node (lf 140204310323383) (lf 8707908115977032499214) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7896026202252887867526) (lf 954870334661230632) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288604825) (lf 8264952076524132401176) (lf 106115288604825) (lf 106115288604825)) (node (lf 1558312547454173258) (lf 8265096220299510841420) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3482023) (lf 135251071254566) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 1153051260938453072) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 954868679756505152) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412634141899923931268) (lf 8265105201110486532124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 15838699628) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 774708755769425936) (lf 13624270987) (lf 13624270987)) (node (lf 7449468943) (lf 7526974222785304559632) (lf 7449468943) (lf 7449468943)) (node (lf 114912724082885) (lf 9371810775139363586092) (lf 114912724082885) (lf 114912724082885)) (node (lf 893009) (lf 91268592222216) (lf 893009) (lf 893009))) (node (node (lf 10134659219) (lf 756690503801831452) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 9371909838938003128336) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544200348022960848916) (lf 7896125296833490157620) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007225) (lf 135249863294996) (lf 2007225) (lf 2007225))) (node (node (lf 12416393353) (lf 918841537910636588) (lf 12416393353) (lf 12416393353)) (node (lf 1564843) (lf 9371846792941266337816) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 828747552714588168) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 114362497499206) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 4764803079) (lf 4764803079)) (node (lf 57727112224777) (lf 963880284506996808) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 7527082322370501181480) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 891803996086911014) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743109) (lf 918823943845543952) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362461225) (lf 7084324422609508073488) (lf 4362461225) (lf 4362461225)) (node (lf 8707854107422429315212) (lf 6715425586424339398702) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1675403389523623988) (lf 8707745983091911983112) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 117110136283283) (lf 864776894858919964) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 6641584554839210524696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 7896107283534492270646) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 114359276273686) (lf 2089087) (lf 2089087))) (node (node (lf 19193315342) (lf 900827139535339566) (lf 19193315342) (lf 19193315342)) (node (lf 1581245) (lf 8264898035527627112476) (lf 1581245) (lf 1581245)) (node (lf 193520556802128) (lf 1071941932861472780) (lf 193520556802128) (lf 193520556802128)) (node (lf 3309861) (lf 130857722298476) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 1008922871206674499) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13490512009) (lf 8265060171711282511912) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 1107993270875504708) (lf 16040943819) (lf 16040943819))) (node (node (lf 139279) (lf 878294296514854936) (lf 139279) (lf 139279)) (node (lf 12282405043) (lf 6715425569931664982032) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 7822284274044454305838) (lf 6510223433) (lf 6510223433)) (node (lf 69826975031351) (lf 130851279847436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3691192343) (lf 1144000075715338268) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719541) (lf 8264916047727113371672) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761481) (lf 7822338327135587500096) (lf 1761481) (lf 1761481)) (node (lf 17249067201) (lf 8707800033984021921814) (lf 17249067201) (lf 17249067201))) (node (node (lf 88255274414891845003001860) (lf 900818886352986164) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 7895990175650529263644) (lf 8523341871) (lf 8523341871)) (node (lf 942147) (lf 1107970730014720014) (lf 942147) (lf 942147)) (node (lf 3326265) (lf 7674728341350577111096) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 548871) (lf 3522875) (lf 8560226100085774745656) (lf 548871)) (node (lf 125905424130181) (lf 954862087988478004) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819292335) (lf 7527082315773431414812) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 936833944576983060) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605864921497911300) (lf 3277173) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234443) (lf 1008923970718318659) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 8265105207707556298792) (lf 15638012101) (lf 15638012101)) (node (lf 15906726061) (lf 1071965573368102982) (lf 15906726061) (lf 15906726061))) (node (node (lf 96216999387271) (lf 783715955561054232) (lf 96216999387271) (lf 96216999387271)) (node (lf 8929043885775664726162) (lf 7896017190651223769104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 663569) (lf 9371846805035894243374) (lf 663569) (lf 663569)) (node (lf 13798732086115580952630) (lf 1153035863212032012) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 47832446984211) (lf 810740302842593320) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719513) (lf 7379481339386699038744) (lf 106115288719513) (lf 106115288719513)) (node (lf 1745097) (lf 8265096213702441074752) (lf 1745097) (lf 1745097)) (node (lf 17248821441) (lf 91270471270436) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3375433) (lf 8560226107782356140102) (lf 1597587)) (node (lf 96218610196615) (lf 954870335600754742) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630403) (lf 7822320292945868685340) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 11007123492) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379382255801213173892) (lf 3441023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739076749) (lf 7822104113566684741648) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 9371756731943835041836) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983726) (lf 6789068426640514777096) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 79724190736521) (lf 954852741401444376) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 7527172381168909221904) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008921229187940496) (lf 8264961099116549947444) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577896633) (lf 7305586274501646270484) (lf 16577896633) (lf 16577896633))) (node (node (lf 31337759301641) (lf 1144021519011135528) (lf 31337759301641) (lf 31337759301641)) (node (lf 516157) (lf 7822239225953552613400) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 9371909876321398472788) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 127555697705016) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 1153052362329145452) (lf 13221568645)) (node (lf 57727112241189) (lf 1008911876090257472) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 7084324435803647606824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 2097307) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143965709) (lf 878297594512916496) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 6346436645261274316816) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 9371846803936382615596) (lf 121510062301381) (lf 121510062301381)) (node (lf 16443662515) (lf 127552476479496) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 783715955829489692) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 6641530511643681980440) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443416787) (lf 9371900851529957670964) (lf 16443416787) (lf 16443416787)) (node (lf 1153056760913526968) (lf 8560172037099036901396) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1286173) (lf 1008900885470511148) (lf 1286173) (lf 1286173)) (node (lf 855787295240175770) (lf 7896161310237346398232) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101304989) (lf 698139315498287116) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 17181491270) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335525) (lf 954875276826345539) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 8264961092519480180776) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1107976778201088038) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 963877532305375248) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362444841) (lf 8264916043329066860560) (lf 4362444841) (lf 4362444841)) (node (lf 5033746447) (lf 7896017207143898185774) (lf 5033746447) (lf 5033746447)) (node (lf 2007269) (lf 8560226073697495678984) (lf 2007269) (lf 2007269))) (node (node (lf 99516339626117) (lf 918820090991370268) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 7895963151853741735960) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134423) (lf 8265060179407863906358) (lf 14430134423) (lf 14430134423)) (node (lf 141304358953199) (lf 135249997512726) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 319523) (lf 1008913530592428078) (lf 319523) (lf 319523)) (node (lf 1548461) (lf 7084324429206577840156) (lf 1548461) (lf 1548461)) (node (lf 15101321425) (lf 10403037198) (lf 15101321425) (lf 15101321425)) (node (lf 3260711) (lf 135256305746036) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 8560181070686570725444) (lf 1138821)) (node (lf 125906229436549) (lf 1008905283517022260) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 7084369465202851627036) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 738675561106538518) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432583) (lf 3211639) (lf 84122371432583) (lf 84122371432583)) (node (lf 8633859947400709554314) (lf 1144037461594194016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399305) (lf 6715398563727063498796) (lf 14027399305) (lf 14027399305)) (node (lf 15906480301) (lf 140750776918086) (lf 15906480301) (lf 15906480301))) (node (node (lf 95667176464522) (lf 878300893584719896) (lf 95667176464522) (lf 95667176464522)) (node (lf 31339638464533) (lf 7379517363785671557136) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395921) (lf 9371864819434403758126) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114783975) (lf 114358739402766) (lf 17114783975) (lf 17114783975))) (node (node (lf 118207768879251) (lf 864783498371137576) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 8264925054926368129048) (lf 12416639129) (lf 12416639129)) (node (lf 15101141145) (lf 9371954901322555981888) (lf 15101141145) (lf 15101141145)) (node (lf 3219847) (lf 130852890460196) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 1153049061244076102) (lf 1409359877)) (node (lf 127004935774343) (lf 1144014371850010678) (lf 127004935774343) (lf 127004935774343)) (node (lf 55531042086981) (lf 7822338307344378200092) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 13154607172) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793767399556) (lf 734170311808974864) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1062952877763674252) (lf 6198808649475800924176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51132458639373) (lf 8264961094718503436332) (lf 51132458639373) (lf 51132458639373)) (node (lf 1144045712696983726) (lf 8559955857719852957704) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 79724123619464) (lf 963853888912908312) (lf 79724123619464) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 7822338300747308433424) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 7896071253637961613364) (lf 14430134419) (lf 14430134419)) (node (lf 16577798329) (lf 107762072190996) (lf 16577798329) (lf 16577798329))) (node (node (lf 1261038683667218440) (lf 878300894926897196) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1007679) (lf 7379562404179991855128) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 90170356359204) (lf 1663131) (lf 1663131)) (node (lf 3244301) (lf 108864805060676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3473751) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999399) (lf 1144021520621748288) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035937878814244998) (lf 8264916056523206393896) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 882795697320525860) (lf 7986798663) (lf 7986798663))) (node (node (lf 80999653353768227677749252) (lf 878301992559493136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176664260750) (lf 7822176171160722800656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323533) (lf 9371864818334892130348) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 17180983304) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 810733699330375708) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 7526974227183351070744) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443416725) (lf 7379562420672666271798) (lf 16443416725) (lf 16443416725)) (node (lf 17248985325) (lf 8707800032884510294036) (lf 17248985325) (lf 17248985325))) (node (node (lf 1279072875734867980) (lf 1144021519279570988) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4362575901) (lf 9371954879332323426328) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 9396248588) (lf 14832738461) (lf 14832738461)) (node (lf 3473695) (lf 134154378182736) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 1144026466477916236) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 7896071247040891846696) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282128667113555558440) (lf 1044936279022436408) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7526974222789667537028) (lf 1143993478645309456) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 368657) (lf 7084333429808762830864) (lf 368657) (lf 368657)) (node (lf 1504246260973486094) (lf 7379517380278345973806) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16443416757) (lf 1153049057083326472) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309074) (lf 954870333855924252) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558553) (lf 6641602569237720039448) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 9371909859828724056118) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153061708849987774) (lf 1153022669743390742) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1368227) (lf 819754091852234787) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 8264916049926136627228) (lf 4362592303) (lf 4362592303)) (node (lf 17248821457) (lf 882790748645785614) (lf 17248821457) (lf 17248821457)) (node (lf 3391797) (lf 8707908128071660404772) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 8560226106682844512324) (lf 1138823)) (node (lf 8412526037914533249156) (lf 1144021519816441908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140750441922748) (lf 8264961085922410414108) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925283) (lf 891797948437413910) (lf 1925283) (lf 1925283))) (node (node (lf 92918464454789) (lf 3342711) (lf 92918464454789) (lf 92918464454789)) (node (lf 4094009381) (lf 6198790635077291409424) (lf 4094009381) (lf 4094009381)) (node (lf 630859) (lf 7895990184446622285868) (lf 630859) (lf 630859)) (node (lf 8523735143) (lf 1107999867945271376) (lf 8523735143) (lf 8523735143))) (node (node (lf 9346855575561) (lf 878301993096364056) (lf 9346855575561) (lf 9346855575561)) (node (lf 93089501971846011145191444) (lf 8264961079325340647440) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724066449) (lf 8265105211006091182126) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577781943) (lf 7674737325460087685134) (lf 16577781943) (lf 16577781943))) (node (node (lf 819738705199775878) (lf 918826693899681832) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101716973658265) (lf 7379508360984463310872) (lf 101716973658265) (lf 101716973658265)) (node (lf 761939) (lf 9371909869724328706120) (lf 761939) (lf 761939)) (node (lf 3326211) (lf 114360350015526) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 8781695128555888640080) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 900827140743299136) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943859833552900) (lf 7896161312436369653788) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 13959913552) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 878287698908119056) (lf 9597722763) (lf 9597722763)) (node (lf 7449468971) (lf 6715317483540607893520) (lf 7449468971) (lf 7449468971)) (node (lf 100344827885064449117683724) (lf 7822284272944942678060) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909393) (lf 7674521149379438624776) (lf 909393) (lf 909393))) (node (node (lf 114358941221000) (lf 1143997876692082712) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002857884217955877012) (lf 8265096187314162008080) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 46734814781461) (lf 7822320306140008218676) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248985273) (lf 129752305074196) (lf 17248985273) (lf 17248985273))) (node (node (lf 12416393367) (lf 878307491996762156) (lf 12416393367) (lf 12416393367)) (node (lf 1548459) (lf 8265006119719660945432) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 698136016694919176) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 134153572876356) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 7046766629) (lf 954873085252239432) (lf 7046766629) (lf 7046766629)) (node (lf 44535120453701) (lf 7822203205952626606120) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 140748495478820) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787531) (lf 900809545336029200) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362461229) (lf 6420241635954756255760) (lf 4362461229) (lf 4362461229)) (node (lf 8117504253868195217548) (lf 8265105209906579554348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1675403390463279156) (lf 7674674271766769500168) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 86321931657363) (lf 878301993364799516) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107859607) (lf 9371648634557661675544) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 8265006136212335362102) (lf 65426781003847) (lf 65426781003847)) (node (lf 140753864720572) (lf 101165136543766) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 990895282651873428) (lf 878301994572759086) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 7084306414808068325404) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 891797947766325260) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 134155988795496) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962468516) (lf 963886874261880899) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14027399367) (lf 9371846801737359360040) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 1044942876092203076) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980976582788) (lf 734172511369134104) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 532497) (lf 7895990169053459496976) (lf 532497) (lf 532497)) (node (lf 6510223437) (lf 9371765740242601426990) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 81373255860236) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1008892084880957468) (lf 1237015) (lf 1237015)) (node (lf 31339638497305) (lf 7527046284777389129752) (lf 31339638497305) (lf 31339638497305)) (node (lf 14430150809) (lf 7896107289032050409536) (lf 14430150809) (lf 14430150809)) (node (lf 17249067233) (lf 1153029266813255702) (lf 17249067233) (lf 17249067233))) (node (node (lf 29140078370853) (lf 864790088998453300) (lf 29140078370853) (lf 29140078370853)) (node (lf 516151) (lf 7084333436405832597532) (lf 516151) (lf 516151)) (node (lf 827459) (lf 1044920335231418382) (lf 827459) (lf 827459)) (node (lf 3473719) (lf 8707800042780114944038) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 8707908145663846449220) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 900819985864613942) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 581699) (lf 7822284264148849655836) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1098963531296833558) (lf 1876069) (lf 1876069))) (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403915789) (lf 6715299469142098378768) (lf 59926403915789) (lf 59926403915789)) (node (lf 614411) (lf 7379508371979579588652) (lf 614411) (lf 614411)) (node (lf 8523735087) (lf 1108016360619688046) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 900809545872900120) (lf 5435957263) (lf 5435957263)) (node (lf 99517816152213) (lf 7822284257551779889168) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229187940496) (lf 7379517383576880857140) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140204310192311) (lf 1153049057485979662) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386017198214) (lf 963877533915988008) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953526441) (lf 9371756720948718764056) (lf 12953526441) (lf 12953526441)) (node (lf 1827037) (lf 9371900864724097204300) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 17181229094) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 1153052360450097232) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 954870336271843392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 9371909845535072895004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 15973179502) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 774698305241579536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 7822122127965194256400) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323595) (lf 7527172396562072010796) (lf 130306155323595) (lf 130306155323595)) (node (lf 860241) (lf 101164197019656) (lf 860241) (lf 860241))) (node (node (lf 12013707411) (lf 878294296783290396) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 9371954874934276915216) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879316) (lf 8265060178308352278580) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105577) (lf 17181081620) (lf 2105577) (lf 2105577))) (node (node (lf 828746454143238280) (lf 954857684640038947) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 7822338305145354944536) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 882790748243132424) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 127556637229126) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 1543626759) (lf 1543626759)) (node (lf 3825541129) (lf 1008916280780783688) (lf 3825541129) (lf 3825541129)) (node (lf 44535120453641) (lf 7822230227550390878248) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 936839992360697894) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787525) (lf 918813493921603600) (lf 112709673787525) (lf 112709673787525)) (node (lf 385065) (lf 7379472327789397770256) (lf 385065) (lf 385065)) (node (lf 8707854109071898083468) (lf 7084360467899201519662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007283) (lf 1153029265873731592) (lf 2007283) (lf 2007283))) (node (node (lf 99516339658901) (lf 878307490923020316) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076626847213796245654) (lf 6715371531134182948888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1540295949585891398) (lf 8265042165009354391606) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 1720444884832141422) (lf 127553416003606) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 19193643030) (lf 918829992434565166) (lf 19193643030) (lf 19193643030)) (node (lf 12685058221) (lf 9371702679952213475356) (lf 12685058221) (lf 12685058221)) (node (lf 193520556802128) (lf 1107970729880502284) (lf 193520556802128) (lf 193520556802128)) (node (lf 3326245) (lf 135255768875116) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 1044936279962452104) (lf 1008922877850550356) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147913) (lf 9371864816135868874792) (lf 128106595147913) (lf 128106595147913)) (node (lf 1071986469458493610) (lf 140750642962500) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3154255887) (lf 774708756306296856) (lf 3154255887) (lf 3154255887)) (node (lf 12148170899) (lf 7084360451406527102992) (lf 12148170899) (lf 12148170899)) (node (lf 663625) (lf 7896071250339426730030) (lf 663625) (lf 663625)) (node (lf 13798732086116386390102) (lf 135249326424076) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5838675991) (lf 1144021518205829148) (lf 5838675991) (lf 5838675991)) (node (lf 101717107974313) (lf 9371720692151699734552) (lf 101717107974313) (lf 101717107974313)) (node (lf 14430052505) (lf 7896125303430559924288) (lf 14430052505) (lf 14430052505)) (node (lf 141304358772929) (lf 1153035863883120662) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 99517413531813) (lf 900827139937992756) (lf 99517413531813) (lf 99517413531813)) (node (lf 1040447) (lf 8264925057125391384604) (lf 1040447) (lf 1040447)) (node (lf 106994141370981130044981282) (lf 10403086356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 8560172056890246201400) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548883) (lf 3350935) (lf 1153035866164822072) (lf 548883)) (node (lf 99517413499013) (lf 954870335466537012) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 7896017197248293535772) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 1044920335634071572) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869319544422404) (lf 3309941) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772000427) (lf 1008923977362178134) (lf 15772000427) (lf 15772000427)) (node (lf 13490495625) (lf 9371909852132142661672) (lf 13490495625) (lf 13490495625)) (node (lf 130307900154029) (lf 1098987171132375110) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 783705509597364358) (lf 878297595049787416) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482805) (lf 8264952072126085890064) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 7822338317239982850094) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783987) (lf 8707908114877520871436) (lf 17114783987) (lf 17114783987))) (node (node (lf 5838921751) (lf 878300894658461736) (lf 5838921751) (lf 5838921751)) (node (lf 12953526455) (lf 7527055291976643887128) (lf 12953526455) (lf 12953526455)) (node (lf 14295834777) (lf 9371900858127027437632) (lf 14295834777) (lf 14295834777)) (node (lf 3162371) (lf 101166076067876) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 8707800060372300988486) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 963877534855512118) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663171) (lf 7896107269240841109532) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 11006861348) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454313395251101828) (lf 3473791) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 846771849111306380) (lf 7895891089861657165840) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 42336231399437) (lf 7084369473998944649260) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877742) (lf 7231790284410349322248) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697059469) (lf 954846689523949592) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025301) (lf 7822320286348798918672) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 9371765743541136310324) (lf 5839167571) (lf 5839167571)) (node (lf 2105591) (lf 90169885884436) (lf 2105591) (lf 2105591))) (node (node (lf 31337759285257) (lf 783720904101576748) (lf 31337759285257) (lf 31337759285257)) (node (lf 499763) (lf 7896026202248525037592) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 9371954912317672259668) (lf 1827019) (lf 1827019)) (node (lf 3457291) (lf 130854232637496) (lf 3457291) (lf 3457291)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (node (lf 3825541159) (lf 1008913531800387648) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044231) (lf 7379472340983537303592) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 2097275) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217707533) (lf 810737552788455440) (lf 42334217707533) (lf 42334217707533)) (node (lf 855780147877691534) (lf 6420223621556246741008) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323589) (lf 7822338316140471222316) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577880275) (lf 129751499767816) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 783712101566103580) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 6715317487938654404632) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482325) (lf 8265105214304626065460) (lf 16443482325) (lf 16443482325)) (node (lf 1040507) (lf 7674737328758622568468) (lf 1040507) (lf 1040507))) (node (node (lf 1279055281468375052) (lf 1008900880973979692) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1548349) (lf 9371900836136794882072) (lf 1548349) (lf 1548349)) (node (lf 1810645) (lf 666609718919331852) (lf 1810645) (lf 1810645)) (node (lf 3359007) (lf 127557308317776) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 954875284275494988) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 9371765736944066543656) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 140748629696550) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093893) (lf 1008895936393117712) (lf 112710479093893) (lf 112710479093893)) (node (lf 368681) (lf 9371720687753653223440) (lf 368681) (lf 368681)) (node (lf 7449698319) (lf 8264952088618760306734) (lf 7449698319) (lf 7449698319)) (node (lf 2007253) (lf 8707800026287440527368) (lf 2007253) (lf 2007253))) (node (node (lf 117110136348821) (lf 918841536836894748) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813353) (lf 8264898033328603856920) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967038151) (lf 9371864823832450269238) (lf 14967038151) (lf 14967038151)) (node (lf 141304358887615) (lf 17181098006) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 352291) (lf 1144009971319816227) (lf 352291) (lf 352291)) (node (lf 1548445) (lf 7527046286976412385308) (lf 1548445) (lf 1548445)) (node (lf 17248821471) (lf 738675560569667598) (lf 17248821471) (lf 17248821471)) (node (lf 3309863) (lf 17181868148) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 8707755023276515573828) (lf 1204357)) (node (lf 6641602578041397330052) (lf 1008905279020490804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115624304824) (lf 7527091322972686172188) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 747682760361295894) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454791) (lf 3252619) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417261) (lf 1144037459110920259) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 7084333445201925619756) (lf 128107132035209) (lf 128107132035209)) (node (lf 1067481769849749676) (lf 1044949473161969744) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95667176464518) (lf 819738698689306648) (lf 95667176464518) (lf 95667176464518)) (node (lf 64325255864357) (lf 7527091316375616405520) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448785) (lf 7896161322331974303790) (lf 5436448785) (lf 5436448785)) (node (lf 17114783959) (lf 130851414065166) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615582834823) (lf 878307491728326696) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288703145) (lf 9371729699350954491928) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843353) (lf 7822338331533634011208) (lf 1843353) (lf 1843353)) (node (lf 3260675) (lf 135250937036836) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 1153051260267364422) (lf 2483101701)) (node (lf 100617059360903) (lf 1144014369366499382) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412128261) (lf 7896125283639350624284) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 13154345028) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 684626312694005776) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 6346382602065745772560) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 9371765739143089799212) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976937) (lf 9002677715489687502856) (lf 7449976937) (lf 7449976937))) (node (node (lf 936828446616682632) (lf 963877532842246168) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424759972) (lf 7896125277042280857616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 8265006135112823734324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023609) (lf 108861583835156) (lf 2023609) (lf 2023609))) (node (node (lf 1261038683667202056) (lf 819749701120606252) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 11585104751533025017898) (lf 7527136356769936703512) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 999920077649821850) (lf 130852286586990) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3195157) (lf 114362363281476) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 918844288233209928) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 9371720700947792756776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 891802896575283236) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017446539126980612) (lf 864780748316999696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664227982) (lf 7895963147455695224848) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629957) (lf 7896161321232462676012) (lf 130306960629957) (lf 130306960629957)) (node (lf 64329148440629) (lf 6789149491433807593480) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 29139004465157) (lf 878300893853155356) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 7822122132363240767512) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 7527136373262611120182) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443613405) (lf 1153035863748902932) (lf 16443613405) (lf 16443613405))) (node (node (lf 10478164998020038557708) (lf 810743593928343587) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4094074925) (lf 6346436651858344083484) (lf 4094074925) (lf 4094074925)) (node (lf 1810589) (lf 738675560435449868) (lf 1810589) (lf 1810589)) (node (lf 3490079) (lf 135253889826896) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 10134610055) (lf 10134610055)) (node (lf 128104447385737) (lf 1144026463994478659) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512069) (lf 8265006128515753967656) (lf 13490512069) (lf 13490512069)) (node (lf 15638257833) (lf 1071957876786708536) (lf 15638257833) (lf 15638257833))) (node (node (lf 7527046280383705464964) (lf 1144003925214478352) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362412049) (lf 7379481334988652527632) (lf 4362412049) (lf 4362412049)) (node (lf 1504262754050588686) (lf 7527091332868290822190) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16443547861) (lf 1153051256106614792) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230218758660702340) (lf 963856087936163868) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772715033) (lf 6715389545532692463640) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101255893) (lf 9371954895824997842998) (lf 15101255893) (lf 15101255893)) (node (lf 1153061708313116862) (lf 7674728322658879438870) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1400995) (lf 819754099167117364) (lf 1400995) (lf 1400995)) (node (lf 532543) (lf 9371720694350722990108) (lf 532543) (lf 532543)) (node (lf 1153045214564942032) (lf 891797947900542990) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 8781695104366632828964) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 8707800059272789360708) (lf 1204359)) (node (lf 8412526040113556504708) (lf 864791194952532022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750441922744) (lf 9371765730346996776988) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990851) (lf 936833944711200790) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499205) (lf 3449251) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020201997) (lf 6346364587667236257808) (lf 3020201997) (lf 3020201997)) (node (lf 7181279307) (lf 8264925065921484406828) (lf 7181279307) (lf 7181279307)) (node (lf 1040495) (lf 1071984265065775208) (lf 1040495) (lf 1040495))) (node (node (lf 1140973581) (lf 864780748853870616) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 9371765723749927010320) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556881) (lf 9371909855430677545006) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577650871) (lf 8781587005880947834894) (lf 16577650871) (lf 16577650871))) (node (node (lf 963853893275631750) (lf 918841537642201128) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622761) (lf 7527082313574408159256) (lf 12416622761) (lf 12416622761)) (node (lf 761931) (lf 9371954905720602493000) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 127554489745446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 1153049061915164752) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 918839882200670272) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670172896167502018) (lf 8265096193911231774748) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 15570526312) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 756694357259911184) (lf 11476770955) (lf 11476770955)) (node (lf 3154436111) (lf 7084252365015470014480) (lf 3154436111) (lf 3154436111)) (node (lf 100344827939109294114947084) (lf 7896071249239915102252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315726417) (lf 8559964864919107715080) (lf 7315726417) (lf 7315726417))) (node (node (lf 1204243) (lf 1144021517937393688) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 9371900831738748370960) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 9371846808334429126708) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007273) (lf 130851816718356) (lf 2007273) (lf 2007273))) (node (node (lf 10268876937) (lf 900814494413422636) (lf 10268876937) (lf 10268876937)) (node (lf 1548443) (lf 9371810764144247308312) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 10402988040) (lf 6510321693) (lf 6510321693)) (node (lf 3424537) (lf 135253084520516) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 1543577607) (lf 1543577607)) (node (lf 31338833158153) (lf 963880282359513160) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 8264925063722461151272) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 828753601303609382) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 900799095143686160) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154485265) (lf 6641602564839673528336) (lf 3154485265) (lf 3154485265)) (node (lf 8707800064226900869260) (lf 9371909854331165917228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1675403390463148084) (lf 8560117987306438590472) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 99516071190675) (lf 864776894657355804) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 6346436649659320827928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 9371810780636921724982) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753327849660) (lf 107762206408726) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 990895282651873420) (lf 864786796906020910) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559213) (lf 7527028272577902870556) (lf 12953559213) (lf 12953559213)) (node (lf 139653010940118) (lf 936833944040112140) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227941) (lf 135255500439656) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 13355901063) (lf 13355901063)) (node (lf 1044928033423917192) (lf 963886881576763476) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035271) (lf 7822338313941447966760) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 1071964473856475204) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 702645109250031640) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 8264925050528321617936) (lf 1466419) (lf 1466419)) (node (lf 663629) (lf 7379562416274619760686) (lf 663629) (lf 663629)) (node (lf 69826975260759) (lf 6051198665889813790732) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1677910035) (lf 1008913529384468508) (lf 1677910035) (lf 1677910035)) (node (lf 35737953443865) (lf 7822194189957278826520) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843415) (lf 8265042170506912530496) (lf 1843415) (lf 1843415)) (node (lf 17249067201) (lf 1153030366324899862) (lf 17249067201) (lf 17249067201))) (node (node (lf 88255274414894044227608610) (lf 878307492533633076) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341879) (lf 7527055294175667142684) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 1071941932995690510) (lf 942183) (lf 942183)) (node (lf 3506487) (lf 8707908129171172032550) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335435) (lf 3211591) (lf 1153049061109858372) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 918834390481076278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 7896071240443822080028) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1107970730551590934) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125901) (lf 7084234350616960499728) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 7527082324569524437036) (lf 15772262603) (lf 15772262603)) (node (lf 140203773485231) (lf 140753461534830) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140957193) (lf 900803493190197272) (lf 1140957193) (lf 1140957193)) (node (lf 134702322573461) (lf 7896071233846752313360) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912656949392) (lf 7527091336166825705524) (lf 114912656949392) (lf 114912656949392)) (node (lf 9372058511608756486326) (lf 1153051256509267982) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1253401) (lf 1008898686447255592) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 7084369463003828371480) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 8265105227498765598796) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 107764488110136) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 8781713156148537688168) (lf 9463472261)) (node (lf 1384489) (lf 963875879145463872) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 9371954881531346681884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 16375570548) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 878296495001272336) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 7895909104260166680592) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 7822320301741961707564) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986913395) (lf 107761266884616) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 774708756574732316) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 6198808653873847435288) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308434414017740820) (lf 9371864822732938641460) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17248886969) (lf 7231952420594004721684) (lf 17248886969) (lf 17248886969))) (node (node (lf 1286299) (lf 954857689941966892) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 7896125281440327368728) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 891797947497889800) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 129755660517446) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 7046897705) (lf 1144024264971190339) (lf 7046897705) (lf 7046897705)) (node (lf 57729259986953) (lf 9371756729744811786280) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1044926383417786406) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293082253) (lf 918841536031588368) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362461201) (lf 7527046280379342618640) (lf 4362461201) (lf 4362461201)) (node (lf 7449747527) (lf 7379508373079091216430) (lf 7449747527) (lf 7449747527)) (node (lf 16443662517) (lf 7674737322161552801800) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525703317) (lf 900809546141335580) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651826838) (lf 7084306412609045069848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1540278906820018198) (lf 9371846809433940754486) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1720444884832141374) (lf 129752439291926) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 19193643022) (lf 954858789453594670) (lf 19193643022) (lf 19193643022)) (node (lf 12685058205) (lf 6420241642551826022428) (lf 12685058205) (lf 12685058205)) (node (lf 23623114844) (lf 140747891376140) (lf 23623114844) (lf 23623114844)) (node (lf 3162407) (lf 17181802604) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 1144030864524427348) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 7896161319033439420456) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 140750642700356) (lf 1941613) (lf 1941613))) (node (node (lf 122891) (lf 774702703288090648) (lf 122891) (lf 122891)) (node (lf 16308936883) (lf 7379508356586416799760) (lf 16308936883) (lf 16308936883)) (node (lf 5436416017) (lf 8265006131814288850990) (lf 5436416017) (lf 5436416017)) (node (lf 13798732086116386390070) (lf 17181016076) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 47832447000599) (lf 774711505823563816) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 6641611576436974796824) (lf 101717107974297) (lf 101717107974297)) (node (lf 1761433) (lf 8265060184905422045248) (lf 1761433) (lf 1761433)) (node (lf 2105569) (lf 8707908120375079010326) (lf 2105569) (lf 2105569))) (node (node (lf 95119098552453) (lf 918833290969448500) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575607) (lf 9371729701549977747484) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 738675560972320788) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 9076680890955053170744) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p31119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45760f2915c9097212c44b8856a1570d5485551938c92208a8c8c8630bb5463e30f913ea25b19d4896518da236020a226c657084a01b4226518b8ca619ca36cc6290a6e1b620dbc1b7008202a2242c633090945962e985ee890b152c24247fd91421ff41d7482383ca09248b247a3883a1e943d1880710be208c3f3844502fe459a8c4c62f0111461e30886a6a30b0cec8b35183836e010405251818ce202928bfc4250cae11f4226517d8e2e0d7221ec423087945ee30086a6a2f30ed416347b191321ec28bbc33b04411346211804b09a1222e410888b0e05022e0f2808aa2eb04e40c451738c1a183c01351718566042a8b7c41d068e455c8b3915fa2be2082268c4d30875130626884c10b5d45b633a86a322531c1c30d488b90be224a40cc1ed04751e4e3c988188c9f2264445408b8c9e44a2044c6750d1d00060448001011545ae20d80310865445633a86a6890b108c24248158f7a1f22382c28b07891c0688a88148bef1c142fb8700a2d307943278347044112160278484a2cf07943288220890b121421e5165856e087a8b1c87b0cd945862a5816aa2bf217c3f3515d8572087a887c42508e6443a8adc079216d1b06360863d0c35456631e8549222141962119064a29b0d1c8a64f01805e00ac78051578c9a156c222515590be1e8a1afc1b300d202a21aec35d07720d7a8a9c03f024a44da87ec1e321f945360f2914ca2a3003c0058194a29f002c0cb514d8c9201841104449884a11223d9c87d0f65452e138849101554526039844c866f1c3c388819886670cdc1d98332a28f415c0ee50ab80f242aa8a2c5690891450e2ce819d880e1db20ccc19d002e066286ec71121b9098e8a182631f16095c7d2426384b6098c7c351439d8a3af412c8eb8a2830ec43ba876ea27f191c33643538cea1a921a8c35306a20f1289ec40506ad44ee30c802683f3078c01a829d03f144e609d816ea26f02d40775135880242e2899c39d0159201645583af10222012898c8a50fe7225c3f941d7837e075a897c1c3037e03b2441c89b110544b63b286a2a25707bc1428026a2530cf411051278802103a892c2b30d4d448e20e80650889221643e8884a2430bec1e2511f876e0f0c153511d83da197c30d511b8fbe1e7a2b2c1410aca14ba88cc2690cbe01ac11c5117810a1f563ea911591361e8240ec085103a22643cf511385060b1a420c897108144462118487221f011421e510d90c6177a218c41b0861442e44c881ca21344247cb82411f15442612a824b1f09441e2d185ad09a944160f181f8a207106c3108461086144063d687d6a1ff1b0c2d750fd861a188c01c81faa1f71bcc3aa50f9827605aa07ac4950b6a12ca078c0f1001a03d287bc5d50e3a1db287ac3f502f60772879c3f90202077a377c6ef0dc2186a876c86910d6203225cc5d321d912d625a8597097143c62d985daa1df171c3738758a1db1df4875c4030edd10663cc87ca882f172c3ab41738eaa1d5c36086370c3505b60b6800f02e502b620c83b1082d02ae056800b01551e3602784388f1700243c6878aa1d319ec25150e78e0e1db42d286ca8ec317843b090e5913e2182871c8650f6f225c3db50e18c6610da86fc62303f1431621290c4a1bb101c3b550db86060f1286cc2fb06b11fe643e87f8a1af108c0f58051004d133e31c84cf086d4356868866c8f5f226c3d747938f26221a869cdf70b5d43468658876a19f1904028843aa19b217c40c50cb91361f52864c477218f195c86150c58ad611d422747dd827a0f123cbc7970fb902f60e180bc8897109422550c3884a113285dc665059142de21290ba8f3b1f442f0879d10d91f1e85b87c6a1831a4416650bf89da41863cd87cc9073418441c50bd8cea1a8a85dc665089908f60f6823ca1730a0c16648358bc220d485bc8a110c107562e481d488a3109422850b5884a199422850a7837e429a859c1ed0cca08f25cdc3d90829223e83c8b9a902f205c3d6c88f0f5942c61ed8414a14b06fc85250af914220d2856c89b102942ae332823a908f228442350a98f7a218a3cdc79b1071213e435884e8f331e6442547f7909e21ac3fb5097837e425a853c5cd214b0f640eb50a39032217c3ed50a18b96136a84fc3d72101413e2e6904ea13b1fbc44b87bea12f173c84b509b8386042284cc2f505c22bba84bc3e703ad425632d86a2a1270a0c164509183ea3e1a847c60b0c221a8a846c5ff0c021a8a845c7470d2e1d72844c3d7081d421e1c89052a10b0d84168c3bf05a1420e0f781f1078941fe3a383f10d2e41fc206508185060ab283fd0510ec141f61f2868d0eb141ee40587bd913a1ef283cc1fd07ba0a9a3f6c89d0fd941de21384290b5d41d646c88d5004d41ce293853ca0e3149c2b0506f85f641b614183dd078941ae17582f515b941a61ef815d2095419e0eb81d307be05ba832c63d0879418e3e987df91321f7a355c10120c51aa635486090d55418e34d8f0e821f03ec82d410d821a0054087480f8f3a203a437c7470ec11e263c4886f0bf9418643f88a6a0b71d1c82d505f9012417645087c6a0b71a5c1fe876120b3077c82bc8a90f9f21ac3e7489f9142227a82ac38f20a70f542075051913e2284404504f837e03a41f181d6a09b14042f041d5837e057c0ea504b837e0752824c5b7079a072a823c3ef03b9) (ReplayFast.packedGroup 6 0x72a934c86f107213ba933c167209549961c980aca4c71ba43aa5261900222a292fc8410a7149763738754a4b7100420a45458a8a16ba92cc5c52361495e37d875e86170c2c3fe5255879e16e4065925382a2073a928c39b0159493e846918aa49b20bc3e0524b808602a2427c84f1151492631f8210a48f128c2d7524581be075a3dac7bd0f69414e1ff837b20a5490e0ba86f506b5490611182c6a14b1714852523f8b8a075a8f8c077089546a61ff838508251e9e31691f0893b09448f8434588fa46a21a0c0550232020a14ac1a723de1f5400040b383c610743d0879f21961f7c88591052292111414a8291068a0d040c287a70f161274059523da3e2047c88b523b827a0c1291cc07123ad48de017811f222e486a91ac2c5022148ce2e9876ca46301cc3e151bf8a6e46fa917d0ad00b2079401886210f1610cc218849d245b16e427788538f36214a44bc071112d48ae324866ca4531e7c3ef8868a24b449410f51878c16461a909c6412425168631685a0a44f04cc07852258d8a0c12911c64100a24782910c5ed0a410cae026863f0656085290fc8490ab948760258438a37311bc8dc521b8c4647c290cc64100a210fa90bc031010d48562d7813f0a5d46560158055232942ae13290aaa427014421e52118ace158c2d75163a2aa458a907c46d10d548363109206a417152c3c652098c5a10c488284a5051e44da240c633090221aa8d6c04f235921ae025886aa40f10cc21885b9240b149c901c4b7105e214a8aec62b23e1192e325915ca403192c411467d861e19f28ffc62d086147e632b91f88cfb18ac0fd449f893e19f28fec2fb06b547ee042911b043d47e623b9140a3ef199411c420f8642083a8fac06b015131ce2558c72a3e71ec43e9517180ce049405a9170a3e300d414b9104a3df00ec18681faa3db018419d8220a3d7210442a51e98c7e0852051c0a3014d479e17d840506b506361ee9080828706340a151e584960adc62851e388024152150c81b0f2e07ea107c2a1041d478640c8239042a0b0c10951df82ee1e1a8eec8050ec5435612c862321a9476e036917ea3b3011424480a6a2ef0f7c2e6904a8b4300f421981fb0a6245da26ec649049e087a26bc4d70b4213728e0c7df22e2452400e91c0a2e3194403287df22e2087a8ebc2c523ab197c11e4897858a225a881c877215a13e488151d38dba186a14fc385081d02de14f8679016d47462ef91cf8ffe218a8e6c2fb0659472e42c88788a9f0a2c30d40a38b22028a146c54f087d02de05b828c902f194c88a46258c4a02bc01b829b019e205c21851c98b861d428e3c7bd20910d3e030834ea38b21d489f51c38cea1b028e0c339033545be01b916ea37f18a421951bd82fa05ec6ad51bb82fe11128dcc54b087946de15b821ea36b0114319843aa3670bec19751b187b2412a8d7c139006602bc3c551ad8a9e41928d5c06d089546a6036887ca34f128405e51a59c9e16ba842c40521090d861df8360a34718bc33951a180d2065a8cfc05f056e192410f51938cba113a7f7c6bd0d6a3fba8afd15f2291461614983090f1d45be2559102a2af18e421d50df8ca619cc3bc908ca0cf034401348a18f0a02b244ec5c507be075a44dc0690366029244cc5c503a5225e32f82389123188489f487f8cca113a43ec657089d21ce2db85de90e306fc833486b8846467a434c0552325208e02c88228d83108c360485f80ca45ba42ec41d22ad216e03291849023078c86f40f589ea03d20fbc1e303ed07ee0f181fa886b106c21a421d83ca0872222c41d0889087e0f2821e8ec71d1c3b1475f8e8e1d7a3aec7470eb91f4640887d08f8b20443e247b990221ee2400c86b100120c64358868900f21ac4184795900e1e523fdc8070ff51e9640387a48f23217c3c8482190be2082059c87f016520be43f882e904f21fc41347ef912e1fba3ffc89d0ffd1e3e44e878e9057227441548039142200a42cc87d11211eae44d87aa8f0f22643c345fd90e617f242bc8710bf9166e42e859a90ab215c2cd485390b2166a401c8530b35200642d859a8fff21542cd43af90060eba3d3c801075d1e3e3ff83ae81671e9c05940098f1e00223c3c78700111e463c880088f2b1e5400451678cba11228a5c1bb229545260329166a28310948a441f98c4e07e22b2c4290ac943f62e99140a1d3109c874425984b243f23c6c4230f1942262009088899f108c26750e188464382862c0772189050e0e08142851b07bc146423983da08e211bc1ed046d128e21384a283a306fc0e841d3837e074a0ecc1bf03b1085e0f58216842b07ac10a421183d60842109c1eb042508d60f682348873108c21c443f884610fa227c425089d0c160f883048a5f10a4297420f83d6083a21dc423087510de2118436a1ef101c87b50b380f242ca867c423219d41f62e5907ca33f132421d42b1877e0eec1ac42ab85560ed4158511988e6430a837c06d0f87197486144d18c721342161c40520dd0b063e183af10d6200a11dc26900d607b488c865f05820b0c11d5177860e05ba3f4c8070fd10d3e1269176847708ec1a783c4a33b0114243835e9097166c4258560a337003408551458cc245128ccc863107f227441f50b580f242d28cbc13f0b5d10ce20d843284430794110517783ca19248bb5195822a0212855c1ed2155)) (q (ReplayFast.packedGroup 6 0x1acc73b481d87860ef40e1811121764502334c1c1038636dc13093930cd2435c40e802b023e39f456491630c8e016c04287a10f3e42b4885938d245a1acc0968e9ea44313a46f64e9f9cee188421884a524423a7a916c4f101ee1acc6d78e770c4210cc2188527094e48b29cbc6b31c792b2673e8db7272609841e183bd038611d456490c30cca0b24088812c9c1337dc7048e1b10d204e40d08e6103120ce411e538f80aa015c8628de2a2c71acc7424e7da726070c0e0866921ae39f49b38db7103a047c015936304c24e3c9b991630c86197c72d805926b602149148deea2c7188433a86a7225a3a243229163005646540428def00b20b1472d538fa6e63a2a9b3d3731ce139f66db93930cd2207408f802b0386070486b826100b602148aa887b26ce44fc30f8e790e6639f29b3cdb7272619a440e811f04c200ac9a5481d8386070486b826126c619fc6e980310d66376c9b9938f26ce3754323805b103a4e329b3c03109e24dcc9c793671ba919a69c984f11b6e09849b1867f07860edc15386b30cd2373c6ed802f26e63754323805b271e02143cf910b271a4d9c9cacdd321a318e4868536780b636ac13080850f424d9c8568dc309ca4832334c6b3272636dc13093950cd2016c91b8e24a72b4dcc71e50b7a16e09da9c7c11321364e3a9c9c6bd1c69475e9c18e128cd3098433485ad0b52168c2d591a5246e1acc02c805500ae3a1472d8def1c2a225c8eb835504f94e46091811f1bad2b2684d847507860edc1de83c1059a4e3c5648aef26c2199411e887f218a15a41ad826507060a9c58c82d515b94e3e08c811f1b854e0612a921aa1a3131c0444e9da1a24e02331c6630cbe196c73246639d3a198c730538d80b611129c5c1c1037e01340b553898cea44729c3c63926f54e16304868ea70707042b58196a7031914336537f840e0a9a89dc1c10386185c89d537d8c7211fc9bdc4c708754dde39b9376a6f3135434751738382070c8b953778e7a1d529bac12109562b7a9b1d3631c714dce23a87c2a6e3015c0d08082a6df02bc08b80cea6db38c422b8e36a6d7025456f81211c694da66ec873d1bbd4d9e02d81c302220b146e882490ca24d6a9b1d3630d7238da9b2c45308ce48c474153638e6e4d8a72ac73f1ca91c06218870101094d8e1db85a30eb148d60e192348c4b12bc312515186aa45428bac057034245d29a6c1c326994d869b082bb056e39829b0c5ad0b52168c2d58de90572434a9afc1c302214d7672c82b71bd94d5e0e081c326ad4d6e0e1811121360acc08991faa6b3446c0425357842607ac3028026a6ab0f349a9c3ef08194d469a88255049639229a8ce510482397a9a7c12921354d360948106a697016c323862122c602129a4c17d03b543ee2e383e121f5488e332807924454d1e06581cca68b088c1c4827aa49b13d42da80cb039a4934378534383de07b416353418b6e49aa99fd097008e4bfa99ec7470b6e1ffa378c5b5258d1b8e37186f10c354cee27693398f36213299bd0a90bbd4cd628193338b6e4cc680a932fa1521782996c0fb0a06077c995c7c70bc54ca631e91ad087a039e07381d8a64f077c812c7c70bbd40561e980c303993b9680a8ee508b24092992c5c90efe1b9c990532381ee04c2990c3e70ea94c7e2bb8d74a59b173c96652ff8b9e4bfa98ec3a126294c6e0ae8332a63318fc10b53178b9e41a298ac22504e54c4e20482cf8e1e17543b642cb859e0eec16552e787be4b9a988c22306b94c3e2dc9202a61b088c985c2b105914c2631a8216a60f10243b7530581c2425a981c5c32603174c3ba85eea5ff0f9c82552fd87ce425c2668416a0a3414495b52e58b864b9297dc39f25f31e0420952978efa0f6c2e192970ea94bde1ed878323514bd61cf878508254bce1cf92d6a5e30f6c3ab52e387fa1bec97152ef87aa0e4420952ed8d324bae1fe886ea5d3100c3bb8412a5cf05740e850878802421a972c7830ead1b1e363852e8d931b2491d52e3830e1d8c82b81e0a2cb1df48b250c181ee4302970c6e9065d4b7e1c98412842318ec10852dd8e221db296dc3d523514b661fb929ca5af0f6420952d58c7e18ec3ac50a781c2429a969c3db25a31e0492d52cf8b6a1a0428592c6a59b0f9c3ab52cb87ce0752964c1450a754b1e24a84b6a58b1dfc93152c38c6e0222960c22f22794afe1f8875e853f0ffc14f484f8a2e491a2b0c84f0ac14af61c1840ea5771e0405652b9913e4ada951c5c307ca174c3ba84070eae1db43b786852545034e06d80d2a56f0ff494e52b5913e4a72069c0d3004d4ace0fe8272a5631e6c27745a78dce4aaa26cc5a709b14abe31c843ca55b1bd40ba835ca5570f943bf85c30ea94aa637d834b226344c43af52a7892a12c2952c7f30f954a6e1f1929aa547196c0b952a1913e21ba94fc7c510894a7634b886ea537171492252998c76085294bc4030ba6104c392876ca52b142c2ed529383fa4a3c948c74d05514a3e0fe832ea51b0f5c92d528b81be425a944c49509dd4a1e0388026a50b0e7c056528380ce0442940c8310bb5492e136924aa4ff038c156527d8202078293dc4030ef6105293cd06109dd49de1ff8387081d47763a386fb05f2477293ac3ff070e104a939c3db24b519863308448a4e320e4275526f892a49a2936c187088642fc0f0526b8292) (ReplayFast.packedGroup 6 0x4d842a48c5918821a5c6ed82971ca515261e183bd05920b9c64c86971ca60904730409b8f02105204bc66926c6152404b865f0136265c747826b1179265e334854903da4eac04d8e731bae025c32f93630382070c4cb8897103237c408b8aad0c76010c10a8027084a3a0422b8ab904be0e047354ab9838206fc49e88b91326027c47d8ab9133615c40cb899d02fa385a55cc53102964e2c7024aad8136375c2a48097132e225c6f881170cd207b49d58e7326c619d42d685a309aa0f0c1db81bf0b560a9c71e8f8904aa4e946248041155a311c215868f189618dc2a849978cd215240f693ab0136375c9b180970cea16b42d184d5078607041db81c304d2099c1538e3d132e009c302868e932f3e2473583b7037e0f0402080951c0a0cb49b5830d17c2031456b409b8b5a168c334854903da4eac26a83c303820edc0df83c10386265c0908fef047e09ac1348267054e4d5c21280270082025404d8099065a2ae49ae846118e638045578a9702922b5a9aece751ca20a5c9ba53578d7a39d47288e83095600dc14b862d220a115486bd0a308613fbe9b18549012e197c45ec8190cbe19d42d483bd1179265e2a480970cbe4d8c33a85a9077a265c45e8818932f19a42a4826b2751025e4cb80971bb2314e3598dda812f19a42a48997012e099c6298fef26ae435c8b753578b5a19a42a485a303da4eac26a8997012e0edc1e18267054e314c7f7936326ba4d5a7f7c1ed0382070c2128665004e026c8614097932e025c629ce910d663a3a04bc6690a9207b40e081c3012e010c013842518a5025e3348549132e3fbc2d685a303da4eac26a936307860edc153935726d219949d4939126ea025c8615391a72239da9b4c5ad0b4613549aed3a126ba12ac9ba8097197a11542308e82a6bb4e7c73853578382070c01391a58c0a184c3474fef851e46947f78e3ca34b010c9ab51019bb20a5c7284fefa7520a5c7f750d7852e137c7294e3d9bae0a5c7c44c73a1ae374a4cbc6690922265a629ce351c62137c71e49978a921964334826b23464d8a2a4cc532202314c2a48669132e38c42399230932f19a471a8997076e0f0c15385491b7a16b42d184d5274e372c7168e3708c231ca8b7c5ad0b52168c2d58dd5052e4692629c549076e0f0c4cb82a71c6a19a49b183bd058e4da46299361102e4d448838035052e4ddc9c087d70fb61eb486693ad22de4d729d6c1210c7201149d588bb274a028421d84a526de37bc022917322314dde6fa82b71cbd441e72482b71bcd314e9b483bd07860b1c2a483b7132e0a9c33481bf18a6183c4d38945052e032c72789dd2232441a629ce3526d204841de83c3058e15241db8997054e19a40e081c327564ddc9d38453004e314c9a893ad052e39342308e50a75b2b5404a8c4098a716b42d485a30b56314c86393aca75707040e18423008a009a9bbce3526d204841de83c3058e15241db8997054e19a42d681c1037e16a42d185ab038613549d3802727564d449bb847d275b4eb472d5377a6a216b42d485a30b56431c9bb93ad848246929d5caad157202546285369877a0f0c1638549132e38d43348dd51ba2370c6e78241023a0adc9b453798ee61d529b4c4250382070c6299173004e430c4c180a11181314e2d685a3008a13546298af1158e13cc04d8aee98a7025c04a8c5109e6314a2a4d379076e0f0c4cb82a71c6a19a49b185ad0b464da46de854909aa31cc22d84551ce931ce9a88121037e4eac5568ab9012a31cc7164ab9964a2ae40658adc955b026c04b8aad1596032c56253aba6a204840e081c32756009a2a4d351024207040e18045004e15249d5d3ab1c4a0a5c9d280a111754eae4db82971c4915261db83c108a6116c9578e510a92152c14b8e991c0e0cd418989aaa2030f0c1de9100a6d31af49b453a98d7a37629bcc3b70786265c15393630b5a168c21186050c264de286bc2971c99265e71a81c30382435c2d685a309aa07ac3348043004e4e9c6e581c3038207ac021802721ae38b409084ab08aa237c52780a1132e38a412584911c6d4e9e2128e30a74b07040e1897f1302009a9d1c2a70d1d4e866ea84df1bb54e7e26f8e76a73b1b743aa539b8dba1b2a6ddc7431b751ce631783c10b5619d430d87390e5a1b2a9ccc0852236192a9c8c6b51ce5463602c918d0c954dde72e8e591c9212ac14b8cbca6bf04b456346698cd248b66de8e36a43707040df804d064606e40b44e6d84ba39b28efce611cb613a46f45193881a43b4826510185924d7a85dc02b0062374a85bd0b705c20b6456d50b795aa0bac5764f0199220bac67b4e4b84a609747254dc1a202033a6dfc381066136f61db85a326ed36d6017802b1b9d22f6351877325b919a69b183c303820edc0e18669272e22f46d990d7054e43426d9c4530f8636cc232845f26cd36ce6df84571b7922f69b193970cea19a422983c303820edc1e085ab03863a7c211863921ae0a9c45e8db31b72370414b803504aa486c22d81210fae36fc3d6865d2462464c6da812f0ad24dbc45d84a50c3610dc37086ca917b0edc1e181c3038219a474f90d7054e4e5c229826108ce117c9c88dd71e023e2474081e3052e486c91891930fa61f6c0978df10ad6455445e80af00aa385c8ef83409d3f3a7c23284671ce53a7e6e084611b7939f685b8bd09593))) (q (q (ReplayFast.packedGroup 6 0x38643d3923d09d2217473a862b1d2e3a6c8e18e988e5b447c04a800b0e5a117c620c65908ba3a3a396ce8308ce11947408e7121a2458a32cc45f08b24df473a449180fa025c192935f223e025c03e812d0cb10afe04b809500fa0c941e183bd00f201cc1638491223e09dc15f812f158e196616c8ac4857f01f404a8079092209dc1de807307860b1c029800b064a38e41368687057e397c7248dd10cb23962343c46d270d0afe04a8053057e3a5c7298ddb1cee19662329236857f36d488f809500a6025c32587e722aa021439682bf188231cc232910089230ef404a8073078601e4163807700a6025c03e8e39092209ec32c826d064a1a1c6288df70d6637d2628c6550f3e1f7c39c886924023a5a39cce5f0d663982343c3251c72114c2a490bb0e5a1a1c2328e591c26486c4348e010fce45549b846878e5a42ec6ec8e191cbe4ddc343472d9bea11946f6465980fa025403c849104f601cc03b80530016025c32c872d1bea119c6f8472d88a601f41928e390e5a119c74f8e171bae3974957802b015e0adc2a581811c0a1e7c9b8472d9bb2386472f937700561a1e05781810f3e486c9b88e068cb301cc03b807900a60c9432c8dd91c3237d472f937722751966192805300f201dc03986bd1be2385c6eb8e5d0caa00ac05782b7222d19568ca8dca892302541de8073078601e4163809700fa0c94248936126bd152626390ce89230ef404a8073078601e4163826d1c710c9671c823f09224d8c39c86551b76025403c823f09224d8c32a863b1b7602540058549042a0c9439c8071003609846fa8e830c760edc2d183c10b5613a474b86750cbe4474365912d0ea9195613082531ca115261308e6c892308fc3178db903d636ec04a801b0a9219548b684911b6e1964343825d1cdd1a1e248823f1b7236ec6db8659012a1a1c03c8c5100e213a43964c5184ba39a2396c25d1bd5196639685498cb2124411f8db91b7636dc04a807500ee01bc343854918a238f427482491cb538f61248de88cb3392c2488db70cb21a1c39f8e3c9c9736e411f8dbb012a002c3178215092236dc725873f0a920e0471e83c3077a01c416682369c9708fc3178db91b7602540058215003612446db81eb07860ef41e085ab06b61a1c0388237059a19d430d86df0d951a1e12486869b7701249a74db98922392c6dc849104a236ea725c2531caa392a9a6c04f0fad1e4e39d934c8db31e4c36c5363892236da9a7c63b054a084a248d363047e4d3c32c849123454d3e714934f048e38aa9b1d34f1c56097c71b535d899a44ba9abd09b024a02529a8c6e906694d3e39d83b70b464d363a08754932307040e18990a44313846fa51f78cb61a9a8b0c2b322c145ce02d8031010a1e843cf84e5215a442c903938ca2c31f7c10f513b80564654057911783021e7a10ec249056e069419d83412236087286bc3c3076e06fc0e180ed01e2012415450758382070c0f68079004d4156316803d222e44127f7c243010906060f287df043e08742fc81810f0d3c062c68579089139ae8b990c29caf11749b24e3d8492399a628c2491cc1312e8798ab9a0be1032556c10118a122f603c91f68faf07040df91608e7309241308e5e8d0f097472b4669a25a05ca2a4c0190036194c39c426d8cba4452100c4a71005025e04a8dcb022e047c6f280671b6d025604b8669091a4d8c3348097116e15241e183b7077a02543eb82a7040207fc0fe868703d609bc13691732276186c21288bd081e265c0e081c320ea27f451a8e2b013a0dcc49048bda6c619a404b88b70a920edc1e187d7054e07fc8b9820103d644ec04a86870c361094136826f077a103c4cb82f514691f5e9b18669012e22dc2a481c1077a070c3eb81eb0c76010c133826f042e009c21288bd20aa265c51a82e9137122f621288b70382070c45e899720e922f61e183bd025237941639055132e38a415b8f008faf4d8c3348097116e38b4334809726c622dc2a4823f012a372c25280371c4a0a5c3d387d70f5a4dbc45e49db807a18b486b87a6917b4d3c6f24095a6c619a445e8097116e152404a851e917b07040e188bd132318143038026917b4d8c3348097116e15241e181c1076e070c45e80270c26264413793a29323070c0e088bd004e184c9b189910d1d264e72984e91bcd26460e181c1117a009c212917326c619a404b88b70a920f0c1db83bd054e099c4c889db1ce2264c1648e77269a48824c8c3c3077a26442128e8307860ef41648e97269a13a46fa49db884a0f0c1de8aad05924d349b089db08ae458a556d17313270f0c1de8991a69e0b1c88a48bda6c60f0c1db81eb0c2a4e8a45bc639008a120c9bd4549917a152404b866907860edc4c981eb03da0a9c9a8897f18e622dc14b934f03da37441de93431b860adc4c148b7837e24e430781eb1b9e032c0618995116e14548618ab91321264e55683b7078619a44c98043054e22f42a480971896372c7168297091a311c9b687c3272d312e0218e24955b19a44c98043117a09547124993917a070c0e080271326181404b8669091a092c12a825f155a02a255cc4571c9d2ab68b98e251c5238ac10a837f1031264e2128549012e19a42468993132f4db471648bd9c6e152604b866926c60f0c1db85a9077a18bc24786730ca6196432a917305921dc4021934d054e) (ReplayFast.packedGroup 6 0x1ec71c8185000200a4018802f005a078c2698e2c83c706fc0e180f3054a39346ff86390a9610fa000c3251c7206fc0e180010d7a078c08980ed26ba03ac32a828f054a206c2488f8883c71af400083251c7217c402d80850f4242b40f18655894a1e2c2a441e3864a016c04287a1219642b471c80bf037e070c079828f054a20440f18f8926fa39322f8c3251c7206fc0e18e81099a4d7409380f31bde0a3c15280551c9e02143ea8810800338e433a83250016011c32a8001094a03742f890ad0f161af42a446558092011c0058325051e036c2f890cb102238922f8c5f103821e8440f8085010e04640cf8e310c8e11142a9909b032e37840d08de28be3070c02d805900aa396c6f78295858a041a000c049008e012c05f8325037e03c408985f10f420214000805b00b2015c0cf8e711c06393c72d8e150c420a548a88e688be30c9471c90cb0be23804726862303f61a3c18986371cf117c685683250c42078c7018e4f052a46fc734873b1d0d078e310841b064a016c32380850f3e442c22285f10e921d2c6d681e30f1112463cb8810830b01ec0c281131c7216b42d485a30b56046409186b321a63a449ae800b2135061603d849122c602fc1928e39037e070c02d8647010a1e843cf90ad2196442c22286b31b5e19542f88e77030a134c408828f01e517c631086bd0be210c232acdaf017e012c0248e771ca618848ff86bd0be312549034549899a134c73944919c7200a4018802f0d6606160df81c31cee061472942bf824e426a0c2c4d3054a03ca045c127021901ee04a807b00e2022c39c8325012a01ec038808b1c720afc2488549030a00ac6294185812a014c04b8325010a1e7c3ef84dd0d36025402983250c92025c042879f0fbe088488587a107860ef403882c900de03dc005807d1c723a1470d8daf083a11142ab8185021a04d4278937d245e39da2a4c09500a6025c6ec8e5f1d2e00ac9cc4491812a002c396849118823a0a248c45f0a91022e15f8095001638e42f8808b0e5a19642a48e82811701ec71c8675012a01bc03882bf00a6025c19286550116375472d8e15005602143cf87df09ba453415991f71d11022e1928097012a014c15f807b00e201bc71c86750be21954005808b0922196c8968dde811738e433a80f7064a00ac04287a10f3e45543ef910b10f6198c70784dd056647dc70f918f0116387439d8e108cc7191c222841d09e238e433a8691064a21742ab866309ba4524159818523ee36c4917937d1cf5198e3488e390cc639948968e668cab3a0c6ec8e5f1c3200ac328885f010a3a6c3cf916123ed17c671c8675012a01ec0378071057e0c942f886550d823a0c72f8e1910be47dc74d46c1857e01ec2f8809500a6002c04b83250d821f9c8aa8085000242ec015802d033e1f5c6e246c1864a0afc03d85f10caa38e433a809500de01c48fb86c11cb638548a68e888d83025403d806f00e20c9435e8e5d1c2e217c74a4655812a01c402982b30caa3a0c72d86c109b9195604a8053012e19546ec8e5f005619448fd4655812a014c04b86bd0ca91b0604a8053012e1f9c8aa80850056372a32acdd71cba00ac9ac84dc8be3395c747845f1d0112466ec8dc91ba2377422f885e80f70afc248807b1d0637bc1928dd51c7215248ca879f0fbe467c72d863b012a0064005801b078216ac8b186750cbe447435386a3044a08543838e8a8a93119c740845308ca1524738407b89220afc04a80530016025c19285f108be01ec32a802b010a1e7c8aa910b10f61d9436086b31bed1b0603a8de30d221af43604765812a01d471c863b0032002c00d83c10b56138427486c11c3619d432f911d0d4e1a8c11282151c421c1e37187650d951b060298e390c76006442e88910e0e086433183251c7239cc7488e950cea1b048c78e928e0f0864331800b003638e49be8e771cf619d435187072239224619288908cab191c22f83251c7236ac6e186550f421e7c856910b088a13942708dd726fa42ec9068dd280f702540058e3900f642ec0158dc309c24df46eb407b877a0f0c163807d012a01ec323845f00a6025c1928e390b5a16a42d185ab010a1e7c3ef910b088a154c4c98de90c96452486983390cea066462891f71bf53146042879f0fbe022c0da8dea9327117c04a8053012e0c94042879f22aa21ec3ef83bd07860b1c192845f1c7216a41de919f23be19d435491f70eda463c3a68e628f17188421845f1812a014c0058097064a38e46ec8df500563104042879f0fbe17c470c80751cbe19a632888228be337d46ec8095012e0afc03e817500f638e40058c4109d23a5c32f80530032006c71c867500560c941db85a3010a1e7c885885d0cd23a6a248c2bf012a014c04b83251c720f0c1de8db50e5a02143d0879f2196442c4c9841d09220b1c11782cd00ea08946288e511bb237d470c81e3247a02bc3c585f103061112628c41d012e025402983251b6a02143cf910b223e191c2228c511bce373c70680af0306061c4c4878698a3025c04a80530c460c943238e39246e1af46d58dc322e64e546eb49939d0645bc4088e4e89230254248807d04ee08b402983251c720afc3968c5118e6264c91b8c5298e7445471c4c51812a01f413b822d00ea025c02983251b6a38e415f872d010a1e7c88587a1219600647288dd91bea)) (q (ReplayFast.packedGroup 6 0x396e3af8de88e3703a438d4e598b3a1dba72bc4431f7539560e082fd20d9394e1038161066539467ac8f5b09be3d82073c16501cd393e13a806b04f9393607c83f903bd392e5fe86591a1539260ac8165004d38f61df82c89c5341748794e218bfe45ea70fc3bf076a0f0c2a74bc9830e2f2270ec3bf076a0cba6b5cba902fa35aa70dc2ff0d951b6636c8db29c330cbc198804d0425385e17f86df21cd38564048e13a0ba3792708c2fd004d383e515836b134538361ee906d21060bfc30d4e09905e37aa38dc5cd03b11c6638d87188a9f420c2a783c49c0b0fb47024e0781f63c32702c3eb19e5380617f83c49bbb03e40ef43359bba0cd26ffcab921e937ee025843e9bef17347e884cd03ad37d62908fd0846b01ac11a4df18a4214147e8431b86360f126f7c16703b137b6350861a8e331c6430d4deb89f24b1a6f4c80f0819379e1f180e90559379607d81de9b5f0f7c6d74de3830e07726f0c61b0e2a08c41ac4ddf85f637126eec3bf055d1c5638587150c35376e1ef904a9bb307f413e4dd787ea49b2129c25324791d863a387609bab09248c6421d80b208726e9c3d32499374612a9236917b1bb445e48698c7a21a20f2c62b03c9373e1ed92fa8de313d43784dcb805a4dc2312c1170c4937261e8926a9b8b0f749474dc380be46da6dfc3d3155936f61fb92568e5b0f843964dbb807a47fa6dcc077270536d61ed92e89b6700ec8df4db187c649126d7c5c924cd36b602791b8841f01241074dab8496467a42ec425228916a6031885c83ab0f640ea44dd8c7616a218fc31f09b90a3631e828c98e7109483a4c5387b64b92628c5cf264121fe24491b480f301e443f4c41a56e43948264ac98b6a4a52556c5bd268d264e2de840d20f64d1a45ec2fb02ce36fa448c223227906762e9819c90d310dc2e693288ebf417444f81dd067e1d7a32cc5bd0cb1217e17e86c09047037c973481d90c2177a3ebc17b208d1f56388835a8f6314042f1476582fa07723a5c7470bc21d84430869120ba44d407b81de8e93177c872875e8e731014920472d8dd21d4a383c3bf076607f415446c185920b3405a92868be3100c20485f08d0f17340eb46638d1a105a32cc0c50399195638691288be317c417082e3163117c684c8cf68b53012415282168b4318dc9c445498a4e4cec2af44dd827a489223bc05909b90a8e31d82a30425113685690cb0b410a36027828c864b12242264323807a18b421942a180d204ec0d8819a83cb0c4c0fd41858c5a06120f1c62d007a0a82000c323000201b423d85a91cd5025e05280a7037609d2000c0011b6e078c04b8e311c6a13849ab8de4812f078c91680970d7a3a0204bc0671bca0c942f8922d03c60ef403583c300ce0b1c03480530b5238e40df81c303ca2ab423b808f012e047426880eb01da1524739828f094a3e24310818483cb10741928e3908ae116c7398e5d1c2e18e488884d103ca467c2a58dd70fc246bc7024477955a023c0808aee83c716a491685f11b7a38e41e183bd116e11dc0f1809500d6019c163865500ce379232ac06b132e38a48f282b7011e2bba2f8cdbd064612349c98e831d1e17c427093571be917c603392208b53002c01f80948a9306fc0e182a501d5061601e8184854346fc18982a08923194403287df224911de095935c864700046db42bf807a18b488241e382264d7404b40019b7a00020c2c43121464412041c62d23dd01ee03d8a9b02962aca03dc151029a2a4a014c47723461d0c139400180fa0c9471c83c3037e0ef403d800108a6134471b845f08ce119474f85491ce206140058029008e01246d98e011c9a39dc40e82cd0c4637b402a8119057639f40f18083231a1e843cf8e5921961ec4332887f216607ec86285530672051c0c48e1283c7067c0d091d6830b10941928e39037e070c83a935d01e63964093828f054a19246f68e4d104600bc8318810800338dc03d807d1c7206fc0e18001084a1af40f18029006200bc01690750a92061407985f1054a3e220f1c6bd000201ec71c81e30646124415f8323084a110483a804b26ce39ca248c07b0002078c212849120ea012c564449180f6000435e81e306460c9471c84910be21acc74844919cb216a402c8ded0232124404245f18c72483a248d36109210c8e71c8549064a002c029807900e644bc2f881130d0e021472c92291bd9078e35e800100f60c9471c83c3037e0ef40e1832303c6002c0298073058e17c4266826d26ba03cc089828f054a021482a9107092117c632a8e5c83c70c8c35e800100f638e40f182bf857e397402c85f0857f0f0c1de826d057e0b1a2f8c6490be119566f8811926b221a22f8c3251c720f0c1de826d26b60b1a0f1c3230d7a01ec19285a926c2078c02a84910b5b046404244918f3e1f7c26e873886471af4000807b0646124403c811903c5124603c923526e604646f84323864a0004212907500f6012403c86bd00fa38e40df84910f421e7c85690cb0fbe1ec432a8323246a4dcc7c48811051e489a191c079084a41d4024804700fa0f0c1de85a9059a22f4859827d06aa199419180790d663a4470484750aa621fa2d4c0f703c512463328079010a0154191923503c71acc0f1432380aa4e3c6f841e38b5a16a42d185ab21a60afc74841859c9a380431d8dbb054a085c191827a8003) (ReplayFast.packedGroup 6 0x3986202822307fa224473083589c974be472582f518dd198e1f286629c9744b43b98e4a8d8b1b146f6512da64248dc97c82f522594d3e1f2939ca25b0abc6978c2101f60f441f286631afe19643dd905d215e44b49358d550d224b729a3d05f23ad4cee8ef920ea6530f941e25321a46e0f9499051b787a246dc8ef532182264c8407d810d0a0a14847864107803e00640835321a46e392c3b98662a5f720546e452578eee100c92b52f99c96100c91b877724ad0d2e1b4834aa13b42746e44e4b821e392c17a8d8c9c97043c725923719120f5c2008aaca3ff41748ff51b587ca1a348da907c9c2b0ff470a52e987fa37fa973c30306b14b9611184051d014b761118405212537a61f88de8a583148c7e852bd8d723f628c0d18104e54aa630786150d45185e30b802506093a2682e889f1cb91d76348875c9c97392c6448e8918ad392e72592a51a320b7c6c64e6987fe4af2725ce4b17fa4a9416f8c209c970abc72582e319cd392e91b92a907fa39a41e883e51c96477c34690ef1a214aa61fc92a505be0f446ee87c90f7a19648ef8d7f252a3612952c39d25754a56373907c986f053461b528f829a3cf2943c373222e3722936c1eb03da09d292ec5c724b949ae24a84f909dd2ab63c08aaca36f05448db526782fe4802931c30106b5495e1eb8414a49b1414275524587d60fc46b7524382fa06aa91ac5cb246948de91b913aa40f09d4903827aa48303ec9a4508582ea1bd43489084a46f1e0491b523d821e352a91bd27305da0b8c64b52358d1248be37287508e3b101c38e51d38b96105c3aa86830d12474a916c3ff0706104218bc6cd062d48a61d9835a955b0e7420842c185f20b0455646718ce209ea913c40504460e0c91387cf1152422c97586f50d224c2a913c38307fa45140ee80f702ea486e90d8738a4431dec3b6521b877e2242860d0c10f7d483e2c48d84a41b0c04448429185221ff28eec3f30d324772903c043263148061fb92a8a3ff0ff46f251e98c7647a28fbc22f058d47be18083c4a3d3010c10a51e5a0ba227c72f83bf1cb90c5e0f98316a3bf0f442dd81510395475e1f5840c9cbb0ff472e4de387ea378a8eacdbd1a8d470e3de81caa37f061c1a592a503b91fbe3f787caa373100420851b7a13a0c628dac2ad055201248f451af803e0044076519f87c2498a8cac049008e0cb2209c3e1064e104a727cbb502f63552157c2af2276393c8c7c4010dad1b6e0a58ea08daf0f841c992f88be71b6c2f986d6a31b10046e7517b87e24a726f6c69f1bd945ce005816aa2df0f8442f87588dd743e4375516d866201341975163802a002c077516190be1d4a8a8c021002603aa13fc27f0f751d7e1fb875f0f7545361fe81dca28f0f8437985c70eb145161fe81dea27b1a5c5484e779cee35545da836f18dd44ee17a82ed1971083634880f7059505960b2820d066537a66f4886ea25f07bc0f682c8a0b34a941a44763a5d60ff482c46eb865a18fc10946df8df61d8a1a1c2fb0dd61b7c6f0427f913e09fc34892ea84ff1d1c1fa905d113e077c1a180f70ffa09fc166512d87ea37921a1c3f721160d0c0ee5129859a0b1c32f8818a24b172c75cc3e10dd24de2122cec51d76091475c4327864e314288fc6e90ee63142073c5cd07be039a88ec7cb21831edc0d54e5f87fa397a733c40725b918fe196863f066138360a292fe90bf0cbc31d8e1883531f2c3db81a8855f43041cb83dd1c9e430415785cf0dd21d64342868b1fe2371442f8e0985ea291a42fc2fd077207c41418e7b07ba07f415381bf1c12217c3298e0c9c9f3fc417a87709c13035c72780268ee30b8c67f4707907e14f2193c32725fd0abe8608397055e1ba483e8c310a1e1c1c7f88c21022643046e282fb0ee2399a157c2f5055e19fc374907d1fe243040fe8d7f0b7a03147048e1b028a0e5c19942af8dd21c1c86083dd0eb2171c1cb81fd07ba37141998e1d05fa0abc023816aa22f41ec20651118a4a3f42883c28305511c1e7f882f5184243041ca81fd0dd241f46e283331afe05142de80c51c361f044178707220319fc6f547078e0e43023dac7b5035d43462dd90d0a1a716ec1e690d18296072a860cff121770bd41798c6ea16715fc6c4509b831e4b0283ad0ef1b093fc61c992ba9de7052c8394edf887e486402582a69cf70f741038e7a9d3f183430986a29d0f0f741038e869d37004c012816a9d330a941974e618dea05d47304e1b818a072212ec25d04c209247f8452b8a561c2436f8e1a9d2f03dc82d4e9587fa451c9754e939f3a0cf47d54e9188ae3b7a740c3fd1d010d5e17d83569d1f00fc0524e8b87fa36f40c391469d130fe4741431d863a0f12743c03f054d3a0614182c7212603dc3488e8103bd3a1603591d49d071a646ee8e81a0ae4baa738c4091ce139f64998377134539ee07282a69cf305ec1a54def8b9237ba73bce7706ee0db46324e7797520dac5b3477196a60db460a471d8e3a1dc273ac0fb1e2539ce1e683cb17d9382670487c09ce31a8434f8e0c9cdf1dcc38891430ea939b63758203066539ae2878d9e9cd320546f24e678a423e8a732c0fb1de5398e1e686589bd337a445544b5885612d242fc3b9077e217a730d1472115397e82e889f2116490c0ee4e1183e2384272ed2eb2182077a0c6c0bf0cfe063226cc59d09b1)))) (q (q (q (ReplayFast.packedGroup 6 0x181422c873d1d9a1cac39b87431fd23f9c3398fab047e09bc1358f911f3a3a4c01e914920c619f2a14c4230e7a3ee2a13ce350e7a3a4621284231d223eb422d8fb09d2311542308fbc9c6b10942118fb908aa3f120f4c4651d21079e0f381e90f1d212e4258e350bce3f42a12c535100517ae41784b08bcf17ac2f39076a8471efc420853a882b0f5420a542187e210329c2c8eb055e284246fc51311bd212e2f68e450bca17a483b408388ca1884425403b807618b41288083086931762ff938497a705340a48bd896b731745e9814b16b5507e02a811b08ce02128ddc7df221646ec110541d9bf60a340ec53f589c23c4271fc6e71c7d488e2e193f498e701446399222a383154c08991c0a42f06ec05451fb857211da8b5c249023e01648fd42a18672154c150484b90ee21d443d90ad22164554323803122d6485c9c684310a4e12542dc884aa42f015c0d292168db31afc36c541b88ae36caa0cc62108ca45aa8afd15f2245505e34b8d04a82b192402c887510f61f7c8859155229211140bf921788ca485aa09c56b23e1504632882411b86418c15f53f587b64fd2a07c2992209029e035804304ce029aa06d0e90b5d502e2f49210964f054459354098c42115c89f46d986221b62127c24504b6093c7c250c18296430486854078d321d82a02c0fb0a064e42962c3e10b864b12910d0a910e5262e20192208fc705ec87a836922391eb66e1936f0f5a1f8a4c2c98b131a0d944c24fef805e3fbaa01c05904920212891c65122454a0694092bea8031784872908aa7ff0f549e38410964b14442898b24a2e7005c8b953fda65e07229fdc3db0ea54fe60bd83f506414fde3bf8c50a7eb1e0c3aa53f39b9220543b2526785f2499a9f8c3db0f0610529f5c78125e14f2637493c8a77716dc9dd85b3157a4fac55b86e720fa4fbe1758aaea7db4b0c40653eb8b6e16cc55e93658f024d929f4c4090ed54f9e32b8448a7cb43942f1449f8d06127a93cc10124f120163a38281100a4bb29f1c3d103954f861fe81e09c3716f470d538387ca4e0a85dc3f5217548361c4920c917b0f7c45e41e5807207929a0c3d126814f7e1e180010cfe0edc1565209805e3e22059c06501651d2e1fe874aa38301bc8e0512f807a4822360d12f0d81060602e8180a5270f7494953d5879a4f52950d2a10bbd01de2b58076a7bb0f4c0e653db8b2215fc22753d9802a002c07953d79b7e329a9ead1170399050e0ab8142a7a716dc2da8bd6a7a30fbc3b253cf8576451203bc077089d4e7e9cf85e09bf7134c6fd4c778b6a16cc63b4335866a10e29e6c5ff089d4f2e1e981caa7930f843ac5281a50222a2950d2a110c10b5e16b8cba85bf0b7c1748c98a78f0ee41d8832ea78b007400780eea78704fc0b553b583d64ed29e0c5cf0eb14efe1f88760a77b0f548934def87be37ba9ddc5b70b6a2aea9dcc0810359264e1e98992a6370a9498d53b7879a07329dac1ef05514ece2da85b31af5341e2da85b31a0d4ec633f8000828714b40a153af8b6a16cc59651318c6610f21a6c3f722620d32768cc231b0203145914ecf8b6e16d42d98c2c866b014419a4a678b6a16cc53346e387c21b8c3ac425d84ba3b44125825f1d9d3b4612e8ed1048e3b5a708c3df1c220cc419781eb1c914eb60ba8320a74b07ac9d253ab8f3a076a812c0dd004d050e17e814295d740940ed454795d6378c57a45458a8e15129d4c83f0a714e9e3de81cca74b07b413953a38c7210da6fdc6391bf54e860c38320a73f1f1c0ee4321a04a077218dc32106354e766538b0b266a303219ac3dd0096013c19a53998c1614ba1abc06f00e20d5a9cbccfd1bc633aa9cad05d21e94e4e15d82b71f311a1e0708686a7230fbc9c7c5e10f8e077a9c5c3ef264d4b0e41885e29cbb227c82e8283080a39725e4c38d013a19bc5e4513ba3be20546f150bb830e0782851cc5125864b323f7c6370d1d06a617c81490fde428c12181a88fdf0be41e8814921ea1fbc18a50a387fa05ec82c90f49e2b0be473c4a43948644ea6f8c18f045e0d726b5c62f0c6e1d12521ca43022637c25e4c22b04f51b165e48d6a8c2f185c3624e4f87ea393a041d0a301050ac61c5822305621ce2736c4431e292f260bd8bc89c970e5c7364a439c9608fc52190baa70f052c6a153838d161b943a9513ba276290e52190b1880642c28dfc2f907ea46fa119c18f071a4d3c38a861b04660d729bdd25d246d494e1e885bb24a54de61fe93778a1e03ec9bb520d831648329bbc69724dd477614091dca403061c9004a439486043c1798c888e370f8c38d537582f63d9a9b9c1d906560a9a36fc3f70dbd37761fd8ddca36f1b348db4c37829230da8f2c40523c94dc60a58f3ca6db07d47c85249a49208443a9536b817e425a0d4c3f702f606a40ee536987b649da9b3c2f9236d4d961ed925c948708fc521536387920c62521c2f5148537c68278df0a6c3339c1b28cf2a6bf20249aec89f22f54d6e0a690729c9f1f2c3f98e4ea6b30fd41fe8d6e9cf30a041e7878e9c9f0be41b48e789487392c8998a43148e4b346288637055e1b7472783a10ee244ec342861b0cde089c13a84dd212d393e1f3925d055e4bfc91b813b027a1dc49ab8e4f1ecd4d5e1c58890a6430da418c52f9801a00740b75237a5fe4cfc0b7512d8af61492842c0f72109) (ReplayFast.packedGroup 6 0xb3c0cb87d513aa184c302911f21f63ae439686e91d364cb42e5868f0666140414181fd225203dc50585dd10c241744724a0ba722246a3e3c7c70f61239687a88e507de286a4fec5b727f127563bd90b091cb43d43b28a2691c71dcc28088e3042a009400d8e7511a6100c167819711ca2754466932b1bc527c643085e293ab100c388838706b60ecc4cd48e3842a0bd445880250ee6275445a89e51d364dc447149d5a23e0f9c9bd499b8ef649d24c3c4031b9d25c699791de842b08544a7c5910bb21dcc49ec50110cf146c7e8446b8846510c7dc425788063c6210ace57260a14042c4932d0afe177443187bd042a29dc4b891df224a282a10ac589265a1774430905d0c2618346f182150d4e1dcc86e89d4842b162499685dd10c2417442388630f7a378c2c8860d0c0a1094012801313e21c441c6825712c625b42218527270a157c4a7817102ea4c44339893d042a19ac2358f4884af0e3438885dd10ce209c43187bd10c2211c82e8e570b22162412b8a550886261c3ea908702ea411c51e4987940e0f449f181cd017e261c04e931102ea50e40964987940e29543068605084a004c3398215133619ac235d001061a3faa12bc38d0e2216443068605084a004c29391df270a27f4221855f02ea4c443398987042a19ac7f5900104ae11aa9c2c38d0b221f548438175208e157c2218a3493e316244aa8a2523be44944f8532d8b6e16cc4b652f38a26144446c4b258a162c9276cc45f1db13c663bd92f29cdb1dcc3314e578b221764291857f003600840848e5711ca14047034e579cae008400d81090b2217642918591084a140478c877b146a39b44694f19884a3c6481480fb08862362736c0fb1cd9395e2c4857f270a16442ec85230b22109499688d90a02395a996c3ef26594e164728a77258f03ec2d9938aa39f473c2ee47b5a1a2052c3da49e5804a004c21184290b8e1b9c4f2529f905e219a89ec79d27a141de0be832094071a4427549d5a1e627524d6ca03135a36fc4a747e3829a1f8a7b5c5dd21524d027b1c1bf0b9a41da73ec3f927e5383e0a481aa9c1316dc2da896695234b341f38df6864f4a141f38025015a0c9c9bd4a878dd229763c08c50948f1a3c9e44a118d0e4a2c7b149e5a1f605a42a849c9a3be4a7c29e49a381c213524bbc5d7289524ce05f88eb89ee4b1a0ddc68f27d5066e0cd897707ce173c0dd86130c0a4a2c84b80e10d1e4b343998758847303846f741bb91d6290c3c08e0911d5066e11c8a471346066c52e8a91037624cc50889e4837708e452383cd037627240e58a7da6ba1eea52ec19b037628ae3b98f3c939316eca26419b8472291c4d183cd038a06ec309860514ba0c1c37483e1270a066c0b18a7d0b76072c3dd87bd101627249ae8a910ee63ae4737872d0b3a28ac34791d71c1e02746e28dd907721cac3b649c98dd241f44e4419b838a08e45238a5d0dd2268c0128013126605ac2e390fb1d721c9c2b98a91150e066c51582fb1ed639f46e289c985d627227b5ca910472291c1f883cd081a202444f913d10dd066e012801b06720db437d817f03363daa4d1c1c5004a004c4d18a5d073205ac3a090fa94bb00940098a5ca5df20548ef4a1186da0dcc5158a111f330bec7ab49e5934606ec79549a38376009400d89a307420e2c4998a2b032a05ec79049a38472291c17889a2847308e44f292bb073a0b744d14a5d82e216240b4423994ba2a443bd82390c0a004c94680ad1392085c1cf8239142207140dd8025002605a479381f5073a268a52ec781047228440568363073e0e741c38933134606a451542398472268c3c09450847329741c9823f07aa184c306801b0f02449c97791a913ca08e42018a2b15221a9410d86991f3129761c99365047e0f540e2860d004a006c009893302d6449c11c839307aa06ec7958f2906de09345158f3324ea1cc4a2341bb837624cc0a28a5d14220524a294a5d94ba38344bb4a5d8376051452e943ca8a30e3c0564fd58b9a03840ec4f638d1e4b327abc6e91d930f8419847d585f6101c3ea4a5d884610a437985378b8e15420ddd4550afe16442c48a8714ba29f476481b31eae06ec29b8fd51ec506ee21181bb1f613d5e21284230e6e1cac7b185371eae3eb42ad8fb69d93164452e857f150e10942118ec908863eb2764c59114ba162453e85371d923f5639994429f833e8475e845f1f493ed622c8ec49d9310942118ec928a23f027b1c42508463d8c7da8fc108ae156c7ea872b1fc951562c48a7d028a4e140a89453a5fe25daa28c4591f6909e63958278a89f1e0452150a1884e108c34680e3214151362c48a7ca89706fc2e79076a0f741ec0e55449a03612bc782544785f60dec198544590c620ac3785443884a3f1474984571fb151061cb81fd066550fe85485e2a87b29f40a58932a877218c41592a6a87303dc0ed543787f64a82a1ac5130bc150ce93590af0f7550c628685e0a85f475c20683f114614ff60a593fc9ceb006c01081091ce93c7e2748f1e84df09bc339542d81f62312889c4012225503e313940ea8570a6415f5429942a25f40a893e2a293172c3aa506387ea4e7a7f3c6971f9538d62128fe71c6a38c422a884a9c6b179c71a884a9fcf108c7dc8e2d0bcd06ee21181bb013a3e7c12f89a29d271094749873d1f893a4ea1484530c1a)) (q (ReplayFast.packedGroup 6 0x4269c582bb2541006e00d8109004a425c91b85cf2516038430241098036172484b80e113ed006e212810903361f5400d802112ba25f423583f10e7a3a4429bc74b0bc51096084819b0faa006c2128423085216dc2f3857308d6177c399873d10c2218c4cb889f0f7a245482481450a6d24560e28021004a004c2118429148229342e38551028a05a46de81cb25da286c1e989d9058626d22f3c1c50036008421280250026108c0b585e7123628f40a58f2d1e5e115c7498f328bcf042400d819b0faa11ac39e8e910bc62184431889f0f7a41248bd893702962a0a084ce350037009400d81090336162c2bb892114b6065c0be8e0b0bce3d9a26dc5d30ed104260108109146a00843ea8a4d09b6145451c88058b6a310226dc57b0042246c74d8425004a006c0cb8a4102fa3942084c1090faa29842ec8e9b0a021a5c6208fcb0b6e146c98289628213161426d857b0faa177c430905d113e042430993d115151d2e95a88608c27140434b93be89b7299c26d932c8c0b184c3028a4689b7145448a4427879a5082109c0210d2e2932084c021123645ec49b40ef89be3f3a010c38f01de00849458427285204249bd819b04261784430905d0e9643cc26d474ba85204249bd819b0426178443187bd10c24174077874b126e43d49a08a3120a6285226dc89f256e27aa213d42902124dec0cd82130bc2218444f80ef12fa4bb43a5894882130084077937b033616c42db85b51b6242844b34021900a03bc9bd819b1d36006c2138423004214040849135118a4d1c34d8f170a4226e42e680e90d1a136a4dcd37b0042006c08488051d3603bc89a934703361404462869b1e2e14849dd8c411e3223ca4d6c7810cc520164d68781100926b69bd819b135a1f544dc894913d6293e2db8c40937326b49bd819b0faa4dec0cd83f901f2077c82e88610a26178474185b712f926b674d80ef0042006c084937b03361404212904f0a423c347e584e91f75260633f86f092530ffc494496d87f6501a4aac0df054d23e60bd9062900b4a3407741bb8eee43aa077d36526f6066c3ea937b033606ec99680ef09e2201447c895512da172c3c08f6b233e281a47cd37b033606ec99680ef09e20e3c2ee88630f7a23e447185cb0f02467c4864955a6f6066c0dd932d01de13c42ee88630f7a218444f898112fa4b649b48954930343441d283d3253a27324a1c3d321a120169bd819b0376184c302868f265a0e3c07784f10bba218c3de8a71125e004c01080f30c2618143478e9b042e26b447189430d2e2012497c7810e5924a61bd91fc91c74d048ef89288377184c30285cf0376429c077937b1ec6148c0cd87d50af6175a40dc3fd0ec9201677d8f8d053a3f6a3d2c3fb100918361ed8aac89af1e04928438f8f024a12193c4030ed5084e9bd88e281df4dec0cd87d501de27349bd819b1d3614047f340efa6f6066c28080ef042624bc3c08326842703bc26a84d708a6129474d8605084a006c009842300423ebc7dd8fcb0c1a3e24109821701420e3c9de8111026518360898dbb007a206c3d284e91e1a0494761805b05ce021226bc4d7137203bc26a860d05da2362306c0bf26f6066c85389630b6e0f4c0e687bd10c64dec2ef819a89af135c483873d2265135e30686050ce6241a26ac4270846135482f84d6895f0f6414f40efa6f6066c07784fb095e46947e444af81de260448384ae930319fc3c093fa895f26e43408a4e81df184c30284250026108c01094290d1e50b424989811f12084c11f80a101de3c143588e9b1e060a6c2574f059d3626ee81c86b32065260630986050d1e50a43c08f04895f3a6c2119019002600844dd8981095e02840778f029e0b004c2118021259a40ec0799449274e3c12a16c73d0c26181434793fb8e6e4fea538c97d14e236fc4e65429a6f614040cd53a7853a26ea9bdc78526f54e1607184d4a6f7488c39d80aca6e31cec9115347820250b2988c58f033545462c588d889f713d427d8a4e9c1338244ae8a39147a246c06293fca16350a45414e9f817e04c274dce9f1d36238a48ac4270846245274dce9b09e24c0c74f505f8c2618142e5868ea00331442a692fe9e331ddc3314e9b9d3e1f54425819a9ba74e9c4314a7787fa4a82513d01b2052115c81b4a0b828a02fc0e449f78c2618141f3928b0d1e1d6439987569347109c21185cd01d213524c7c6811ba524be213842322a2172c26a49158b9a268a472c3d9081d238e3ea819a91bf142c46f47d580360854012898f032a289c3ea89d511c61dcc48a891b143627dc50588e506d21404800491594ee2454486892f06ca0f244ced3471bc5263e4ea82150c261834012801b080e1c443b982cf0ed6065c3538e591d36263c4ce8f1911f540063e487cb20ba1ef43db8861268206ac2ee895d028a16d41f38fd514713fae9e8905f26a53c663e393d09d37009400d819705e2246c5208e7582fa3d9a72cc38b2621395e280913c920f3a4421284231f5e3eec22b8fc68fab1dcc10a89d50faa0e5c1c08907003608540128195144e282c00d8215004a06547b3490792360bc447d47d593aa0854012801b0faa101c2048195144e241c53bc01b004a06545058f66944f109421485d50e1e15b2483c91b05c2241a505c17b02fa289a3eac7d50c2618343538e591d711f5610a80250036) (ReplayFast.packedGroup 6 0x4604936434b8df60d2a0c2c60f0032008c30c858f0b0215dc2c5852f089e29440c286db109e24ac4848011004605bc2e1923711ea05442218e030f6a13f47a3484f8b1e16042bb858b14a2061436d8607002210f430c80230a5e05bc2e19237109e23560a5814d1295213e00c860f089e213a3dac615003e1ed2427c615003e3cb47978dfd08aa3cc43dac5e5109d1b6e0898011004605bc0f589f9123a295c0a68527246e1b6c4af83d113923c9c18787b48f4705f450d46db94ae149c48e89f90032183c2278011004605bc91b895f07a205340f681eb13923c9c7948f2f061e233402c82430ca21e8c86041858b02181c008858b087a008c2c7816f0efe00640f580a5246e394436d891d139a23544af8f2d1dea3a8479380c5018601fc0c246db8b1e008c2c092370b16004400c80a514a2183c2bb844f0c0e10f40b781eb0db6242447a815114e51b6e0f586db029a29ce5398f2f08b23cb2539cea91d4e3a8c22b8ead0e861cdc752830f1d5d1b6e463894b01021b6a528c5810aee163c2c58a5114e6281449280190c1e113c008802302de05f40cb923712d205242218f2483530dd40d44e518022007c0758663235d39262dc8495240538d6454929c9c3f0a5c6f04e1187a24a1a704ce0906d20d9448b4e0992120db44f94ded8022008c0f881eb065e0cb4376816a9bcf06fc1f390829bc326ac47e8149127d045608a8ecc97a707b40f58f8704823e4a1a5c2f906950b361b293668427101414182cd037e0f8c1e283010606084c06b80e5004d2d6e27b9288813302640ff82729573088c86c4aad859a241c16345a9867e16a2545c015001603b2541cab903b929c63468de68b3312cc2cc853a94cf50cc32c439b873646e224fc28b093d29860b9876c94b741cc4f5876494ab149c2ee853da33214f2526d36b0de1084e1418212948f0a0c85c8213858e420410982a69483174c3be84030ed928f633f90ee94730f3483d8426946b41748234a318b9e4b3462889b50fdd289633f93ea94370fbc50ad11d03b9281e2e985c30eda05cc3b749f7a4f243ca4f8c3f10e9127262dd8151139127ae42087ca93cb174c35448d39486239a186c30d11a527663aa859d0b461db48418654852b0924325407180e20a52380c03108c6016438040cf8536033a4e6c9f90292257a4dcc3e10dd24582480c60907020bec30585ff120126d61f2934f27061d5c342861a82e7196c3ab867502e50676388819c8dc31b842d045ad80aa16b24d2c07308950d066d5911b0681268e33a865d0c35265e2d985de92fb149c2af49778b82145c2f7409b87b6026a445c18b031e13ea2d4c5a90ab6222a4b3c127226d258e0258dfb087e257631e8758929319dc05c84a28027004c70846e380261b8a49bc0131c9108ce00982329243004c8e9434380260d0a48dc0131bd924560098e708a9f004c2a7490d8026387a38cc0130e311b0600986c08cab004c32a490780264e222d0c0130b4124060098de08e2b004c38a40d38026034a47dc013254523ce009912a8ddf004c3774173802605ca30dc0130c35009e0098026889b17543878768886701b488c443188624c3c21941b1808a10e209dc13b0362010422648e3901e237e1b291d691b30db497448d383462e440c38b989173013c45c48cd80b23fba462c69b282d22fe0958e8e9173152c0b74069808201a40d880a4916b0dcc7f548b1829607221abc013080a0a0c17d82c31caa070c9ef9195004e0d5c8fb484b877e0ed419644fb8026035481244e78026036483344d59eaa3af40d08f2a842b2f4c5ad4213802618ec9c4419b801e453a00dc01b1d8a09247cb401b84c2092c75d40138426066c009821500350486976905721e5006e009859109ce218442582130336004c00d89630b1229542d985e109f64c14979401b89ce21843dd884b0036084c0cd85b7079a07342f080bf09e2048446c84fb21421352273c01b26ba139a425d4270036084c0cd853709cd1f56331873320f9139e109819b002615fc2c48a830b66177c431886d0f7a203c4bb932d0036004c4be90b1079a41241cc83e10dd20514198833305f628c4a17836b134a07f417589cc80434b2497f401b8042006c526801307fa163c0cd8589147a16cc2bf8a410a4e1d1c8e8932709ce4a82211c84110590bbe28985e123fe218200dc01b0025084e2c7801280371f5498840138026066c42585050026066c71a801b22a1004e00980210faa293400d88d30a26178c430889f05de084c43742ef80421f541fe8a4c8027006c00987d505ea23ca009c2ef0036004c45a88b11d360b8417582f1118a22fc45c842325ba178c466939510c11d2e40685e7906210a229bd35d13e10bbe1f882ee884713c44d188de85df144c29b40258b6e177c87684268027008400d81c5004a004c211816b05de246c51e88d302964cd479e89b50e6641f446f8e0885df0f3421187d500360bbc4798937150643443de88630853144c2f142ef838a0094009842302d616dc00d85df10c621b43de880f11c6109c1b184291162243499a82ef0dd20ccc48081fd11f510a61b183cd21a20db45038f991449108e2f385b7084610a42e386e70aa2177c0a28605a38e218a2f3c5d90042006c0e288d313ca1614373873d146a241c99a852520fa26d2235c3c906e61032212c14b2795))) (q (q (ReplayFast.packedGroup 6 0xc2e1f483b103da07bc0f583cd048e264c20680bf10120a9c82e889f0615044630c81110dd2261215cd05b14d9061682d8978822307c40f583630c320cbc4c2401f8c2a183c35181ed0032007c0888185272624420c2c019003e044430a860f0d46065407681ef03d606144f492eb084a228c4e6928b054e4ed441589dd0d5602fc33f84f7092a16f425b42518d4a03e410683e90762065407681ed03de00640f5801f0812101c3b3811104a24e4c4c184250c32273494582a713ba1ab4355425181f208341f483b1032a03b40f681ef03d63c3c785842504a20ae44e6928b054e18644a289dd0d5b02fc12346a5841a03e40ca87d9131918661b181ef03e200ec30c92930d59181e175897e861723f44e54251931a0b844c142478b7a4f520c2c69713d103e61d880f9041a065407682470db6263449c81850db6267c1d8925d133216ec1e681ef03d60bac4bf8663054e265405f8dd31591091e92e80f90022008c0f881eb02d63cf49a8884e841b07b40f5820d048e07b40f5873f2211091e0f681eb17a609441238f84832b1e041ed81ef03e2065472283c4832b07b40f58195041b3e741208f90832b49cc30a860f08061a941ff81ed1f3a3f8c15c80190046274c4c19251032903e607686150c0e2842076c20d01f203b2106c7810136083447783db0c2a183c0f781f11c8a0f1420088c10d4a1a647f1420d87b6100c3bb8e45210503e604d80f9041a0614473420d8136379c20088c1080623bc97688a910620c2c8278ac911b503e604d81ed119e061447380f911de1ed446088bb209e236c28585b5272208349df47b581360b8446740f98136233c6f3840905c2230204dc2f5013603e46f388f508121ed2442c36505f24d8a160c8632869041e374907c81f3044c076809b8226026c6f3840101f20bcc4c1838f058103e604d8de70226100408386150c1e100c35280f88137026c140840113f1026e0c281130136278446983f90eee221204dc09b08060ffc48286150c1e1a94089810701f307b407c89119e160ae4787490583da27a44a289d30b6e144c831940102f60d1c19f8905073e3e4a47ac2e313ad231e3de8863159122ce1e88658915b14bc92340ed8022007c45688bb139a03b20c2d2c5030922b60f781eb115a22ec1f282a6915b07bc0f583db054e0a02442ce8315191aae35589448ffb0f342de81ca8e6b0dac2064729a442477a315c7bd10c6265a269c69b1f4d113e1be8ab8886b07b40f7842525520b2213bc80920ba227c47e40eb86da37fa01dc28100760e8430c88ba807708fc0f680110032008c0f5801f122200ec22780eb072e05a421a87350e521cfc13b80a508a6134c79c8f331e4e3cec77a862b1d3a4572269cde105d222b44638149116510d6011801102d207ac7c88f3d1c3e3bfa01dc911047e07b4008802303d6007c089892502d21ff47c88f9d1e7a37844278039052e0a642988eff1fbe03cc26684d3094a3f447dc862d0e0200ec21a8ecd1f56204c13881250fbe3f646d58f128ffb24940f681eb0e7a49b413b838b01421ff23ecc74112391cd6398873524d917ce18981e50fb222142f947fd8502061447a82eb0ff92496488839707c237b23fec7fd12962712488c0110032007c488839724da1cdc009491192220a0445d4911924a1724488893e85370a6c14c8ef8929726bc4db91d70a224fb249fc6150c0e0f9c3ac86870d1d24960119236923b1cf493649118e761cdc9364909879a445c86948fda28a083497548f587920f2c4d548d587de0f246ff484f909e2474492484f91aa213c50241d38b9e074a45dc8f505ea0bac45d48f5919e0bb44d846ad9c121ab23fec9b111fa0db44d746ad93de285c1b98910884b10944d382eb13ad109616c82e113610a065128281076207c40f5839325c10c2e16c82e311750ad644f87fd056a21ba140c281144a100c20089e905b2272a160c39d089d0a061408a2508020b044d3838f07fe10044e989d1120a05ec18587c922990c2e1ff840113a60da417c83cf0fda0c640a2814925fe2512160c2c10f7a28941ff830b0f024a140c287bd00461e049b29237084a28344b991df14f110963de8747144a0fa449f84251e2a2812212c5b311ea2424212894a8617008c4f7878126ca4a1451091df246e2542160ca2507d21f240ef84010806185430781ed0d5a4e4a148c69d02024b8a0cac19526ea2412140c6cd0f023144008801f144a0ec43aa85cb01e616c4011936502e210041ff840307d224fc1488a13145a27a4536897914fe0f3c17c828124aa032c0a887bb1b8e1ff2148c023002205c414889ef13fe252c06593dd0f76417494290f512110a461e78747052225a44ef8a2114c60a041604291879e1d1c0f5829113a6287c4a8828124aa032c0a887bb06163bda148c3cf0e8e07ac17c88f5128a27748ef815101961eec1488ef691eb0be41e78747050239e43fe87c90f76477c94290f511e924fe51283ff135626bc4df893f23be1eec82e90f5250a23f2512c1ef03e20f6c1e285a3144a0002524c2991c4927e60f781f107ae4ed49d883c4939b1a341f293b492bf149c4e4491d923a2422495cf2b0e823cf248ec15111e9213e0a48968849f0dcc83f42458b16147a121c24f048a3e5c1218f8a8f6b043c52446db8742186604e93a4889f07b4008801903d6) (ReplayFast.packedGroup 6 0x45c05787d301f21f7c255864b1f9e08cc7f04029806a3f0c01780771f6e021c7eb8657012e118c7e790c523f23d94788802900ca3bf204bc0871fae01dc7db862d005e016401a8fc30482094c77e80291e2247e47e78123123a1c0482a8fe1094a12a414791891fb900a608c8028810f01dc7db80351f861ae404b86b31fba0acc1368fe080ef016401a8fc3048201dc7eb80870c9636ac7f08f11246202ce236808b8d7a3f3a043c02f0fc21f7c86582712702503c2298efd09a23f7203bc0351f8611c4319865700b209040438f1123f248c47e78fe10246192c3f38dad00ee455479d8dcb1ec9021e01a8fc308e2195c01780771eca08743a18fa880530adc01a8fc3048218b4043940f057e3f74147808b012e3f5c8c480291fc23f3c2318294812f0164120846508ee1f7c138402980fa00d47e181f30432195c014408b894a13343808fce810f0adc02c8e410fa61f6c3ef91550c96087c2d68fe10c86114c2318fcf11fa1124908940b0996146a032c03d056e09043d380af03021f4a01ac1f3010e022c22980351d9600bc22e84591f9e3edc2408633090a3bf479d811f0e863b2c10c8fa904e6069c8c58dd51fc100d60458453010e19440328241012e3edc01e84551f9e00d48a58fa901661f84865867d054102ce10f8dc323da0acc7888f6500ce466c44d40978116114c0438241008a18cc21e853122b212147f285f31e75022e043865100ca09040f9808b1d9604947e78035091e025c7db88b709023f741558efd053607e456e87d30fbe0b8c10f4097810e022c76581251f9e123c01a8441048204ec19d408b810e1944032802f012e3f3c0458efd04a6047c8b58627052a0acc7ee88171fc1025e01780870ca2019412084df02463f8446686530f421e7c86587df281e087c7ee82b32229022e0178087048212047db862d01161e7c3e988130b5a44146dd8f11051e1294488408b8ca201943ef821f1b860acc0458f10810f01947eb8623012e02cc76586bd04a6021c7e740b39fae025c35982411c8604947e780b327021f4c3ed86b90fbe442c8668fdd1b56448c45b8fb713b60c8c25684a716b6149c42940979fae194412081f30432114c22f845b08ae3b2c7e78fb7006a02cc02280972702019c3e98f110fbe370a059cfd703e6086477e808708a6117c22b8ecb1f6e00d401f84c9012e2a2c8b1921d0b920f8c2a5904a810f3bf4311865100ca090472181f71d9600bc13887df0cd211dc78882b3024e02d4085806f1eca46ec059808684e300bc311879f0fa60214176910483ef188c12091c50fbe45c46d58f10824b04940f1c6bd1fad049612084e11e22019c0f18efd007e45c409287d3102644bc7db848909a247647ee82710c4e503c14c8fa9007207dc79d830f235a3f920f1c4df1fc21af47eb865304821aec7ee8fe90cea1cc42488fe50fa6457201ac651048204ac0948efd1e220a5c01a8dc30f5a50443f084a51f6e432c43f88111fad04ee09d8f3b03c60a8639b8fe482771944032813b0fc2207c11082a122450cee7e1914b1eca18b412082191c863ea41ae885b06761f848af8b0d215a432c2ab83231b7650ac24e84f91c9124760918295919a446c14a491192ce049c99f80f081df11ec24680ef1f85243679d813b10ed2416005844a91fb02e425f90e891eb0f9c9e044c5887610f426284bb11df150c2d748e782720cfc0d1818891b7010c8fa48d38382034c9ef48cf98be2f746448b69118348849a048bb880a4d0c2028283058e08bc1f288bb01a607048f748bb87ca101414193df116b436c52348b1a66e477a356c5d50e1e1dcc204876c884b0ee41cc8f56813710942da93d301362b2c63b92cb16c60f9c1f782eb1892037c6f78c5b08d6202444f92b70d59109604d85b30b6e10945ec930515991096205842486870e041a1484f949200023ecc3c911691ed62dd88b083d311840f4476786d2499a14ac05905291cfe1eb91b88c2f0eec486419d8ef20672261c4c3129108ce23c906e816709040594019803208ca0f8c1f10c2d1c6e1e791dc8c1f0f8c9b94343880a0d0a19ad3a30669094e01a8252884b10941f383ef01361b9c83e85890c1e202430c846b05d62b1462181671fa9183e21286e720fa0f9c35592b905d6313a212c5b70dce41f4307432b85d62f3a04dc4250b6e026c19546a3a6564f42195c2f505da2f541958c448137026c2d985b126ca1a8c0878c830baa0f6c20181ba8d4716cc9b285130d4631fc07d932b2691109663b85b50b6e2f5c351871b18d60fbc6d78de518b64174212471ba6ca31da0ddc77714c206ea195d07d0d1a03a438d832b05551a8e2db85b50d462f5c63b83e7021e1ab663e86ab8ee64972351c5b30d461aac0878c828d5716cc2db8bd90a261dcc54846a582be1c6a351c58926ca1b9c83e861996be18561758b568c1f2f3c1758bd48c0f41744308428884b2024235430b88061dec16742b987e24d7c23542819c52218213bc775140d09461f2868d24fd00ee01d81ef83de07c41f293b50cfe000400f83c483db10241e2418587c6255201dc281136200ec178897e822309dc9a9403b850200ec4d840f9806a3704882401f841a1a9400f89cd0849007e07681950762083407c86a504a2007c202811103da185430786a3059603dc15c830b030a4a2c212c03b0c0d)) (q (ReplayFast.packedGroup 6 0x9062028223059204441df83631cc108ee17d8ec8843f078c10ed0a91165084e20f84210ffd083e202930c841b3e7c7d284571f4107e63ba85c30e761cbc3aa83b1246507de039887c83e7170c3ac41ef82aa033a0f5c5c303ca48bc21b41e5898e4e8a0f1c5b5286106ee1b482f9236d047e20183db0b96047a0cac3e303ad06061dc82d082e710248494169a5164c1462e92cc82771de426d4127824e04ec5a58151177104ee0a4814d1849049e6018b95029634d2092c26711b5048e31b86770075004600888d2823f00440dd411d8022222a08cc0111345045e0088172822b00444da410b802228c207cc01104ed03be008821281db004448040d380220d5a067c01109cd02d600884fa816700443714097802224da045c0111241021e0088342810b004448d408380221c6203bc0110ca901c6008871480c700440694061802223ea02fc0110ddd00ee008861a804f0044013402380c245a200fcb9f16de0b545c04011841a018c0ca803b00be07ac0f789b1109e245c4ac80110046007c84183e102d227cc21a81491455017e02f86db01d9018e00f8de680bf00ec0ca898c80770bac01d405b87ce1aaa02cc399137100f644f905d007a077202ac5650b5d00f6956908a80733c4c08a8efe806b172c3ac402f8efe4722016c13900ba1e1a014c02f1fae00a47db802d08ca3b2c2308fcf08ae01dc7e1402d807a3e6c0178fd70d663f8432f80cf1fba19d401682c50d4d00b60178fd7005a1af47e784751f86191c7f485ed019e00a47db80391d9600c401a8e431e2216b43d0879f215a442c27294190f164e3425285b90a4e148490180bf025900f60178fd70d7a3f3c016803d08ea3f0a01ec0391d9601640178fd70c9200a47db8031006a390c01e887510f6505404187df221645547b28fa91b564e3404281b523823c4201ec02f1fae00d40384039805e3f5c35e8fcf091a00b201ac03d1d9600d47ee802d007203bc7f04039847e00bc7eb8e4104c2092c12a825f1d963e6c7c78fa900860a8c11d4035847e00bc7eb80291f6e0984125825504be3b2c7cd8f8f1f5200d477e86250d623c4444b8fe0806b00b40178fd71c82083c11d8fe100723f0c23c8034807300b426f848d1f9d00b60168ecb007200f601782611fad00e601c887b22aa21d43ef803d1f8600a47db802d1d9600c40178fd70b5a3c4491891411fc219948fd8f9a807b00a47db802d1d9600c40178fd700b6502443b887b215a45543c58085094a044c881805e807300a47db802f1fae188489f866d1f8600bc7eb8649007100b60438f9b00d600f40db8f3b005a022c7e1802f1fae00a47db940910ee42b46d98054807b00b40178fd701163f0c32380871f3600a47db826704d23e3c7d4803d28124354486403d84ce3e3c7b28063005e3f5c32380291f6e1ae401e86211c86502443b8875215a432c8858dbb06464e0415f8445094a12542938efd051e454c9fa8430805b00bc7eb802d04aa3e3a016c0871f3601ac0178fd7008600b2045c039010f00bc7eb824b00523edc0178fd7010e3c443108dab0fbe21d49154087810e3f3c09485230bda3fa2043c02f03c501c60148fb70c4248aa032c6110d1d017e28f8fce805300a402f84851fad017e045847f0052013c2a592af010d01567f287331fd10146237915a8073456c7cd40358d6e3f3a016c23f04be00d2014c02f1fae022c0178fd700523e3c043805126f900a60168f11005e00e40598fdd1d9600a47cd8fd700aa3f0c22f86bd00b63f3c6e886b31dfa3f8405a812700e101560148f9b1fae017c33282c5222900e67eb8087116e022a016c097005a3b2c239848300c900b604b8453005a3e3c0148f9b005e3f5c12a8f3b007201542d68dd1019e1e8477e8fdd219637ec0f28fe50dc2017a067c02f01671ae47eb4097805a3e3c0178fd7012e3b2c02a86b91fba134477e8dd101661acc22f800b1fc21f0c7e14097808a02cc04b8efc816709543118117015e0a5c07c86b9094a455c7ee409789a2021e35c8fdc805b3cec3208087006600b477e8ecb01663f0c2708fcf090621aa043c64100a2390404b8ecb019e099c0358c73010e4782067c0971d9619040178fd71f3636ac3f087ab01663f0c2708fcf090622dc867886b1fba129477e8117015e033a059c02f1fae10cc32e805e812f1904028802f1fae3cec720811904c2025c0d381a11f523d940598f9b1b561f9c8aa941f28063f3c229845f098a3f0c2b391f081670d5413290ab00ea2064043cfc30cbe021a04bc097021602cc7e1410b80a21ae42708fdd26fa3f3a04bc26106823e6c867915b1f861ae42708fdd098e3f3a043c4e91fc101967e184e11f9d00d690b8fa8805f1cf47f44029806a3f0c0148ecb005e3edc1928fd7011600a476580351f8600bc7db832500c901de119805e805f00bc03b8fce805f00bc78880291d9600d47e186b51fc248c423e81e280ef00bc78880291d9600d47e191f900cb08cc7eb805f8d663f82017c0351f8600a4765806d005e04747e782331fc243243598fd6805f00a4765803d006a3f0c036802f1f9e1af48bf8fd6805f00a4765802f1dfa017c15b80f7006a3f0c0368241043211e411988bf02563f84165864b15de1f84865940f1fba1334578842b15e615d48d5402f80be18b40148ecb006a3f0c12082970f4e) (q (ReplayFast.packedGroup 6 0x1dcc21f426780fa24c43a382670f020c3c48c426787ce106c210841f18a249743668267124d10fe210841d087e101c20c8912887f01f4498876b0d2210fc240c07d0a0224c221fc41d083e10fa23ec421083e4742234c41d083e1a5c280843f906a13aa040c17d01010a36210841f0bbe0a3443083a910050c3e280830e88470fc43a5846a8593106c210841f1cfe4742146c421083e464c1d691d084ef176c94f84b2810302041468276852f140c470428d883a10842af88510f721f4424181dd075a0d0c2d885b5051a25ac9b2895a851b076c1468a3b14ca429c07d88e0851b076c146936504e10a3607d8269236205140d583631b6909de03e897504ee2a3c2418a4507b249ea132c297062908ee1f385cf12c6074c027828d087e18e447a421380da4f3488741eb870208ea040c07d0842107c241817d04ca21443cc87d104ee07741d688550b6616e45478975148a29ac3bb90a7148623a203ec0810aee132c03e821303d62a244b78a41080609820f5c21300fa132c16480810956162c20e841f03d6297c4bd85c5214a46c41ec80bf028a0b44537868711e203ec6eb8549145e05f48d4893485a3106c210841f084507ae16481eb0101098639792d68427084c2bb808100fa4a5c544421380fa138c109826102fa24d2130c08100fa138c109818725ee28ba109c4ab0b76020420d8421083a157c424883f04c214e20f5c4b903d6290203ec2d10e8e12ac26385bb04261f2425687bb099602042c583fd0eca01f448f8de323be287496d89fa80fb131c1fe82d10e8e12ac2dd82130f921d94256883d104a071416480810836108420e8469095211f429d807d02ea061c37a814509020e7c0de44c7898e020491186cd0956106c21084e10a71131e164841d083e137c41e90af098d137e164841d083e137c426879b098d137e25585b105a2132c040841b084210742ae86fb07b6488c3668253028a46c493a895289971e1404042c9899612ac2dd858b059213f44b042c98102488c36684cb0b6212ac2dc85770b16106c8d8814504a620f442384df14d2099416444dfa60a141427e88d6899702043c285770b1613f452c84e314be137c2bb858b14b217144b0858f0995138e94b808089bf1d1c04084ab083610842c784cb09be46c40a2853b09c312b441e44df89be23da265c747010212ac265847d06860ffc1c392750dea05d491444cb8e8e106c210841f10aa11f442086fb0a76052c4894481810212ac47b891302a224a448542c98b1e248a040c2c90102163c48c41eb8d221bd42654081859212044ad84ab0b76052c20d858b1466108429d883d095a292c4218827033e14c4981877509e20204468819d258a07e428b8a1913ea05b40f583691e7d12b6210841f0e8e200a240c4ab0592162c519841b0842071425684e11092213441f88270a7616e41348481010113862bb82c904ca28fa256c5c509560b240a2814d1bb627d2255c2c90956160425644df82fa0d0a265c421083a107c27593390ab911f6210841d08f912b625692971501131e34b84ea85a315dc2c582d114b112b62c785770b0229d413b89268957160451d44a98e8e0d0a211c5b90966108c29d4489a14e2382240c2c90b1613fc519447787f211da238c4e322890b4620e841f09fa0b421a1c421083a0d0a218d3030eea4bf2164c58f08e2120425484890592170428b85772602120c54442c9859225942c08430891315dc244443188622992244c4830b16122452c4419830e378c20c855e895311c416489230a2e17042c5891f260212a2240c2c909024c1449144a989fa0c3c49a448989fa0c3a240c57705924c142418a6888e3163c2c5848111ae22bc27e830f11e2067446583eb0b16235c27e841d083e122418790f511e21f342e9877908e112463bf8662861f107420f830e89031414240448f8892112c2ff800b0875122623b88c289030fbc07d832488fb084c90f4081883610740408468864747ac29d42c987de0b2419183e709ee162c20d841d0efe4c949fb86dd259a21a436686370cfe404c08c847d09b61134330447d9502106c210841f0b7212c421185388647162c23e832314be122424084f1260512262c584310906294c2b78a58890b2a2475c8a08864711f428484810862120c1918775150215bc544448384ca10649e844818902163c49a44818eea0c8e23e85bd0842107420f8e47064511f64bd847d0b1e23da23ec58b12c214241f7841d083e0b8417882eb128e24ec4a0840905060c9407b90b90e721a444a984eb20c243d2164c41d083e13dc164929c84db1d1c210841f04d911e6482843888ef040419244718f36280c983432390061ffc4148837064613aa236c40901f110d636689c888671b3429c4431883610842dd814b2846434a1abc3f1253a20e41a0435589ee49a21a1c2131092157a1a0c41d083e1a5c926433b87ce03e2192c41d083e42fc0ef427787fa09dc3b243238836107c35886b509610c3e164917a85a34adc164c69724e10afe28784b28567107420f84f909d90a8e48c8a3b2596256a150c421083e166c3e881dc853305f414ac6971d2909de3e5879904c909c68a681dd07de292a136c8011c6909a651b88d1260a256a133d25f10a90996210841d02fa157a130c6cd2445095603f8375035d094e29f85950a81092e1f086e91cdd) (ReplayFast.packedGroup 6 0x175403e876d076210244f1811f00fa1d542e58a6b09ee11da08fc07d023e29ec010870f0baa1db42018a4521ee28a436682cd0dd2283a08fc70f0baa1db41d8925c81b310240ba807d059e2a140c38a290e22396417889a081030f8c06f81d88043020401081af023e03640af8a751c1a09da0afd365061e28fa010c15f023e06bc06c8021036a429c9b2874708fa16cc08788e0852f1404126d3e5256d06d60da874712464d945438a651402053419141b58e8e16d423e402182be047c0d780d907ce06d40a28021049a14dc13b8687052e075c9af850307e2232423588ae84d3106c21085b30a7509361f881450e8e108420f824d04d216d48e74269924609dc2f18a6510da075c407846b140109361f8814509ea248c13b8a6503ae28041b983c908d637a4404905d08e100860d780d9049a28dc2da83e70836107c28580210bb628ec431882b147a12c2126c0d9212e129406c826901d20bb44d941b5a5fe03620afc11f035e1d1c0da80d9010206bc0af824d0aea28ec06c81af023e1d1c23e829d021e12220afc11f035e03640af92fe836b16cc23e415f8e8e05140af827708fa0a7482789c105d206d213bc41b08420d5a126c41b08424bfc965814506ae29d20d7c0d9023e020403e8a85035e15fc498807d06c609345078a870dd229141b683771452268417d8dc504a70bac4e3424d80fa0dcc1b48a4503734da451441af837201f40d78a4503ae283c115c3c920fd075e29485c90ae21bcc8a381671bde13442a841b980fa06bc52281b912620ff40df81d726a611ac1e58a0f138e0abc47480df03a6051450d817b14520b0c17089e283af0f9c2e787470842107c4048803053a075c03e81af148a0384474807d055e283c1e483fd1c2a10320dcc3e70b9e06fc0dc41af80fa06bc2bf893083734bfc84b841b083a06e47d08f9f0ac6159c2608962835f4bfc03e8145035e15cc53d41af883614c40d782530d9a29720d7c74700fa108420f883d108a417440187b921ea0a740d78a29214e23a46ee807f13c6489c4d04221a59a1ccc47a41b5a60a238208fc0d9010208ac08f877304ce29bc54483e7049a01f4547841b084216cc4cb8863107e0bd429d88f1028a3f5208fc22b07ce01f420d842118a24974366811f151e29bc54085b30a7220fc431807d151e10a498288f0823f08ac08f81b514d2198c17589c2836b314496683e724ba173c1108dfb212d047e1f3925d045601f413b81b50b660a74542811f148906d61f3925d04ee3144366807d0836108429c883d215e0acc226830b0d2206d452242b398a21b34210841b07ce497413b8539107e218c03e904d150909de5328a751476047e2ea811e84cf1e043b98a4a845701f41158773151e2a242858021049b15cc54040218b6a106c20f802126d612ca010c41b084220b44208020845712941f385cf00fa4b34628925d0cfe1b34a0e829d045608841648a848457129414e807d0836108420f8a8f150214e428585eb1085088636e86370bf6106c00285f9083a1c3c167844d081204642d0881720223fcc80686fd0f2622547fc87e9067a093411040d981b20ff411580d8836b107420f81b4845701f44ba841d083e1a5c43788a70f3606d628084ea81b302044b7897b01b20c2c4ad40d992f60fbc03e8975083a107c28084770bc60c944a3886101ee102485784eb05d61a4485c894081030364133807d12ea0204234897a81030364115895b010206d40c38953070a36d20dac0d90456256c133808106861ddc6da81b51c4508ae06c807d12ea0d044a9826708d225ec20383ef0102108420e847d0642177c146817510c20d8c423855d0dea47f41ae894d06e224ec3b9822904564f6c746426781b201f44ba85b312d6162404040d9810201f413380d904ee23a415992cb05390ace03e8a6b057e42bc07d82b2857f173c20d841f105220f41608433057d0b0603e841b084205140af853b14f509de040826701b209dc97f82d1083610840a2815f053a299429d883f058109de040826701b20b4420d841f0a1a16d413b909685a3237427a92ff028a057c470936b05a110ce03e80bf018e07641f189c684ef02fc13b44199056464206cc081259603620c7c18b031e033a14ec07d053a29ec2dc8a6a81b3099c20c829d01b24a2c20d89c125fe08ec0a28e2f06450a762d985b514c903661338419103a108420f880301b2106c20e8e2f1c66373490c846f1c4e4e8c14e8e3a81b3106c20e80d91c5e38cc2378438883301f420d8421083e29ec53592ff047616e40a2853b107a38bc4014267a60a099a1a0c421083a1062151d4351c262182133c08104ce075415183410e8e4bfc0a283e70b9a0c8c47085130f0237dc9f543238836108420f85b306450d060ea92ff028a0a8c20d842106820d5e2d9853b107e44321a0c3e711c22a0428987771bee4b32151c07d289e23a2133c07d04ce23a452282a306ae2a3a151c07d11d21dcc52142678102067c13388d1054616cc2198a4b0a26176c43090af068110ce2d9841b0842144c2ed88630ee620fc2198c5084cf0204965830f0836108417a88f111c21dcc2d9899718a2218c36693a8810301f4040893111ee099c2d985b5124e248c373936520fa246447f930505d222ba133c07d1262107421082670dea15743cc88650902176a133c267126a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x173c1824489a1c60952242d31909ba23d21e3c69717950c96111838925cd01463418070805b00b402880050efe198c192402d805a0f1a241c3e524b911a60638468853b0a7443a43c780a200146be848301f64de46c585d30eea11b498383c707ce1a445338c1e890733f40a98d7c89034e0c03b447d8b6e501223bc07727d111c62d985b51b31030e07880c31dfd0146028802d1b1111be072802680a3001428982f500a10c8e61e91df1b4901460288005183e16dc99985e1196e218c1f287bd064635f4346907d21de1ba46c191df1a590c8e0288c1f064600120aec5cf02ba1ba41cc93c92636074a234c681096d0c8e2db943510c2218c3de882b0b6e031432c88b31c361bc407a8495075234b433f8803228e14d46c14305868210241f381bf223e1dcc1918c51259a1b743728c5d010a153c86e831f060a4f140e9432387ce1dcc628923501161b741914051800a0bd4028443f8b9e0d063b99383022a4d3c191c0850e1a4fa2028c00506460d0419282111afa2b24430905d215e37941fa8050886b1dcc08a44338f660022210c14d035501460288d52883f0e048f3441d8b6e16d4617441b8b6a184a20bc37503590e6e345868500750e161c586e91bbd03f607e83578d362d6a1a1c86d0792238a192c2ed06490d0617a82f318d90c9617a8cb686470b8c17a8cfc861f0f440e643038f3a3932168c42b09650ace2c6851e851b0a3415940c38186031c0628bea818733240618c2e8593144c735402d85ea0012001c0030059002600180088583000c3ca42bf80061e1a159c00310ad0a8600185fc853b000c3c4428d80061e4213bc14902963502138d21d0f1a2262136c4030ef64b7a134cc131b92348a133c69d09ea49ba123c3e501f1054e34d810121e641845ad40d99c9e43d2028c28325ba1ce434880f716b50016002877302a62c7c06c83e5000a014406c8663165e2ce429084f51fa1054e06c80050eee054c06c8005252e2ce478c8b2f03b30a0456441b588061df41308a4082a74a3457a40d982a6001494b8777167214046fa8005252e2ce406c85010eee4b341ec8df681b303640a9c153163d036655f8ae3000a4a5c3bb8b392776263c59785cb05b2413457a88630f7a3ae45828dc9036a2a9a002cb3b000a048457a407d8dd21e049ff40059676001457182eb05ce2c7c1238ace800b01f4582800504ce10040ec93f1167101f6002807d15c60bac5438b1e80fb00140df82c3231e2c4c58f807d05e20db456780d9154d094e17d837d1cc100161298b1f02a60014582825304cf2c7c03e82f106ca2b3c9728b12800b094c58f800502a70bac571400584a62c7c55f81530009094e55f92730f06293c59c424788021832108c28314e10766200828314e23a245978861159106e63c1928c836b2b8c1ed8b05082e0e6c108936d159d054e1ee828325ca07f483c8b13220e02fc3468b2f02a6478c58f41538b7a0ff4123875f276d01f61f782f105d62b3c571828304562c140fe9079017e01f41ee9107157e091c3468b2e80fb0bac571828305e22b3c9728b1304562c1483c80d901d22a9c59790f520ba218403e8ac9167103661f181fd220e0a0c73d907902ba0e54199832d07720bf417f86371d02241c360407d85c22bd41788acf25ca2c4c46c83c9258a2c12028c46d05c22bd2010c3bb1cbd001e3c29274800b0bc45674003800615cc010800700fa00141e6805080fb001c1f78051836a099a002c0070006154c03e81b5004216dc20d841d08fa0c847178e330ad211bc72192131c4e099c010807d0b6e177c43187bd0396073400285f5051a239c8f9849c800f391c010807d0b6e11f2001c07d036a00842db85df10c61ef400185c7000e12149a085891259001e0018531004201f42db847d0bbe218442381b50bf610842fc85f5083a0d042ae86ff111a220c3698e3e8007008403e85b708fa0ea42ef88630f7a072c1d6832102ea20fc4308847036a17ec21085f9083a036483b83410aba1bd437f888d0f5e220c00191df1502249c5118773071a0b24746805106b9000e010807d0b6e17ec20d8007000610842fa81530daa14e206cc1b5004201f42db841d151203643b98eb90e5a0b24746846f099d06d603e80210b6e108420f933d2219017e2e3805f0ea1047e181939a81b329d4504807d0042477c0a887bf108209a203ec02100fa047c52281b914d603642dd8a7b0dce41f412940d980fa047c52280d9151e008420f84210e8e200445492bf0dea166c3e888031012109c0da8271228a0d8c4f18175067e03dc51482b123ce26841b88a0e837301f408f8a450042107c21080d9151e1d1c2de8801115245ea0dac07d023e291406c8a8f07e21d1c210841f1002166c45487d1279e21ba08fc07d023e4d9453d411f804201f408f89310b760364547874707fa0a840bd81b8823f00842dd807d023e1eec8ef8a0f00fa0364547908713c60fec03e80d904da2a3a08fc07d01b212b454740d980fa036452284030dae01f40ec8a29036a29ec08f8a85004244ec50741d980fa036452283db036a29ec0108421049639bc21a8a0e81b301f41f781b514f600843b981d91452092c50791df0f7641740ee90f301b2278a0ecc07d023e0d0454241b580fa4d9452286ab07ca094a0d7c3db0eee1d520afc3cd030e2a0a08fc7730e1e) (ReplayFast.packedGroup 6 0x2e3c2b68bfe886716dc2da8bf681830fbc5c38903168616d494085e127222184431886d20ba1ef440781dd20924edc213813900ba239c01980c108651756216844119f22014680442d85c210b22b6c3cd2092068c9a9454197ba2fbc1c28c16885b11042d485b502423602146c42f085a0a32220c4410a822e1c29a8773059e33bc1d8817b0d56341c831454185c219f2220c67d07de16d42f0886110c621b482e87bd101e11043eb846b0a8214d42b98cdb19e2447c8698bf28883150433e83ef0b6a1784430905d03ba05d4436880f215e175438785350d3a2e0434884e7092a2dfc2758eb9088215b22a0c5b50a8219f2369c285050e128a35bcbaf21ea353a066c7a9019919f633e8cf9170616d42f0886120ba43d429a8cea8d3b1dcc226467d8a6a1a7433e8d4f02f643cc080869b20c61f342cb92b08d4f04cc7e58e851f291a765d7867d8b6a16a61fc85a88cf70bf406d816a8cd316d42d98bbc8ccf36fc6e48c9a8ccb4f5c606465f96d636fc5a14659a2f62ffa32bd17b171d19565f984e717e119461e691d68693018c83c42bd857a0d22327c2e305da323a326c2ed19650b5e16b8d008c7313d458d4217842e013402481d284eb000431c93de84b3040457c40d795564fe458b401383fa376412c827500d6004c06b85ea84b301044258e8680d301a412c42818a020a042f1464b8d3250da324d365275d191e6208af88c8b1c4c333464191e60a9a077d113045e03ba31cc67f21ad0c6e18d82a68c5b16dc9fe46278baa1c72312cbc327f2359a2b6c59f0ad918864259078896307f4258461b8cae09ea2fec7090e261c941cd875280d31e0403445fb834a3a822fcc4f1271d17de4dd85f58d621ae481a45f383821f722f5c1fd1c3a41e20c9c22f032645f225cc5d90a06148425c45c98b6e25c22e3c2f902924c82244c14d09121772282c5051fb116c62ec8df48b5b310459145a982024e3a292c101264d1116140904c867f1ba419f42598af6096219fc33122da43e219ac501258509662ec8501258101a612c810700d1096603483070aa617642b9857b04b2149459283350e4e1ccc3a0873d1f9a3ebc0148fa31f8e1afc32285a91102221c441910b0c9e433443b84450e063eec19f856b1eb516a631486d48b37176429085011fa10cd621b863d066916363098d0c8ae3184c5ff45679c9a2ffa2afc5cb0165154624a84f509d91506080939080d315ec03440f58b6e196406284951c360ea4a1280f48a6b17543b98e668a530fac70840a7857e1ea2034c57300d2029a28ec5b70b663072282c4571f8913866c38d3123be308a26fc151147112766b98c1923be34a2053c57f0faa029a1a7cd811a6222cc61143038a1a0c0a12cc5d904b10cf655b91df15f90966592911083db07b412c84571f6909667de84651d8107b67d68fb108be3afa053c16d0bb2154c592852509be3cc4393873d0e661d0409380291f8e3f347d186450c3e1afc18886d51102222432787970e06096419f833d1f123d6c7ca90cf014e15ac0f441d19f820114106407b80f62af45528149160506568798aec81cb0a0c0f640698afe15cc0348195209e176429085d50eb6154c38780290af614047ad8fd10e661cf43a08fcd1f8e3e8c35f86450dfa223444a889310b242b43f4882110f20d3c7ca915b0ada3eec27084450a523eba034c175093a1764827852101ca15ec2b5850100d21412072c5d9209e14840ca870f00520f8c0e880e50af615ac280921d11363f447988ec31f763ebc399874108b23f3436c8fa28a0b1e347dd8ec31f5e178c22c8861146a2c6224ec573032a1c3c3ad83e30bb2154c2bd849d0ad6413c01485030a3a3f447dd87330e7a19347e68fc70d7e1bf4446889310b242b44108879088a3ebc3c6921d03a1111622b9409283611149c6823f1e62014c0db8ec2893b15ec0ca870f0eb617642a9849d22b6413c01485030a3a3e547e88f5b068e1cf43a085f71f8e3e8c44a87e9069d12762bd8195093a03a490e85d90af61474281870f09be3d6c7d78fbb00521ccc39e87410c9a3f347e38fa30d7e115c2d4449d8baa1c3c29a856c854b19ec05d84a2832b12742a0904f166616d459185050a16178c436880f07de0c840ba819516120f24178935305c22b4c1b28af91cb22c5a0cac5cf07c64f24374815d15564fe40ca8b17054a0e048d94541893a413c2a0855103ae15d430985b516020ae455145058b9e1c4c28281148abb20344188ac88aa3150424e904f0a934ebc3094541893a413c29fc805163514de1f888611cb621b229ac59f032914b61f8846a8a530f8c43483348a1f1ccc3a0833083d33b940f48ed920151416384872109f70e6c47a4091872a07f4048931489cf0f2446f446f81ae11ba267c5b3099d138e1809328893b15fc08782f5209e06fc5db8d810a1a16d42f0886120ba393487a8d011aae0a0c20282c30ae606fc97f849d246d13861f1859f0a5a065482580e502dd137e8968fd0899f16d46ce44cb84360d22263c4f51665099e1fc810104cd106620c86f085930c7c00285d90cc60b24290831f005a001494684b981f6043478644b38dea1d7416544b190964a4419944ad83fa41e4155874d1c390c7e3c0802c80cb0c7c91d88f50c060192255c5cf005a0f6c3c08793015912a600b800b02dd127609e9328860b)) (q (ReplayFast.packedGroup 6 0x64a2b6c2f50ba9064e034819305ea4eba1f5c3f107d6359a0c9d19306da1cc2043c19100d219ac0608087212e4f142b99236832303043568787018219ac3848037032615b466683cb032115b606080370af619ac3848787032618fc1e585730ada265c663463f806e19ac38480c10f0e15ec0c985730eb215b44cb419387de021c2b981928c5b0bac66641938e42064c1b991930b660bac663419385d6327a0c8c3ef01d6359a0b2c3730c59021e38b8405037e0f7c1c080ed05f614ac20f81930e0a00ec0c880870c7e0594013832f05120c723c3d28b0cd51d7e0bd82948eb323646b04731961e0ba4654472187960f2464f470d87de03aa384c0c1006e15ec3568d81188215cc9d946f1a66e4d02335c66b018200dc37886050d5a30ca302c3cd0b6e0fbc2ef91930c0a0c82378c66b0c2615cc76746b78b6e184a335c0c1006e15ec3568d81149e306a316c36d1a3d15b6430905d0d6e0bac2b641ad80fe0dbc0d645b18f02467a2bdd2d3018115b687a8ca8889f2b0c3168b368843355c6c38d3106d210821c1c3cb07922b5a0d5c3690355076e65590d317c500de3ac80370b6a076c22780690a160e0c5db8aab05d22df2227c1db006e16d40608805176e142c564939110c621b407b87bd101e0bac5be88bb05062eac2738b9d089e2d5406f907905e22da2227d3b705e202fc83c8b6883b7142c01b81db0f0216c20edc1db1592218c3de882b089e2df46df8681149a2d52227c1db1592218c3de80c1231e2e74945936516aa477c5e341db8a022b2443080c108023a2414183b5077e218c3de85d90f024d94384860d1736105420881db0af61d0c6df851b16962cfc335903684ff0f3429b41db96822db45bb8b6f07a209fc8ef40378eb2140401b80690b6a03042f0886120ba113c2b681db05da43d46578cbb0e2e411c17881751cb2313a0edc0c100d215b42da81db0bc115b62da85e110c2417487a8b1715ce0bac234d3691645113e2da83838bc24ae443041db8a1a218482e90f510c620ac2da81db0e1e125423441db90c620ac0ed82bf818e1a046f541db88022184857905d01f649ac0ed869102ea0bcc6278383044638f44484179880a44820bbc8070fe103fe227916e819b040c0828026806f2b24390856d0b6a0304430886d20ba203c87a850b019a0fbc82382eb272211ac17880370d5a1c3a01bc17702f2218482e90f50a16218c41581c502260f8c14180df210219fc07f9079131200da07fc9ed006d0336390886120ba43d444f870d01821ab439840378b6a03fc37892a7006e0afc066472195921c841f7856d01822184436905d101e411c0ef846b02ea03dc3ae87171cb2107c17582f118850d8611183610e711d7620281bf07c60a0c06f88b48e432b24431882b0ada4a2c3868535100a19c665d8681149902861c58223014219c238ec0f7117515b638680c10e421d7c56483ef10c2218c436905d0f7a203c87a904708d605d42b6871d0eba1df61758be28ebb1c5c3ae91e68ebf2b24430886320ba227c3de90f50cca14d495b81d68ebb0d8c1c0935307962f82069c38101a51c8638680c10e421d6635680c08e432b242da886110c621b482e87bd101e43d439083ef208e077c2b680f711761d2e3098c168e43218482e90f5113e16d43908731a56e355a390c8630f7a218472e8c23117637240828d3100220b0a38ec3ef08d61c661758be08e2b21b440788630f7a218482e85b50cce15b4823471397ca0b9c5ea41d783ae308a386c0c108021c345cd874111c91c3e6208cae8e1b030418585b5100a1c3420085b50f024da420a837b15911c369b486a68dc32184431905d0f7a43d43704709870e397a37fcdc91b7e32921bdc86110c641743de90f51b92349a18dc37b277903ce05f831a807f04c4099803f01e51bbe430886320ba1ef487a86ee850f141c9cf40c1850e030438486ff0e120304222830b0e174d9426747098182048462093651a0d1c0e9b28ece8e0316cc9fc46ff8616343215bc2bb056d1a9e60b93f916a90ade07b82b70d4d1bbe5f98dbf19191b8e1dc885e850f13d406087810af61764433420b80c60e6c15682ab050e23cc105803a8dc3305c6df8cae8db72eec2158bc68d7717643548521207a1a5c34d8bff131e3262327c6970d362e3a31cd3f919e918160d186048bfb140c31c425981f609622fac3e50bf9057e1fa815e8b8f0bd432744858d7617d2194c3d10b8d0c76194831c8903012424244738ee61202192c405064901f61c9807c86970fdc1a542c980d20b22109c4730425047e385811e84db0f5413646d985061ce2227c405089d03b620280ec86374224141840127be0f5c18d467d8ee6276200cd3830031195e2d98a54869705fc1a5465187de0c8210ac19f0429034e1ee80d28bab01a456f44418a062a8a216c5b7079a464a15ec36d0ca107761fc90f502f60be41b487c90f963a543c787f30579030628080c083af36fc65d40c18baa10b422080c103ba195c2da8d071a1a075c15c8ce08cb30dcc1e48de88caf07741f785e110da203c23586570c2633a232bc3ef0bc2218482e90f5113e0f9c374929d19ea0e0417d82eb065e32640fe82f118b107765c385b50bc2218444f8656818317541f7842d0882154c21985e110c2218c436905d113e1ef440781dd0cfa03042b686588cfb) (ReplayFast.packedGroup 6 0x122c23a811308a63b347dc8fd91f8a00c49a5404980921b02161c52104d31dcc7e8403f807e044c13480c3806e12ac06142698b6a14342ee886120ba4902060c5b50a021a0420c403f802600fc88f8269007e030400985b5006e0b0c2ef886110c641743de8de304961992161cc1f131e32da143cabd1b7e2b82134c287007f16d400980c1007e09a415fc77318a24b34372868f0cea41dc1f487230ed509a6060803f04d200dc1618037018200fc1348cb700260b9c63685cf07ce0b6467e82230ee643741c58e6f0eae462490342698026173c3bb92cd035e18dc34786750e460c9a05bc3d9080606fc3bb92cd25fe425c9398db502d2445405b8327078a0d44364403f807e0afc4ea8012840b0814042403f818216d401b85d904d20c6c17985df10c2218c82e87bd0cce4d249fc80f70cca1c4c39c8289007e028428d431b983e1c5456442698182004c01b82690eee0f6c2da85df06360ce492d86ee86730f6c4cd431b8b6a021a13bc277180e053461a4269a6d209a20d5c3f30635030606081ab050e0ce21a7c3dd0ee61ba439693830d0a19f219cc013006e0664161833182fa1dcc7b3428784da004a142c4f50b5106ae06080130b6a00dc1428287058606ac9fc8b0a835710fc06f85b50bbe21943db833903a605140d5808719d506ae0bf81aa858716d427a85d4850f16d42ef88630f7a4fe414342bf956e230457e42879a364d0460642698b6a2b24430886320ba1ef487a8268850b495c00940c18182092c00940c1802616d414280c1057e177c430905d060a0a1c3ae42bf806e4a2c00240c1850a16d401b82c30182177c43187bd057e16d42ef886120ba22ec143c0f7269103062da88c701810a160098037050e0a141ba85b506624a2c1a7437586c6004c20388e4866305e419842858b6a0a1416182f38bbe218c3de8339010e4d045fa4285802600dc14242878b6a00dc14382c306620bcc1a7c08715d90bce06f85b50bbe21943db82f303a50ce60438cdc8663076467e42c382f2004a143c013006e0a1a15fcab71b922bf2143c5b5050a05e42ef88650f6e021c9218cdd02922fd2142cac90b6a218c3de80c102f30f5c4cd40c1983e37246964097851205e203fcc5905aa313a009c01300fe00dc2058113005a14342da913c80ff01fc0098037012e16d41f790770181025e15f807f002616d401b8097050a0b0c72b82fb000a335c143880d106222f44cb8da4850f0f2c2da83ef081a0b941b18c87112202840ba82871b290b0e04b85b51cae335c16a8d16850b00dc009807f0b6a395c6a483ef0585025e2da8e57000a0fbc1618d49012e0bc4643409781be0df40fe907910960a1404b808f04524aca161c55d08d50afe01b801300fe16d472b82be835b218c3de81ac857f181461e4201877e0ed419841ada09203ce0a280fc80ff106c009c03701e601fc2758b23057e0804009819185da32ea009c5cf037e0f842da802d164614342ee88650f6e1ba49e481911aae06b463881fd072e4f1c70e8e01073619bc009419185860642100c0f300fe13ac15f85b5164614342ee886310561ef476882011b0e44048a342bf81e601fc01b802d09d616d4591850d0bba21943db886310561ef41a78d3106ea0ce415f8cba86eb34c46ab817f06d210849dc85851af10ce62da8b230a1a177443287b710c2417419c429d853a19b219cc02d03221a9c9a4837501ee1b6463842f3828a490a100cc231da21ed20f5cadb1b7e2ada07ec6e903d501fe07984eb00fd035e1768ca480ff00dc07e84ab01ae2a1c2da85df10ca1edc31f807f040218341f4907680ff01fc0d68d2702fa105a06bc5b5006e03f425585df10c620fc17980d716110c6e1b784ca85e716d43c0936518a22cdc366935a84034fe463341ad82fe06b207ec2010a1a03f417983d50f02496c35d42f381fa0bcc5f782d907b61e0492d8bfe85e7080407e850d0b6a50fc37f40fd840214342da85dd10c2218c85787bd06720c6c8c782f301fa2ffa179ce1b02960bcc3c093652266320a18dc86120ba16d418d840106f6159a19cc5b5040214342ee88630f7a0a3c19c83ff06360bcc2a082fb070e386c227c1451ead0c6e2ec82f30c1a233a100c5b5006e2b0c002887310c2218c3de883f098e4d9459b844f0a4e052c868853b0752080206bc0d7010e0c6c57c44eb81e613ac01b85550955158637d85608bb724bc374885e894f129c29d44eb81e6142c2ed85b509d5176e01b80c3800a0c7c16480c281e703cc40286390b6a142c2ed886310564a2c338463987b216d401b863f0a1619ac31c912706c616d42ed88650f6e1a9e70692428c7316d431f850b0cd6021c31c466b91f235b231fc3d924ed175647c8d528967088c25982b08af707f42f58a0b066515562da850b09d7176c4308863113e42bc1d2c747092a1a5c84584eb0aaa1ffa079c5b5006e20142bd85df01e62184431819120ba1ef49a493f903ae03dc45d8d5681e74da42da85df10c61ef483b80870d4e1b841bd83a50c7203cc0e6457b8b6a362c61e8ac910c2218c82e87bd21ea37246b690531a9115b66de92ed17e5064e1fe9076832334040438d8a81834fe46b6408787f241da01bc0c10d5a00dc0438bc3032216cc2b98bbc8323021c01b857b0c262eba043c0c10d5a06443848037010e0fac2b9856d0796))) (q (q (ReplayFast.packedGroup 6 0x1ff42ce8145260e392c042411f9cce1c4486e838d0b4a1674350869f023e00ec3728d6b0ea1109e1708bfc8843139c40587bd23be15cc6d3439583fa0e54310441785e20b8462b43c585b233ca1c5c3cd1bc644ec3e4905d1a961ef440486e90ffa0514a20873519110df62cf868507361d3c23986ca86ab32e40658c2086630b641758cfe85e7061c5a34207840e009a168caa505d22dda15fc4950d2e0d52121c5b9092a13cc168402f87ce11b4017423d85c20b645b8423b87f61a6424a84f7047500be3bc85d3047a0ec487e876d0cb61c8c88a802e847b170c3bc87570eaa31743919115027503e61f080f88477040493442378eee0f1210dc40504460e2c03892e683db2cfc1b88b44808f0bcc6f14031808e2f0401883db0f02054c92d8b8c822316f434083308063011c5da803105ea2aa2018c047176a2f041758b7b022213dc0184111a5162d4c2de8773179a0b845c6828305e245ec5b388a311564b943de880f17524edc27380bf111d011e088804703721e0c94b837c808f314c91186370d1e19d462e9297258a4d941e3804702da07b45c38bc3169a2e5c5de869902a23cda0f6d2c526ca05b43c183db226649dc11b81ed16d62d045b68b770436054479441ed85b20afa023c3c726ca4b1462992230c6e31743c183db214a496410b823b008e12a493b8577047a1144899858b0152468c12181ec878f1e0c939411182220f1c20b8baf02a62e0a20bc3c7082e2dd416a8b86882f0f1c175815316d50afe3408b43057e197a1e3c3c7175e2dc4340841707ce4c942368bb1212e15dc5db85b9017e2ecc24a84f70e8e481220bc4171691106e1758b7488330d945a344178b7a0cc21e3c3c70efe4b1417582f116822db45ab841716fa06749898b6f16f20d940af4417a58a2db43bf9051084e139c1b18b6f23ca39843dd83b323be49745bb43c78efe4fdc96686e518ba1a3c33a93f70dca1b7430b83e708da4c943bf92c525fe4cfc2bb9237227212a42f98451080a1c7c0148fe31ece0f1c7e243f78b7a4eda1eac2eb05ea2a5a166c2eb05e22d5a15fc7c10b7a032c15f411182221dfc1668baf044f0b845c3411187aa0f9423685c3258a1dfc1668115175e2f0c5cb822725ca0f245d1836502210f561ea8baf05e22d8a1eac77f05990f1e2ad83c6859b0b342c5929b07ca497411d851f07aa142480d842b17620bd455243e38506101427143d5975a0bd455042cd859a0df416682830b8615dc1f2925d258a1d5c3aa86371dbe162c0b68f3d1f72049c21586db0a122f1424a92b70d2e110c938437d8d52193c7f14335866a2d641788b82859b4c0c166929b048907b60f68b60859b0f942e187750eaa1b342368061258a49740a98b8316862e045bf82cd17110cd617082dd16bd086e5b7821b16ad0cc66df80cb0f820afe41788ea81cb06fc1f180e482f31a5c1e683651bd1021e0bc837c802708ac061911f02ca021c1158013006e066419883d482cb030c136822a8187021c115803702ca030c2558773033239d20b2c0870456004c01b819901860f9c2e780b70ee61aac15f817d0f263db40b28d4f27664fe215fcd631a760da46b18d3b11aa35f2061c087006e066411580130ee639d46b18c2f1a761f8c20b93651b31021e0618087223e08aa077c3351019030e15f85b3006e004c1158087018603bc1f38e6f0dce35ec3ec8d38857f00dc009822b010e030c07785df10c241742e783f706820afa077c3e71afa34ec1f7846b101a20c44cb86ab1b31030e043822b016e140407780c30bc6218482e822b0eca0fe49b283051a0d03be043822b0a021ddc01b80ef06f90fae1f58c05029a30b21f5c149029634e2043c22b049608ac009803707d630bc60287d918361c0c60287d918360f6c3bb817d010e2bac5fb80f701f62aec45d922d17ce0b9c5eb43eb802600dc2db9369082e177c430886320ba1ef46e483ea882f18146be43f7a7a2021c67c43eba7a234aa1eacd7d0c0a30ba115c01304560f546c083f71ace0fac1b682f5166610b4619928b0c590fde009822b006e36841ea8d8107de1f6430290771a7e30cc45e84ce87ab004c11593690e161892115c4170836004c01b841907aa353c35b8c0f0456184c2d98420845705941158d1e87ab0fdc37d83d50b2a1d22210cdaf1ac110666be802d08324a2c20ec2eb1991106e14c8013082e106c01b8d7d005a0fc40098037083a34ec45e847114ee0c844f8869902ea1bd420f8d08883b0fc400980370a5a2024170905d113e34240ef928b01ee332425982e718f1106e20d84170026107407e8145032616dc60d817d07fa285474a83770d32026c1298432883b064c2db8c1b0fb2301220dc417002600dc6be8419883a184a20bc013006e4da420b8013032616cc74593651ac1105e6b190f520ba4d9443089971b31104e40a894287e716dc0c943d59b7a05fc2b0437b914a1e6483841f186e6383a077c3c509561774430905d269203dc0be92cd18a218dc1f380ef26d20dea077c1bf01de039489a891503e10f162018413016d0ed61ec925a86fb0f6c7338e6f21ba1674372808925e106ae17c81aa86f717749cf886107f24174920854686eb110c6a64351a1e633ea18dc7f720e10bce3e788a90dbd00fe2e390b68027004c01f85d90ee6142c018c2f11fa2148428d848d08fe) (ReplayFast.packedGroup 6 0x21c0a180b7080602140b041c78f921fb419441618c1a0366173808a816f0b640428cfe810f050c01880d91972332c65180b70eee2fb42de8dc90f76417487a80871959036601880d905b6058408881c706d235920e3c14907a604446b282f921ea1f243de87ed04ca071a16dc1111a7905860a1834d022235fa06cc03102860cc418c80d9046e0b6c1b48d5481b330846188c150eee100c0b080d90dea0c9c3b6869f0b3a4bc43f781ae85b7050c0188319046e35540bd82db0ee61ab48518c5103324fa43928f6c85b7050c16d434d8eee021a198cd2f016e302218cc14302c630841ed8777245a0b9c5ed41638ee6058a16dc237049f35fc0a98cfe82870bac1278cad069a050c66582db1ce6021466c88d91d160c645bd424f869a050c1758ccb0b960b6c739835519b2093c10b8ca2849f0cc41278b7a86630cc41c48e6120b60efc07b873886ab0bac1a68143010a332a1a6c2eb09610a2e145909481ff368c46c8d6480e30e0437482fb00e203fa045c2d918ad02162048773246a0d2404583b3069a021424f803a869b1dcc36e90e686931824350847681071a0c344808285b7050c1f382eb0d0e332a158c2d919cd058e85190dc82bf1a242af414385d61294205801902c62fb42de814319b20fc47088ca302be1d7c19882531959050e3b98bed07de0ac4656836d02850ac6125853519464fcc66a416385d6102c252801902c63364158875f19590ac6175816319b2102c25280190b9e0b8464b82170572328a10bc2fb0dd20e04129916e82c70f9c20584a500321dcc88f86ab18a2428c6518cd10d9a11340a683ef0b72296c66a416188da058a0a1c9091c22334487d8ca2821710141b040a187ce173c96a821681330ee41df82ff1559006600c8d7f006202646d1810b1aca3a2c6cf82eb19964a2c61883cd05c20284685410b85d6332c17083491a15028683f836506d634f40a18c7a813300646bf803101324a2c61883cd0ee60d042418d0b1b3616ec87987c90f7a477c0e681cb05b634f405f8145072a31ea04cc01919960bac6bf4019803200c40b080990142042c34b83fd08424a2c61085bd216635549078495090109e62de883f0477129c3ff40a198de0b9c65c409982c2006401880a125160f94610827901323554048857f1b121bec0c38d2f05f20e8404e908b069a228c45482190f7a1f3c13990bb01ee055405f84dd24a641d2085c23b19fd00263fc8008814332e42388cff080e0d5434083fd0142355408588a31b7a42ca085c82b021502860508d770a1202749a283a10e560ac410780f70d2249ba238c2d91971058600c803102c211c2240c7470a4e498436f44718662105c1a482f118ca3a2c2bf8c84889f0bc45ed442182f222ea180c74d10bd082617c8365240105e607b82be82c30064018827902c20264945809106020824745817909150c0660a8e8b06010586203816122f6416c45180f70f7a055405f83f6880f425c97f93170902132c0f74279806200643ad86a909ee1a5c0bb8fca831f0e8404e818f045209e41ae428d851a14ea1c5c3cd20fd0d2674b88ba86630bac1788c4c841334948bd88a30f7a477c21040918dd202441a482092881050e0a18348841300740ab416185d62fb2010c3bf0041057e1708331192d042e2c88d770b12058200cc03102be042c6c680191aaa125427b834119fe1a6c08084ef10761f4485d90b281670f9414182a92102102472a82090d821a8434f89150b4602ca0e7c82b12660552085cd8d0716047c2048cb90d021dcc0858c2106aa16f41e988eb10661f140e78145080e34bc75c86e907321cb470b859d066618ec2384407a4a6483a08fc773023d05860b08d84871732e4192c2d919fd0266111920d0db20e2404c4205871a1c446f8809d0562088c9068273064a083c0818205004d05de2c8851a82c72ff416c8bec82bf05dc9458031080e30fc22783e507de12cc6b7815f24ba369c1c58162896722ec082801108e622ec1f183890446026608281030132009a227c1531a31101e203834188121dcc1a0434985060d220b9c40905060f9445d810500220f8c86d820b04621a840b94407a51600c400c815317fa15fc22743018afe30ea00cc77307ca101c1c687111cde43748a186dd0eae1a142d0801906b20d7418085910366018c28d8134887f04041ab4177806205dc259811119b21dcc21f44b382ee0bac5f68cd9081212d20aac09d0259042e0df85cf25fe41a41f3816918a2042c0aa84b282ef05dc68c82d919b105de236817709630b8464b43198afe33520bbc3cb0d021dcc16c8bfd0b9e425c97f9069259612c462880bf028a339c6888cf326c21b342dc82f9063205dc47544cb811a4c7225ac1bf0b9e4bfc83483e702aa1dcc08f816918a2042c259d2250e09058628484b482af055c0b08026896305a4966911521b9122e2bf8d46884316246b4415f822233642108d4b02be058e2bf8da882bf0e641f2838b02be369c1b5816309623222210c36502be10846d4447385e232221a0c3410b3a4c1c3b6869f08e5113e3b9848302a634546798d111bc644ec3e48ce70f7a0d3c1cc87fd0772113a1a4c091069111d61c4921a887f4c4c21f4471810a4c1a236c11108a3054c64b443f85d633540a98c970812047c6568de302be0dac1b287c9189a328c3de8eb91c2e)) (q (ReplayFast.packedGroup 6 0x218c5c0805d03061a5434985590dee20fc07e88bd23a205145c484990519039e5c18107035d00860738013020e064c0ee81010b6e0082080c1e117e900861f085cb0dd21d549e49125020e4fe40c582fb070204048b6802083bb077430281e08327004c8928107042e064c2db93bb04162fd20c9c1fd032608b62b9802c842f07743028ab104170ba45ef40e78026082c07382168453177c430889f256e3402073c3df1faa056411c85cd01ce041c8cf93c9045216cc010422999f6086e1758c928043041c9fc85df10c2062c17d83810602008468082eb193100861fe8020842f413c01f420ba24a004a0c5c18b19d507fe0c3906283fb2be464c933517fd077667d862b03b907861758bde83bb2e0c6478cfb12862fd20d7c2eb16d5062e1758c8c82d7329c4a18d5082cf13944be41619b7a2e7a0adc5b30c2504166df8b788203056c28740ff8ab63f1206ccbef1b7a2f8a043cb371b7a2c4203ec6cd0cad016637681672881006e1fc927c8033062c931401180b21f5400c801124ca1e0400cc07d002200640cf805900360a0c04390fb01b203fc73b86e9020903fe02c80110036021c03e828301b203fc87d8019033e1ba40808105a0f20e5ca20867b1b89036606f85cf18a241e43074087803601f40088019033e016406c8105010e39da082c01100fa006c06c80ff0032067c02c8087003205840828c15071635ba080c10102c305846aa4101a6b20404082c47311b20f3422740878dd20a0c1f281fd20f20e5ca2080db278e17cc043816a81ff0d0402c401b81fe006a080cc15121235a207fc0110032067c02c86e9072e51046e285eb05fa037c06d816b21f6021e8a386f3095a371403182ff011e0e6c11692b280fb004402c80d320a6016400883850037105c67f82dd18dd004600892d300b200449458019003634f40a98ce680374da400d936513aa086c03e8bfd1a224bbc87a407d80fa0f443a381dc80fb3054618869902f604045ad906127c1010e1fa93f28037099467940118032016403e80111a5e35fc06c8c210b7a0d046c6801b1176355461092fb21e9006e61080f725f64512008c07d0032016406c83410022491400d836d0086352c60482bd121220246a1889f0ae64752021c01901b2016403e834100220f2400d924501fe23640d7401ba48a021a008c05905060f9445d84050206041400883e321b6018c013820b054e010c11881ff2126194c00d8e811911021e6928c150352359203ec24f00fa021a08cc6d30b5d021e1708ce680fb036400c837303c2067c02c83e5042e1d6c355877302da30dc03e9383010e09e41d185f50aa60b3c34e86cd047e00a41dc83bb230e1d4c3aa8edf0d7e0df408c88171e5a190c7978f332812472c37e421781b200640f08e0506e6085c1144279853209e4679429984ca09e644293950fd509960a98d64845306bc6d141e1849e078400c82e10d2e1964673421785c20e2c5fe41e1803201641f282171b1a33fc6978d7f0d5614d473783f91b0a362436685b902fa04049ad89eb03c1085e00c805907ca086c3558535042e4f443e487bd01b2109c1e690d105c2344210dcd1902a6368a10bcd1502a6367a0d7c1a9187d01f60cf816d00fa3cac9c38c08835316f4708401980b21f54018838f0031050e04e91e881b34a2c02c4021a0ba008401e9145045203dc05a91a7004d02de1a586fb02fe0c6a043c6c503323c8203ec16d186e3caa02cc14300fa016465c83db010e0e443748781125e1b5c92886e2810f050c02c8cb907b601f4651878124ee373c1cf925124e632b420186a9189a325c1b384d280b3021c03e8059033e421c00c85cb028602146c68217016e355202cc07d010e4c5c0cf8143073203640d487810dae0ee402c41a98dd2050c00c8cff1842172c1e98eb922de363417b87a481b3135c192408780fa021c1c78143033e00640428d8d1a5e4ae49828c210f764cea05bce8b2165022e10d803a810f01f40a1832507b61e041cf92772266492415883c501160d9c848407d8286021c05b8cb916f60f6c06c93650f020e4c5438cd117da06a465690f50f921ef43da91b916f6050c65c81a9195a05ec4978781233e172c62e8ccb150e2fb49b28cd102961ba41c98cd90e8e0f6c64b83530d320b74626860d00fa0ee490c833f04f23dcc2998f8283530e4c1ff82fb04c9036666c8b7b028632e465180d908021e049b4860d076a32b462681a917d9036665181431972325c9b28cd108a243cc66587c9214e1ef48ef8bec816f02dc0d7918f01b1071e2e585b0835f06bc05b83db01b2100414c93650f0218341da841106c6071c2e587550d9a0b6c6928c091a86104c87a42db85ce2f6c63293671901071e17381c68533100430682e716cd036605b92bb073a0362132c3db0c1a176a0e3cc7b02222f6a0d7d369016d05863af8d8c816f050c0438d8d176a02dc3af8d54816f050c0438d8d016e050c6c6871705b233fc34b8e9502ea39641738c6e816f2ed414c8d88810f050c04380b719722dec11b877708062fb487d8cd10296092c656817b07ea28541b7860d189902de05b84030eee105404340b7810e050c16c8cff016e02146bf40b78286447c0888c20810f050c04385cb016e32e45bd8ca3214e06bc5f686cd02c232b40e390f482c31ddc1ed922d189a0b740428c96816f) (q (ReplayFast.packedGroup 6 0x3f20eec1dd03d63074843803483d707740eb85b3006a421c6208c2283bb075c2db85df10c61ef49e5814501fa00d48438c410bbe218482e80351aae378c2bf8d8a83af00d40c2c5d90ee602142c8893c830715fc01a415785de32ea081c2f5156903ae17d909b02ae025e0e1809681bf0a1c59640b183ae3602038c1eb163500d601a830701e6034c01a830701e6014c14182510162086c1a08071037e037c6d7818520f2074c18e83e901d607744cb886120ba227c6f1929d175503ae01b80c905e22d92038c03705fa03ac0828103020201c2075c037177e03245d38bcb16a209fc56440b1860e463c0794053806a0c1c07980d30436080c11f830701e600d48c782c900d20d0437482531b5e4bfc84b88f50cd207740a28159017e11bc33f85e10a4e195c029886110c64174415883f042e14ec314810501d6378c9c884b7085e060c4878bab0162125c16094010df21bdc1504253847e0bf42f081050206218482e8de300e1092e183834101e5086e0098203820e00d20fecba3168e36fc5b7415fa5421d249939085064103ae19083fd07ea2eaa01ac30701e6463c01a80eb223e07f437488f5037e0f8420282fb07020cbc382863b02bd07f60098037020604145648861113e0bac14c8b78820b004c01b81fd031503ae18380f3231e00d400982db0dd20f8408282fb0702092c1018e1904a603ac5db4203860e03cc8c7803505b6041417d86e907c20e04197916d0c76080c39691470dd61c9c20f415f81da0e0417d86e907c2022c70c4105802600dc0cc81050ee63d9c179818717462e7c4878008820b004c01b81fd02060414038c90f00122d1a01ad125038e00d40388daf02be03ac17580e716ed057e5db80e7176104160758e8b059d040e10d8bb280e344940e3803500e203ac1758a4f168103ae1758b7c80e32d245278bb6806b172c0af830701e60f8437480350d0601c40e3912501d636bc8bb81450206041414482eb19550a262d982eb0e1d04160bd836d1435040e0818d5101ce355a081c17b21ea41744308997020a361a075c5cb02be0c1c07983e10dd200d43418071038e44940818199051218143be83ef02f603ac1b683cb05e23d541cb8bce85130a246a98c0d07e6355a144c9fd183e3a2c61141038b96057c18380f307c21ba401a868300e2071c8928573020505ae95b8c228207040c4cb816b0c0a076e1758be882d735446c3817b020b0a3474a410390c2218c82e87bd21ea040c17581da820705ac60640d5806e062c0828b50813716dc04d8bd4817b0a2408184a101aa02f20afc5ff0c02057a17fc3e10d550bf62db85b516990bde1738b7085bb470c43142db802600dc06482cf85d62de215ec73706650ac60d185fa85332dbc6de8b7c82c305845db428d8d2e361a13ccf7d200e068c7a7426587a616dc0e5424f88362eba11fc50b088108e609984cd025908a614183dd26fd086e5cf8e8b176d085e6f18b9e84174bb46c341fd97463a2c5e141dd974a3a2c5e341c9a14e12aa0d6c5b7088902d60998131011a02d20c5c013177d059e2db85b3024230e20b2c131250604d2079c281004103260098bb2804301dc0648ce11592218482e8077004233740c58de326d2336a064c077004233744d680f2804301dc0d6816717e216dc0c580f3139e00840cf800902ca3382004c3cd0b6e0fbc564850b10c2218c436939120ba1ef440782f1208e378c1fb840d00ba060c1bc80af019200220d6c07715d20084963858919c5062e03b80210afe33920b2c0770cc61dcc0b24167a51603ce03b816719ca03cc66e802107b61e049b28ce3132e218482e8de32352336a0b3c07701e633741858ce902ce293c5f8416780ee03cc66e802103aa338c2d9830b02cb310467440f380ee0bac64540c59b7a1bec0c3837a80ef00841c7807681874d9457940778042031403b80c2814f029c9b740779046041c21980f3073201dc411810708661ba40b286131a1a2b2443182f10f7a15ec62c4165873201dc08384330ae101de37487731d720d3c39693830b3a0ee4342837d00ee1d14329876881e7041c67c8ac910c24174114824b0afe4e5a061c0210b12008407980c302ca15fc0b3416582ca078410d83ef132e06b419081870315059e1758c94818705940619125045103ce98b8020818b00842c4803f004207741cc86e902ca03140798af31562265c43182f10f7a15ec56340f3818a0594a0240c5820e05945768cfb17ea33e44cb80c510c2218c82e87bd02ce03cc0e441dd807e057401041939d1615fc01641678592378c0348bf30a8e11f467541658b6e16cc5fc41018a1607fa061ccf917ea263c647402180420404672802116fe05f4061936519c616cc4cb852720ee2bac43083ad108e059c8e841018042030c1858ce926ca338c073c5b31881030e0108b7f018633741f780e719ca41dc2d98ce305d61b9c83e8c8a81cf00845bf8cdd0186039c674802105d6184c64585b320fa1b9c67140e780422dfc3028bf100422dfc1f386ab0a6a338c3808cda8043008407381c7006e2e1c5c583931592218482e8de317020ffc17d8e5f04da2e3a073c1c702c900860108b8307de039c5a185b7170610b42ef8363066a0bac4318b6b0f7a1ba42bd40e780422e0c481911f171e1d1c0738037170e2e2c2da8ac91d16194453b938b13e2) (ReplayFast.packedGroup 6 0x2c40b5810910c24174042819482d704240b580b103ad05ae176810901622c8c2c480e7163904262c48108827302142e3410985ea0bac0588109018e2b9a084cae10b664134078c3ef03060e0c430886d0a6e417444f880f15b2077c437935306c60aec8f28ad4818f021401f40b587e2464a058d30500bb03c42db80c700ba03dc0c181090a024e3c2f093ab075a218443190af0f7a02d40588cb3092a15442ba87ff0aae32da058c0c701e204242db805d01ee14049c785e110c61ef4415886120ba0ff405883f905e636fc09c41098a0204220adc02123be33ea084c58901e216dc02e80f7271e031c2f088630f7a0fe40ad810923be021467d415b8a02031c07885b700ba03dc0c1938f0bc20ff443187bd0b1213820a7c085058503c602e80c701e2053c60d850b0b6a03dc24a8ac9271e4eac43083ad07ea42bc4018c0d0aa22d6c2ab86910c4e307a0a7cc1b01ee308c1fe82be81e3031c02e8be51d2e308c16c80df810a2fd2063c0c700ba03dc2db938a818f056c02e80f707de077c3e788a920ba20240c187190792139c9a9837103c20cac06382eb040a2f8a063c1e10602031c065c2eb17dd031e9758691048101c6286821c80bb01740a780cb0bfa031c2db85e110c61ef4038901502d622cc65940c781e22adc5f28c1b018e3992065c14f00ba05c423e80cb08fa16dc28085e110c61ef48ef858901bd05c60b893ee8197060c56b8b0109ea032a0b8c5030bb21484703416b83060b6a0a7c5d900ba060c0a7816b02e216dc0bb8adb1936140482680fb10c63c343de852323be161c65a4177a66a0b640428aec82e305ac0a7805d156e03ec3b98f1282d7053c02e815b08fa0bac170808515a9056e17582f5155d053e02e814f02b6075c2db93350b59056e18c810f1845053e02e814f0b6e11f4175861315cd053e17a8318816302c44638d80828f302c0fa8bdc82731ab408f8d7d1bc6353a08ecc411aad037637a832480bb162402e40bd823a147405e851d1162037208ec44519f503762228020817b11145fa40a7850a008203fc3651339017603f805d1d9e060c2ef88630f7a029c05ac0b5196a477c64d40b59b7e09946bd81511a55029e03f805d1d9e2f941738bd517ca306c34085df039e218a03fc05d1d9e177c431886d0f7a203c03f80b523be139c05382eb19560b8408f8c92814f0174767807f016a177c43187bd23be21b440780a71882334a053c7bd079207340e58dbf0636367203fcecf0bbe218c3de81830bb202f417593b705e202fc621809d02ee04ba02ec05d0a3a01fc2ef886110c641743de80dd0212477c05383508213177c430905d010a055206ec05d0a3a177c430905d014e43cc5fa40a7810a01fa02ec0dd07de129408485b72716177c190886300ba1ef482493b723be053c0a380af05d626f40534109816a16cc0ed40dd87de12940c180bd0b6e4e2c2ef832110c601743de9049276e04e401980af05d626a4053409f8f7a027a05ac3ef07920c848c9817506ca0dc405a407f8a0201fa05ec1830e31027e74f830e80ff060c2f188630f7a01fc28e8c4109c101fe03f80bd0bc621b440783c9013e4d4a05ac1e1065611d43be409f9fa202d40998733002e027404f81b71f9a0c4479840d9988234c205ec5e310c241747e887270e7a1d04399857f00523f1c7d18fcd0d7e187c36a88890ff6067c0c1815b1bc6097c1bc409ba53a302a03fc5d90afe175c0c185cb017a03641c685e310c2218c436889f0f7a203c129809b00fe037409584bf023a05c40de409b82d6477c1058cfa80ff0fbc1e4840d06e204b404e807f03c2026c8ef810918a903662f1886110c6227c3de825304fe0a2406c856d050d09fe8ef827e84a7178c430905d02ab43cc01040bd8b9617642bf85d70a2a060c05e815501ba04ac25f817104a601441924253851a0e842f1886110c61ef40de817504a505c60b881c1232d094e44f905d0306411c14c825309c1055605e857f02aa0a34028831d064901462e587270e4648d40288750851b060c14685e310c2218c436889f0f7a203c0ad8323064e4b646a9415b9a8235240ad8d2c851b0a342f1886110c621b444f87bd101e0c9c14c91df02d50c9e1f783c909ce1034180837123be3182146c1830bc6218482e889f051a16cc19381dd1a350c9e0c18de30c26349a192c38d1be2101400c8026863b024c096421d843a1782065d3330b6e2c0457e80cb265e0fda18dc3cf0e8e0fc48c2942086332abc1758ab686032f8c1758c0c85e733e406592ce85b74cd464d42cf85d62b5a160c50315850a866118dbd181909fe1508d8719f609fc65a42a18542333c16a8d0e85430a841048cab05aa33c2150c2e11a250a666c392d91aa10a366908dbd1a890a2660f8bfb05aa2faa143c2eb184509fe6c1871b1aa1078617081e084a7227c42392d91aa60dd44be40d981b22faa101c1dd1aa1060e18380f3006a16240c14201a75a06f20f5cd5703bb0fd49d04183806a4c5c0c141d79976043c56d418383ba00d40c18be9132e218444f81d701fa2fbc5f18dbd0afe2faa0c1c1dd006a16dc2ef886110c641743de83990dd2075c07e8183209205147ab820107723a246578de30afe335a0c1c03501fa16dc2ef886103ba060c0f59087194d07ae82e8de3210e32da0eec2eb03b903f61cc83e101d6))))) (q (q (q (ReplayFast.packedGroup 6 0x7640108b4322762e0201ec01f25a6007c0098003007a4d940b8807d020a0204080864b175500f601b8013007902065c78b81018a2e2203ed369003d01de5cb8ba3169a44ec5de401f8026000c03b801f175e0324564886120ba085c03e8b8302e62dc44c78163169101f60018013003e07645d7401f803e0fbc0018035006e004c03e8b97173216d42858ac905d64e3c4308b6d01ee417445d8de3172101f600f800300ee00dc00983c900fa2efc03f8ba302e6093a03ec50b15920d0c2da80770006007c1e483ef00264e3c2f080f710c221b482e880f208e4d4c0ba836306e201f4175834116dd01f60b9921b0c29007e00180370026007c5c581d90315007e001803500ee004c03e801f05d62db200fc013044e0f2403f80130ee6020404890a321ba007a040c1d9012501f60018035002601f401081d9172d01f60098003044e01dc00980030132173c040814500b61dcc0bb809d00fa314204ec1d9171102662da83e5006a004c048877324ba05dc0b685e11e7a21840a8905d21e62e2203bc003006e004c01a807701322f0c5e58bb7173a16d41f783c900fe2eac28582eb271e1c745be40998006004c402824f251605ac62040778006004c04c8003002601dc402822681332f0c0ec8b8e807b00f45e5409380262e1c4c78b6a81230b845a14077975e099c5c1403d806e004c5c58267031500ce1048b468007006c04885b700060f5c1cf840f07d200cc071803d09e204c407b9326807b006c00183d7130e00f41cf840f077600cc07182a7055a024c0a1807702ae027411a809107d216dc9c786a92725024e048801b00060f5c1cf840f077600cc07182ad07d216dc11c813501ee17e2019c5910006006c1eb839f081e0fa42ec803d02ae02442db851b0a0217849c781cd10c603dc04f80208007006c019828304a2026404885b7000614042f088630f7a162400d8033038a0d0404984e101a615f40604099803600cc1a080910b6e000c28085e110c620ac3de8589003600cc0e280931af2361c0b38d8109c206340664093812216dc00185010bc2218444f801b0066397406e40338b12140404880030b6e1784430886320ba1ef4879815a8007006c0018e6d129d000e001803300360236141825080671644001801b050602442db85d907ca146c28093910bc203dc43188bb0f7a4edc82480bf028a4204153812f013a02340499129084a4a62001c5890132140425283ef01220f342db811d27221784430886320ba1ef482393b7209202bc019936f0f52000c0f3874705c2279a04cc0910b6e02642c880910b6e178443187bd276e02fc436880f26aa4124430905d272203dc2ec851b025e02740aa83cd02a20dc41848c8301b6315204cc50b0131073e2228d00839b0adc9c741679b02090c6c340db87f61d1c15a40cd8a0e43c4215943a81230e3c00d928b01210266222858c81230264048801b0682029e1408bf48137165c4fb40998122308c04c812117e9026600d8c23050609444028c1a8123024404c801b014e033404d82e1086503362d985b5019a41f4373816717f1029e00d83e50b6a0a0c1288ecf014e1aac61940a7803616d414182510792416c34b80f71bd222ec1b28c0e8133006c04c8341060e140417085e105e221b45e88773101e19543888bc9228610d204cc0a7013103361708bf6814f006c28093910bc203dc43688bb101e139c3a5409b9cda006a04cc61305c22ffa048c0cd014e0fbc0668ac910c2024400d889f0682026a048c5b5003602640488c4105e22f72066c01b019a3014059801b0132034c6198c0f1d1615fc61740cd87ca038c346908101670b8401040998812036c72a80b3019a19fc3458099000241b2075c37f01d5032601b80c88397101498541b785be0b5a0c5c037031506562dd8ef2831f08fc01841778a0200c206dc0db045105c6334803082d7004c17e415787ae0a7a09cc1c107c50476147801a8213067c10d40f3860e03ca03bc30700ed03c60cf822a8027067c00940d18b661222058c47f098902863ea801a80cb1434997401b871e006a02ec2dd0bbd00f61cf9126803703c400d80b1196616d401e8adb0606323c02e818300ca055a01ec05d01e202c400d8cb325964bfc84b8cb5028a02fc0848cb10afa017497f909703de02fc0a292cb267e16d401e87730a024b342f0867f288900f602e80d1017e03c401e85910141037696c811c818307ac6c5403d8b6a360c6c3820307fa099c564838d19f62184117803c814316d40848d751af20774285896d07fa1d246a680dd19ed006e02e9097017e030407880b100362c6c07880b10c99006e02e92ff028a02c407892cb0306028409c8d4f0afe02c40788d7b2766006c6be4139a5fe425c0f7818f05ce31aa00dc52701e202c402e8183030e03146c080650ee633e4628801b0d9a1c1c3e440f182d62b2409c82eb016201740c1803f00ca0bd40788ae682d70bac058813905ea2b7a09cc57f027213d402e81390b6a425c05f85e110c620ac4c082208273017484b92ff03de4b2c0c180a107de0bac0588721193e331c66485b300fe464c6548371031e3122084c5b50a0e10ac8c8882b107e1662053c5b5014d01962e7877307ce1d5437286dd037e047c20483490a9e019497f40b182e202c40b581090272265c2c48b1c82e305c409c816a82e3) (ReplayFast.packedGroup 6 0x1ec203fc03d010e01fc06382c9018600842008037007e027c61c8b55182e2fbc057814d06d20be41e785e310c61fb418a860d028d030e01b803f18462c8c99a8cba810f00dc04c9337010d02be01f82c0810f00f403f80c7006e00fc2708087013f0b240638037013200fc9a080af1555021e01b8021080a00fc5618c3916aa144c068860d17b901fe01b8099007e177c43187bd09c2030c03f8b5501031ca45e3407f935a006a01ec0371d9e00f42ef886110c6227c3de807f07920fc44f880b525421bd41b183710d2202046de8037007e012417a80870e522ad2024c0130042083c00c82f5152900660e58231080a006c00c83e5050609d486d839b055a0124154407f806e3b3c2ef88630f7a01fc040c013006e031c16480d480ff00dc767803d0bbe218c3de8861113e36f403f808101270f6c96880208103036c066407f807a4da401b8ecf0bbe218c3de8861215e227c06680c50a261ca41d28c1a807b00fc01b801300e2026c76785df10c61ef42ec85210b2200f403f88b3013d01fe009803700e2031c01f8c391866149c049403d806e00fc61587291b2500de01b8081007a00dc03f80d70a061a8c2b984aa807b00fc01b80f101ae413c01e8109059d035e06b810f00fe00f401b8109007e4d9469840d780fe00f401b810926ca2bf203fc07f021e01fc01e80370212039c581407f807a00dc084803f01e20084584821101ad00f601b80ef0a02093401e807f0a0600fc01b80f10f022a4203fc03d007e00dc07880210422064201ec03f006e03c4982803d006e00fc5918b170fc64d9459b403d807a01fa040c03f010101fe01f846880a700fc0b080df175d00de01b810f00a500de029803f00fe008401b821101e503ae346909e806f01fc01f8053022600dc2558bc30b6a14342f0886120ba378c0758baa81e70bb45be40eb807e4da417a8bb681bf43940f1407f820a014c087807f0b6a00fc26781d505ea360203fc2ef280a01fa06ec03f1b02355c28681fe80ff031c01f82a30a0603eca1a83ad07ea4eac430807f092a36042578d6680ff42bc06e880280a700f403f8053007e2aac9b280e71549014e03f8a9f00a60b240754053807e01fc5558a9f00a6082454e80df01d70bac54b40df80fe2a7c01f8aab00420844551818f0b6a4efc178869125ba2a52064ce8b161501fe010801b00fe00fc0ae821116122014580407f8042006c063838f042201fc06485890036031c01082110a9201fa064c01b00420e3c108853e80ff008401f8b23098e2ccc1e485b500fe4e4458b82f101ee1b645694077879201da063c01b00060b22062cd7b043e3072061c03f01e2230461c85cb07b6027405940c185ea308a059c14d0239019601f801f00ca2c8a053c5731795026e01f8b370e522b0a038c09b007e007c5aa8bc300e22aaa04dc03f0b6e16d46194065807e007c6118ed11b0216dc032830e812f4d945db4021852e025c001809b007e2e3c01080a711822ffa053c09b007e025c0018b8f004203040778d00813706b4090809b012e00fc053801f252a0b645f740a787f20264292409b8242025c06082e1007e1a6c0e785010135026601f85b70b6630e204bc099021e025a04cc0a7007e025c0598d1326ca0262059c03f0042026406182c900362e3c3f180b2818700fc28985b30bc2218482e80991bc602ce9b48cf4814f031404bc097050202cc1648ad5014e16cc17580c28167008405385b327762bcc0598a990fb2030e0618aec81671a9400d40a7807e191a04ec6cd0f021d5204bc4b9012d026601f82f51a01025e01f809715f220145784097806e00141fc82e1012e1924325803f0642061c9b48b16812f00fc5918b1b04ce2bb203ec3dd06fe025c07582fb239a426c103403f807e092c0c1403f80fa027403e8085013201f401f83410026006c5b682e91535026604c807c813b021400f4099810a275401f8013030a2e4a03ec07d007e02ca03ec03f0042275404c801f01e639b404e403f818e23040638013010a031c08080a7007e004c03e87b0814f04044ea80c700260a0406f403f818e004c04280c7014e27543ec82c9007d029e0638013010a031c46089d50202029a063c0c7003e0324042801f00060b841758e6d16d5031e4ea87730b3639b406340c993aa0324001801f1cda021411e8b828193032404cc10d13aa04043b9803f1e26120c07d8099156d03be1b983c901de4d4a080c03d020104762d989970a4e14f2080c11d13aa0c14080411d8bb214842808268820b413c00d41019cda00fa06ec55709d9036e60688b31a9d01a65a488b3175d00de01b80690035034e00d8b71266a2d22066c33d163903262ec8501029d03163038e4c8183429c00f40bd9be6214a029c053153502be80a91df19a5027e6ce8d910a22172204ec2d9193502662db80bc812716cc283842b0bba218c41f853b0a720c4c7c492191f5d02460a4814d183901ce039812c81034c14078407d87920dcc431886d0fda203c23583ab03c2038c34682ab062e41f203bc373016900f6982801f803e000c01b801307b600f411b80350d5601dc0c58b9916a22f1456490a923bd01de001801f007a08dc0b583db002601dc1a0899b02ee02442f04077807a007c1ed86ab000600d411b801300fa01dc009808081232184431905d0f7a378c0fe4081813a)) (q (ReplayFast.packedGroup 6 0xfc459882bf01ee1b641788ad08043007c0018009004232e41768b208043000c1fe8b2104224ddc6bf401f8012007c0048003060a0bd459e401f80060c146c6401b8efe0452009c003055d002600480130b1e000c17a8af680270b84004c58f0026002400183d9289e000c57b878123520a4458a40138b1e000c3b88b2080130024009801b209e06dc591401b88621dcc00c40138012004a00cc00314862c82009d2cb021a004c00c8d011b0e360412c86a90d36149c2dc849506ae37e4429401985664c0a009c003021a35fc5908cff1b0a148407d84f9092a149c2dc80bd06ad002612b858f0006513c59e40038026060c083801b0032007c01085b7002600d406383fd221a3a2c3a3800302120c1c1e682f503ce00245874021802600d4063801b0b6e44343de83fd1d1600848438003003203246a78e1b0a260e640a28761271e1a4407b8024803f008401b8013030600d400d80c71d16007c0018019020500960098183006a1ba4729800300423d5ca208201030201ac0514019802600d40c180190041007e84380191819006e0098183020e006c2db8013006a031c00181830042421c01f8019003e0374591401f802600d4063800302120c1c01f847d11da0024599401b802600d40638183006e008401f8019182e378c82e8861020e2b246194019827201f2009c013149e0062009c01b003200fc019801300062e742db93f926d2349a00dc01b003216dc019803f0c0a036200dc0330026000c00c801b0b6e184c5c9401b807e34c43028b9c803300cc01b802100324b4c6004019806600dc0108013003e023438c401380264d9401e401380a200f401980190036009499a8013252a0bd464d401380260bd45c940258b6e00cc3098afc803716dc01f8b09173a144c0789331252a329200cc051007a00cc00d887310c2218c3de8053003242bc44f80c7003616dc01992950a260bd41d28d2a803300cc01e80510036031c43988630f7a014c430889f1b7a01242db802115fa00941f889f1252a0d8c00c886e80a700fc5848d311cc64a5469f4051807a4d9401b803318020bd455940499a360bd457d403d852e00fc0198b090a2600dc04c8c0b1a8a00f45ce80f10bc64cc44318ca5107e0b2483e86cd032900f6019803f1a8a2c2400d803d05ea26b4698403d806e00fc0198c0b10e6218c41587bd10c22c2407a8d3e80670a5c01e8033000600fc02485b707a21ca402e85df029221845d58bc720ba378c0534049800600dc01f8b55182e1f1c87a403d852e00cc01e8049003e00840468003007e23045be82eb012d01262db86f1000600fc040403d807e00dc019803d26d2308a01ec037007e008400f808d019500ce01e93650092014401e80370b1200cc2db85df10c2218c436889f0f7a203c9a08053266a087c03280d309ce2dba032c2c91b7a4a545d14053953e139c54e403380a200f4024858900a600cc034822d0ece0192034c03702063032032c037168e08240694053806e4eec5498077156d00ce1648065252a00dc009803300a5019601b803f15264a540784049807a4d9403f8051006e012403285b70bbe218c3de934100d20bd406940698b6e177c43187bd27c60c3c9a0883107a21d1c54b8a9f07e200941848293075d0196028807f021e0192024c07f00a200f401b9295002605ac03885df10c61ef402482f500d10126009818f006e05ac54f802513e24efc17883630dea1a440244071806e004c0b5809f1691019601b93bb013e2ada00cc6f50d220062028c03d26ca00f403d805100ca16dc01f8087018601c41748b7d0a5232ba038c5b7007e2aac2948b1680cb006c439886310da1ef44079365006e00fc94a806509ce359c7318b1680a301ec01e807f0126024401b802100a223040384093810e030c23e803f0c0a2aaa048c03f11822aac99a8b7c810f00dc460929500e101fe2c4803c80f700f49b2803f006e0304561405187b6026a01ec03d006e01fc0288087018e01ec04883c90126508405a880d0bce4eea049c3730831024601b803d00fe014404380c702da01ec164809d012600dc9ce809106d224aa04ec03700424b4c5a44087810e082404e872905ea2c4204ec209006e040a043c021010e16dc460872910e62184431889f0f7a36f41878d51174a02fc075801a810f172c01b803f01422184431889f010e20fc1508dbd168e0f6c60885b30139028601b899708522af2043c01b006e00fc44f89ad0541014603f803700a2031c03d80a1010d01ee16480c7006e16dc2ef88630f7a4d049f191df00f64cd45bb4087806e021c9b4851c810f014403f85df010e4da42ef88650f6e031c01b80211692024412a83fd02be088c5ea408790c61ef401b93690199014603f803d00a2021c00d80af11821ca416840af806e006c050c09f0b664eec2118b4e813f0fc41e48037004227c405a92a10dea0d8c1b981ed0d22083a043c037010e0bd49dd408780420a0c1f892a10d224b748da4051807a021c02888c10e522a945d89335013e2dda028c037010e05b403f803d26d2014204ec09d26b5027e1ed802101370a0c73491b480a3154c3a380370bb214744ab8b49156e30742ef80910166149c43188651e7a1b4436787ff0f6e164c028873d0936095422980291e661be414e4087814200f203fc03701360bd403f87bd10c6) (ReplayFast.packedGroup 6 0x426402fc2eb00bd01c6074807101a5017e17a807101d2017c5958cc525360fbc0468d91010e01c407492c5007a34dc0d48bba80bf1024074833b081203a42e98087079a1dd412380f90ede1db464e865b0d3e0fbc042880b0f7a477c65f858300be2dcc38681a90102020c65e408581d2139c0424071820e01c4074849120d501c606580c7038a01c407440c7818e0bac06583cd01d2102c34b917b05e237a445482e106c61f3c82d8e9501ee05d40888d031036163c07d4111811a311c660921b1d160202063c0cb079a03a42bc86971bd20bac20580c701f602345b940c781d2102c1b980c68197021c07493050195041e06580e881fb1dcc01040e980220bd403540cb8196102c15c80c681af021c96280d71ae634d46c792230b7a03f206bc0870b76035c074810719ee39f498f41078b76488c07ec6cd02324da404040e9a58a34cc0a98cde81af4b143bf80d724e634a206bc0870b76477c3df884101ae4aac0dc86cd26b64c7a06bc087078e35c40888cb080e3021c962877f01d2120c06b8003007a29f407e82f50ffa2c9c03840fd9a66477c6c740e98b02021c06b8003007a41aa06bc3f10816031c0d483731212363a069c5770085031e2c092c51a6a34a406b8087018e0bac64e40c7a5360bd4038d2c515fd010e0388043010e4c940218087018e2eec6ca8d9300e24b1469b80d30fc635e400380808087031c5dd8d9500e2170c962877f1a6e0f440748d930b7643444af80430f7e1b3404087b724464aac3aa8d79198a0ecc0f882d505ca05d4682935718e903a62c08070818f163c03840158892182c3048014818703a40618f4308ce3d12061c46508c63d2a00ac44b002a005c45640c189aa0ac406340bf9e5e3c242748f36814f05f40bd8c6281473ffc79f8ff91ed2156c13b405d80ba028c7a484551e89028e22d84611e81021e04385810b1e2d2c0438577184e4b146018c250146034c60c40a3810e4b140b68b4b0aee4da408a4085833a02060518d4d010a0202051c0bf1ab2028c1e380a6817f028c05f85c10a2e163c5d091650f0a0f1c2bb8977033246f44f288c51ec102fe58680a305ea353494b810f1abd029e0a98cec810b163c05140819742028c0408373010902060518081010b4b1468e40819742028c1e48feb0aee356a024c56f087100ce05f80198066029c0a980c3010a01dc00c8081015e0e2c17082eb0166025c02480fd032602d2042c033014e054c01980a7003202040598085073e1dec39f8111012d0216042811f0169021604287c91bc61ab401640858f7a36fc1a08096806700cc3b98033010a198c04b408585b20214059403380320204083803301660b8405789ad018100ce04d8077071e02bc0199295014201240124107820e071c04b812185d602ba024c09b015e0dc40a18048803304e400c80a700fa020409083db038e4d943c09369013602848a481bb01690486057808100fa00cc4d68107252a02bc04d81210141006609c807d010216f409d80050eca4fcc3e4809b0f7a00640a380af26ca028409787b480331dcc13682ff0032434c050413b82761ab40a980b28277020403e813b015e051e0198077079a0b841c588d901660ddc05a8143a5ca01fa09dc5bd26d202d487a87c90f7a37247f8809a82730fd41f783fd016a02bc19c8076825f16f441f87bd21a2052c29383a9047504862dd8e10823b08340e890648233427419441158332049c8de8f20821b0b1c14582ca8213170c00841059dde1abc7784103886e4e8c4ae41018b72296a07dcbad05c22e1201ac517006903d62bb91aa81e711ec8d540f18b1610da077c19b06bd03ae7af80eb1d8d03166dc80c481d7068479a40e99d4e3aac2308eac81cf18f40f940df8786046206ec5c30b61036e22486610cba04ea06cc77f24b9001e1ec800681af29f486940d5a58a4c940b740d186f64afa048c09101a2163c5a040d1812215dc5f5817d01a20a545f740d181aa2f9418580d117d5035606b8be101221f645f5856f17d21dfc0cf853101aa035e962809081ab2f840b6928e81a70dcc0a687a281a302442e987791cce2f8c87a87cb0f32061c4c586f520e216045f440cd8f020082065c58f000503267a98f8103464022063c4d51d62069c79040c59bfa36dc0d08e0a817f02fc061d2d3016502fe05f92a500fd030616c8096817f425c05a809b05a6025c00480e900fa029c0bd81ab0fea1e6c21f40bd890a17dc35a86bd207d00c622480790c35000e0018030816b000c58a40b380062bda057c0031641029e0018b308147000c6ae40a180062cd204fc003176902760018d768137000c583409980062f3204bc00315c9024e0018b668123000c5f64087800630a2040c003158101fe0018ad080fb000c554407b8006363203bc003167901c60018d9680d7000c59440698006330a032c3ef06da05ec46c90f5074e416202ecf431e96115c7a3405389fa07a200dc5c30035014620492328093000c5908b1506ca2c1a01fc63504dd00460018010807b000c2c78010806f3a5c09840358b824e12012c5bb09bd0026004857f0955002698b858f0011007e2f285ae8013000c00f8b0700120c1491e401f803e463400440218006290a00fc01f0042009417a800304122c52012c021004a0bd4019c00305d62b92012c009003e0084108810f0006))) (q (q (ReplayFast.packedGroup 6 0xcc3bf901a81bb0bac66740db9d7e027476240d981b60364050809d1dad036e7fd8ed5000e401206cced301063ff206bc08b205903567bc80a11ee1034e3a182bc81a31dd402840cb8196021404b8edc81973b8c0509012819319841ae40bba066028477540b9813a001c77340ad9d9a3ee40458fc481333bbc817808b2041014e029902e81030f341e58090808f011c048407da43a06c409a406b80d601f47d880851f7901f604e808d1f590046008801880d73eec7d780871f8d019e774808b2051016e11e805b1705017e3ad8035801a00d42e98779000625dc038807d0b1602043bc8020806b01ac006402180a63f12006c00d16fa006c010400d801a0bac5db402180420262006c00d16fa00d416c8b8e806b0f1c04c400d800602e41eb80990192145c071813502ca04c4033801d006a003402f4035800602e406480990a2e038c0988165017600d409a8067019602b4243924a81971e1404c40c9971e0b8c55540b98372026204fc2eb169100860018491004202e2049c3b122f1008695280c90022006404980210f020bc404f40c98006124406880c926e2032a068c0cb26e2000c24886188197000c3bf849101962d5c05682eb16bd032e3bf80ad00061244064c2f1018f0bdc5af40b987aa2a7c1768b7080f7043c03d40b3817202ca061c27b04fa01e490980b5816a030a034c27b04fa01e403440c39d7e3b140438ec0816b02d47d8808b1f7902d604d80071f5902ce25f84a2815f15fc23c40a9801610f2052cfd11f72027404280a51fb100de00180e30a2e00da052d3e71f8900be00d8431005d001e2328006814713f400340a188c6001a04ec461000d026e22f8006812f1174003408d88b6001a045c459000d021e22b8006810b1154003408388ce001a040c07101b5004e96280128083171444c804110e101fe00d868e80fb4a5c01640718aee01ae008803c80d3484c0214063863e4bc401640618b0217a42f2921480bb13fc003405b847a06ba00dc0110036146403180f50022163c1f28109003600442f687550bca018c09585190a2e4a6c02d854d22e6017202dc3e50022036400892c507ca0424008801b0a2e018c09585ed0eaa1cdc001851900b604a4003929b00d2018414188bb054e049416581170aee0664064807d0146115c801406180d2004400d8517000604241f285ed0eaa1464031805b000e01c4030857703320324035807d80ee3cb422b8f2e80ef068c7b340719fb21aa43598fe280d70474003405d80820174054405b808a016a031c06b00d2004400d851702120f942f685e50eae1d5433f86850002018c2d7854521fe1594297813f037a0304001406b8aee0042034c10907ca1e4a031c4c3094602ec096405f80c6190202ec16d2786037c83c40319142004200dc3e502121e4c00892c50efe120c94d858f0922000c1f2857725564e0c00d80310e6e4a6c078819f02da017485a858b000e46ac02f80c280bb067c0b6805d0b16001a018c011021219bc2bb92c50efe163c2c5800302da001c081805d235600c2032c509000d017602e83eb0a12289a02fc25d0429016e8ab80e70875004e008801280b3001c2828fb880a7110c00340478292052c65040438926014c003403d81fa0062009c013003100ce21580068033010c04b8033007a0e0417d801907be06fc2e786e927920cbc8b7863b05b202cc07684050e0a022a021c033007a0e0417d801907be173c84b86e91d324f2201ec0b5006600642e7803d008641a4057807700fa048404b80590df605fc06880470141016603e8121012e00cc37480af0032173c016852b09f605ec0328ddb212e3a54178821902b211bc348807f088e19bc3224047815e00cc00c805905e201fa021c019150e00ca01ec019223e00ce04d8033003202bc004807d008e010c1b983c926a6202491b92ff027a4ae403b80e5007a02ca023c033015e026c00c800900fa0dcc1e493531012227c00c805b256e01da021c0970066048201ec033015e0fb404d8019001201f41b983c9189500ce9b48032800f011c02f803d00860274003858f01ae2eb202fc03d0086027402f8d790eea198c65885d312ee0bb458c405f808600f404e8007258a011c24e87bb20ba017c5d6881b263d017e01e80430b1e0272023c03d0086160404e404380e2011c003805f00861e0c1ed936502da49d42bb81148087017c0238b95008e001c043804323be4d945dc405f81ba01c2021c0690f76417403892970086453402f9369237901a62bb807080bf01c402383c721e62e12023c58f00e1001e003808300be429c035904f05da01a2003c083036a001c02f87850aee010c04081c90df600a402388c508020982041c05f260a00f40418d79021e2c62041c03d0106027202fc05f007a0274038c011019a01aa02fc77f00be01c2041c5f1067501c6800933f212e4bfc62892cd007a4b142c7873b0e6e137425480a504c602b413e8c6880bf017c966929b18a218dc34786790d9a4bfc0a2933f07ce00f499285770b1e000c06a80710be635c46b98d7507d20402038c3d924b6001c35488c5033246f47b0405fa53600ba01ec0e9010601c42e98775007a4a6c4bb802e807b00f407480710eea198c02f82e105d6324201ec071010603a40ce803d258a020400185810aee07e40b6812706da06648de8f228107) (ReplayFast.packedGroup 6 0x9676d807300750076041801d004a00fc2478e39002200c42a58f4d0342504c7bd403f804a020c71c856b007e00447e4403fa41603aa012c0831c72009400880370076154c07185690ad6484c7ee8f7b1f1248248ad80570c46096c7fa834700461f843f290cb0f6607ec8ba8189060e3d3409b88b8807701c4018c44b0062112201bc0df01c203b422580318bfe02a2012c00301c202ba008c09101ca12ec00885af0ac6005e2258449002e4e6200ec083202e027c810401b8002040a009d02d01063b8a008c0d101ca23ba000c07100b603340448001002202cc0658013037e02040e980e901f64be4874801b025209ac0208093027e03c42d7401b800202cc07d81d3251603340448011025a006c3a18024803748e416280f50d51004e00d801302d9006e06680010062032c21b806d0036042c06680890002194c01f80d2803700040068089019602cc00d801d025a0a9403780950122039404f87430e5616bc0868051211d007600080cd0112004406580b3011e025400e401b819a022400086530062006c0658437016600dc050803f05560a6c023809f1e7900de3a180c08003022c0658037006201fc01d8677019a022433f8001018e02cc84b806701220394395805b00e61d0c00685af00c204342b28129007e034c05f802900ee09dc7d0855b1ea901fe065807e8117027c04586b11fc5022e04580cd019600c421b8fdb013240bc0948f1e8117022405991db23f204b2044c08901fa022c04f806d0179022e07e8089019a032c0188437013e02f408380d71dd64074045902a820f027c06680cb006210dc07e92bd014103f6065803700ce03340658031086e006c0638089021e410a044c0cd019600c421b8107018e00dc00d80670d6603f200dc0cb00360222083c0cd02121ae4050809f00da041a084c109013e03da084c09f0d66411205ec0f7208100c6018908d013e02f407b85ff019a0424821904103ca019c087c107205a04a42748f1c82131acc018908d013e02f407b85ff019a41140f2806701fb408c043903081ef1ae43589042817b18bc04f863101f900c605e803101ee033439580cb00b60cdc397800d021206c43c680c08213033402c40f7819a2172036c0b3019a01b2033c0b3019a019a059c0e50122033407b80b30c12042403984488213027c0958109019a02b2083c107205a404c0038ee281ef01cc07b8109025603349f3810b813e02b207bc10b0b56042409580cd016a484407b40d78d72035a07bc4490896182c00b80710a5d014607b8051230d041e083808701363b7203fc61100fd043603880730b5601842b280c0821716bc04f8e448213032c066886b243a433c02584d10c02034405980e50a8616bc0df83b70786264415493d8820f3bb4045901e810b3dd40428f7c8207028c7e840c5818a000a080ceb51d66027475b40cf868a07dc0994011819e0042018c031002103f68e48010803f007c00840fb913a004200ec01d00210106020801080c30184008404980920042028c051002103e6980801081ef136c00840f5833a0042078c9e5002103b6780801081d348fc00840e78ba20042072c5e50021038e2b7801081c3160c00840df8af20042068c5bf0021033628c80108197145c00840c78efe004205ec779002102de2f78010813f17b400840918bd20042040c5c50021017e2e0801080b7163c008403780363172006c05f0022016c1e38011010200340018517006e024482d80b7013d024600880810006145c006809120b602de07093228103004402d83c7001a016c00d81c501020b34063408187fa020414a929d20b605d445480f70f9e02dc202810b0446043205bc0110aee02da040c08100221a5c14a905b05d637a40ba80f706c6486c5b78e8b0aee2de201bc037002102de10b8bb280b7004432786a90006145c0068fe3016e016c09880f70ec502de3c2801080b7000c071805a80f7162c00840738aee004201ec03d008501960be802c80bb0914008400580ba019400240718b020042036c65d00cf430c0368072807b1cf40044011807a0042026d131008b011406f403d819a0bd4089803d00f50096139827b009a4c2200cd08d017900260658066800b039400c8009252e4d941ed8b33165a00945878577000a02dc00192f508020a445784025a6d2002658d83c90012000c073802520fe2cca012cb1b0012000c0738019033a01c4587800505c246fc57886f501a1002658d801900122aec0128b33033a01c4587800522762cb417585a715bd009658d8009157603a40128589165903a658d82e115e20dc41b28acb161e4b941758ade81cf2c6c1b980e580262c0206fc04b026903768b9918281af407c06b8eec805f00bc7e440cf8ca619cc92790df0e5600c200ec5770bca17a48d0801d02825032050c0a10e7a3f7a050c233091a3ecc7e980871f7d019e033901a8067066c44d403189b60144710402f805e021404b8eda805f403c0508ee0803f007c911873b0061007e84b802f0066362c1fe93051afa05e401780331b164c146be85c51b621a5c27b801f1f961dfc851401fa5fe037401985c51b6232dc98282d919fa0b9c636802f037e317485e84c305960894067813f003d03763bf92cc806700cc0df92ff0efe4fdc0b492cd0dba048c03040338b024c142c585c51b6209c406e841d00ca)) (q (ReplayFast.packedGroup 5 0x4c002805b000601ec0398071002a38ac0d28db68013001403d80730cc2006c00f801300f601cc002807900b6000c00792bb00e20024032802b04ba010200fc07b2826001200ec07b00e6001443e834500b601c4040809122e6033c011401380e6004c03d93e70009006e023800480270014007807b00e601c4004802f01ca024470580148013001403980f2800b01ec00780130076001400e873d007d001600e807b001e00ec39e8009003a016c001801f0e7a00ec009807b00e2006c06e800504f1007e02d8003257601cc0be801f0059007601d800f00f601aa009c03b00b601ec03980130066003c03d806b0e7a01ec00d401380f600f4007c04900624aec03d807300b601c40098001013e00740168025006a003c3958029008b03fc7b34035800606c4060400f80260244072809f009201cc03884bb0b5e00d4007852f0d8e1b0c3a24035802601c403d809f246a10f2012c09101ca066c21e84390c0612ec02a4019806a1bec54e401380b64aec00c8073005a01ec0188071008a1cf439380250336004c44d80c2804b00a4012855b01463eea022d2bb003201cc016803100f60082012cf591eba02347ad401980f601c403e805f01f201149578025009a0062024c04900b64d3403d8071242601cc0cc83b707820cb47058dfd1c4a0c34715404983820ef41e0807300b6012c0cb807500920d62025c3bd07820d6c024c7271c8900c6039807100f600c2023c07300f64f9a020c02f06ba029a01fc0851eed00ee000805c8027031c0094023800600140118ec2802700dca09919d002500de01b81b301de15ac0354037a826010a017c10101aa001c0418f6e802700dc009802f012e3bb201bd0372052026c774402f811a004a015c00100d1009600080450879008e79881a71f4500460128011004600bc03890e100be44c402584d9016e1cf4012c023002200947708ee7011a3baa012c0250106025c8154025a066026c81340238022024404f800100e6014c031401d81220394905804f0a96132425d80b10b5e180c00e813f01be14ba00ec04f027e21c49e140118082004400e80231dd6027c082807322cd008e0038fd2803b010400880b90175004601f801d004a456c023803b1fee09248ad8ff71c7200dca09885d1efe3f741a380230fc21f9486587b30022154c073856301c645d426092131ea23c1c7f68dad005618742ff81fb21860c1c254401190ba3f748ad8ff728263dfc01187e722aa38e40089033006226942a58f1b1ea2046c6e5403b8076011e00e901d008301cc9f3403f9f66123c024800b218617fc0718436807718cc9f390c70016038c21e401d803a) (q (ReplayFast.packedGroup 4 0x3f640468fc48003000c3a0874300f601cc00080f322ce001407b8010800b01c402d807300f603940488001000603cc002844b001611242ff843d002e1d0c25e80070b5d0016225800b002a070c0df81c1018a45cc013400180061cbc01480010e8201ec039805b000a0024055839d008a00b2004c00500061cbc014809100021d043a1807b00e601c405a81e5008a018a002c00300e6016c0cc8387000201cc016807b00061d04010400380f6003c002809f00120164002800300e601ec0078009000e004c25f800d25760004016809f00b601c403c80f32826112c4d2866122e60d7401480c100720062003ce371c5a021c0038e3101e636da009c00900060014072809f00be003c03d807300e216bc00b8058801b000c002809f25f90026395807300f600149f392bb000200b404f800f00b600a4056803300890016002807b00e61cf400780a4800b003c03d80050086504c017801b00f601cc0078005008601e413d800f000a01ec017805b257601cc004802d008601e4006818701922d72006c07b00e6003c002804300f20972004c07b00e6003c002805b00e200ac01b800d003600ba002c00f00f601cc079806a8007003c03d807300b6000c002801f00260024048801d01e6006e06c81a501b63b0a004c00500e603cc00480e5003e) (ReplayFast.packedGroup 1 0x100061d043a1807b00e601c40028fd11fb202740418fb904263b32002c00100061d043a1807b1fa2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31119 : (runProg 6 (evenMask 217) (s31119,get4 s31119 0) p31119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h24 h39 h56 h64 h79 h80 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s31119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,Z7699,(R u1 Z3 1)⟩,⟨Z922,Z4435,Z922,Z922⟩,⟨(R u93 Z1581 93),Z5116,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z6194,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z159,Z3842,Z159,Z159⟩,⟨(R u29 Z1044 29),Z4671,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z5398,Z1856,Z1856⟩,⟨(R u56 Z2750 56),Z6570,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4064,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u93 Z1292 93),Z4829,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5541,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R Z3022 u60 60),Z6951,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u15 Z524 15),Z4256,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u124 Z1443 124),Z4967,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5724,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u126 (R u124 Z3303 124) 126),(R Z7387 u64 64),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7762 u64 64),(R u65 Z30 65)⟩,⟨Z960,Z4486,Z960,Z960⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5143,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6290 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z186,Z3881,Z186,Z186⟩,⟨Z1138,Z4741,Z1138,Z1138⟩,⟨(R u109 Z1906 109),Z5436,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2831,(R (R Z6749 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u24 Z369 24),Z4084,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1344,Z4854,Z1344,Z1344⟩,⟨(R (R Z2080 u103 103) u120 120),Z5591,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3079 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z567,Z4295,Z567,Z567⟩,⟨(R u124 Z1459 124),Z4992,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2315 109),Z5806,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,(R (R Z7435 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R Z7836 u64 64),(R u65 Z63 65)⟩,⟨(R u24 Z990 24),Z4532,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1765,Z5313,Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z256,Z3994,Z256,Z256⟩,⟨Z1187,Z4763,Z1187,Z1187⟩,⟨Z1957,Z5467,Z1957,Z1957⟩,⟨(R u113 Z2921 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4131,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,Z4906,Z1374,Z1374⟩,⟨(R Z2162 u44 44),Z5632,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7248,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4343,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),Z5024,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z5998,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3455,(R (R Z7458 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1008 24),Z4588,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1830,Z5356,Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z6434,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z288,Z4023,Z288,Z288⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4806,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u39 Z1984 39),Z5512,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u126 Z2978 126),Z6851,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z499,Z4151,Z499,Z499⟩,⟨Z1412,Z4942,Z1412,Z1412⟩,⟨(R (R Z2212 u44 44) u47 47),Z5673,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7303 u16 16) u80 80),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4402,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5089,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6102,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3500,(R (R Z7484 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R Z7722 u64 64),(R u1 Z18 1)⟩,⟨Z927,Z4447,Z927,Z927⟩,⟨(R u93 Z1594 93),Z5122,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z6218,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z166,Z3849,Z166,Z166⟩,⟨(R u93 Z1082 93),Z4691,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z5411,Z1860,Z1860⟩,⟨(R u126 Z2777 126),Z6594,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4070,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1310,Z4837,Z1310,Z1310⟩,⟨(R u56 Z2042 56),Z5553,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3028 124),(R (R Z7038 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z536,Z4265,Z536,Z536⟩,⟨Z1447,Z4972,Z1447,Z1447⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5738,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3318,(R (R Z7403 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3671,(R Z7775 u64 64),Z35⟩,⟨Z970,Z4495,Z970,Z970⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5152,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z191,Z3885,Z191,Z191⟩,⟨(R Z1143 u88 88),Z4746,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1936,Z5445,Z1936,Z1936⟩,⟨(R (R Z2837 u103 103) u120 120),Z6755,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z386,Z4096,Z386,Z386⟩,⟨Z1350,Z4863,Z1350,Z1350⟩,⟨(R u109 Z2110 109),Z5598,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3085 124),(R (R Z7189 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4317,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1472 29),Z4997,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),Z5856,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3372,(R (R Z7442 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z995 24),Z4550,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1812 u103 103),Z5318,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),Z6350,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z265,Z3999,Z265,Z265⟩,⟨(R Z1196 u88 88),Z4789,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1963,Z5475,Z1963,Z1963⟩,⟨(R u113 Z2934 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z471,Z4136,Z471,Z471⟩,⟨Z1381,Z4910,Z1381,Z1381⟩,⟨(R u108 Z2176 108),Z5642,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7259,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4352,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),Z5042,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6038,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3462,(R (R Z7463 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,Z4599,Z1023,Z1023⟩,⟨(R Z1840 u44 44),Z5363,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2628,Z6498,Z2628,Z2628⟩⟩,⟨⟨Z293,Z4031,Z293,Z293⟩,⟨(R u24 Z1215 24),Z4813,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u39 Z1996 39),Z5520,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z6862 u64 64),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z506,Z4162,Z506,Z506⟩,⟨Z1416,Z4951,Z1416,Z1416⟩,⟨(R u108 Z2223 108),Z5688,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3258 u125 125),Z7343,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4418,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z5095,Z1553,Z1553⟩,⟨(R u108 Z2472 108),Z6118,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3506,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z7739,(R u65 Z22 65)⟩,⟨Z931,Z4452,Z931,Z931⟩,⟨(R Z1654 u88 88),Z5131,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2515 113),Z6250,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z175,Z3855,Z175,Z175⟩,⟨(R u24 Z1096 24),Z4708,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u108 Z1864 108),Z5421,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2787,Z6614,Z2787,Z2787⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4074,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1323,Z4842,Z1323,Z1323⟩,⟨(R u56 Z2047 56),Z5567,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3032 124),(R (R Z7080 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z554,Z4274,Z554,Z554⟩,⟨Z1451,Z4979,Z1451,Z1451⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5760,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3325,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R Z7793 u64 64),(R u1 Z39 1)⟩,⟨Z980,Z4512,Z980,Z980⟩,⟨Z1735,Z5160,Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3976,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1147 u88 88),Z4754,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1945,Z5454,Z1945,Z1945⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z6764 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4103,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1356,Z4871,Z1356,Z1356⟩,⟨Z2136,Z5607,Z2136,Z2136⟩,⟨(R u124 Z3089 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z593,Z4326,Z593,Z593⟩,⟨(R u93 Z1484 93),Z5005,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z5947,Z2329,Z2329⟩,⟨Z3422,(R (R Z7447 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1000 24),Z4562,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1817 u103 103),Z5330,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),Z6378,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z275,Z4007,Z275,Z275⟩,⟨Z1200,Z4794,Z1200,Z1200⟩,⟨Z1968,Z5489,Z1968,Z1968⟩,⟨Z2966,Z6812,Z2966,Z2966⟩⟩,⟨⟨Z478,Z4142,Z478,Z478⟩,⟨Z1390,Z4915,Z1390,Z1390⟩,⟨Z2187,Z5656,Z2187,Z2187⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7278,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R Z718 u80 80),Z4370,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),Z5074,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z6050,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3467,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,Z4620,Z1035,Z1035⟩,⟨Z1847,Z5372,Z1847,Z1847⟩,⟨(R u124 Z2674 124),Z6534,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z297,Z4047,Z297,Z297⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4817,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2030,Z5525,Z2030,Z2030⟩,⟨(R u126 Z2990 126),(R Z6880 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z510,Z4168,Z510,Z510⟩,⟨Z1424,Z4955,Z1424,Z1424⟩,⟨(R u108 Z2270 108),Z5708,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3263 u125 125),Z7356,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4424,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z5102,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),Z6138,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3569,Z7582,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,Z7744,(R u65 Z26 65)⟩,⟨Z936,Z4471,Z936,Z936⟩,⟨(R (R Z1658 u80 80) u88 88),Z5138,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6270,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z181,Z3866,Z181,Z181⟩,⟨(R u24 Z1108 24),Z4737,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z1880 45),Z5430,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2796 56),Z6662,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u24 Z359 24),Z4079,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1330,Z4849,Z1330,Z1330⟩,⟨Z2074,Z5580,Z2074,Z2074⟩,⟨Z3038,(R Z7151 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R Z561 u79 79),Z4286,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u124 Z1455 124),Z4985,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2306 45),Z5796,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,(R (R Z7419 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,Z7808,(R u1 Z43 1)⟩,⟨Z985,Z4520,Z985,Z985⟩,⟨Z1760,Z5177,Z1760,Z1760⟩,⟨(R u113 Z2554 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3988,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1155 24),Z4758,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1950,Z5459,Z1950,Z1950⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z6779 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1360,Z4889,Z1360,Z1360⟩,⟨(R Z2157 u44 44),Z5618,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3093 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u108 Z607 108),Z4332,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1489 93),Z5014,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z5974,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3439,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1004,Z4567,Z1004,Z1004⟩,⟨Z1822,Z5339,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z6410,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z284,Z4012,Z284,Z284⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4801,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1974,Z5502,Z1974,Z1974⟩,⟨(R Z2970 u60 60),Z6840,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z491,Z4146,Z491,Z491⟩,⟨Z1408,Z4938,Z1408,Z1408⟩,⟨Z2205,Z5663,Z2205,Z2205⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7298 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z722,Z4380,Z722,Z722⟩,⟨(R u93 Z1529 93),Z5081,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z6078,Z2435,Z2435⟩,⟨Z3493,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3797,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1039,Z4654,Z1039,Z1039⟩,⟨Z1851,Z5384,Z1851,Z1851⟩,⟨(R u113 Z2714 113),Z6558,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4052,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u29 Z1255 29),Z4825,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2034 39),Z5533,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z3016,(R (R Z6932 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u15 Z517 15),Z4186,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1437 u60 60),Z4960,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2275 108),Z5716,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 Z3296 124),Z7371,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z906,Z4430,Z906,Z906⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5108,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2497 49),Z6155,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3585,Z7688,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R Z7704 u64 64),(R u1 Z7 1)⟩,⟨Z924,Z4436,Z924,Z924⟩,⟨(R u93 Z1583 93),Z5117,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),Z6198,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z162,Z3843,Z162,Z162⟩,⟨(R u93 Z1070 93),Z4672,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,Z5402,Z1857,Z1857⟩,⟨(R u126 Z2768 126),Z6578,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z329,Z4065,Z329,Z329⟩,⟨(R u93 Z1293 93),Z4831,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2039 39),Z5545,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z3023 u60 60),Z7012,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u15 Z525 15),Z4258,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1444,Z4968,Z1444,Z1444⟩,⟨(R u108 Z2281 108),Z5732,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 Z3306 126),Z7392,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7765 u64 64),(R u65 Z31 65)⟩,⟨Z967,Z4487,Z967,Z967⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5147,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6291 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z188,Z3882,Z188,Z188⟩,⟨Z1139,Z4742,Z1139,Z1139⟩,⟨(R Z1920 u103 103),Z5438,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6750,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u24 Z372 24),Z4087,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1347,Z4858,Z1347,Z1347⟩,⟨(R (R Z2081 u103 103) u120 120),Z5592,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7177,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z568,Z4296,Z568,Z568⟩,⟨Z1460,Z4993,Z1460,Z1460⟩,⟨(R u109 Z2317 109),Z5810,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,(R (R Z7436 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,(R Z7839 u64 64),(R u65 Z64 65)⟩,⟨Z992,Z4534,Z992,Z992⟩,⟨(R u39 Z1770 39),Z5314,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2575,(R (R Z6343 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z261,Z3995,Z261,Z261⟩,⟨Z1192,Z4767,Z1192,Z1192⟩,⟨Z1960,Z5468,Z1960,Z1960⟩,⟨(R u113 Z2927 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,⟨Z1376,Z4907,Z1376,Z1376⟩,⟨(R u108 Z2164 108),Z5633,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7249,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4347,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),Z5028,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6030,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3456,(R (R Z7459 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1009,Z4594,Z1009,Z1009⟩,⟨Z1831,Z5357,Z1831,Z1831⟩,⟨(R u113 Z2616 113),Z6438,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,Z4024,Z289,Z289⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4807,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u39 Z1987 39),Z5514,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u126 Z2979 126),(R Z6855 u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z501,Z4152,Z501,Z501⟩,⟨Z1413,Z4943,Z1413,Z1413⟩,⟨(R u108 Z2217 108),Z5674,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3237 u47 47),(R (R Z7304 u16 16) u80 80),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4403,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),Z5090,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z6106,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3501,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,Z7733,(R u65 Z19 65)⟩,⟨Z928,Z4448,Z928,Z928⟩,⟨Z1606,Z5126,Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z167,Z3850,Z167,Z167⟩,⟨(R u93 Z1083 93),Z4692,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1861 108),Z5418,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u126 Z2778 126),(R Z6598 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z349 u103 103),Z4071,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1316,Z4838,Z1316,Z1316⟩,⟨(R u56 Z2044 56),Z5554,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3029 124),(R (R Z7069 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z541,Z4266,Z541,Z541⟩,⟨(R u124 Z1448 124),Z4973,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5742,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3319,(R (R Z7405 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,Z7782,(R u1 Z36 1)⟩,⟨Z971,Z4496,Z971,Z971⟩,⟨Z1723,Z5156,Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z192,Z3886,Z192,Z192⟩,⟨(R Z1144 u88 88),Z4750,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1937,Z5447,Z1937,Z1937⟩,⟨(R (R Z2838 u103 103) u120 120),Z6756,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z392,Z4098,Z392,Z392⟩,⟨Z1353,Z4867,Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z5599,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7191 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4318,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1473 29),Z5001,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z5879,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3373,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z996 24),Z4551,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1813 u103 103),Z5320,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),Z6358,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,Z4003,Z267,Z267⟩,⟨(R Z1197 u88 88),Z4790,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1965,Z5476,Z1965,Z1965⟩,⟨(R Z2942 u125 125),(R (R Z6791 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z472,Z4138,Z472,Z472⟩,⟨Z1383,Z4911,Z1383,Z1383⟩,⟨(R u108 Z2177 108),Z5646,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7266,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4366,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),Z5046,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6042 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3463,(R (R Z7464 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,Z4603,Z1025,Z1025⟩,⟨(R Z1843 u44 44),Z5364,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 Z2647 56),Z6502,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z294,Z4032,Z294,Z294⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4814,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R (R u39 Z1998 39) u47 47),Z5521,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u124 Z2987 124),Z6869,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z507,Z4163,Z507,Z507⟩,⟨Z1418,Z4952,Z1418,Z1418⟩,⟨(R u108 Z2224 108),Z5693,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3259 u125 125),Z7351,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4420,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5096,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2473 108),Z6126,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3563,Z7533,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R Z7740 u64 64),(R u65 Z23 65)⟩,⟨Z932,Z4466,Z932,Z932⟩,⟨(R Z1655 u80 80),Z5132,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),Z6254,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z178,Z3856,Z178,Z178⟩,⟨(R u24 Z1098 24),Z4733,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1867,Z5424,Z1867,Z1867⟩,⟨(R u56 Z2789 56),Z6618,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z353,Z4075,Z353,Z353⟩,⟨Z1327,Z4843,Z1327,Z1327⟩,⟨(R u56 Z2050 56),Z5571,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3033 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z558,Z4276,Z558,Z558⟩,⟨(R u124 Z1452 124),Z4980,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2290 108),Z5773,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3326,(R (R Z7412 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,Z7803,(R u1 Z40 1)⟩,⟨Z982,Z4515,Z982,Z982⟩,⟨Z1736,Z5164,Z1736,Z1736⟩,⟨(R u113 Z2551 113),(R (R Z6315 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3978,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1148,Z4755,Z1148,Z1148⟩,⟨Z1946,Z5455,Z1946,Z1946⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6769,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4104,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1357,Z4875,Z1357,Z1357⟩,⟨Z2144,Z5608,Z2144,Z2144⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z7196 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u108 Z600 108),Z4327,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1485 93),Z5006,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z5954,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3427,(R (R Z7448 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R u24 Z1001 24),Z4563,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1818,Z5331,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z6386,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,Z4008,Z276,Z276⟩,⟨(R u24 Z1202 24),Z4798,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1969,Z5493,Z1969,Z1969⟩,⟨(R (R Z2967 u60 60) u62 62),Z6829,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z483,Z4143,Z483,Z483⟩,⟨Z1393,Z4916,Z1393,Z1393⟩,⟨Z2189,Z5657,Z2189,Z2189⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7282 u64 64),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R Z719 u80 80),Z4374,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),Z5075,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),Z6062,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3488,(R (R Z7474 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1036 u88 88),Z4650,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1848,Z5373,Z1848,Z1848⟩,⟨(R Z2677 u120 120),Z6538,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z298,Z4048,Z298,Z298⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4819,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u39 Z2031 39),Z5527,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u126 Z2991 126),(R (R Z6886 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z511,Z4170,Z511,Z511⟩,⟨Z1425,Z4956,Z1425,Z1425⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5710,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u126 (R u124 Z3291 124) 126),Z7358,(R u126 (R u124 Z3291 124) 126),(R u126 (R u124 Z3291 124) 126)⟩⟩,⟨⟨Z883,Z4426,Z883,Z883⟩,⟨(R u29 Z1564 29),Z5103,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),Z6139,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3575,Z7588,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R Z7747 u64 64),(R u65 Z27 65)⟩,⟨Z941,Z4472,Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5139,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z6278,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z183,Z3868,Z183,Z183⟩,⟨(R u24 Z1111 24),Z4738,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5432,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6666,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z360,Z4080,Z360,Z360⟩,⟨Z1335,Z4850,Z1335,Z1335⟩,⟨(R (R Z2077 u103 103) u120 120),Z5587,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3043,Z7158,Z3043,Z3043⟩⟩,⟨⟨Z562,Z4288,Z562,Z562⟩,⟨Z1456,Z4986,Z1456,Z1456⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z5797,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3335,(R (R Z7421 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R Z7811 u64 64),(R u1 Z44 1)⟩,⟨Z986,Z4527,Z986,Z986⟩,⟨Z1761,Z5178,Z1761,Z1761⟩,⟨(R u113 Z2555 113),(R (R Z6331 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3990,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1158 24),Z4759,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1951,Z5463,Z1951,Z1951⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z6780 u16 16) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4127,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,Z4893,Z1368,Z1368⟩,⟨(R Z2158 u44 44),Z5619,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z7200 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u108 Z611 108),Z4336,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1490 93),Z5020,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),Z5986,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3451,(R (R Z7453 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1005,Z4568,Z1005,Z1005⟩,⟨Z1824,Z5343,Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z6414,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z285,Z4014,Z285,Z285⟩,⟨(R u24 Z1206 24),Z4802,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1975,Z5509,Z1975,Z1975⟩,⟨(R (R Z2972 u60 60) u62 62),Z6843,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z495,Z4147,Z495,Z495⟩,⟨Z1409,Z4939,Z1409,Z1409⟩,⟨Z2209,Z5666,Z2209,Z2209⟩,⟨Z3211,(R (R Z7299 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4384,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5083,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6086,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3495,(R (R Z7479 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨(R Z1040 u88 88),Z4655,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u108 Z1853 108),Z5385,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2719 113),Z6562,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4060,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u93 Z1281 93),Z4826,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2035 39),Z5535,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3018,(R (R Z6942 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z518 15),Z4187,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1440,Z4961,Z1440,Z1440⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5718,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z3297 124),Z7372,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z907,Z4431,Z907,Z907⟩,⟨(R u29 Z1568 29),Z5109,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2502 49),Z6162,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3587,Z7689,Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3596,Z7706,(R u1 Z11 1)⟩,⟨Z925,Z4442,Z925,Z925⟩,⟨(R u93 Z1590 93),Z5118,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z6202,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z164,Z3847,Z164,Z164⟩,⟨(R u93 Z1076 93),Z4675,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1858 108),Z5403,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u126 Z2769 126),Z6586,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z332,Z4066,Z332,Z332⟩,⟨Z1304,Z4832,Z1304,Z1304⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5550,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R Z3024 u60 60),(R Z7015 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z528,Z4262,Z528,Z528⟩,⟨Z1445,Z4969,Z1445,Z1445⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5733,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3309 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3652,Z7770,(R u65 Z32 65)⟩,⟨Z968,Z4488,Z968,Z968⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5150,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z189,Z3883,Z189,Z189⟩,⟨Z1140,Z4744,Z1140,Z1140⟩,⟨Z1924,Z5442,Z1924,Z1924⟩,⟨(R Z2835 u120 120),Z6753,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z380,Z4094,Z380,Z380⟩,⟨Z1348,Z4859,Z1348,Z1348⟩,⟨(R Z2082 u120 120),Z5593,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3082 124),Z7179,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z573,Z4312,Z573,Z573⟩,⟨(R u29 Z1468 29),Z4995,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z5842,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R (R Z7438 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R Z7845 u64 64),(R u65 Z65 65)⟩,⟨Z993,Z4535,Z993,Z993⟩,⟨Z1789,Z5316,Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z262,Z3996,Z262,Z262⟩,⟨Z1193,Z4784,Z1193,Z1193⟩,⟨Z1961,Z5472,Z1961,Z1961⟩,⟨(R u113 Z2928 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,⟨Z1377,Z4908,Z1377,Z1377⟩,⟨(R u108 Z2165 108),Z5637,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z3100 124),Z7251,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z671,Z4350,Z671,Z671⟩,⟨(R (R u93 Z1499 93) u125 125),Z5036,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2359 109),Z6034,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3458,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1017,Z4595,Z1017,Z1017⟩,⟨Z1834,Z5358,Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z6442,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,Z4028,Z290,Z290⟩,⟨(R u24 Z1212 24),Z4808,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u39 Z1990 39),Z5515,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z6857,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z502,Z4155,Z502,Z502⟩,⟨Z1414,Z4946,Z1414,Z1414⟩,⟨(R u108 Z2219 108),Z5675,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3242,(R (R Z7305 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4404,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5091,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u108 Z2466 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3503,(R (R Z7486 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,Z7735,(R u65 Z20 65)⟩,⟨Z929,Z4450,Z929,Z929⟩,⟨(R (R Z1629 u16 16) u64 64),Z5127,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z6238,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z172,Z3852,Z172,Z172⟩,⟨Z1091,Z4706,Z1091,Z1091⟩,⟨(R u108 Z1862 108),Z5419,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u126 Z2780 126),(R Z6599 u64 64),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4072,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1321,Z4839,Z1321,Z1321⟩,⟨Z2045,Z5558,Z2045,Z2045⟩,⟨(R u124 Z3030 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z542,Z4270,Z542,Z542⟩,⟨(R u124 Z1449 124),Z4974,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2286 108),Z5746,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3320,(R (R Z7407 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R Z7786 u64 64),(R u1 Z37 1)⟩,⟨Z972,Z4510,Z972,Z972⟩,⟨Z1729,Z5158,Z1729,Z1729⟩,⟨(R u49 Z2532 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z193,Z3974,Z193,Z193⟩,⟨(R Z1145 u88 88),Z4752,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1942,Z5449,Z1942,Z1942⟩,⟨(R Z2839 u103 103),Z6758,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4099,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1354,Z4869,Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z5602,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3087 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4320,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1476 29),Z5002,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),Z5899,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3375,(R (R Z7444 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3721,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z998,Z4552,Z998,Z998⟩,⟨(R Z1814 u103 103),Z5322,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),Z6362,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z268,Z4004,Z268,Z268⟩,⟨(R Z1198 u88 88),Z4792,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1966,Z5480,Z1966,Z1966⟩,⟨Z2946,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z475,Z4139,Z475,Z475⟩,⟨Z1386,Z4912,Z1386,Z1386⟩,⟨(R u108 Z2178 108),Z5653,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u126 Z3195 126),Z7267,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4368,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1503 29),Z5050,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),(R (R Z6043 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3464,(R (R Z7465 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,Z4618,Z1029,Z1029⟩,⟨Z1845,Z5367,Z1845,Z1845⟩,⟨(R Z2652 u60 60),Z6510,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z295,Z4045,Z295,Z295⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4815,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R (R u39 Z1999 39) u47 47),Z5522,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u124 Z2988 124),(R Z6873 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z508,Z4164,Z508,Z508⟩,⟨Z1419,Z4953,Z1419,Z1419⟩,⟨Z2241,Z5697,Z2241,Z2241⟩,⟨(R Z3260 u125 125),(R Z7352 u64 64),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4421,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5097,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2478 108),Z6130,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3564,Z7552,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z7742,(R u65 Z24 65)⟩,⟨Z933,Z4468,Z933,Z933⟩,⟨(R (R Z1656 u80 80) u88 88),Z5133,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6258,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z179,Z3857,Z179,Z179⟩,⟨(R u24 Z1106 24),Z4735,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5425,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2792 56),Z6622,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z354,Z4076,Z354,Z354⟩,⟨Z1328,Z4844,Z1328,Z1328⟩,⟨Z2069,Z5572,Z2069,Z2069⟩,⟨(R u124 Z3034 124),Z7137,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4278,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1453,Z4981,Z1453,Z1453⟩,⟨(R u45 Z2298 45),Z5778,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3327,(R (R Z7415 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,Z7804,(R u1 Z41 1)⟩,⟨Z983,Z4516,Z983,Z983⟩,⟨Z1737,Z5172,Z1737,Z1737⟩,⟨(R u113 Z2552 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3980,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1152 24),Z4756,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1947,Z5457,Z1947,Z1947⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6771,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4119,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1358,Z4884,Z1358,Z1358⟩,⟨Z2145,Z5610,Z2145,Z2145⟩,⟨(R u124 Z3091 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u108 Z601 108),Z4328,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1486 93),Z5007,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z5958,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,(R (R Z7450 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1002 24),Z4564,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1819,Z5333,Z1819,Z1819⟩,⟨(R u113 Z2603 113),(R Z6398 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z277,Z4010,Z277,Z277⟩,⟨(R u24 Z1203 24),Z4799,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1972,Z5494,Z1972,Z1972⟩,⟨(R (R Z2968 u60 60) u62 62),Z6831,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z486,Z4144,Z486,Z486⟩,⟨Z1394,Z4920,Z1394,Z1394⟩,⟨Z2203,Z5658,Z2203,Z2203⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7296 u16 16) u80 80),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R Z720 u80 80),Z4376,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),Z5077,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),Z6066,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3489,(R (R Z7476 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1037 u88 88),Z4651,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u108 Z1849 108),Z5381,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2708 113),Z6546,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z299,Z4050,Z299,Z299⟩,⟨(R u56 (R u24 Z1221 24) 56),Z4820,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u39 Z2032 39),Z5531,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2999,(R (R Z6902 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z512,Z4171,Z512,Z512⟩,⟨Z1427,Z4957,Z1427,Z1427⟩,⟨(R u108 Z2272 108),Z5711,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u126 Z3293 126),(R Z7361 u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z894,Z4427,Z894,Z894⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5104,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2493 49),Z6146,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3577,Z7607,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,Z7754,(R u65 Z28 65)⟩,⟨Z957,Z4475,Z957,Z957⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5141,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z6282,Z2522,Z2522⟩⟩,⟨⟨Z184,Z3875,Z184,Z184⟩,⟨Z1114,Z4739,Z1114,Z1114⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5433,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u39 Z2807 39),Z6694,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u24 Z363 24),Z4082,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1341,Z4852,Z1341,Z1341⟩,⟨(R Z2078 u103 103),Z5588,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3044,(R Z7162 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R Z563 u79 79),Z4292,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u124 Z1457 124),Z4990,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2313 109),Z5801,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R Z7814 u64 64),(R u1 Z45 1)⟩,⟨Z988,Z4528,Z988,Z988⟩,⟨Z1762,Z5182,Z1762,Z1762⟩,⟨(R u113 Z2556 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,Z3991,Z244,Z244⟩,⟨Z1161,Z4761,Z1161,Z1161⟩,⟨Z1953,Z5464,Z1953,Z1953⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z6782 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4128,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z4897,Z1369,Z1369⟩,⟨(R Z2159 u44 44),Z5620,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4341,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),Z5022,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z5990,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3452,(R (R Z7455 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1006 24),Z4572,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1825,Z5345,Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z6418,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z286,Z4015,Z286,Z286⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4803,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1976,Z5510,Z1976,Z1976⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z6847 u64 64),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z497,Z4148,Z497,Z497⟩,⟨Z1410,Z4940,Z1410,Z1410⟩,⟨(R (R Z2210 u44 44) u47 47),Z5667,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7301 u16 16) u80 80),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4386,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1531 93),Z5087,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),Z6094,(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩,⟨Z3496,(R (R Z7481 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R Z1041 u88 88),Z4656,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1854,Z5389,Z1854,Z1854⟩,⟨(R Z2731 u125 125),(R Z6566 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u39 Z310 39),Z4062,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1286 93),Z4827,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5536,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z3020 u60 60),(R (R Z6944 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u15 Z519 15),Z4188,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1441,Z4965,Z1441,Z1441⟩,⟨(R u108 Z2277 108),Z5719,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3300,(R Z7376 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z920,Z4432,Z920,Z920⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5110,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2505 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,Z7691,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R Z7711 u64 64),(R u1 Z16 1)⟩,⟨Z926,Z4444,Z926,Z926⟩,⟨(R u93 Z1592 93),Z5121,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),Z6210,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z165,Z3848,Z165,Z165⟩,⟨(R u93 Z1077 93),Z4676,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1859 108),Z5407,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2770,Z6590,Z2770,Z2770⟩⟩,⟨⟨(R Z347 u79 79),Z4068,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1307,Z4833,Z1307,Z1307⟩,⟨Z2041,Z5552,Z2041,Z2041⟩,⟨(R u124 Z3026 124),Z7022,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4264,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u124 Z1446 124),Z4970,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2283 108),Z5737,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3317,(R (R Z7400 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,Z7771,(R u65 Z34 65)⟩,⟨Z969,Z4492,Z969,Z969⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5151,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6295 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z190,Z3884,Z190,Z190⟩,⟨(R Z1142 u88 88),Z4745,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1931,Z5443,Z1931,Z1931⟩,⟨(R (R Z2836 u103 103) u120 120),Z6754,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z383,Z4095,Z383,Z383⟩,⟨Z1349,Z4861,Z1349,Z1349⟩,⟨(R u45 Z2084 45),Z5597,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z7188 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z579,Z4314,Z579,Z579⟩,⟨(R u29 Z1469 29),Z4996,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z5846,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3366,(R (R Z7440 u16 16) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z994 24),Z4536,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1811,Z5317,Z1811,Z1811⟩,⟨(R u49 Z2578 49),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z263,Z3998,Z263,Z263⟩,⟨(R Z1195 u88 88),Z4785,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1962,Z5474,Z1962,Z1962⟩,⟨(R u113 Z2933 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z465,Z4135,Z465,Z465⟩,⟨Z1380,Z4909,Z1380,Z1380⟩,⟨(R u108 Z2174 108),Z5638,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7257,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4351,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1500,Z5041,Z1500,Z1500⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6035,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3460,(R (R Z7462 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,Z4596,Z1018,Z1018⟩,⟨Z1837,Z5362,Z1837,Z1837⟩,⟨Z2626,(R Z6446 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z291,Z4030,Z291,Z291⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4812,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u39 Z1993 39),Z5516,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u126 (R u124 Z2984 124) 126),Z6858,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z504,Z4156,Z504,Z504⟩,⟨Z1415,Z4947,Z1415,Z1415⟩,⟨(R u108 Z2220 108),Z5679,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3246,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4417,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5093,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u108 Z2467 108),Z6114,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3505,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7736,(R u65 Z21 65)⟩,⟨Z930,Z4451,Z930,Z930⟩,⟨(R (R Z1653 u80 80) u88 88),Z5129,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6242,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z173,Z3854,Z173,Z173⟩,⟨Z1095,Z4707,Z1095,Z1095⟩,⟨Z1863,Z5420,Z1863,Z1863⟩,⟨(R Z2783 u120 120),Z6606,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4073,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1322,Z4840,Z1322,Z1322⟩,⟨(R u56 Z2046 56),Z5566,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3031 124),(R (R Z7078 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z546,Z4272,Z546,Z546⟩,⟨Z1450,Z4978,Z1450,Z1450⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5754,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3323,(R (R Z7409 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R Z7790 u64 64),(R u1 Z38 1)⟩,⟨Z979,Z4511,Z979,Z979⟩,⟨Z1730,Z5159,Z1730,Z1730⟩,⟨(R u113 Z2549 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3975,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,Z4753,Z1146,Z1146⟩,⟨Z1943,Z5453,Z1943,Z1943⟩,⟨(R u56 Z2841 56),Z6761,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z402 u88 88),Z4100,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1355,Z4870,Z1355,Z1355⟩,⟨Z2133,Z5603,Z2133,Z2133⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z7193 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4322,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5003,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5939,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3413,(R (R Z7445 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,Z4556,Z999,Z999⟩,⟨Z1815,Z5326,Z1815,Z1815⟩,⟨(R u49 Z2590 49),Z6366,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z270,Z4006,Z270,Z270⟩,⟨(R Z1199 u88 88),Z4793,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1967,Z5488,Z1967,Z1967⟩,⟨Z2956,Z6807,Z2956,Z2956⟩⟩,⟨⟨Z476,Z4140,Z476,Z476⟩,⟨Z1388,Z4914,Z1388,Z1388⟩,⟨Z2182,Z5654,Z2182,Z2182⟩,⟨(R u126 Z3201 126),(R Z7271 u64 64),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z696 u13 13),Z4369,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1505 29),Z5073,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6046,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3465,(R (R Z7466 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1031,Z4619,Z1031,Z1031⟩,⟨(R u108 Z1846 108),Z5368,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u124 Z2663 124),Z6518,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z296,Z4046,Z296,Z296⟩,⟨(R u24 Z1218 24),Z4816,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R (R u39 Z2001 39) u47 47),Z5523,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u126 Z2989 126),(R Z6877 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z509,Z4167,Z509,Z509⟩,⟨Z1421,Z4954,Z1421,Z1421⟩,⟨(R u108 Z2269 108),Z5701,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3261 u125 125),Z7354,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4422,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5101,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R Z2485 u80 80),Z6134,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3566,Z7553,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,Z7743,(R u65 Z25 65)⟩,⟨Z934,Z4470,Z934,Z934⟩,⟨(R (R Z1657 u80 80) u88 88),Z5137,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6262,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z180,Z3861,Z180,Z180⟩,⟨(R u24 Z1107 24),Z4736,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z1879 45),Z5426,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6658,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u24 Z356 24),Z4078,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1329,Z4848,Z1329,Z1329⟩,⟨Z2071,Z5576,Z2071,Z2071⟩,⟨(R u124 Z3035 124),Z7148,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4280,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u124 Z1454 124),Z4982,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2299 45),Z5782,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,(R (R Z7417 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R Z7807 u64 64),(R u1 Z42 1)⟩,⟨Z984,Z4519,Z984,Z984⟩,⟨Z1759,Z5173,Z1759,Z1759⟩,⟨(R u113 Z2553 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3986,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1154 24),Z4757,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1948,Z5458,Z1948,Z1948⟩,⟨(R u56 Z2852 56),Z6773,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,⟨Z1359,Z4888,Z1359,Z1359⟩,⟨Z2156,Z5616,Z2156,Z2156⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7198 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u108 Z606 108),Z4330,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1487 93),Z5011,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3434,(R (R Z7451 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1003,Z4566,Z1003,Z1003⟩,⟨Z1821,Z5335,Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z6406,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,Z4011,Z281,Z281⟩,⟨(R u24 Z1204 24),Z4800,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1973,Z5498,Z1973,Z1973⟩,⟨(R (R Z2969 u60 60) u62 62),Z6833,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z488,Z4145,Z488,Z488⟩,⟨Z1407,Z4937,Z1407,Z1407⟩,⟨Z2204,Z5662,Z2204,Z2204⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7297 u16 16) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R Z721 u80 80),Z4378,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1528 93),Z5079,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6070,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3491,(R (R Z7477 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1038 u88 88),Z4652,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1850,Z5383,Z1850,Z1850⟩,⟨(R u113 Z2713 113),Z6554,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z4051,Z300,Z300⟩,⟨Z1254,Z4821,Z1254,Z1254⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5532,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z3011,Z6903,Z3011,Z3011⟩⟩,⟨⟨(R u15 Z513 15),Z4172,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1430,Z4959,Z1430,Z1430⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5712,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u126 Z3294 126),(R Z7369 u64 64),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z905,Z4428,Z905,Z905⟩,⟨(R u29 Z1566 29),Z5106,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2496 49),Z6154,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3578,Z7618,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3644,(R Z7758 u64 64),(R u65 Z29 65)⟩,⟨Z959,Z4478,Z959,Z959⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5142,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6286,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z185,Z3880,Z185,Z185⟩,⟨Z1131,Z4740,Z1131,Z1131⟩,⟨(R u109 Z1905 109),Z5434,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2828,(R Z6698 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u24 Z365 24),Z4083,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1343,Z4853,Z1343,Z1343⟩,⟨(R (R Z2079 u103 103) u120 120),Z5589,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3051,(R Z7166 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z565,Z4294,Z565,Z565⟩,⟨(R u124 Z1458 124),Z4991,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2314 109),Z5802,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,(R (R Z7434 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,Z7833,(R u65 Z62 65)⟩,⟨Z989,Z4531,Z989,Z989⟩,⟨Z1763,Z5186,Z1763,Z1763⟩,⟨(R u113 Z2557 113),(R (R Z6339 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3992,Z247,Z247⟩,⟨Z1167,Z4762,Z1167,Z1167⟩,⟨Z1954,Z5466,Z1954,Z1954⟩,⟨(R u49 Z2895 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z4905,Z1370,Z1370⟩,⟨(R Z2160 u44 44),Z5624,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 Z3096 124),Z7238,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4342,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),Z5023,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z5994,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3454,(R (R Z7456 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1007 24),Z4587,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1828,Z5351,Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z6426,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z287,Z4016,Z287,Z287⟩,⟨(R u24 Z1209 24),Z4804,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u39 Z1983 39),Z5511,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z2976 124),Z6848,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z498,Z4150,Z498,Z498⟩,⟨Z1411,Z4941,Z1411,Z1411⟩,⟨(R (R Z2211 u44 44) u47 47),Z5671,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7302 u16 16) u80 80),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4394,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1532 93),Z5088,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R Z6098 u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3498,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,⟨Z1042,Z4670,Z1042,Z1042⟩,⟨(R u108 Z1855 108),Z5397,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2734,(R Z6567 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4063,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u93 Z1287 93),Z4828,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2037 39),Z5537,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z3021 u60 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z522,Z4254,Z522,Z522⟩,⟨Z1442,Z4966,Z1442,Z1442⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5720,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u126 (R u124 Z3302 124) 126),Z7383,(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨Z921,Z4434,Z921,Z921⟩,⟨(R u93 Z1580 93),Z5114,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z6178,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,Z7695,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31119 ok31119)
