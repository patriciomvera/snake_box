import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s37832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358953199) (lf 7969876226739257507860) (lf 57349)) (node (lf 319523) (lf 10939432990) (lf 1153056760375722092) (lf 319523)) (node (lf 12953559225) (lf 1144009971319816222) (lf 12953559225) (lf 12953559225)) (node (lf 8523620447) (lf 1130537658029604902) (lf 8523620447) (lf 8523620447))) (node (node (lf 7305658333200028598407) (lf 3162407) (lf 6789149506826970382372) (lf 7305658333200028598407)) (node (lf 15906218149) (lf 1144024264971190339) (lf 15906218149) (lf 15906218149)) (node (lf 119310502125765) (lf 7527136367765052981292) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 1130537662458789992) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 3391829) (lf 1107976775717748774) (lf 1187857)) (node (lf 31339638464533) (lf 6715398548333900709904) (lf 31339638464533) (lf 31339638464533)) (node (lf 130856783528078) (lf 1135007169977679926) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298240007368015970476) (lf 7969876220142187741192) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963870386017198226) (lf 3506559) (lf 1153051260133146692) (lf 963870386017198226)) (node (lf 12953526425) (lf 774702701744472088) (lf 12953526425) (lf 12953526425)) (node (lf 48934106603593) (lf 1130538755527983112) (lf 48934106603593) (lf 48934106603593)) (node (lf 138554908754100) (lf 1044912086343876620) (lf 138554908754100) (lf 138554908754100)))) (node (node (node (lf 1204363) (lf 141304224555201) (lf 9076861015148939018260) (lf 1204363)) (node (lf 125906229502117) (lf 783720904101576748) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128261) (lf 1008906378532012062) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345474265) (lf 1130512371275055172) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 110511187435657) (lf 3375413) (lf 8781478931584518651940) (lf 110511187435657)) (node (lf 11745452199) (lf 1135024762163740739) (lf 11745452199) (lf 11745452199)) (node (lf 1663051) (lf 9372080991117006307372) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1130538762775740532) (lf 16040911047) (lf 16040911047))) (node (node (lf 1204243) (lf 3375457) (lf 1153030368606601272) (lf 1204243)) (node (lf 9002857885867424759972) (lf 8855247882485865283600) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473473078722576) (lf 9371864829330008408128) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140203907735727) (lf 1062924286098538504) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5972893717) (lf 1008895936393117712) (lf 8707908146763358076998) (lf 5972893717)) (node (lf 2056383) (lf 8264916047727113371672) (lf 2056383) (lf 2056383)) (node (lf 123709622509721) (lf 1130537656284774412) (lf 123709622509721) (lf 123709622509721)) (node (lf 1144050111280365782) (lf 6051207674188580175886) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 9076545764274534137878) (lf 4630814725)) (node (lf 1368201) (lf 900819991971561526) (lf 1368201) (lf 1368201)) (node (lf 12027736542807803314182) (lf 1080973869248479262) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876163) (lf 1044943975603830854) (lf 1876163) (lf 1876163))) (node (node (lf 3020005387) (lf 3522875) (lf 1153030367264423972) (lf 3020005387)) (node (lf 12953444497) (lf 7526956208386795044880) (lf 12953444497) (lf 12953444497)) (node (lf 59928820162629) (lf 1008901980485746734) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 7305577260705321746440) (lf 15638241481) (lf 15638241481))) (node (node (lf 5704458261) (lf 3244397) (lf 9076861034940148318264) (lf 5704458261)) (node (lf 93696104730989123407855638) (lf 8265006115321614434320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726246480931749908) (lf 8855355999663247949896) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1657386792527921232) (lf 1153056753664835592) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 119309428007049) (lf 819738699561877528) (lf 1099005860212703312) (lf 119309428007049)) (node (lf 499757) (lf 9371810764144247308312) (lf 499757) (lf 499757)) (node (lf 12765696389844770111562) (lf 1130531059751780372) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1693418338862825560) (lf 972855590743834638) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 972859988790345750) (lf 1543626759)) (node (lf 7181033515) (lf 1080969474624847936) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745223) (lf 1135024762163740702) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 138005084799056) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891648401540) (lf 3260743) (lf 9003056033251550101540) (lf 918828891648401540)) (node (lf 3691405331) (lf 1008885487810887696) (lf 3691405331) (lf 3691405331)) (node (lf 130305886822541) (lf 8855355988668131672116) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 738665111048454152) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47830836371475) (lf 3449251) (lf 1098986069003206724) (lf 47830836371475)) (node (lf 3825655861) (lf 9371864802941729341456) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881943) (lf 129752774959212) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662515) (lf 8781388846397831544844) (lf 16443662515) (lf 16443662515))) (node (node (lf 532511) (lf 1135014318682636312) (lf 1153051261475323992) (lf 532511)) (node (lf 4228309023) (lf 94563637493790) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 90170356006948) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 6125057704176870785044) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 286739) (lf 9445881521099734106334) (lf 891794095449096212) (lf 286739)) (node (lf 1400995) (lf 117653516083230) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 918833285130780702) (lf 565315) (lf 565315)) (node (lf 8523603999) (lf 1130512370469748792) (lf 8523603999) (lf 8523603999))) (node (node (lf 79791760533807327459983364) (lf 3309863) (lf 7969741127546529169444) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 1080976073842098252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125705) (lf 8855301941074556616748) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274535) (lf 140754334580840) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140973577) (lf 3539285) (lf 9076861025044543668262) (lf 1140973577)) (node (lf 64324987297813) (lf 783705505637187600) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388905489) (lf 7527172407557188288576) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856929839) (lf 9002893888271801679880) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1253401) (lf 684626312694005776) (lf 972886377069412422) (lf 1253401)) (node (lf 516147) (lf 864774695634059288) (lf 516147) (lf 516147)) (node (lf 5973401673) (lf 698139315498287116) (lf 5973401673) (lf 5973401673)) (node (lf 8523800691) (lf 140746884251660) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1597587) (lf 1157564759124213952) (lf 6125057705276382412822) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1008900885470511148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840344261) (lf 900825483422728222) (lf 125907840344261) (lf 125907840344261)) (node (lf 140752589668572) (lf 1044942876092203076) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1138699) (lf 3522869) (lf 7305793448880598712356) (lf 1138699)) (node (lf 16040452263) (lf 1135039055815114819) (lf 16040452263) (lf 16040452263)) (node (lf 1679563) (lf 8264961095818015064110) (lf 1679563) (lf 1679563)) (node (lf 15503777959) (lf 7305541231908302716936) (lf 15503777959) (lf 15503777959))) (node (node (lf 10109185075051545919507) (lf 3490145) (lf 1098979471933440056) (lf 10109185075051545919507)) (node (lf 9002857885867424645268) (lf 7379517363785671557136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 1135012667535818816) (lf 14430134419) (lf 14430134419)) (node (lf 17114718439) (lf 140746615816200) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893705) (lf 1080953530431176720) (lf 9076861042636729712710) (lf 5972893705)) (node (lf 1400987) (lf 8264925054926368129048) (lf 1400987) (lf 1400987)) (node (lf 1008925627905540248) (lf 1130512367651176462) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1144050110474928310) (lf 6125057700878335901710) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 13221568645) (lf 3211529) (lf 9076626829067826954262) (lf 13221568645)) (node (lf 15637733513) (lf 900827140743299136) (lf 15637733513) (lf 15637733513)) (node (lf 13490512007) (lf 963882476215304222) (lf 13490512007) (lf 13490512007)) (node (lf 1892547) (lf 1130534361642156102) (lf 1892547) (lf 1892547))) (node (node (lf 3020005381) (lf 3440961) (lf 1071946878650286116) (lf 3020005381)) (node (lf 1417361) (lf 8855121781696298680336) (lf 1417361) (lf 1417361)) (node (lf 59928820162573) (lf 8855256909476329340980) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 8707529810309797806088) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190675) (lf 3375473) (lf 1153055657374416952) (lf 99516071190675)) (node (lf 135802102669463) (lf 7527172381168909221904) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1135019264605585484) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419363561) (lf 8559955859918876213260) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7969822186296669536392) (lf 900803493189935128) (lf 1108015258624950352) (lf 7969822186296669536392)) (node (lf 12953559213) (lf 9298059816646293913624) (lf 12953559213) (lf 12953559213)) (node (lf 2056413) (lf 1130504671606538262) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 1107963581578215438) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 140747555340310) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 1135012670153392192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 1144037459110920222) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 17181139024) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603750411) (lf 3408201) (lf 9076861023945032040484) (lf 25840603750411)) (node (lf 12148170899) (lf 6420241635954756255760) (lf 12148170899) (lf 12148170899)) (node (lf 1062970472097464460) (lf 9298167918430513791028) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873101) (lf 1153012773199069192) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 84022336846697872777953286) (lf 3375485) (lf 8707836088069808390212) (lf 84022336846697872777953286)) (node (lf 3825639449) (lf 1134986279256752144) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 882790748243132424) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389566579) (lf 8707610877302113878028) (lf 8389566579) (lf 8389566579))) (node (node (lf 4362330129) (lf 98966985670686) (lf 9003074085033454960744) (lf 4362330129)) (node (lf 8523341855) (lf 1135001672419213342) (lf 8523341855) (lf 8523341855)) (node (lf 794717) (lf 1130531060825522212) (lf 794717) (lf 794717)) (node (lf 141304224653501) (lf 738671708118220820) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1138821) (lf 141304359002353) (lf 1044916484390387732) (lf 1138821)) (node (lf 10773132750418740527108) (lf 131952334995486) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1614019) (lf 1080962874132037662) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 1130531062167699512) (lf 1827031) (lf 1827031))) (node (node (lf 9740205143287027277828) (lf 3457325) (lf 9076545771971115532324) (lf 9740205143287027277828)) (node (lf 34637770711055) (lf 117658683621460) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595131529) (lf 8265060173910305767468) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798663) (lf 1108015261108060268) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361882121) (lf 3490135) (lf 7969876246530466807864) (lf 44531361882121)) (node (lf 134702322573461) (lf 9297942718657935556624) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192777) (lf 8855337980866691924032) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438291503) (lf 7969885227341442498568) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48929945346069) (lf 107212047630352) (lf 1098987168514834502) (lf 48929945346069)) (node (lf 1564861) (lf 963853888912605208) (lf 1564861) (lf 1564861)) (node (lf 5973385289) (lf 1130504670935449612) (lf 5973385289) (lf 5973385289)) (node (lf 7986667575) (lf 9003056020057410568204) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 738672807629848598) (lf 1409359877)) (node (lf 11745419399) (lf 1144008874291871788) (lf 11745419399) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 1008911876090232862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 1130537660042870852) (lf 876645) (lf 876645))) (node (node (lf 13624254603) (lf 3506487) (lf 9076680879959936892964) (lf 13624254603)) (node (lf 96218744414351) (lf 1144052852273938499) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663115) (lf 864786791604420654) (lf 1663115) (lf 1663115)) (node (lf 7047274569) (lf 8707493781512778776584) (lf 7047274569) (lf 7047274569))) (node (node (lf 12013723795) (lf 3309923) (lf 8707836081472738623544) (lf 12013723795)) (node (lf 65424767508531) (lf 8264961079325340647440) (lf 65424767508531) (lf 65424767508531)) (node (lf 46734814781461) (lf 9298122889031309770816) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 8707908112678497615880) (lf 1974385) (lf 1974385))) (node (node (lf 101715094462613) (lf 1143993478645571600) (lf 1044953867785797712) (lf 101715094462613)) (node (lf 1548349) (lf 7379517368183718068248) (lf 1548349) (lf 1548349)) (node (lf 123159866572952) (lf 1062934733740933134) (lf 123159866572952) (lf 123159866572952)) (node (lf 7986913337) (lf 738668409583337486) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 11074183301) (lf 3326217) (lf 8560172038198548529174) (lf 11074183301)) (node (lf 15637880997) (lf 105564055699520) (lf 15637880997) (lf 15637880997)) (node (lf 1646665) (lf 1144026463994478622) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 140754334302278) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787525) (lf 3178821) (lf 8560262117887677497380) (lf 112709673787525)) (node (lf 16174653585) (lf 783705503086919696) (lf 16174653585) (lf 16174653585)) (node (lf 100344827939109294114947084) (lf 7527136372163099492404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 7231799291609604079624) (lf 16040943819) (lf 16040943819))) (node (node (lf 810731505810817156) (lf 3482023) (lf 8560181070686570725444) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 8855337954478412857360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 9372081008709192351820) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175177961) (lf 1153003977374351372) (lf 16175177961) (lf 16175177961))) (node (node (lf 1269899) (lf 918817891968114712) (lf 140753863868496) (lf 1269899)) (node (lf 16980091053) (lf 9298167903037351002136) (lf 16980091053) (lf 16980091053)) (node (lf 2056415) (lf 1130531059885998102) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 1153051256509267982) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 9076843001849941131286) (lf 11208302727)) (node (lf 59926403915789) (lf 1144021520621748288) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 7084333445201925619756) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 1130533263338471512) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961448974183116652550) (lf 3440973) (lf 882796791798988838) (lf 9961448974183116652550)) (node (lf 8929043885775664726162) (lf 7379472327789397770256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040681615) (lf 7896071254737473241142) (lf 16040681615) (lf 16040681615)) (node (lf 132507057627309) (lf 7969822176946659196936) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118207768879251) (lf 3473789) (lf 1153040265016705092) (lf 118207768879251)) (node (lf 12416639157) (lf 9298122862643030704144) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 137997836746760) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 882782498147827724) (lf 8389566517) (lf 8389566517))) (node (node (lf 532505) (lf 105564055535646) (lf 1153052362060709992) (lf 532505)) (node (lf 12819292335) (lf 864786790262095902) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1130538757407031332) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513899808129212) (lf 9076536755975767752724) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1138823) (lf 141304358904001) (lf 8707908119275567382548) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 138546787147806) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 900819985864507422) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 1130537659237564472) (lf 6510338129) (lf 6510338129))) (node (node (lf 9731907717) (lf 3457327) (lf 828752496758816804) (lf 9731907717)) (node (lf 11142328850567594852390) (lf 138546787287107) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044945627757707400) (lf 8855446056262632734764) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577798375) (lf 140753327054956) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956877) (lf 3440987) (lf 891813886658396216) (lf 9731956877)) (node (lf 134702859460773) (lf 7527082309176361648144) (lf 134702859460773) (lf 134702859460773)) (node (lf 12396716473473078755400) (lf 7896125303430559924288) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13503584176538450182190) (lf 9076689871766028861448) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 48929945346057) (lf 819744752043212816) (lf 8707836089169320017990) (lf 48929945346057)) (node (lf 2056381) (lf 1143997876691779608) (lf 2056381) (lf 2056381)) (node (lf 6510288921) (lf 1044920335097200652) (lf 6510288921) (lf 6510288921)) (node (lf 140204310323415) (lf 1153051256375050252) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 8781388851895389683734) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 963869282075697204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 918844280247222302) (lf 56630687899719) (lf 56630687899719)) (node (lf 106994141370981130044981282) (lf 140754334285892) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3359035) (lf 8707755005684329529380) (lf 7453250302387237781643)) (node (lf 11745468561) (lf 6641512492847125954576) (lf 11745468561) (lf 11745468561)) (node (lf 59928820162635) (lf 9298023799943902789678) (lf 59928820162635) (lf 59928820162635)) (node (lf 13282160193960349040712) (lf 8559928836122088685576) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1220629) (lf 3228009) (lf 9003056044246666379320) (lf 1220629)) (node (lf 30239992635415) (lf 7379562399781945344016) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632900) (lf 9371954901322555981888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695761) (lf 9003074032256896827400) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119309428007063) (lf 107212584501272) (lf 1108004263508508752) (lf 119309428007063)) (node (lf 8389140541) (lf 7896071238244798824472) (lf 8389140541) (lf 8389140541)) (node (lf 778323) (lf 1130504671472320532) (lf 778323) (lf 778323)) (node (lf 7852597337) (lf 828740402130911246) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1006706695) (lf 3424531) (lf 891795194960723990) (lf 1006706695)) (node (lf 1908873) (lf 963877535526600768) (lf 1908873) (lf 1908873)) (node (lf 40136939708425) (lf 138546787287070) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 138004279394384) (lf 1876069) (lf 1876069))) (node (node (lf 918813498284261508) (lf 3342661) (lf 9076770951952484466724) (lf 918813498284261508)) (node (lf 16174817425) (lf 900799095143383056) (lf 16174817425) (lf 16174817425)) (node (lf 112713566560397) (lf 8855301945472603127860) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722712141) (lf 8707538817509052563464) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 30238650343447) (lf 3252619) (lf 1153030369411907652) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 7896125277042280857616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 9298240000213807661152) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896947) (lf 7305649320498383061004) (lf 7986896947) (lf 7986896947))) (node (node (lf 2080563215) (lf 963853888912908312) (lf 9076843038133824847960) (lf 2080563215)) (node (lf 4362592303) (lf 819749693805658142) (lf 4362592303) (lf 4362592303)) (node (lf 1728667) (lf 1130538756467507222) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 8559964871516177481748) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 9076870023447705403414) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 1008916278633300040) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333745161) (lf 8264952087519248678956) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 1062977065811017832) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745239183) (lf 3211601) (lf 972868784883367974) (lf 11745239183)) (node (lf 29140480991253) (lf 8264916043329066860560) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040845455) (lf 9371810780636921724982) (lf 16040845455) (lf 16040845455)) (node (lf 139104127393965) (lf 9076626821371245559816) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782145171) (lf 3383707) (lf 1153049061109858372) (lf 118209782145171)) (node (lf 12416639129) (lf 9371954874934276915216) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 1062934733338279944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576181) (lf 9076680866765797359628) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 794689) (lf 109955995164702) (lf 9076870070726705397868) (lf 794689)) (node (lf 1581121) (lf 963865983540641822) (lf 1581121) (lf 1581121)) (node (lf 16980386013) (lf 1130512369261789222) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529086) (lf 8560117993903508357140) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 90117) (lf 141304358887647) (lf 8560172037099036901396) (lf 90117)) (node (lf 417827) (lf 5637693470) (lf 1153056760912593012) (lf 417827)) (node (lf 17248559293) (lf 819754091852234782) (lf 17248559293) (lf 17248559293)) (node (lf 6510338079) (lf 1130538757541249062) (lf 6510338079) (lf 6510338079))) (node (node (lf 1122313) (lf 3211559) (lf 7231871364596804927524) (lf 1122313)) (node (lf 12684992653) (lf 112155823800387) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147973) (lf 864785692092792876) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 1108013062084804712) (lf 1892455) (lf 1892455))) (node (node (lf 9346855575561) (lf 3424597) (lf 140748629082150) (lf 9346855575561)) (node (lf 64325255864357) (lf 7084333429808762830864) (lf 64325255864357) (lf 64325255864357)) (node (lf 130856783495310) (lf 8265105215404137693238) (lf 130856783495310) (lf 130856783495310)) (node (lf 9298226494919463764140) (lf 8560172030501967134728) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7896026202252887867526) (lf 3539327) (lf 9076897070334237114436) (lf 7896026202252887867526)) (node (lf 864792845495992472) (lf 783709901133430808) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973401685) (lf 140747891343368) (lf 5973401685) (lf 5973401685)) (node (lf 134706416615604) (lf 1062926485121794060) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 1335435) (lf 141303419248833) (lf 1153051256911921172) (lf 1335435)) (node (lf 8412526040113556504708) (lf 810742501865848876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 1080963973643681822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942040) (lf 107762542051396) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13490069641) (lf 3391797) (lf 9002839860469435924516) (lf 13490069641)) (node (lf 11745452175) (lf 1144031964036055126) (lf 11745452175) (lf 11745452175)) (node (lf 7181279307) (lf 7084360467899201519662) (lf 7181279307) (lf 7181279307)) (node (lf 16040911015) (lf 140754334679156) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 3408225) (lf 972878680488017976) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 9297969740255699828752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 963875879145603136) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 1071931485487497224) (lf 16175194287) (lf 16175194287))) (node (node (lf 31337759285257) (lf 1008885487811190800) (lf 9003056051943247773766) (lf 31337759285257)) (node (lf 1466539) (lf 9297933715856727310360) (lf 1466539) (lf 1466539)) (node (lf 119311441666201) (lf 1107970729880502284) (lf 119311441666201) (lf 119311441666201)) (node (lf 1144050111280365750) (lf 675618014800035854) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 1153012774138593302) (lf 9463472261)) (node (lf 1908903) (lf 1144014371850010678) (lf 1908903) (lf 1908903)) (node (lf 98531217821732469624815622) (lf 1135017065582231582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 1130531063107223622) (lf 1876131) (lf 1876131))) (node (node (lf 3020038157) (lf 3350935) (lf 972867685371740196) (lf 3020038157)) (node (lf 16174817455) (lf 684626313834856464) (lf 16174817455) (lf 16174817455)) (node (lf 44535388872717) (lf 9298167915131978907694) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145161) (lf 666607517010395144) (lf 16175145161) (lf 16175145161))) (node (node (lf 46732801155093) (lf 3244399) (lf 1153051259327840312) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 8855301925681393827856) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400518164) (lf 8265105225299742343240) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192107241) (lf 6051171644292049518604) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 828746454143238280) (lf 864780748853870616) (lf 1108013059601662032) (lf 828746454143238280)) (node (lf 8389107757) (lf 7527172385566955733016) (lf 8389107757) (lf 8389107757)) (node (lf 1827037) (lf 1062934734143586324) (lf 1827037) (lf 1827037)) (node (lf 1693418338862694456) (lf 1044913185855504398) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 1044917583902015510) (lf 2617368583)) (node (lf 11611234443) (lf 1080969471201927232) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 1144031961552699422) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 135250333057104) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 3293511) (lf 9076843009546522525732) (lf 1171471)) (node (lf 7717969971) (lf 1080943082922557456) (lf 7717969971) (lf 7717969971)) (node (lf 1062970472097464516) (lf 9298077846437966217268) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722466349) (lf 1153011673687425032) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832446984211) (lf 3539321) (lf 1107993268392165444) (lf 47832446984211)) (node (lf 4362543159) (lf 963849490866536464) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415303) (lf 698134917183275016) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 9076536751577721241612) (lf 16577880275) (lf 16577880275))) (node (node (lf 794655) (lf 1143997876692082712) (lf 9076897081329353392216) (lf 794655)) (node (lf 8523341879) (lf 963864884028997662) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 137999715794980) (lf 6510321749) (lf 6510321749)) (node (lf 114852565098911132447113276) (lf 6789140490831622602772) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 548883) (lf 9445881521099733975230) (lf 8560181044298291658772) (lf 548883)) (node (lf 1466531) (lf 123156241842206) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 98961684070430) (lf 581699) (lf 581699)) (node (lf 15101321431) (lf 101165472284728) (lf 15101321431) (lf 15101321431))) (node (node (lf 9740205138888510980100) (lf 3326247) (lf 8560036937906308562980) (lf 9740205138888510980100)) (node (lf 1433647) (lf 1135019264605519939) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 9298023798844391161900) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986864231) (lf 1071986464089030764) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361898505) (lf 3359063) (lf 1153052357631524902) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 7895990169053459496976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 900825484228100160) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856897071) (lf 9076680864566774104072) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1677910037) (lf 878285499884830736) (lf 1044943972181082182) (lf 1677910037)) (node (lf 516139) (lf 900803493189894168) (lf 516139) (lf 516139)) (node (lf 48934106505241) (lf 738675560435449868) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986896951) (lf 8560262104693537964044) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 7158066364012550996100) (lf 1157564758318907584) (lf 6789140491931134230550) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 1080971124496269356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713432342661) (lf 918839882200645662) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589668568) (lf 1130531062973005892) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1006739467) (lf 3359031) (lf 882795692287361060) (lf 1006739467)) (node (lf 12819226767) (lf 1135039060579942512) (lf 12819226767) (lf 12819226767)) (node (lf 15772262603) (lf 9371765740242601426990) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 630578719991365640) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 3514795) (lf 1107986671322398776) (lf 10134659219)) (node (lf 1499191) (lf 7527091316375616405520) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 1144019866924777536) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 8560262102494514708488) (lf 16040911023) (lf 16040911023))) (node (node (lf 5973155865) (lf 1080943082922860560) (lf 1153051260267364422) (lf 5973155865)) (node (lf 2056363) (lf 6715425574329711493144) (lf 2056363) (lf 2056363)) (node (lf 123159866687640) (lf 85221681266702) (lf 123159866687640) (lf 123159866687640)) (node (lf 9372058511608756486326) (lf 6789140487533087719438) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 10000375941) (lf 3227913) (lf 7305793441184017317910) (lf 10000375941)) (node (lf 1515685) (lf 918839888039215168) (lf 1515685) (lf 1515685)) (node (lf 15503909063) (lf 1008918473160097822) (lf 15503909063) (lf 15503909063)) (node (lf 1892515) (lf 1130537660177088582) (lf 1892515) (lf 1892515))) (node (node (lf 5167751181) (lf 3473729) (lf 1098968476817162276) (lf 5167751181)) (node (lf 1974445) (lf 9297843639466133225488) (lf 1974445) (lf 1974445)) (node (lf 59928551661581) (lf 9297978767246163886132) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288176133265261412394) (lf 1153002877594271752) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 99516071190661) (lf 3408241) (lf 1153056756886061112) (lf 99516071190661)) (node (lf 135801968418983) (lf 900799095949033488) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254295) (lf 8855446073854818779212) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194345) (lf 6051207673089068548108) (lf 16175194345) (lf 16175194345))) (node (node (lf 972878684850667656) (lf 900809545872900120) (lf 140753326932048) (lf 972878684850667656)) (node (lf 16980123837) (lf 9371846792941266337816) (lf 16980123837) (lf 16980123837)) (node (lf 1810587) (lf 1130512368188047382) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 140747018469390) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 8560262110191096102934) (lf 4765048839)) (node (lf 1417261) (lf 1135012667535679552) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 1135039055815114782) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 17181925456) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603750407) (lf 3457353) (lf 1153051257985663012) (lf 25840603750407)) (node (lf 16308936883) (lf 6641602564839673528336) (lf 16308936883) (lf 16308936883)) (node (lf 1062970472097415308) (lf 9298239976024551850036) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127639757) (lf 7231952413996934955016) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84023517438318590189256710) (lf 3391869) (lf 8781623064364780814404) (lf 84023517438318590189256710)) (node (lf 4362543129) (lf 1143993478645710864) (lf 4362543129) (lf 4362543129)) (node (lf 118211661586583) (lf 1130511267736879112) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852679253) (lf 7231952416195958210572) (lf 7852679253) (lf 7852679253))) (node (node (lf 6509813777) (lf 98960543219742) (lf 9076861061328427384936) (lf 6509813777)) (node (lf 12953575607) (lf 1144008871808172062) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 1062939682415673380) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527037) (lf 7969732111551181389844) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1204357) (lf 141304359002337) (lf 1098959680724140052) (lf 1204357)) (node (lf 10773348927599370608674) (lf 131948912074782) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630403) (lf 1135006070465789982) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 1062950677531951160) (lf 17114587351) (lf 17114587351))) (node (node (lf 10268778631) (lf 3506477) (lf 1153012775078117412) (lf 10268778631)) (node (lf 61027123585063) (lf 117653516222531) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107668906121) (lf 9371864818334892130348) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798631) (lf 1108015258960576620) (lf 7986798631) (lf 7986798631))) (node (node (lf 5435957261) (lf 3277145) (lf 8560172056890246201400) (lf 5435957261)) (node (lf 101716973625493) (lf 9371729694952907980816) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 9298059838636526469184) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584177088541573222) (lf 8560181037701221892104) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1677910025) (lf 774708755769425936) (lf 1107994367903793222) (lf 1677910025)) (node (lf 1548467) (lf 1008889885857398808) (lf 1548467) (lf 1548467)) (node (lf 48933972287513) (lf 882790748511567884) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826975031351) (lf 9076842996352382992396) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 7969732112650693017622) (lf 2483101701)) (node (lf 12282290311) (lf 864786796906020910) (lf 12282290311) (lf 12282290311)) (node (lf 1026930679425286276) (lf 1080969471201902622) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827459) (lf 1107993270875504708) (lf 827459) (lf 827459))) (node (node (lf 11476787339) (lf 3522871) (lf 891802891542118436) (lf 11476787339)) (node (lf 131403384971407) (lf 684626310210977808) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 7896071250339426730030) (lf 15772246155) (lf 15772246155)) (node (lf 7584161893) (lf 8781280757807751200776) (lf 7584161893) (lf 7584161893))) (node (node (lf 14161207443) (lf 3342691) (lf 9002983986652628320312) (lf 14161207443)) (node (lf 31339772698647) (lf 8855256889685120040976) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610181) (lf 9371909865326282195008) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 9003056017858387312648) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119307280507029) (lf 83565232767000) (lf 1062968266563715152) (lf 119307280507029)) (node (lf 4362575925) (lf 7379562404179991855128) (lf 4362575925) (lf 4362575925)) (node (lf 778333) (lf 140754333843470) (lf 778333) (lf 778333)) (node (lf 7986815065) (lf 7969732108252646506510) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 13221666949) (lf 3195149) (lf 8707745990788493377558) (lf 13221666949)) (node (lf 15637717129) (lf 105558753960000) (lf 15637717129) (lf 15637717129)) (node (lf 44535120453701) (lf 117653516222494) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 118757658394704) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3195205) (lf 8707836070477622345764) (lf 112711552868493)) (node (lf 1581201) (lf 810727101253795856) (lf 1581201) (lf 1581201)) (node (lf 100344827939107644646129676) (lf 864790090139303988) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943787) (lf 7305586267904576503816) (lf 16040943787) (lf 16040943787))) (node (node (lf 98966046916740) (lf 3506545) (lf 8707755023276515573828) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 9298059812248247402512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1080987063388209236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952557) (lf 6125057699778824273932) (lf 17248952557) (lf 17248952557))) (node (node (lf 172045) (lf 918841536568459288) (lf 140753998102608) (lf 172045)) (node (lf 1135012671898681516) (lf 9371954879332323426328) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1826971) (lf 1062934734277804054) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 1153052356020912142) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13355786375) (lf 3178785) (lf 1153049058022850582) (lf 13355786375)) (node (lf 11068316684945203691532) (lf 918844286085726280) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333810761) (lf 8264925065921484406828) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241477) (lf 1130537661385048152) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961448981879765196806) (lf 3457357) (lf 7969876236634862157862) (lf 9961448981879765196806)) (node (lf 1482805) (lf 7527046280379342618640) (lf 1482805) (lf 1482805)) (node (lf 16040845511) (lf 8265006136212335362102) (lf 16040845511) (lf 16040845511)) (node (lf 139104127590605) (lf 8560117987306438590472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615582834823) (lf 3506557) (lf 8707908145663846449220) (lf 100615582834823)) (node (lf 101717107974297) (lf 9371909838938003128336) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 1130522262853320712) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564565) (lf 7969876222341210996748) (lf 7852564565) (lf 7852564565))) (node (node (lf 794649) (lf 105557613084702) (lf 9076897090125446414440) (lf 794649)) (node (lf 17114325175) (lf 900815587817930782) (lf 17114325175) (lf 17114325175)) (node (lf 761933) (lf 140754334023716) (lf 761933) (lf 761933)) (node (lf 9335178535360133824700) (lf 8560036929110215540756) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204359) (lf 141304358772929) (lf 9003056024455457079316) (lf 1204359)) (node (lf 12148121765) (lf 138551552344094) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 918834384642424862) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510288977) (lf 1130538758749208632) (lf 6510288977) (lf 6510288977))) (node (node (lf 10268778629) (lf 3506479) (lf 7969822192339821985828) (lf 10268778629)) (node (lf 11142328842320922066958) (lf 139648916504660) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560262138234951729288) (lf 9298167914032467279916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 1130537662861443182) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956873) (lf 3490139) (lf 7969885253729721565240) (lf 9731956873)) (node (lf 134702859460757) (lf 810727103401459728) (lf 134702859460757) (lf 134702859460757)) (node (lf 12396644407632368042000) (lf 8265060184905422045248) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175194347) (lf 1153030365385375752) (lf 16175194347) (lf 16175194347))) (node (node (lf 48932092846103) (lf 864780748316999696) (lf 9002983994349209714758) (lf 48932092846103)) (node (lf 1564851) (lf 7084324427007554584600) (lf 1564851) (lf 1564851)) (node (lf 5973286937) (lf 1130531059214909452) (lf 5973286937) (lf 5973286937)) (node (lf 140204310323383) (lf 1153052355886694412) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 9076536757075279380502) (lf 4630618117)) (node (lf 1368229) (lf 1080962877555081268) (lf 1368229) (lf 1368229)) (node (lf 47833655336967) (lf 109956800512030) (lf 47833655336967) (lf 47833655336967)) (node (lf 1892581) (lf 108862053679174) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3391803) (lf 8781541981979301953572) (lf 1155085)) (node (lf 1581231) (lf 6715299469142098378768) (lf 1581231) (lf 1581231)) (node (lf 44535388921869) (lf 9371810776238875213870) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145191) (lf 9076437670186895654920) (lf 16175145191) (lf 16175145191))) (node (node (lf 5704425491) (lf 3309929) (lf 9076843020541638803512) (lf 5704425491)) (node (lf 65424633258023) (lf 7527136352371890192400) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762089264516544363790356) (lf 9298239982621621616704) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662171752) (lf 9076861008551869251592) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 101715094446217) (lf 878296495538143256) (lf 140751984590928) (lf 101715094446217)) (node (lf 4094074925) (lf 8265006119719660945432) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 85222083919892) (lf 778315) (lf 778315)) (node (lf 7852597305) (lf 882783597659455502) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1543577607) (lf 3162391) (lf 8560181045397803286550) (lf 1543577607)) (node (lf 15637880969) (lf 1008911880586788928) (lf 15637880969) (lf 15637880969)) (node (lf 48933703852103) (lf 139646433132574) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 129752774836304) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046280383705464964) (lf 3162439) (lf 1153040262869221412) (lf 7527046280383705464964)) (node (lf 1080969475363537040) (lf 918813493921300496) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 130305886871693) (lf 9298023803242437673012) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722712109) (lf 8781325793804024987656) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 47830836387863) (lf 3375481) (lf 972885277557784644) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 8265060158517142978576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 9372026976508780085344) (lf 119311441748119) (lf 119311441748119)) (node (lf 111830139851395719213236274) (lf 738667310071709708) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10551960982613777367054) (lf 1080947480969371672) (lf 1153049062452035672) (lf 10551960982613777367054)) (node (lf 4362592287) (lf 864785690750451742) (lf 4362592287) (lf 4362592287)) (node (lf 2056395) (lf 140754333909014) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347548) (lf 8707538824106122330132) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 1153052356557783062) (lf 11208417415)) (node (lf 11611234445) (lf 1080973869248479299) (lf 11611234445) (lf 11611234445)) (node (lf 99135754527527676485877828) (lf 8855247897879028072492) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 1130533264412213352) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222795) (lf 3244369) (lf 1044926379995037734) (lf 11745222795)) (node (lf 64324987412517) (lf 8855211853688846254096) (lf 64324987412517) (lf 64324987412517)) (node (lf 130856783528134) (lf 7896107283534492270646) (lf 130856783528134) (lf 130856783528134)) (node (lf 9298240007368016167116) (lf 1153022668803866632) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118209782145159) (lf 3408255) (lf 8781713136357328388164) (lf 118209782145159)) (node (lf 12953526453) (lf 9298239956233342550032) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 1130533257969762312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 8560181039900245147660) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6509764625) (lf 112161125400606) (lf 1153052362329145452) (lf 6509764625)) (node (lf 1441187619047702584) (lf 1008901980485435422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353229) (lf 1130522264866586662) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 1153022669609173012) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 155653) (lf 141304358887615) (lf 8707745989688981749780) (lf 155653)) (node (lf 1351843) (lf 13086916638) (lf 1351843) (lf 1351843)) (node (lf 17248559289) (lf 864790088797028382) (lf 17248559289) (lf 17248559289)) (node (lf 8523604055) (lf 140754334040102) (lf 8523604055) (lf 8523604055))) (node (node (lf 40133852274697) (lf 3227943) (lf 7305658340891777351716) (lf 40133852274697)) (node (lf 15906349229) (lf 963882476215304259) (lf 15906349229) (lf 15906349229)) (node (lf 110514274869385) (lf 7896071249239915102252) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 1130538761970434152) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140973581) (lf 3473749) (lf 1153049059096592422) (lf 1140973581)) (node (lf 64325255864341) (lf 7379481334988652527632) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 8855401025763917086774) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 8707745983091911983112) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963870386017198214) (lf 684626310546522128) (lf 1153055658179723332) (lf 963870386017198214)) (node (lf 516157) (lf 810731499300306968) (lf 516157) (lf 516157)) (node (lf 48934106603545) (lf 140754333794312) (lf 48934106603545) (lf 48934106603545)) (node (lf 138554908639412) (lf 1071933684510752780) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 1597579) (lf 1157564759124345056) (lf 1153052356423565332) (lf 1597579)) (node (lf 1368103) (lf 864785697394393132) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 1135007169977434142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958095064) (lf 138001863278660) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 13490135177) (lf 3424565) (lf 9076626836764408348708) (lf 13490135177)) (node (lf 16040452267) (lf 1144031961552699459) (lf 16040452267) (lf 16040452267)) (node (lf 5167996939) (lf 8264952088618760306734) (lf 5167996939) (lf 5167996939)) (node (lf 16577781959) (lf 140753998405750) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570207763) (lf 3440993) (lf 1044936275599687736) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 9371756716550672252944) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7718215763) (lf 1008911876090396736) (lf 7718215763) (lf 7718215763)) (node (lf 17114718443) (lf 1098953083654373384) (lf 17114718443) (lf 17114718443))) (node (node (lf 48929945329673) (lf 1008913528579162128) (lf 9076843028238220197958) (lf 48929945329673)) (node (lf 1466523) (lf 7084333434206809341976) (lf 1466523) (lf 1466523)) (node (lf 123709622395033) (lf 1130538755796418572) (lf 123709622395033) (lf 123709622395033)) (node (lf 1144050111280234678) (lf 9076473702282449567758) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 828744800177422358) (lf 10000343173)) (node (lf 12416508041) (lf 1144014369366499382) (lf 12416508041) (lf 12416508041)) (node (lf 12027736550504384708614) (lf 1144024264971190302) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925351) (lf 1062958374113345606) (lf 1925351) (lf 1925351))) (node (node (lf 5167521805) (lf 3375425) (lf 1044925280483409956) (lf 5167521805)) (node (lf 16174669969) (lf 7895891089861657165840) (lf 16174669969) (lf 16174669969)) (node (lf 59929625501773) (lf 9371954891426951331886) (lf 59929625501773) (lf 59929625501773)) (node (lf 1080992019110461640) (lf 7969660047360073564168) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5704425477) (lf 3285391) (lf 1153052358839484472) (lf 5704425477)) (node (lf 101717107859607) (lf 9298023783451228373008) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 9298239987019668127816) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 6051198665889813790732) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 972861642219094152) (lf 864774695835664408) (lf 140753058463824) (lf 972861642219094152)) (node (lf 1024061) (lf 8265042148516679974936) (lf 1024061) (lf 1024061)) (node (lf 1810643) (lf 1130538756333289492) (lf 1810643) (lf 1810643)) (node (lf 1693418338057388088) (lf 1062927584633421838) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4764852231) (lf 3473693) (lf 1062931982679932950) (lf 4764852231)) (node (lf 15772000427) (lf 1080971125838446656) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 1080987063388209182) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 135248185573456) (lf 7315693637) (lf 7315693637))) (node (node (lf 17043571204103) (lf 3342663) (lf 1153049058962374692) (lf 17043571204103)) (node (lf 92487031301390908245950482) (lf 1134986279256309776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990904631520952460) (lf 1135006070466052148) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792233005) (lf 7305658325498614562824) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836371463) (lf 3187075) (lf 140750642348100) (lf 47830836371463)) (node (lf 3825655833) (lf 1008885487811330064) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 1130494775062216712) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 1153011673955860492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4362330137) (lf 94568939094046) (lf 1153055659521900632) (lf 4362330137)) (node (lf 4228243487) (lf 1008900880973791262) (lf 4228243487) (lf 4228243487)) (node (lf 6510321741) (lf 1130522264732368932) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719085) (lf 7231862348601457147924) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099197104318) (lf 1153030366190682132) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 123151745310750) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 963869282075574302) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 138001057972280) (lf 1843423) (lf 1843423))) (node (node (lf 9740205143286557491204) (lf 3375405) (lf 8781397866791225835556) (lf 9740205143286557491204)) (node (lf 25841409253391) (lf 1135019269370642508) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906181) (lf 9371810775139363586092) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927751) (lf 1130534364192292972) (lf 7449927751) (lf 7449927751))) (node (node (lf 5435957263) (lf 3408215) (lf 7305793459875714990136) (lf 5435957263)) (node (lf 99517816152213) (lf 8264925050528321617936) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395921) (lf 7896107289032050409536) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574767) (lf 1153029265873731592) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13745439023113) (lf 89619861585936) (lf 1062958370958999622) (lf 13745439023113)) (node (lf 417835) (lf 918817891967811608) (lf 417835) (lf 417835)) (node (lf 5973401625) (lf 1130494775330652172) (lf 5973401625) (lf 5973401625)) (node (lf 8523800663) (lf 8707836057283482812428) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1089541) (lf 1157563658807279808) (lf 7231862349700968775702) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1135001675037114412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878649893058) (lf 105558753935390) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 140752589652184) (lf 1062957274601717828) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 9597722763) (lf 3408183) (lf 7969876235535350530084) (lf 9597722763)) (node (lf 16040583343) (lf 1144046255204073539) (lf 16040583343) (lf 16040583343)) (node (lf 13758980235) (lf 7379562416274619760686) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 7969624018563054534664) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3162467) (lf 140749837041720) (lf 12013707411)) (node (lf 31339772796967) (lf 819734302656217104) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089988771729391762) (lf 8265105220901695832128) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17114718383) (lf 8707836055084459556872) (lf 17114718383) (lf 17114718383))) (node (node (lf 48932092846089) (lf 1134996725959720976) (lf 1153055658313941062) (lf 48932092846089)) (node (lf 2056347) (lf 7084360455804573614104) (lf 2056347) (lf 2056347)) (node (lf 119311374549144) (lf 1044920335231418382) (lf 119311374549144) (lf 119311374549144)) (node (lf 7986913385) (lf 7231862345302922264590) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11074117765) (lf 3260681) (lf 882787995705966614) (lf 11074117765)) (node (lf 1351817) (lf 918839882200670272) (lf 1351817) (lf 1351817)) (node (lf 14430036103) (lf 1080976068271767582) (lf 14430036103) (lf 14430036103)) (node (lf 1990891) (lf 1130538759688732742) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017446539126980612) (lf 3522881) (lf 1107975676206120996) (lf 81000834017446539126980612)) (node (lf 12953428113) (lf 9371630615761105649680) (lf 12953428113) (lf 12953428113)) (node (lf 100344827939109294114947140) (lf 9371765743541136310324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 6124994647185017716744) (lf 16040960235) (lf 16040960235))) (node (node (lf 83572884127876) (lf 3441009) (lf 891820483728162884) (lf 83572884127876)) (node (lf 135802505322663) (lf 7896107262643771342864) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 9298167931624653324364) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248952559) (lf 8707538819708075819020) (lf 17248952559) (lf 17248952559))) (node (node (lf 972878684850651272) (lf 900803493190197272) (lf 140753461166160) (lf 972878684850651272)) (node (lf 12685058221) (lf 8265060162915189489688) (lf 12685058221) (lf 12685058221)) (node (lf 1827027) (lf 1130522263792844822) (lf 1827027) (lf 1827027)) (node (lf 1007731) (lf 8707836058382994440206) (lf 1007731) (lf 1007731)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 9076770944255903072278) (lf 9597689991)) (node (lf 24741897609229) (lf 1135014321366990912) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745221) (lf 1144046255204073502) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 1130531064315183192) (lf 6778560549) (lf 6778560549))) (node (node (lf 81604190059559036492267526) (lf 3244363) (lf 828753596270444582) (lf 81604190059559036492267526)) (node (lf 12282388627) (lf 6715389541134645952528) (lf 12282388627) (lf 12282388627)) (node (lf 16040681671) (lf 7379562420672666271798) (lf 16040681671) (lf 16040681671)) (node (lf 132507057823949) (lf 7305739390291907379208) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 9002983993249698086980) (lf 84023517546404981246148614)) (node (lf 11511056563710617616408) (lf 8265105194513416765456) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 135804116164759) (lf 1130512367248523272) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389566565) (lf 828739302619283468) (lf 8389566565) (lf 8389566565))) (node (node (lf 6510092319) (lf 100066497314846) (lf 1153051262549065832) (lf 6510092319)) (node (lf 12953575599) (lf 810743593928343582) (lf 12953575599) (lf 12953575599)) (node (lf 8389369941) (lf 1130537657895387172) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131228) (lf 8560027921910960783380) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1335429) (lf 141304359002305) (lf 140747421122580) (lf 1335429)) (node (lf 10773348923200854310916) (lf 131954482479134) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663171) (lf 1144013269854748702) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 1130533261190987832) (lf 2089183) (lf 2089183))) (node (node (lf 13490004103) (lf 3359023) (lf 7231952429390097743908) (lf 13490004103)) (node (lf 61026049777679) (lf 131948912214083) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258756) (lf 1008900880974118956) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 6912794663) (lf 1130538762238869612) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435957257) (lf 3359067) (lf 8707746009480191049784) (lf 5435957257)) (node (lf 134702591025317) (lf 6715425569931664982032) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843385361) (lf 9371846814931498893376) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503521126143666995246) (lf 8707754990291166740488) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3825410071) (lf 783715955024183312) (lf 140750776565830) (lf 3825410071)) (node (lf 1548459) (lf 1080947480969068568) (lf 1548459) (lf 1548459)) (node (lf 5973385241) (lf 1130512367516958732) (lf 5973385241) (lf 5973385241)) (node (lf 140204310421719) (lf 9003074034455920082956) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 8560027923010472411158) (lf 4630585349)) (node (lf 15503646887) (lf 1008901984982138926) (lf 15503646887) (lf 15503646887)) (node (lf 1026932878448541828) (lf 1135012667535654942) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 827427) (lf 1130538759554515012) (lf 827427) (lf 827427))) (node (node (lf 13624270987) (lf 3178809) (lf 7969885242734605287460) (lf 13624270987)) (node (lf 1433773) (lf 6346364587667236257808) (lf 1433773) (lf 1433773)) (node (lf 1679437) (lf 8265006131814288850990) (lf 1679437) (lf 1679437)) (node (lf 7047258185) (lf 9002641686692668473352) (lf 7047258185) (lf 7047258185))) (node (node (lf 14161436819) (lf 3178857) (lf 9076770962947600744504) (lf 14161436819)) (node (lf 65424767508519) (lf 9297978747454954586128) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972254741) (lf 8855446067257749012544) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946257) (lf 9076842994153359736840) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094462601) (lf 89620398456856) (lf 1071975465952673872) (lf 101715094462601)) (node (lf 4362575917) (lf 7527136356769936703512) (lf 4362575917) (lf 4362575917)) (node (lf 761939) (lf 738675560972320788) (lf 761939) (lf 761939)) (node (lf 7986815033) (lf 8560027918612425900046) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13221798021) (lf 3162383) (lf 9076680872263355498518) (lf 13221798021)) (node (lf 1515657) (lf 107215269298240) (lf 1515657) (lf 1515657)) (node (lf 48933166964805) (lf 123151745450014) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 138003205521488) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 3227973) (lf 8781623046772594769956) (lf 112711552835717)) (node (lf 1974465) (lf 819734300642754576) (lf 1974465) (lf 1974465)) (node (lf 100344827939109294114897932) (lf 7896071253637961613364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 675614716265152520) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 98966248267908) (lf 3359091) (lf 9002902928456405270596) (lf 98966248267908)) (node (lf 9076653869361651925142) (lf 9371846788543219826704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 1135039055815114836) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248952553) (lf 6789140486433576091660) (lf 17248952553) (lf 17248952553))) (node (node (lf 4093812749) (lf 83568521404440) (lf 8707908156658962727000) (lf 4093812749)) (node (lf 1564735) (lf 783720896249823262) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 1130537656955863062) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 6051207677487115059220) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134610055) (lf 3178789) (lf 9076861016248450646038) (lf 10134610055)) (node (lf 11068532865973856059428) (lf 109956800512067) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933703852041) (lf 7084360466799689891884) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241445) (lf 1130538760896692312) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956875) (lf 3490125) (lf 8707745999584586399782) (lf 9731956875)) (node (lf 31339638579237) (lf 774698306382430224) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966907023) (lf 8855301946572114755638) (lf 14966907023) (lf 14966907023)) (node (lf 139104127590573) (lf 8707691939896383438856) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118207768879239) (lf 3539325) (lf 9003056050843736145988) (lf 118207768879239)) (node (lf 12953526455) (lf 8855446040869469945872) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571270) (lf 1044920334828765192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852433461) (lf 8560172032700990390284) (lf 7852433461) (lf 7852433461))) (node (node (lf 532497) (lf 107215269134366) (lf 1153055660595642472) (lf 532497)) (node (lf 17114325167) (lf 918829986595848222) (lf 17114325167) (lf 17114325167)) (node (lf 1024093) (lf 1130504672680280102) (lf 1024093) (lf 1024093)) (node (lf 2089087) (lf 828743700665794580) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335431) (lf 141304224686305) (lf 1153049057888632852) (lf 1335431)) (node (lf 12148056197) (lf 139648916504606) (lf 12148056197) (lf 12148056197)) (node (lf 42336097181701) (lf 100061195714590) (lf 42336097181701) (lf 42336097181701)) (node (lf 12986944728738600517712) (lf 140754334187576) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13490004101) (lf 3162419) (lf 8560118002699601379364) (lf 13490004101)) (node (lf 11142328850567594852366) (lf 139646433132611) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044953874296258696) (lf 9371954890327439704108) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257831) (lf 1130538762373087342) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731940489) (lf 3539291) (lf 8560181064089500958776) (lf 9731940489)) (node (lf 134702322458773) (lf 7896017190651223769104) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716465226405969936) (lf 8855355995265201438784) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194343) (lf 972852292208951304) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677893641) (lf 918841536031588368) (lf 9076770970644182138950) (lf 1677893641)) (node (lf 1564843) (lf 7379472332187444281368) (lf 1564843) (lf 1564843)) (node (lf 103971162662587912732344344) (lf 1062934733606715404) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140204310192311) (lf 1153056753933271052) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 1153011674626949142) (lf 2483200005)) (node (lf 15637733541) (lf 1080971125033140276) (lf 15637733541) (lf 15637733541)) (node (lf 12027736550504451858498) (lf 963880277192015902) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925349) (lf 138001997496390) (lf 1925349) (lf 1925349))) (node (node (lf 1140957195) (lf 3440955) (lf 9002902910864219226148) (lf 1140957195)) (node (lf 1433745) (lf 7084234350616960499728) (lf 1433745) (lf 1433745)) (node (lf 42336231399437) (lf 900815588623450158) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257865) (lf 6789068426640514777096) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801122323) (lf 3342697) (lf 1153049060304551992) (lf 46732801122323)) (node (lf 65424633159703) (lf 864770298930003984) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 9372026958916594040896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662171728) (lf 1153051256106614792) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 119307280490633) (lf 783709902542848024) (lf 1062977062656868432) (lf 119307280490633)) (node (lf 499765) (lf 8855301930079440338968) (lf 499765) (lf 499765)) (node (lf 680011) (lf 1130522263658627092) (lf 680011) (lf 680011)) (node (lf 7852466233) (lf 8707745986390446866446) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 2617319431) (lf 3277079) (lf 9076689879462610255894) (lf 2617319431)) (node (lf 1044936279761125512) (lf 1008911876090257472) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874311) (lf 1008923970718318622) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 138004547862608) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891648401546) (lf 3211591) (lf 8707908128071660404772) (lf 918828891648401546)) (node (lf 1466419) (lf 79170474590224) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 9371810779537410097204) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722662989) (lf 9076473698983914684424) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 47832447000599) (lf 3408249) (lf 1044942872669454404) (lf 47832447000599)) (node (lf 1515577) (lf 8855355968876922372112) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 9372081019704308629600) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896691) (lf 7969732107153134878732) (lf 16577896691) (lf 16577896691))) (node (node (lf 253977) (lf 1080971123154092056) (lf 9003074076237361938520) (lf 253977)) (node (lf 8523358271) (lf 900814488306286622) (lf 8523358271) (lf 8523358271)) (node (lf 1663131) (lf 828752501791981604) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675347516) (lf 9076473705580984451092) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13355901063) (lf 3309861) (lf 9076897045045469675542) (lf 13355901063)) (node (lf 15906218155) (lf 1135017065582231619) (lf 15906218155) (lf 15906218155)) (node (lf 99135754527523827993837576) (lf 9297969755648862617644) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547845) (lf 1130534363923857512) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 3342673) (lf 1062940778772955174) (lf 11745222791)) (node (lf 33538930286629) (lf 9297933711458680799248) (lf 33538930286629) (lf 33538930286629)) (node (lf 122059348295822) (lf 8265042165009354391606) (lf 122059348295822) (lf 122059348295822)) (node (lf 9298240007368016167084) (lf 7305793433487435923464) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 819738705199775878) (lf 3441023) (lf 9003074065242245660740) (lf 819738705199775878)) (node (lf 106115288703129) (lf 9372026932528314974224) (lf 106115288703129) (lf 106115288703129)) (node (lf 1777753) (lf 1130534357481406472) (lf 1777753) (lf 1777753)) (node (lf 138554908754148) (lf 1153030365653811212) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10625756967207314849808) (lf 112155286855710) (lf 9076897092324469669996) (lf 10625756967207314849808)) (node (lf 12953575609) (lf 1080959575597105182) (lf 12953575609) (lf 12953575609)) (node (lf 1826911) (lf 1130531060959739942) (lf 1826911) (lf 1826911)) (node (lf 14093884496544365527102) (lf 7305793440084505690132) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 155659) (lf 140204310388927) (lf 1153029266679037972) (lf 155659)) (node (lf 1368227) (lf 117658683621406) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 900818886352863262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6376054815) (lf 1130511270958104632) (lf 6376054815) (lf 6376054815))) (node (node (lf 9739988966106397196292) (lf 3260711) (lf 747687703466000420) (lf 9739988966106397196292)) (node (lf 15906218125) (lf 1080976068271767619) (lf 15906218125) (lf 15906218125)) (node (lf 128107668906183) (lf 8265006130714777223212) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274567) (lf 140753058881640) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361898509) (lf 3490133) (lf 9003074048749571244070) (lf 44531361898509)) (node (lf 33538661720085) (lf 7527055287578597376016) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843418185) (lf 9298167919530025418806) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 8781532959386884407304) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 734170311808974864) (lf 1153056757691367492) (lf 963870385950048390)) (node (lf 499763) (lf 819738698689265688) (lf 499763) (lf 499763)) (node (lf 6510288983) (lf 698136016963354636) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 1098955282677628940) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 1157564759124345024) (lf 1153055654958497812) (lf 1335443)) (node (lf 10846928735012479320070) (lf 918841537910636588) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115943859833552900) (lf 1144014369366392862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564942040) (lf 1130522266879852612) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7379382255801213173892) (lf 3506485) (lf 1153022670682914852) (lf 7379382255801213173892)) (node (lf 11745419407) (lf 1135030262339436640) (lf 11745419407) (lf 11745419407)) (node (lf 12175328511995280900106) (lf 7084369475098456277038) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577781927) (lf 140754334695542) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422740499) (lf 3473761) (lf 1062950674377605176) (lf 3422740499)) (node (lf 9002857884217955877012) (lf 7084369458605781860368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 1080969471202066496) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 1107960283043332104) (lf 16040943791) (lf 16040943791))) (node (node (lf 3825410057) (lf 1080943082922598416) (lf 1153049061244076102) (lf 3825410057)) (node (lf 2056371) (lf 7379481339386699038744) (lf 2056371) (lf 2056371)) (node (lf 123159866687688) (lf 1130504671069667342) (lf 123159866687688) (lf 123159866687688)) (node (lf 1112522164304265398) (lf 1153003977508569102) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 8781478923887937257494) (lf 11074084997)) (node (lf 15637880999) (lf 900825483422752832) (lf 15637880999) (lf 15637880999)) (node (lf 14430052551) (lf 112155823800350) (lf 14430052551) (lf 14430052551)) (node (lf 1990887) (lf 1130533262130511942) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 3408193) (lf 1062939679261327396) (lf 42334217707533)) (node (lf 1581229) (lf 8264825971336519286800) (lf 1581229) (lf 1581229)) (node (lf 51132727140365) (lf 8264961099116549947444) (lf 51132727140365) (lf 51132727140365)) (node (lf 1925227) (lf 8559955857719852957704) (lf 1925227) (lf 1925227))) (node (node (lf 5704687637) (lf 3342703) (lf 9076897063737167347768) (lf 5704687637)) (node (lf 135802102669479) (lf 9371810759746200797200) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 1080976068271833164) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194349) (lf 7231790286609372577804) (lf 16175194349) (lf 16175194349))) (node (node (lf 972878684850667668) (lf 878307490654584856) (lf 1099008059235991632) (lf 972878684850667668)) (node (lf 12953559221) (lf 8855337958876459368472) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 1130494776001740822) (lf 1810635) (lf 1810635)) (node (lf 1693417238545760312) (lf 1098956382189256718) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 2617434119) (lf 3490077) (lf 1107967979624726550) (lf 2617434119)) (node (lf 15771984011) (lf 1135012667535654947) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852101) (lf 1135030259721961502) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693605) (lf 138005219033168) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 3375433) (lf 9003074047650059616292) (lf 25840603766799)) (node (lf 12282405043) (lf 1143993478645268496) (lf 12282405043) (lf 12282405043)) (node (lf 1062962225558880396) (lf 8855446060660679245876) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110016824868412175078228012) (lf 747672310303211528) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 47832447049751) (lf 3219847) (lf 8560262135479863541828) (lf 47832447049751)) (node (lf 4362543157) (lf 1080943082922999824) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415255) (lf 1130504670667014152) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 747674509326467084) (lf 2007157) (lf 2007157))) (node (node (lf 6509813785) (lf 95668450738206) (lf 1153056759033544792) (lf 6509813785)) (node (lf 8523341871) (lf 1080958476085461022) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 1044925283906158628) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719069) (lf 7305649324896429572116) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 972858889278717972) (lf 1106053)) (node (lf 55528894341157) (lf 123158389325854) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 1008905279020367902) (lf 680003) (lf 680003)) (node (lf 17114603743) (lf 1130522266074546232) (lf 17114603743) (lf 17114603743))) (node (node (lf 9740205143287027277830) (lf 3391789) (lf 9002758795676143108132) (lf 9740205143287027277830)) (node (lf 61026049810471) (lf 1144026463994478659) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502109321) (lf 918828887621337132) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 1130537662727225452) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140957193) (lf 3424599) (lf 882806687403638840) (lf 1140957193)) (node (lf 134702322573477) (lf 8855220860888101011472) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418129) (lf 8265042170506912530496) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438324271) (lf 891787498379329544) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 31337759301653) (lf 79169333739536) (lf 1071965570347958342) (lf 31337759301653)) (node (lf 11585104751533025017898) (lf 83568521101336) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510288981) (lf 828747552983023628) (lf 6510288981) (lf 6510288981)) (node (lf 8523800631) (lf 9002983962463372509196) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 872488965) (lf 3162371) (lf 7305649325995941199894) (lf 872488965)) (node (lf 12282355879) (lf 1135014320024813612) (lf 12282355879) (lf 12282355879)) (node (lf 918844288368394372) (lf 963875879145439262) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843877) (lf 1130533261996294212) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3424567) (lf 8560172045895129923620) (lf 11476770955)) (node (lf 16040452239) (lf 1144052854756982908) (lf 16040452239) (lf 16040452239)) (node (lf 1925323) (lf 7527136368864564609070) (lf 1925323) (lf 1925323)) (node (lf 7584161895) (lf 8559919828922833928200) (lf 7584161895) (lf 7584161895))) (node (node (lf 14161191059) (lf 3195235) (lf 8560262128882793775160) (lf 14161191059)) (node (lf 31339772796951) (lf 7896026197850478526480) (lf 31339772796951) (lf 31339772796951)) (node (lf 48933972369477) (lf 8855401031261475225664) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372026984762366017710) (lf 1153040260990173192) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84122774184073) (lf 1144003925214478352) (lf 1153056757825585222) (lf 84122774184073)) (node (lf 9224227824150015983770) (lf 7379508360984463310872) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1008925627905540248) (lf 1130531059349127182) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986913369) (lf 7305649321597894688782) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 13221601413) (lf 3293449) (lf 7969876227838769135638) (lf 13221601413)) (node (lf 1908901) (lf 918841539252813888) (lf 1908901) (lf 1908901)) (node (lf 8486466154191170060422) (lf 1135019264605519902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 140750777180230) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787531) (lf 3547567) (lf 140748494864420) (lf 112709673787531)) (node (lf 16174817453) (lf 774698303697960976) (lf 16174817453) (lf 16174817453)) (node (lf 100344827885064449117683724) (lf 7379562419573154644020) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 6789077433839769534472) (lf 15906726059) (lf 15906726059))) (node (node (lf 98966248267922) (lf 3457393) (lf 7969885260326791331908) (lf 98966248267922)) (node (lf 135801968320663) (lf 8265042144118633463824) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 9372026965513663807564) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419347177) (lf 9076473701182937939980) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269907) (lf 900827138058944536) (lf 1108019656671526992) (lf 1269907)) (node (lf 16980091061) (lf 8855446045267516456984) (lf 16980091061) (lf 16980091061)) (node (lf 1827019) (lf 1044920335768289302) (lf 1827019) (lf 1827019)) (node (lf 1007723) (lf 9076861011850404134926) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 8707908120375079010326) (lf 10134560903)) (node (lf 33538124849165) (lf 1144019866924638272) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933166948361) (lf 1144052852273938462) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 1062968269717995608) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961376916589078724614) (lf 3391821) (lf 1153022670817132582) (lf 9961376916589078724614)) (node (lf 16308953267) (lf 7084324422609508073488) (lf 16308953267) (lf 16308953267)) (node (lf 13624729743) (lf 7527136373262611120182) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091597) (lf 828737103596027912) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615582834835) (lf 3441021) (lf 9076770969544670511172) (lf 100615582834835)) (node (lf 106115288719541) (lf 8855401004873196158992) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 85221278613512) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566549) (lf 8707691942095406694412) (lf 8389566549) (lf 8389566549))) (node (node (lf 204817) (lf 105557411520542) (lf 9076870068527682142312) (lf 204817)) (node (lf 17114341567) (lf 819750793317302302) (lf 17114341567) (lf 17114341567)) (node (lf 761941) (lf 1107975678689460260) (lf 761941) (lf 761941)) (node (lf 9445872513900345000124) (lf 8781388850795878055956) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1597573) (lf 141304358904033) (lf 8560262109091584475156) (lf 1597573)) (node (lf 10773348927598900822020) (lf 138549404860446) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728707) (lf 864791188308672542) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 1130534360702631992) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432581) (lf 3408175) (lf 7305739405685070168100) (lf 84122371432581)) (node (lf 11142112669538808283150) (lf 131954482479188) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 972888033719779464) (lf 1080958476085788716) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040927463) (lf 140753327317100) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724190736521) (lf 3391835) (lf 1153029269094957112) (lf 79724190736521)) (node (lf 134702591025301) (lf 7084360451406527102992) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192721) (lf 918839882737614912) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584177088541540398) (lf 9002902895471056437256) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 31337759301641) (lf 810737552788455440) (lf 8560262136579375169606) (lf 31337759301641)) (node (lf 1548443) (lf 1134990677302820888) (lf 1548443) (lf 1548443)) (node (lf 6510288969) (lf 85221547048972) (lf 6510288969) (lf 6510288969)) (node (lf 140204310421687) (lf 9076861010750892507148) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 8707601875600417259542) (lf 1409392645)) (node (lf 15503515783) (lf 918833290969448500) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 1144019866924613662) (lf 1630279) (lf 1630279)) (node (lf 843843) (lf 140750642962500) (lf 843843) (lf 843843))) (node (node (lf 13624500363) (lf 3277113) (lf 8560181053094384680996) (lf 13624500363)) (node (lf 12953444525) (lf 6420151563962208682000) (lf 12953444525) (lf 12953444525)) (node (lf 44535388921925) (lf 8855301942174068244526) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161865) (lf 1152998479547695112) (lf 7584161865) (lf 7584161865))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 1153040264211398712) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 9371765723749927010320) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 9298167925027583557696) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 1153049057083326472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119307280507017) (lf 83567380250648) (lf 1098997064119550032) (lf 119307280507017)) (node (lf 532541) (lf 864774696976515096) (lf 532541) (lf 532541)) (node (lf 761931) (lf 1130494775867523092) (lf 761931) (lf 761931)) (node (lf 7986683961) (lf 9076536752677232869390) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1105927) (lf 3244303) (lf 1153029266813255702) (lf 1105927)) (node (lf 1908921) (lf 963875879145463872) (lf 1908921) (lf 1908921)) (node (lf 57729259987013) (lf 131948912214046) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 127553751547984) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774698310208405636) (lf 3293509) (lf 9002983975657512042532) (lf 774698310208405636)) (node (lf 1974417) (lf 864770297587548176) (lf 1974417) (lf 1974417)) (node (lf 130305886871749) (lf 8265006135112823734324) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 8559964864919107715080) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3506547) (lf 9076689904751377694788) (lf 1237015)) (node (lf 9076626847213796245654) (lf 918813494458548240) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 9372026971011221946454) (lf 119311441748167) (lf 119311441748167)) (node (lf 1990771) (lf 7231862344203410636812) (lf 1990771) (lf 1990771))) (node (node (lf 1279072875734794252) (lf 107212584943640) (lf 9003056061838852423768) (lf 1279072875734794252)) (node (lf 4362592311) (lf 810742494416699422) (lf 4362592311) (lf 4362592311)) (node (lf 2056403) (lf 1107970730551590934) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 6789077440436839301140) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 1153051257046138902) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 963880277192015939) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874249) (lf 7527082324569524437036) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 140754334449752) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956871) (lf 3178833) (lf 891803991053746214) (lf 9731956871)) (node (lf 64325255864371) (lf 7895981161854204739600) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040648847) (lf 9298023804341949300790) (lf 16040648847) (lf 16040648847)) (node (lf 130307497500845) (lf 8781478916191355863048) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782161559) (lf 3359103) (lf 9076843027138708570180) (lf 118209782161559)) (node (lf 106115288719513) (lf 9298167898639304491024) (lf 106115288719513) (lf 106115288719513)) (node (lf 8191327264458147414166) (lf 1130531058946473992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329169461) (lf 8707745985290935238668) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 794641) (lf 109955994902558) (lf 1153056760107286632) (lf 794641)) (node (lf 1144019871287656622) (lf 95663149137950) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101305037) (lf 1130511269750145062) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529118) (lf 7969822183543728963604) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1597575) (lf 141304224686273) (lf 9003074038853966594068) (lf 1597575)) (node (lf 15369412773) (lf 139646432993310) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 963870381587218462) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490649) (lf 891820488761327684) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 10268844169) (lf 3195187) (lf 8707691955289546227748) (lf 10268844169)) (node (lf 11142328850567594819598) (lf 1080981565829988419) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044953874296242312) (lf 9372026947921477763116) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16577847527) (lf 140754334629998) (lf 16577847527) (lf 16577847527))) (node (node (lf 79724123619464) (lf 3318163) (lf 9076689898154307928120) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 8264952072126085890064) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716473473078755344) (lf 9298077853035035983936) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 17114734831) (lf 1044909887320621064) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410069) (lf 1008885487810928656) (lf 1153040265150922822) (lf 3825410069)) (node (lf 1564827) (lf 774702704428941336) (lf 1564827) (lf 1564827)) (node (lf 123709622509769) (lf 1130533258238197772) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805189939383) (lf 6051198666989325418510) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 7305658333195195957270) (lf 4630683653)) (node (lf 1515687) (lf 1135006070465912884) (lf 1515687) (lf 1515687)) (node (lf 12027664485213765386246) (lf 1008916274136809502) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990885) (lf 1130522267014070342) (lf 1990885) (lf 1990885))) (node (node (lf 42332338626571) (lf 3473723) (lf 9076689887159191650340) (lf 42332338626571)) (node (lf 1974447) (lf 7379382255796850196496) (lf 1974447) (lf 1974447)) (node (lf 59928551710733) (lf 8855337970971087274030) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145189) (lf 7231790284410349322248) (lf 16175145189) (lf 16175145189))) (node (node (lf 3556974613) (lf 3359083) (lf 9003074058645175894072) (lf 3556974613)) (node (lf 93696104730989123407855654) (lf 7896071233846752313360) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974708232082422267924) (lf 9372081002112122585152) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1657386792662138960) (lf 1153055654153191432) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 119309428007061) (lf 810731500307120152) (lf 1071984262045827152) (lf 119309428007061)) (node (lf 8389107765) (lf 9298023787849274884120) (lf 8389107765) (lf 8389107765)) (node (lf 1007699) (lf 1044920335634071572) (lf 1007699) (lf 1007699)) (node (lf 7047159865) (lf 891790796914212878) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 1153030366324899862) (lf 4764803079)) (node (lf 3154485291) (lf 1008913531800387648) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 1080981565829988382) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 134150821412944) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891447050372) (lf 3227975) (lf 8781695104366632828964) (lf 918828891447050372)) (node (lf 3691421747) (lf 963849490866094096) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 8265042163909842763828) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 1153003977105915912) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 30238650327059) (lf 3424633) (lf 1062957271447371844) (lf 30238650327059)) (node (lf 35737953558581) (lf 9298077826646756917264) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653084887) (lf 9372081028500401651824) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443662547) (lf 8560027917512914272268) (lf 16443662547) (lf 16443662547))) (node (node (lf 253969) (lf 1134990677303123992) (lf 9076861052532334362712) (lf 253969)) (node (lf 4228309039) (lf 918828887084204062) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956932425629850) (lf 1130504672546062372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675216444) (lf 1153003977911222292) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 1153056754604359702) (lf 13356032135)) (node (lf 11611185293) (lf 1144024267454660680) (lf 11611185293) (lf 11611185293)) (node (lf 99135754527527676485861384) (lf 7379562415175108132908) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 1099005862830047336) (lf 16443547813) (lf 16443547813))) (node (node (lf 783705509597364358) (lf 3375445) (lf 1098969576328790054) (lf 783705509597364358)) (node (lf 64325524332597) (lf 9371720687753653223440) (lf 64325524332597) (lf 64325524332597)) (node (lf 130855441318030) (lf 1080963973643927606) (lf 130855441318030) (lf 130855441318030)) (node (lf 8855504637150434525356) (lf 882780299124572168) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963853893275631750) (lf 3473791) (lf 9076861041537218084932) (lf 963853893275631750)) (node (lf 12416622745) (lf 9372080975723843518480) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 1130537656016338952) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980596) (lf 972854491232206860) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 303139) (lf 112163272884254) (lf 1153055660864077932) (lf 303139)) (node (lf 17248559295) (lf 1135002771930857502) (lf 17248559295) (lf 17248559295)) (node (lf 6510338135) (lf 1062940781927301158) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 882786896194338836) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))))
set_option maxRecDepth 524288 in
private def p37832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12421a52e185ce0eba75cc10d1d7144be3d887af225d4b7e029814ca5bb08040c9833d010e4b6e11592b3a446211a956c1330ab614b26f7c45f1b31379e30684fc9bbb211c41888db08812c8e6ee8b230ede2c6a6eec7710eea2da26dfc08b1b7721dc6dac9671091366618a8d99011523de96588f69b57102c220808b1b47236c6ccc965108d363e29c897792ee25e447f4d8b88ee11746b64d898a72361e4b7890392c2240a6b1cc5703be2d9a4afc72d01fe13f24a6c411091e20f60248432906b2d0c28fc1e115c5136e32b87d50ec6177a18ac40b0402220446d822b0f22110a10cc7450cee1f9437d86fd096a09ac26d84e10a3e36643e9880310024ab40e8883d0d6e1acc4af86170f0a0bcc10c8d97129a0c546c581ff042621dc41a88f90a36040408681151b0e36246b142198d6e363c3da828103a208640808113020a043c6d58d6f1b130abc03680fe843309ac10c883511f2146c6c44d8f8d6e09ac73181130502086441a88f90a35257e33b87450fca4b6c37e494d9b461ed46c7483d89ba1f9433b87850fca19dc3a286d7107a0b1c41686250efa191c97182811bcd20f61e683a5039e1c1c106873b129a20f44af92db08221d9c312857d0f8e0d7418f8053086616940a64d99904e4b7c412451f8cee1d143f286fb09b6137427084110dfa09ac25a92dd0c2e4b7c41387d3100620049568625039e07443c2877d0c8e195414092e3256604046da8d991bce395c01c851f11f220d442980cd03a602ac6df8dad00a603dc0154db5843220d447c851f1b2e398c3da8d899c160c5c0e98dba84330bcc43b8db51b46362c3da81ff0cc2363c10c8317007a36226dac87705e64b846f787b51bba0c5c0e98db4a5c307fc01c866104314ace1d2839725c24aca971c48d0d894b86208837f0b4a0c7c961c05308654ace96192b2a5bf206c3be8647056e1cba96ec7e50e8a4b6e163882ca5932dd495ec1df18c9136e33b87450fca1bec37e84db0fa6201495e92c9050a09f41d792d98ec21df296bc97911714b561ec83faa5a725bc3e192d1907a257a967c3b90fb94b3620484229e8f00e40208f46887b102c21e52cb92ca236a964c5cb0bba1392963cd11188207945e352c583fe0852961c1f503de2ef23eec7c90fb94b0603780a69faf06740c981a71fad4afe55981e115794af633b87450fca4aee14386fc8fb71f243ed52b780ee4ada95cc7c9077e1f72959cac91686079457144dba5661d1433b87e50dfa1bec41286212572136a95bc07f09f9136e3f28745104a188430f92790cee136c3be875f8faa1d7a959c7450cee1f9437d92b7104a17dc95952b78cee1d143f286fb0dfa4adc2e592b98bba0a1c27252b78e8a19dc3f286fd050e20143e986770e8a1f9437d86fd255e1d8493b85f7105a0f2413e83aea56b102432f846908454abe3f286770ef94ab63f286770e8a135c26e92af2566200c95652b3904a4ac63068624a55f1f943a292af0c3e200c41252af8cee135c26e92ad8efa1d7e3af85dea5570c04330803d042d0386095814c81bb037400880e0a5531f4c309879d10154a9e3e5878d0fed1fc61e186e50fc116de3e983ef0c1e206c405869f079617e43f886cd253d135630792a6899f133c2db84d4a42f17c436f9216a54f1f4c40d92a587de2032951d26110dd4a862fd87f0a53f1f443f787f10eba055633b8656829f053c0098154a53b014c217529b801a20d44195299a41e248294bc3f5101d4a56339842ca527198410a529186aa0b9c0a9528f8ac6113a158c0b3056203fa946c6a50eba0d243d3528b85de0eba944c2e706a54a1e0298150a50b4a1489191250f6644aa942d28523621edc8e152858f7e1ed48dc52838256060a407c7d3101d22de4a288b6a50310441028055005549fe33c84dd086949f634080550861235e48f88d6a4f7259c43b487f8eba1e9a41dc83b10fd02e60e880b89227251448952798bee49de25484e4a4eb00840c352738c9a1dfa938c72d0a0149be3e986150e5a2032936c2070d5208e24a0c959128149ae3ae877c915317dc2724843908622a2934c5f9079e499e3e887f0a4cb259c469490b92f2242a447c96d111d498e9098922922324ac4885261907a243a92fc8d312ce24da92ec771077e1f7a92dc6cd0df949664a7873ca4af22944b0896ea4ab1a6436252538c761e8a928c69f0f45253e4bb8979129120fe41f894ea46f0f0491b524fa41e25a2926c97b242649125aacb5503be3112922c3bd2489492e104820b075d492625685dea48f1f441e886f90fe548a63e49228908b21144558340a48b1f242fa87710fbd21864b68860a48748cc1fd48a392da228a920c415082e177a91fc5830a4614f291ec5230aa548ee90a8740a4731b8413b52378bea1b843f052358f920d9c3b883fb0fba48ce90988c6a46314b42ef522f83ea078456c522d85be0d02915c379039548a62fa87dea44f19f4219522590ea488e4b28880a443260c1fd88cd90862332496c831125a18e290dd21b0ff9487e1bc809302e6072a90ec29d243725fc44cc951113122564bc8894a433087412e52178e7a1f8490ac94b242725b44b5486b92f221aa908c98110e324ac438520f92f225da906c39306a5219e4bb8979118921064208866a41702940e652098956138a903c6d50752177a902c4af09f5) (ReplayFast.packedGroup 6 0x1a3c864874910021b1422387a09b6b1a6c209844f0f4e120c3ae90ab0f12432a3d4cdb511a51e2601a93828e2700d49c190cb0ce21ea2004c69b0826121c22785650ac640c4866805b27822124428884f108e259c461891f12ca24bc4a3888910b60024843868b84021a4c19e822a80131a6c2098487089e158c86685652062002419b800a80131a6c2098487089e158c866856520621514004800b848e4262004c05b032e1ec40b690cb219e002c00486710d8a1cc43a490c90d921a2c38987890c714ce686290b326724f2486253cda77e36aa9ddc05327754f2e100869504554f2602f93bf0116214446188e50486478c84353c78486421a9e2d0c92787200486753c181164efe01680352156104433993bb891a10ca96dc201032e0ccc96d808ea67342cc861933921324eec1239086a777430c9dd90b2a673017c20581ad0f6e1ef404790cf219a432c428884f0d321d74461891f11ca22249de9087277e0d3c99c9030a77f102c3d393030a8a43243468442a77b102c10086950456110c19585450f4d4eee02f81a927694e3e85990c300be433434888db12ca211c9c753b990021a54100840b26061e9432685450e5e110c14593b791c64e9c11453b5811e4e864289365918623948f153398a9210fa348c40b0d22151c221531da6724c749b28ee100e642cc23093b4a6cb04242328fb100f242ca98ed33900ae4e84770807300de01c403690b32062421c98e8fb126ca4ed686193b3a6f2432c3dd93aaa743431c02b81091f6201dc03c8075210e4c74859903125da259449a86b90e621ccc86490cf27024e829b2c2010816152422188e3123e222449d82290d720a543989364a763003c00f9226a6cb43249d090cea673431c02b90ab26723b8401a847102123ec403b807900ea421c98e90b320624e8c0c9936485071a240cc808d219e214442788c3123e24f444486b90e621ccc9d090c884f70a0c13d83aea75f21fc86553ada4ca237299cc05700e601bc038806d263a40c48438fb1267200140ec934d2757095484c5381a702222a9a6c201032a0ccc0b4934d04554ce68558073216601c4843806f20624c74863805726714ea63d287a70d3e13529d3c91f11114e962e784e2906320c4468533988ae4ce49d1c20108ae102435c87310e66432486793a11106222c4b388c3125e234c472842308864d9c36c8545219a18e434f88010eae1e829d0c20104564dc4114832b219a0a2c9cfc69f10024e76981939b8c9a1cba9ccc28701b612d427090ab006a108a9cbc00f0032196c9cb5395850e4e529cbd0c70cbe0a1c855939589c2036a979c07b210e01f4859869500de3b8423180751f62015c0d4810925e515862b0855b0bbd4e4e9658934a72300d4855848d21861144155938f8352023a155c10100623fa40958035215610449b6802d1bc637840848fb1015a00ac1058209271a0ebc1559318a71b0a0c998538b84021a2431c53898fca4e1e37e93858c9a1df29c1c4090cd214cc212538191862394220537f8816238421f483d8826121441e537d8eba19f432b537b8a6a10929b4c40900d2115c2a6936726d205b29bcc67d12994dde2089226a6eb016c0b6800501194dce0c9808ca6e30cf49a9536f8f7e1ee484c831721954db6019802f1eb54dae205844302d64da619488e0a6cf1a442a68442a6cb24ec0469363923e213a1acc6a500e6113a1abc35707360d629b0c043022e4c52955c1ff25554d4e1009352a6bf22149aec95910ad4d6e329864726b315942275357801e05fa9aac20104524acc04653538d12019c11553518402048c0c7833304564d3e0b6934d910e0ca64a2885c864b0ca41c98324a69718442238574a693182c31253478c1a18a29a2c6150e3e2022937c3f524dd1e163c28cdb078631d23c2c3b907660ed463e41858b92170c1f9880a8303061400d81808f0312a427e47058f0a18fc3c047018e0a18f438053438bf2207431453418f9217c406387f10dca4cfe13b933d92e222464a88890a6771dc43ba8d28816b140c27d80b501fd25ae3b887dd12d625c44b689511296224439e811304ed4ce649a896511b6478a99bc25f05394cd63408222a6671b343975331815a035a997c75d0efd4cb698092b0a657143c0638f82a6530fc41a85327825605fa992c63b0c7a1cba90dc29d0f96486a991c8c3127921de100844111ba238c4b3891f10ee222410b836104554c8633c925aa63f20c449a531ba63647048d887bd22494c76343868921ed08560ff803904e2085298dd31b236e1eec891531b8f7e1ee48945319815a03fa98bc6110bbd4c5605680da8f531d743c147a58f4a191c3d452d7871e4b5c4b45313840e08e63538238a62317dc958530f83de077c5ca530b8b864c2a986c60d0c4a4c2e2e384faa60310442fb84348c5b07dc980462b8c5a170c3155309930623061c788cf11814c1e1a0930592fa22be4b088aea6071a7c40087a2a60307bc0ef8b92a5ff1e8c3d0834f0aed4bf61f6872ea5f707d40f781df17114be605680d8a5ef074406c42638412098c01552f59566078c56352f38882368c0474dab80be36aa978c33504554bbe423883190624bb646d8440a5d7007432b51e38d2a11062058440a28f10442165135a28e1eec3dc9134a28f451c3df91e2a5d3174c27e52e7881601ac22152e58822)) (q (ReplayFast.packedGroup 6 0x42649df806b08a21b1416b82bf0e961d4486490c70d92198c04393190d21198e34a806b0402102c424884f12ce247c49788890e264f2c866832b0ace1e9c3ab875d0c72198c86540bda18a002422c90ab0ce6104484c93bf00d60804205845127fa065c441888112ce25944198847010e10cc9dd804f1fd23d6c09180bd00194d9e40b92f38c1e18a245cc00702d1216e12190c48cd325e445c838e811321744a2884c80134314004808904ae01f4039807f1dc2015c03c8fb1210e42648188197066619a4349868f219a43243a5885b218636d48558035011a21244278967123e234c44493832196433c338875d279136d634d8db490b71a6c24385630d8a18fc9e187a08cd3042496d443f929a42aa044d0c501120022118c75d0f4105ae86493c30f49022612b8259213242cc02b8ee1276a02248618243210e05ac81892f3218505ae2a493d88113426402b808900f6421c9df81a7274102269df909900ae40c40b58089210d05ae0cb93fe811342648188197277e015c007801b00ee3ec40848089029a1a74205805710922144423896711862594469883311ca216c9b390cd02d6123485582310a8a19a2118c85111862394205843e82d73fa409180771f621a7402b89c9060a00343ae823304621e9c5d3854501d205aa9dad0b300ae4f1c03d8075210e3b847d8818902124ed29ecc40b27b119a67f49401219619a429b8424a80319c43ae87830efa1e9c17383cf063d4f1e9e390b2a7ff023495993fca78f4f1c0e553d98d2a4f649fe53c7a0620624770909900ae4efc046884f123e22249e393fd86664f2a9fdc1bd27f30114053536580d64d949e553f7832a2ec29fac06b0e264d969b2888a860b3fa484c90cb064a0c145d7400980124fce770825921894fc60c58fe8a7d314d456153e3882210ca9ecd38f08854f569ee90c6a5e3234c4b3806b25e14f4e98c8fb08adf259442d4009a18a15bc00453d1866608aa947c411009e4a3a9e7c567069206029d0d3a101194f3625485008e27080438953c1862e053a3f5c5450f4915be2b7805d278d1a460878f5a8adf1a4485993c10ade433412190870d2608049e69031277a430c0d487eb01194f363498201067a08ac4408965108e4dca9dec69b08264ef29e0c41327a14ef62439358a74f1924325802aa723102c19e936727964e3e9d388e2a51f1384218456f8486421c34890b30ade4a3c9ea456f88261a646f18de1005a00d49b690ab0ce6120c22784310ad215bc9bfc4df09b2177a947c2a3218601740d693cf011936d633993e89b3302340188fe88d23090c843805d04ae42649d08691218606b404680051b320aac8184d99835a0174199854902da21744a2937e8d23090c843805d2742095c84c93bf034e0232151c4130d32121c947400b8d1a1102004d0c50016002213ec2a304fa02cc13446358bf24ac2005c6350c5e366400590cd0d22421c02e93d30fd7213c48f888927e51a4600590cd0cb21a446cc938f27e2430a005c62f0cb21a446cc938f218618d4005908700ba4f4c424884f12ce247c469888904560cac12b8db5213215cc96d90308017002c32c86911b324e3c86181ad011e4f64424896711a6081c32c86911b324e3c861869b0826378c6f086c5090642ac33490cb0eba195c36686cf0fd64e449368db50f4615bc1fa93dd10194e461a5834d075d1fae32c87eb0ef94e3e34d848727c5366631790b31b321a649e6938e9b3342cc9c88d99271d4e4685986911b32430c9de90ab0822017c32c93c1011e022c0cc802d26da40c4270939108614f0631792eea77b017c01a866901164ef48654d998c5e4f32348c6590c6a18bc86386630cca432c85584110d221a6c241844f1b32430c9e090cd27ea01749f89086a7eb4f4c427891f11124fc484393f384560cd49ea53f1848e1edc84c53c18d361044241844f0ae640c402d8243210e4b6c9ea4d998a8a120c20893bb0aca158c21992951fd240c4866804f0952016c9e0818d024613a442385fb0bee259438285b110b60dfc0b6833721311a4631790b300be1a4434e8699210e43349c793bf1b311a4602f90c70cca42ac33190cb0cb218cc31793f121864f5c42888c311ca1a4486693bd8eba4ef29ebc1a9011d4ef6319862f10a2213c461891f11ca222422193bd0a8a15249eb9086a7e3017c20893bf091a4b8c0458433252a214402788c311ca110c2a285a70bee13a42e787550c514fbe4b3892f0c714fb67f493eb862e1e0a9f3c755219d4f9618b9339833a3fa2978c8dd23c5024601080de80134314004933901224f52941c20100ba1c4e34992f081234a0c86187130f6e4332047c08f00020242389d28321861a6c33793e7210e01749e9884912ce234c9f290990e2642ac24187510d894fa624186c4a7cf002c94190c327cb19bc3de90cf27ba432a941c69b090e19bc9f141b183624a0a9f1d3d90d894eee20893baa7c31a546d553dfa70a1bea9eec75d27b71f943be53d98e9e433a9ebc7a7069e40c2004d0c5218e4ce4121908700124f5612b90988e27102438953d38826022c9e8c02d006a42ac241867308651c4e01a8425270614d438990cb062e3fa2004c009218601740d6808f279f21244b388d3109e247c444805d0f6e1ef486790cd21961d7433893c906560ccc6da857320614f26100869b0456) (q (ReplayFast.packedGroup 6 0x3b8411c831700ba4ce218bc34d0b5640c411c8ee100120c5c86687ad21964efc0dc93c0862f0d3400285ab206201f411c8ee10d4a0d249768316869b00142d5903100fa08e40dc8ee100122124428884f069a259c461891f210e24bc469893d11120804344822b065606c40c18fe9002600c46cc90cd082600243c587ad219e432c21190ab0902489a211c0090812197c21186390d7212d436387310db2431c33b93b49b3301f40d88fe900121a9442d887f0902432c855865d102314dc3abc409084916ae3ab90cd1dc208e42d580090f5a432c0c9808d062e00c4323863b27d91d5e77085ab000a1a940c983168b57001420980091092214442789671186247c497893d11120d3484382010d124dc41149353219a0cac352887f0f4a1e9c86587570cba1ae49e190c9052a1c247d8938b00f210249ec844e869b08fc11cc00921324f54770823900ba016c02c908720623ec415388108473001435282391dc2069c18bc00508263b84004808f011a040401a803126da42ac7f48481253a113c2709397263908e677080090472017402d8059210e40c47d882a710224f5211cc0050012213c48f888904724f54352800906964e24195834f2192421c3428315840208aa11cc005047240c2155c2010d124f4211cc84f123e222442888c3127a104c00487bb0f6a432c86690cf0d4a1d741a59389065643249a98685210e01fc22784812156197c35c8733255e431a002cee12166017c11c80090d0e102c18a85450886236c4b28847062e238c48f888911ba259c46980050ace0aac86687ad2196433c202823f210e0804115832b27ca0e0a002d0311dc242cc02f823900121a1c20583150a8a110c471891f111208fc84382010452064c002427d8d9e09f2002c28b00121a1c2058ee100be110c46d8965108e23744b388d3011e0234080802d000a4db49b5834d01ce4f4a18bc189037e366218ad0b304724e3481881b90b564334770805f00121a1c35687ad219608fc843831512ca211c46882ab033a3fa418b812b0b5a4a1c24c538d8b56433485982391dc2017c9c89339847e421a2d5d0b30b564e8411c52ed83624ce2005c20100160a549db45aba16640c47708193280a08e4770805f00121a1c2058de3011e0234080802d006a00c49b690ab1fd206fc9e485ab2196197486784050c4204247d892ed271a02b44b288d1126a4e6435c90c70fe61cc4399882710024322155cee100be102c155808f011a003c1a6936ca71300243dd90cb219e1d7413dc8010f4108e684c8ee100be0024343840b0d5a097413d85450886236c4b28847047240c403d940884730024343840b1dc2017c22188e1128a217446d8965108e238c48f893b11ba259c4698207032e023c0469375005a00d49b6832b066e42ac1a690cd04720afc15a82a90f7643249e290cb219e1ccc33e9389218d09ee00486ad04ba4264770805f04f601eca0188c310a250260d382aaa75f040c04542ab80be0aaa408c07b040e0d3c11c427b80121ab412e90991dc2017c8188197280a023c046803526da42ac9ea86a704f60d2a1a6c1011dc2002400c939727324c721a5c0090f764eba13dc6a70202378c6f0822f069a0d2c13d80090f76432c867875d0cfa1e843be881510220b6aa03c67727b95016770805f10a2230ca01c8e5001250063438440a7e7014c01546318c621ae20c8d3f30011022602d81a5011206420d2c031034a023207dc0fb00550aae04782ab01194ffe2a48442a7e71efc84c52318bee113c00d84a90c1a48c29f5c7bb21954f9e2a7890f8b82243c4b08918a7b3120485553d58f6a43329e7c7ad21994f263ae93c78cfa4faa9e2c0090d721eec32c865b21964f5486753bf9fd200c49dec19d01194eee2b28180a76b1f9437d532390a24c8c35c442d8012378c6f087ad219e432c310867d0bbe12a421652978e5a4a5a9a8c1bf0b590646091819102d900269da8008a18b01f49de44f589ea177a42dc41300fa15cc22740bd80ce4d42004d0c504b2216c8438ee100ba02f486293bb00fa01e48188fb1277e19cc855803500124334349810925b9002600490c50ce642ac23790c30cde431c31f90992062216c84383331f62017405e869b0ac61e843fa93c50e33080434782950d9208ac4198718a77f426477080bd277601f4818885b210e0ccc03c8fb100ba0804862869b0012114436287310e961d4486490c70d1e0a54364894704554eee84c8ee1218a02f400493bb21961ec486682a3218611bc85593e71b694eee05e800908a2431434d867127ce1b1205ed3f3017a00248598459215643142288673003e003c21945038952177a27fc4ff0b9e140a05ed3b5017921564b28854a76b095c862494392b2250a9a7c05f031a048c9a753a183724f3a9a7c33d0a9a4d3c9e540bda166002486280bd2186118c9d040bda18a02f49d0c2591dc102f6859885b210e01ac84c800908a2431422c93bf215619cc3488fe9017a068c7d893a10d8a1a648668713110225944238109010d4e8634a806b04021cc43a587512192431c14a86c90452251e38a88339116230c4a346918ce64eea05ed0b310b6421c862800908b242ac3399099277e01ac2288fe9034602f434c90cd0e2622044b28847010e1a44331c411009e10ca05ed0b310b6421c05e9031218a002422c90ab0ce6) (ReplayFast.packedGroup 6 0x23d2428c8c310a120e648f883891c7247c47148f392a223ca475c95111d504a64b08128914b2584452489f92da227a42cc96d10b123be4b688ee922b25e448a46cb92f21b2a45ec979117922ae4bc88aa894f256425348fb92b223ea172c96705c9214e4b38852906f259441b482f92ca20ba3adc9570eb524564aa875a8d9724fc3654639926618e2476c9310c71170648e85c0917f24642e048bd922a170245dc91b0b81227e48b85c0894f23b4253438f917a0e3a44ec8bf071d216645d838e85cb227c1724837913a0b92094c8590251003641b800c905f20bc0064839907200327a3c7e50cee4e1a770c07d26b5378e03593ca86b3104c1ac4667840a4cd210ac6670429105e20b92ac9bc31f4c9a24ddd80d6478a6ccc03d1e8d25163e892a0927b104494e492f8fa64a92480c41124fd236e2089294856301dc1584137839e04da3b2c7d50ec909a6104826890131f4c404480b8fa6202a406c7d31019088e1028222885f10442174435882210d236ac7d70da91fbe3e887ee8fdb1f443f6444f8826113a178c20b05e114b620b852c8fe71f443f948d3878a48a2218c4110861220630a929690b71a9442d427d841209f2219c3f325510e7603f926c8693104493e422b8bf6491a0c8c06500d63ea20b6c3a3073a0d4a002c005216608ac0358433210d002642a88d0800b00140c883490012430c0db816c8693001424490c30013064400487bf0f661ee484c90cd219615cc946424586220eba0c8c245213200148188009069201a40c890b28b57171c2804349845600141229099001206460c88881218506460c88245800a09142d583489117046c07f4349801242641a49031210e4264004806704560014440c30527a9109601f84248a07008406b43058912104c2b183588457001400490b304560c142308457218642ac9bc90cb0f761eb484c93a121990c16182850290bb1b3437d4305860a0024859868706ca10cc8439381279508ae182903127e242cc002800910ba430c1158457276642aa42ec00500121efc9d548578b86213e2e384fc8b6319e4947430580120c1486187bf0a0716ac84c4305860a42cc00280091bc637840de884f08a2115c855841126f24a7486585ad0b6217dc3d6860b219a1564281484f860a08ae00290b30866421c11593aa887f230c445422b887e0024343840b0f761ed486590cd219e1d74a0390c7045640c4155888b1186239449e84430d721514399827b219108ae21f8005037a0024343806f0256159c115827b12ca432449a892e84570804205888111b608ac221832b0a8a060a363c1d9015603ba35ac8df12b2215c077443f800a002432c865f087d1ac625484e8860b16ac182427b8d3e09ea2d5c255000916a6366920486971a1c98f4305860a16aa1a4c7bf21850c1684c800921660014182845721564de49f54305a13200248598687000a0d2481881b7060a42ac32f8433210e08043da90cd263e1ae49c0822b065600243dd90cb0eba433c2b3834b260618ec864873327b6431a219c24100090c160029379091e0c121a4cfe9213242cc00283490482421a216d3930d710d260048687000a4e4415587bb219a222c86588c326f224f4855865f007e4e8c8639407219d0a0e94d88dc84730cdc9b4416b8ade24d2044c4a909f500167708009000a1144238846508f242ac85990c30822022402b805d00b6421c81886a926b102267708009000a11c4855841108f2430c23290b308a2378c6f0808902d606fc029929d086618fc31d867d219608e42b193ce847348c42d4416b81123b84004800508f2430c23290b308a205ac0dc816d8aca16b20b5cee11fd200c40448009000a11e48618465216640c4091818d02d615142b190cd047205b442e8945110e4d4c99c416b9dc2001400484712156104423c90c308ca42cc22886b50d6205ac86687ad219619f49d885a70866113c30680130c8e14b4216416b88220024352844f00f201fc7d8908702d622044b28847010e4c740818679251e3d6a0b5c201045608a4195829502d5022600284511dc2002423890ab08ca42cc23c90c3011242620d8c96d1201022620880090f761ed486590cd2762158c352844e800b3b84427908700ba213c84383490d8e06c400290c31dc2151400487b30f72433486590cf0ae61d7481880891fd24dbc9e490ab0cbe00d414190c70cee1f943bf484f847e1b1a044c75d001200c40d2808910922144195896711864c0c469893d21921a1421290ab109e431c32d892f8e661ae2427c67d27b91096204865f26f50d2636381b10a8a00148618ee1001242cc205868700be110c46e88db12ce259446988470f72432c0d28fe900121ecc86693c92156197c01a808d0b2a10920d8c6c7000a430c77080090f661ee486690cb219e1d7449790870d1201744279031069221fc98186a5219242cc005840b1f6201d40d88fe91bba0692427c0090f6643343dc90cb125e421c02e8199109e06940468fe9006a4f24855484f801224bc843868910a2213c461891f11ca22249a9832b10fe1a94859840b27fd24be353834710fd1b1e00285ab8322430a211c75f0bbe04cc296434d825e177a18bd39b0f4108e619e9338800b002477082390a8a00142b190cd0aca40c43da9099047e421c9b8833d1102221c4b28945108e21740c993748473)))) (q (q (ReplayFast.packedGroup 6 0x147f38009254a0a0c01b884f013e4a9a957c8fb11a9002600292a5050600dc03983591bde42c400452ad9eaa1ed47b14fb18666027c5944cfda06a40ac3da903a801300147f385b1001206ec1ab90cd0d8e48e47d890d08d8f40cc81d90290c360cd467e40099e96018491c90ad21a23d74363803b0012431a91cc1d90c3630fa141c28300e6064491c90ad08d24342954cfb3006e3e8494e8faf0a92350e002861b109e350a7eac3590f663eda7a5cf4b03a63f52363cf5d0d8e40ca953cb4f15b2076430d9032a54b44bc024885727c610bc950c6790d6144be02490cb80e644ba859d0b321954a760398190a52f19cc9f1529583b240d2949cfb71f6a1ed47d5528fa06611cc81a528d86ae2b7c56a8ae70f2642944a39090a4ff07648144b4b83b240aa4a3c333066a40ea04bc4c3259900de5a5927f00de251c0c88037008a010c04b8004a4ff01bc4a38191006e01240098005050606dc0bf527d9f5e114c7d64fe9905e23424a3c947169701bc01b801302fd251e4a38005006e004c024804324fa011404bc1b7012e3f9c5a6884f169e2d2c2bf8f5d03a63faa4a3c037002601bc0bf806f216237bc42d8005006e004c024804324fa06dc04b89470b623f9c7f4527d80de48e4861885b1bde05fc4a3c1b5036e251c84d526da4be485a861d0c3216e11a4854525d80c603bc9ae8885062a378c34490b6a48f3d7c2348f56a47311cc23390ae806f096401b45af8c1a16ba91bc4b10a0148c63448228a453422c913cff126c9485e32f86b8a1631a842274cbf8e6e0a5465f4037a16200da903cfb508d23eb28f1d08b08d2420a897c44f0c764f8a7f4c61b169d00de8978037109e00144de806f04aa09047d5909b2102425c086861b26ca2d3c195809f03063fa409581a11fc544be01b885b04aa4332871cfb308e63ed2867d08908e6422a866d09b219742943d9909ca1934e3c6f150c789864ad2861c45d08a642ba859c7b70f7e438a858c1b70b5942661c883529fcf04340898f429eb717dc31449cd852a2726078935f045126f67ad90b508ba43422d8d2b10c1a16aa141c283216a114c856428388ce116c85441318c1a1e0201bc13100de029c0bf812b0242001416b825904820af4164811d05a626f427f87070b6200dc0cf8fe11f3e3fb47f380630d12426201bc9cd13922f1c5d38b9d17660f641da90b11fda3ed484590b71ebe018c6ee803701560a0a858c25f0e7209d4446889505320a7403186891fde42666ee88e5087e40c618a8ff1865606022d8c5b108ba3fbe7f381d31eb126f60bf812b0242001421b844f10b61a0c31d86a1137a42647f7819f0f6a3fc27f7cbc70e6e3fbc0e98f60937b3fb47da908b20623d7c86f819f0402018c18a803701560a5444189bd25354266095800508d242640cf93e31fc942660028469213242ac3068501095210c43da90b0a1572eec0f08b92a13314440fc8bbc928f3ecc868908921b2018c4a387129fd315f4002884f1eb62f122d8cfed03a63d7a098c131013e06bc0db806f000a096412085b11f66434484480630d12251c18a832b030d251e34480631112238c7f490b508ba11022d8c0050c3616c4427894708b642622d8c5b1030d251e002861b109e42dc7d78473021a2d3a2d8c32b000a186c1ae8413089e216c341864b0d4205b401584b10172140430685b10f7e3fb47da90af0a6a04345b245b18c3616c485584731f6a422c86f90dd00c60c5414a87350d92251a855cb4f03be30fa7adc47308b642da6f7c6a9089d064634d844e826305bc090809f035e06dc0028259048204c40c88feb1fca3e7c7f6861b08d204345a787b5109e216c7f84191800a064486890891f6642b410080630d1204342048469007e2b643da90d906b242d46ee938111ba08a441ec0e925350646002861b032210dc22d884f2131064600287bf206242bc2338dee8263090412c816f0262073c04f81b7000a20f421b819109fe3d6c42790ab21a242247d98de50d0e117419a8ddd021a43644728ad9169e1a7c21f81ed04522ce486d828b05aa100c1ff8801075e1b4c39750ab88b6186c84ccb4f0f7e04347da4f5b800a3d6c8688fb308ba421e0868b289eb7116c6f7483d80de3d6c818883d211242d419a885b21b120f6002861b08e620f2818d08b216e0cd442d90e2907b001441e8faf021a2d3c427d2b10c1a213a41ec06f089e18ec41e4f5b9eb6434485a8fe990b63ec63da90d89eb7001430d8def08e63ed485b810d089e2cc431d932c9bdf30644bcc1df165125b634f93b892cf1a4c6f74423a482108a4b2c4112585258635392fe92b3016c96e471980c61c624abc6892699255602e935492a31f2490b43178d3e0c5a005c68d001524fe1e1934084331b3410c49338fae481a498c3c3247124ae208937c925301ac9c8491f80d64ff248ec7ad225d07fe0ff92928fe31f243f845b78b6e135248dc605254d246633992e28fc71f243f1421383fe084a108c1ff0421085e0ff8216884f1024213422d840208b2113c201044d110e20584428453080411447f98f961fe23ffc7cb0ffd1fee3e587fa8fef1f2c3fb49178f9248da467c7c924b91f7e3e487de888b102c22247e18f921f823fec7cb0ff9109623684249167233c4594869919e21a245dc92b1175241e495892891eb24ac48348c39256) (ReplayFast.packedGroup 6 0x11440028095206a40a481580630d1204848178ddd26ca18c4965832b128e24d404e902d242e1cc4212409d891e0272212c96d2079048681a82552056122404ec7bf2065025612a8009012a0294051809d08a204842128943130a00144de90852102420c032868708824b2c49a92170e6e1ed43dd908d212642440b1908e937b00144de8b4b212e42546ee865f26ca2374965832b24ca24d40c19217004204ac39c8fe3213e00fc1438f449697018c0028b4b20613d1696684b501b52d2e444922311c624d46ee90a9242e1ed439c90bf0f76430485c94072179250e212812100120294228898504aa025405280a3013a11440028943212e42043438ddd26ca4b2c1958935030600849ca88d1213d250e2478989091e025405280a3013a114400289bd0f7e42d46ee936525960cac49a818300424e5486988d18cb61ce435c442584aa002404a80a5014611442448485128642040319327213a1a2484d90951fc6433421286a511a21ee491190a3062a1d7419587a6928700144a18b4b035643425a5cb4b035642225a5c0630f7e42b41b28830928700144a1810d169605fa67ec5f709c52d2e85790d102564fa47f64943928626263df90889287018c3df90ad1fe220c63da90d90d120c543dd922321ae436c49a875d242e09ec39b90d4824309540048095014a11440028943130a2d2c4c48cfd024242144189082824308049138121081242a267ecf591ea63d5c03286871bba002c9b292cb1ec21ed419589351ec6485c398896d1ec904860558063137a489c854803b0241262622880a5130a123c3df89889697425c9139080931342d49139088930b48a485b494384aa002404a80a50146001424484851285048647088d1244620bc18a81210656060a4a1c943264e26147f581ab1fc526160cf81a12135250e7f3817f130a2624090812b1fca250c7f08f451fda018c055803b19f9250e7f28985131200fc5a590891eba4344031894296974fa47f2400984820022470c03b218d1c5685e90c102c71d7413d400984b2002201bc315271e110a004c0091f6a00dc0b18fa11f521c547d782551e951c561ac8fb70f6a09547d540098e2a058c0048037000a09547ea8b4b11c2040408e8b8b187a05747f4819521013fa69b2925d01563d627eac255205e40d4814902b00ca002c6ee93650d2a043481c88e5128e1a7c21f822905163f5416b82d3258e1ce481e903710024cca7eac365157d250e0558cfc8e2b001401b800902c6095403990b1089e1a0c318835906ae07645c58c3d02ba3062318d035205240e403182950e6e08a44429223128624d431887149f674b740784fad80923d7e339843082c700242d681629a87173c31449bd8d121a5485b46c78c7625320b1c0050d8e058c8718fb3253a116c7d746c780e237bc12489bc82c7095400280370012058c00282591379058e039835903220d5c94790cf02c60ccc0ca80f383b22e1a004cd430d8e03cc01b800904823e847d48faf03823d2e7aa8faa8d8f350c0798009006e0964120800503823d7c04f80051e962d2c3634f4b80ca0014814810d1bba13fc42b88df26ca2b6447d832b1e96078c5a785210c1a18a4398896c9ebf40bc08681d9013e2b626a1c0f31ebe3ebc01b8fa11f6615240048d429f3f1efc7d94f5f81e6002401b809f1ebd2d2e5a5927f06664a5493f868900c60c5444488e31bba07648174f5f800a213c08692a69eab0ccc9b24f4b9696251c93f40f3801200dc002807306b206446f780f303824a4c04f86c706ae2d2c93f8947210d27de28084a9050702c406c40f3806e00240798073216237bc0c88359000a16c412a828291c30764363c10d15b10a0e1ab90cd0d8e48e40868fb1211103ce7ea8fb28013001401b80f300120a0c0de81c111c2430c124800501e600dc0048283037a0704470809f000a430c27f869710ae4b8c93e81d9021a27dc94687a10b4e1834314863f1e871d2436249f789fe185438f878115c6141c56d48e180e60d640c88def06ae481c7d691e3248e11a494a909d021a0ccc08e8ad48d6b1a6411842399666059c5b74163a13a11cc84d40f382c603cc0048043085e1e0430685a682c703cc0048043000a4a5c4de40f38012010c8654009801206f40798f4303a63e7a079c259000a00dc9528009037a3f9c0c481c11fde058c7a580610d6a27dc7af8f591e8a3d54343812303b2110411c895711be23847b18f5326ba0ca403880f302d20a2c195931293ef001495280091fce00dc0de81c11fde058c7a586b5098627da67ecfe9218d27de42b927703b230e235ac0611eae42bc85480ab0d0e076435a844082c701cc1ac81911bde0d5c0b18fa11f563ec47d4416386ae33f40309247255230f460c816313ee4ab47af49f7881202ac01d89f6a5532d2c7d8927e93ef03bc4fb92dca48f4aa48414fef9fce3fbc903929d24f93fbe9238fef08a63f967ab81d31fc94b8e81784532059491e03981911bde491c8f180ab0402018c7d692a9081211a401d8fed252a048c07792dda6ba0032954c0631fca42bc84a812303b2255a7d6d03508d240b2004d2a5006e001414180091e863eb47d08fb31faa3ebc034854925ba3ed4002828325514b7601d8687218e4eb42214fd580e606447ea8fb4a587173c312400984b20022418c68700ca00ec41890c68013)) (q (ReplayFast.packedGroup 6 0x477c34890c51ea64082137d1c923f2090c884868f04ae450412790e9017e3cec4aa8f97005e3f9c74a8e911d2604447f88fb51fde022c96d8fcf23522124423907500f2499493d9223218a06448148229062a477c2b8856b09de45fc1478293065a06b42ef86730bc2259481083010422085c137866b118225d43f188db0bf607345e4502b8cd6085a7f8c451017e3cec4aa8f97005e3f9c8fc81110116212493290291fe245fa814c66d012d3fc624191a90d1b1a347f7c02f022236aa7f5c2e706a93fa686281cc9fcf02fc79d805d1fcb090c8844fe38352477a4aac0bf1e7647244aa845108d645fc7f0c04f252d25568fc824322121a3c05f8f3b00ba093c874803304ae45048e48fb51f9e046405689551faa023442392231f3e41d403a80fe9fab02fc0d38f3a92ab02fc79d828b034e25527dbc11501153ed6347805d02160a5404592b304513ec686291de902320448fe4faf890610c27d5c0bf1e76117c8e44fa9836e4b02216c42d08813e86966925f0d7100fe01f8301042d3e7e033833306293d9629e8903117d3d862e18578826f05c409b48b980c221542b788b901d93d5e020866d0a6a0c0446c883b042d14d629a87569e871a5c7a14f4ba6121fe205fc0bf1ead2ec60ec8ada887f012421744258e9a480209ec405240102fe05f8f4b23bd02fe21280bf1f9e018c100843f20422ec42478489092645fc8d491c923d6102401f865f1bba2374932927b256a23843ab84b51f2e010c08e8f6101b602a494d813d049a3d8e10b90e89ec309ac13f8f5583fe43a25d8c43f20422ec408e81d31f2d2ec612a9141084a02fc7e78063087e408412c824d23d643a434492ab0cc200f443a887d24f6488c46b89371ec60aac18a86b922fe41d41b292cd036e2afc28791c8884b47245d891df08e6109265fc61127992ec612c825523d645042348f6322fd10fe05f8fcf008a3d2c8ef81bd087e46a4039848927f6047412c824104aa09348e48f9723d644248a090e900c6198401c8bb108d245fc9bb91fd0606038410b8f5520e92ec621f91a900e63d2c8ef848904aa4504120910904b247ac9fd91c905ae0af405f8fcf197e47e4858856520ea06545d8443f887e3d5a43bc69122fd10fe34a80bf1f9e10fc8e4811d1f2e019412c8255049a47ac8a090e908ba198401c8876887f3d2c8ef81bd0482442421f93fb04aa01bc12c914106ae41d48f58f6108ba47227b0c33327ed10fe7a591df091e45fc24991eb017e3f3c032868708a2110446e88e5087e49ec32f8255049a45046f190e906c2010410b4f59848647aa7a5c25904aa3d148f54bb182ae090412a809f014644241ab914106662ec205fc25923d63d2c8bf80bf08d247227a9c0bd20e902fe7a5917f04b247ac05f8f5323913d5691282aa9e9709548a0825923d63d8c7ac40bf817e109612c91ea817f3d842048f550cbe3e5c01d8f4b23be06f40e081b72042450483a8123048244241ab820100ce0aac441926525364b3405f84251f613d8608d806d014e096412091eb22123d547cb8f59084b12248e4842523513d763df91de9eab046c02191c91eaa090412a824d221243a43448f6122fe11a47ae4f61a2823d8423991df1ec74de43dd91fc9ec31984344914100da1ae449b893524f6048495591a9204212149bb93fb22693d7602086610d7224dc932927b259a4b1425a826b26c13d5e12091089eab045c021806d0e6e47e4120910909ee46a422e8f57014e09547a5914123be3d540db90749eaf3d5c8bf848f1eb33d2c8ef4f578e6e47e4120910909ee46a422e91c90cbe1cdc8fc8255049a450487484f7008246a49b2812106c221d410b4f53808e011402190e920423e5c47088d910764aac12a91409e9709547a2c7bf22812d2e228848122fe472439b9216868b0d145a5839c85f32124423927b2446085c9628229062a0eec17c825f07be2164275c8ad0681069602e81a489cf139c2e384ea969708bc0c049bda4da23820b4c123031e05a24c4c2f3029d2616173831e92db174c2ee84fc928f191437d49438da602bc13440098482002246ac4c1256920ce957851c9063377447b851a8e330fcc1d7471589be10d2318c5f90fd9055603382aa813b235447d861b0a35002612c8008812b1d8c13d40098012114412a809502ae02747da908b213a0ccc7aa90b70826122486890b30f7a1a9487090e50eba058c3d387a121be1fd41f986150e320d4428090dd041612bc0aa409d812a095400484510c623ea47d5833326ca02747d74631812a095400480050c62420438a8687210a12244c4471584aa420438a90830cbe018422887bf0f6a1eec8449091211e424c244875d210a09ec846871788821cdc2164715891e2622318c06104aa114431887150e2e425c494800b26ca4294850832b0f4a200485347178d12122484d90b30f721a9485190a70eba1e9c13d87a1065642843fa9353052a1cdc41987168e2b1a24030845105560ccc444922311c624d46ee87bf1062122485492170f6a1cdc85f87bb0e2a42ea418c831215918c6030825508a212142478631212e426c494800b26ca4294850832b0d3e1ee443f90a28c630184155888911c637743df90b4812b095400480a508a202547d08fa91f6a3eac04e92271f5d109697888e082434b2c6ee409d89123e7a04ac2550012) (q (ReplayFast.packedGroup 6 0x164078810b010e4d8c49d82f90e621d2c8f5868908ee1ae217cc2f923d602fc79d9021006209bc884813d22823f3c02c81a30216021c4239223109249ec183828b0452089c199907507061a5423a8fb123510e0e09e914104de442405f8f3b204200c47e780590346042c04388472446212493d82f923d60c1c1458227066641d496592651bba46a486291df0a6a45fc2418b39049e0d7c7b1430785b6093c13592c521d10be605f8f3b204200c41379109027a45047e780590346042c04388472446212493d8689255648c418a90e905160b6c1b0836304362c5a09ec0bf1e764084018825723d609bc884830723be11e40d2884924f63f3c02c884724461a2418a832b06ba3a4c09e824b21d2198410b82f905e6055c0e283829eab0b6c125826b1ea924b68458fce860f02fc79d8fcf02120c1a298d2f125990c1e2be825723d609bc8848689017e3cec1ae803104023f3c02c80f10e0e3a4c817808b1092211c932927b244648c418a828d05223f8c8d491c9211e0ce4298917f09020c1c48ac66121010c1e1ae8307122a0c248404915817e3cec0188217206243a2183c57d017e3cec0188e9323fa1f0c33e895b27c619a402a90e9060e085a298c4090cbe1d5c96685370a6212dc3e1895b0d962454496508f9f9e095c8f580bf1e7600c402c826f221240bc045835d0d123f8c8d480f11d2641d403e8565216212048bf865f05f242021a2c345011542366ee91a8a11702fc0848f3aa11314d48bf47619b76085a178c76105e14216336917f20731b1405f8f3b00b2120c2289038a107012c0a95037902200fc87448b983b222e2408c6590d0219fc408917ea06724342a7502d89be40ae027842e9ebb3d747f7c48127c53f8e0188daa9f5712042174f598d02015421a4f538d0e119401989cd8cc240ca369c6d304d109be7ac8fcf017e3cec1378345017e3cec02c823b21d200cc81644f3806a0232137c26f047643a2137c0f1084a03c415480bf1e763f3c02c86a30cc200cc424927b042e0bcc11f91410ad647f4955902104de46a41ce8e951d2213cc27689cd0e5e0fcc4058f5d0e0a1f9c2ef851d0ebe04bc296426f908e4b2c05f826f1e752736326863d0f0509be232940081e347e413791eb1ea6273487480f10cc21a147d540f1a06e41d47a980f11f2e47e413791eb0d0a02fc79d893b26c62d2c7e780751fc602fc79d80f11f2e3d4c49d936321052d2e0178059275d27368fc826f23d6273481591df210a4d8c49d8f5301e23e5c8fc826f23d61a1405f8f3b242e1ae48bf8659239201547f78b4b235140ae137902b23d5421681b90751ea603c47cb91f904de47ac34280bf1e76421402b8fe380ba043c02f9109011e46a48e48737137a45fc7f190878aca12046f750859ea602fc79d80f11f2e420e017810f011540de7a980bf1e7603c47cb802f00b64dcc81b90e9017e3cec02d8f5301e23e5c8fc826f23d61a14424936324ca24ec8e48fef206a23848d4865922fe015484191410f7e477c5a5cb4b27c5420e81b9081849643a2815c7bf205540e622091a8a06f02fc79d805b1ea603c47cb91f904de47ac33091c9206b00bc34281110e6e40ce991808aa0631a0402a93e2a05f02fc1a28f3a9ea702fc79d826f068a47aa28ec55d0aae177a078c26f23d602fc79d80f1068b11dc8e440f1817e3cec07880591f9e02b402e910900ae046415380fe81e30d1413791eb0a3a43a433080f123f21a1405f8f3b205e02321a2c26f23d61474874866123f21a141a28f53205f4d8c49d8fab8d72273639b91c8868b06244e691a9017e3cec02d805d20ea44240d481a723be45042b283449ea703c405f8f3b1f56022a28ec0f1017e3cec28e902110963f3c02c8f53011a068c815c24b22813d4e425902b1f9d212e08c804d04fe4cc228ec04d040a03c44e691a9082647e413791eb0d0a02fc79d902f1f9e02b403c802b025641d402d8fab01164d8c49d851d23921cdc90b86b922fe19747a991fc8a3b02fc79d804d139a46a42098205205e3f3c03c80ad005604ac83a805b01e23eac045884b11f609bc8f591f923921cdc28e84b525f13eae7d591c8a05f02fc79d805901e240ac816c109011540ae05f8f3b00b209bc8f591f9108e488c11d91090e2b0a5491840f1939a46a413791eb23f202fc79d8e951d2200040168003006600d401890e922fe40848e48fab0e2a3f3c11d9109052a03c49af92309fe306b404747158d0202b403c9281025e1c5427a4fab817e045479d4f538d020c7421a80d3044527368fc826f23d61a1405f8f3b00be3d4c08084411b56237c0168033006a23ec874917f0d02472439b89cc9ea702fc79d805f23f209bc8f586851ea600b4027804d009645fc87490210cbe3eac2164fe7831a02327d5c0bf1e76017c7d5936327793eae13791eb24021cc432f888910fa00fc0ff914104d6101416d823f051648c48844f53a39202fc79d805f23f209bc8f586850e6e1c5c08a84410cb2197c46f917f11f6273628e84b5086925961258fd522811c5e342871692ab014c9bb487789064f8a2b8c0bf1e7611d4235887723bd13d627784f48ad70c0c81542938ce21b12137d1f9017e3cec7f389551f2e095c121914122121a3c13782931f9e02ac08189cc8527114405f8f3b1f5646a403c81910a8a4724235847522fe) (ReplayFast.packedGroup 6 0x7541c184c7817e3cec0ea81251f9e0164001917f006a24b4045884724460334137910901e20cac1ab83f107e60c546f1812b0d061a248d491eb00fa1d2c0bf872f088e18f436241d5a282049405f8f3b1f9e0164001917f006a24b40458847244609bc88481d520ea0d5c48f8333055646a48f582ad83b2072c2438c1883ab04f48a08125017e3cec7e78059000645fc01a892d0116211c911884924ca0334137910901e206cc8ef938323fa0d1490082ad0e9a0754402832b062a1efc34191eb0e5e19c43268782884b0334212815283ab03c490082ad03a90e0e066812b024a02fc79d8fcf00b2000c8bf8035125a022c42392cb04de44240be818100fa15148d4869508850d161c78125017e3cec7e78059000645fc01a892d0116212493d8383019904f605f8f3b22820fe40928fcf00b2000c8bf8035125a022c424927b24ca03341698345025604f40d991df270647f41c7842502a60e0e1798382884b02fc79d800322fe00d40928fcf00b224b4045884924ca4b3493d80cd00a2012c8748f9701964b121c7c00322fe19b432f90e9049e47aa094c38f02524a6a1c1c217063a43a21a2d14104de44247e7907506ae0ccc0ec8ad4827b049405f8f3b1f9e0164001917f006a24b4045884924f6033409e805121d219b44c48216827b049405f8f3b1f9e0164001917f006a24b4045884d116e03341379109027a0bcc18c80e120e90c660cb833306d904f60a780cc824b02fc79d800322fe11ac8e44003819a09bc88480bf1e763f3c02c8e93024a04f48ef869123d6000c8748033061e422c1a2430f8cc200cc34480591092211c93d922303fe085c918831505be0eec1468291042319a44468276800709bc88480cd00a604f48ef869123d61a2405f8f3b1f9e01643408f591fde4f8c25a91a908a247246ee810b11be23946d5883126ba214400180ef03ce023a09ec0cd1f9e02fc79d821123d6472408585710279084605f8f3b1f9e11e4084813d827a02fc9eb8f3a827b08448f5813d122a3d12108c84725960334029826f221219cc8e485711bba21dc8d4413da6c624ec4239223024a3e5c066805304de442405f8f3b1f9e01640788e910d1211e491886b905161efc3dc8731228247f4900867d278e10d4323864d09be136439788030ebd04960668053024a47ac09e937723fa08443dc91de842304948f580cd00a604f49bb91fd0cba02fc79d8fcf020600bc02c93e30d0243a410888490689084605f8f3b005e49ec2b5821722820bcc0df814e827b09bc88480bf1e763f3c2288b4b108e4b2c09e91df0902423209ec12523d611443df914104de442405f8f3b1f9e016409291eb0d122d2c423922304520a2c9b1893b109249ec01780bb122a1ae43989201080a047c7aa41259f9e02fc79d8103005e033413791090d22477c09291a90d2a118c6d54125819a19cc0298876819b09bc88480bf1e763f3c02c80f1204200c409e9141034604940808087109212ec9329075019a18bc34a8689235247ac86291df042245fc17cc74b1b690846018846f0a6903367e780bf1e7601641379109204200c409e9141034604940808087097641d442392cb019a47ac108917f239211ac6ee91a9218a093c8ef8f5721d1084681080bf1e7600c47e7813d2282049402c81a30202021c06691eb01e21d2c33980f10d2e211c9659038819b09bc884813d228202fc79d8fcf00b2408401881a3024a040404388472596212493d92ab21d203348bf80550d02472423b8ddd1eba46a2066d1c9027a450405f8f3b204200c413791091f9e01640d181250202021c238865f2402212493287570a6e47f44239223062a49ec95590e910221024196832b04520a44146828b01e23a5474888e1019a3e5c0268943061e088c17c8319075e075640283f6824b408405f8f3b027a45040d1826f00623f3c02c81d504224724085808710924994212812523d609741c1917f11c20c3c7cb4125817e3cec01880590346042c0438125108e4b2c424927b01e21a5c12790e90602085c32c9084884b3f3c05f8f3b00b209bc8849021006204f48a081a32392042c04384bb20ea2124932862f0d2a1a248d491eb218a477c23a8425211112ee423856f244621241008f9f0666048c31b8227107a05a2212c38323d602fc79d9021006209bc884813d22823f3c02c81a32392042c0438847259637748d48483157e3fa48a0910920ea0d5c1998b28870702fc79d9021006209bc884813d22823f3c02c81a32392042c04388472596212493d84772556377487491a90d0201547ae430f909249ec93280bf1e7600c418786590cea40dc23891ea861f013442480f11d2a3a4411183c70576093c4a191eb05f248041ff83ae85f349ec93280bf1e7600c4238865f206e1d5c1118537061e47f2108c2c703ab408405f8f3b027a45040d1826f221200c47e7805905f218bc31991c90216021c424884724f6488c114831505160a34148832d024a0b6c13580cd042243a2092c42501e1033605f8f3b204200c41379109027a45047e780590346042c043884d1226211c42a92cb1092214c1008e9304d609fc7cb80ab019a4a6c25a84c30976131c0ea8125027645fc46083490b8211446ee80ef2352181c30184810b3a477a108c30104210be68e49021017e3cec09e9141034609bc88480311f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x30a44528bdd21a643661c081f3171525964478861079620844b280cb0be6075c86983811716050461d50d3880e0fb486d8276830b061491750a18dca17c43f147f18be21fc260cc4a909c5259636b86e324ce20746204185983222945ee83b521a617dc61c80cb0bc217e462187f112e621040eb813912e222444b792d112d2242c3728c3b12ca43642be85a10c4230f40c290a10c0a311413b926f21b7097c5f941858f1a061462250d9914a2f741da90d30bee30e406585e10bf2310c3f889731082075c09c8c3b0a62301c4b290d7813e0dfc0e650d5813e0732869d34712ca22945ee83b521a631143078813102e18946218c410afa168461d8c3d0a461dbc2f6884d12de25c448188910a7a074c498825f057a2fca850c523219e154c1ae81572141434e1da87cb07ba1834958857d0b4230ec61e85230c0a1e343fd897b12fa25fc4c19261113223342a7843707f60d8c9b285ef113e128427e84fb01c603e4383829f17e5433e2c1876f0f85433629185830aa5432e3058628a18f20749a348a5914a0b2491750bf8b7214f285ec9030a7942ee0ab8552817312c405c4c1983f230fa0c2c7870f22061460c50b987ba3f8e3028fe2a16f0f743fd50b592b61f12452c8a5058e30a2859c4250aa52ca65d9873d0b762ca44a550af8e1a2542854c6010add429e29185830f1a14f44bb87faa14b183c4098628a14714f409c90a1813e070a84bc3cd212d427e40b860f121640bc67683f30e3e203284ec60707d21e3426fc4df1079426e2fb8624a12f0b9c10d831ea12b1c343fe40b981ea02e22e7c5cf09d1424e20c84e4a12319e49f1508f917625ca846d2430fbd422e4218908a113055c1ab508585be21be3bb886ea10318242b744c78bda1f0c26387dea0eb0fec91987e0914b0784452438f871e133281fc76f1a1540e62fc8d0b0ede344a81bc8170c5540be2be85a11a1a342c30381670f2248f2457c60f1026189a452c2c703be0b2459c486f877e22921a0c3e10c0e059c3c881db068222bc437502190d224227f4c8cd12c53f9640e862a9fc71e343fd4fd586f233b243fc4d507de183c405869f10fd229618588a512de1f7a7e7c1750702024c0e54fb7a4761f6a7d8c1e303be2d3a7cbc69f27393d8e3ba87c29ebb112c32b4f5782ee16842bc8f558b8a4ac27a2c09f03953cee2d092b09dcb1c345d94ecd8c7e0d1274ac50f12a12afe0ef8abe978b078c5e24e9392e6241c30e4da38bda233a5d9d2590ff92ca647784d09313208c9a3492d925a25960f881e1171524b65d981dd185124560f181e11a1d244e370891711cb4cf413a48df91320a6244ec3e707d22fca43bd2570615214e4bd9213119d21362f6876f0fbd20f63b788d29063493c3ef4811a5a225f23afd24f0add18ce45d89808b83240c29c459d8a46153a2b8c7930ff515be1f1878f0ff514d616f86688a630eec2f580cb0a5f051c0eb44dfa49e1fea263d2d112dd10964888980871f230c4b9438392de4b443e343458c9a1bea183c0cb17cd0bf63728f98855b0fac1bb840683ff07fc156806b00d23b32156c1ff1dca019c76941ff80b6017402f903e825301742318695011a368c22140f189164a72066c6710ce645f205fc5c50845000e0ff8129017e3cec001802d006600d4874917f0cea4f8a001c2ad01e2000c27b91a9017e3cec8e4845f019a3eda156c0f1000613dc8d480bf1e76472422f82fd025107fe094845103fe120c8d482ad05fb211c9658ddd1fc90ab68e48451019a02fc79d8fb7025202fc79d8033049e43a2155c695045107fe22880bf1e7645fc01a812904ae450400182432212033407880bf1e7613dc8d48ddd11ca21447ea808c819b03c400180bf019a3cea094c00301e202fc79d8129019b017c0664129800603c406680bf1e7607fc016803522fe00c4810802f1f2e04a4874824b025243a434091eb22821eec8fe831d04fe088a0ffc0bf1e7647ac2328687025243a497781fe85231b4c1d741ff817e3cec4b2808c83ab19840198849108e49ec91181ff042e48c41dd825f03a904a605f8f3b23d60a448d484650d0e00cc0944291800613dc078426f821e023a0eac68900ba48c418a82df07be04f614e8899113904a607991c8824b143c29840f3822a36aa066c4f7235100de2a2832b006d000e0669081017e3cec001917f006a04947e78059125a022c4249265019a0e3c966927b04de442474992c501e6032c18740f384ae47aa066c125017e3cec7e78059000645fc01a892d0116211c911884924f6499420480cd027209bc88482011d2645040ea80f306560d5c1a982ed062a378c113813d02ae0b74173862f0d1246a414682910eae47ac862815123be420c028852f1f2e43a4055821705fa04a2079c0f30706033407981b323be24b409280bf1e763f3c02c800322fe00d4045884924ca4e0c8fe838f019a04ac1a28424827b033409280bf1e763f3c02c800322fe00d4496808b109249940d991df270647f41c78345025604f48a08847244649ec137910901e2089c3df828b23d61d2c1839083023d03ce8a08125017e3cec7e78059000645fc01a892d0116211c911826f221241d448f8333055646a48f582ad228209bc8849075066602fc79d819701e63f3a0ead141017e3cec7e7826f221207540d384c709be41d419980f289bf) (ReplayFast.packedGroup 6 0x190c0154e1f88ba11a470f5271808a054a936c41309f549760e781d1082201240154af181322bc2714c4531c512bc65a480cb15e14966102804700552ebe22b81848347068c1808baea4af321c0f18bda9b2719bc37f86450d89088e02882229ad335a42388d929ad335bc2348d68a48f032c57452398c9a1c0a7a9c05f1ea548c60e78051029948be2238184a453073c0a6522780be06b40464a5b9416078452d5211839e07449d350d588a60612863c6450e05428e0d4826ea13f378c81fc88911c6111281cc1cf073e0e940bf818703720d4a817c47503093ec602d818d010d20ce41992cc9b2f132c23892cc9b2711dc7114d158d861262374c6e9099213046c946e99b2e132c711431d8dd21bb432b4223863a088a688c411082a138a686c7790ef6195a685c6470c761e0a684c6010c0630da676c1f703c62b5a667d15d1e3e11648c54cad88a611ac776492d88d611a479b475fa2ca3c3423b9178830b1d7c0c2892c98ff147427e4c418a46154248ac5230b0a14f213cc3e9188106163af818504f224524bcd2d9063d22961da8b8a908719dc93986fc8e4301e42bd42238cfe088a25bc079089d09e63af8185114a210c0f08c7f078209e42f085f70bf234246898d0b0f921b94390857d0b42188468686070a4640e484e87e31a2a25a44b7909f117a240c3808539096e472a390c1e112f231fc13c85e10bee34242fc8d1301960f0439089731082075c09c90d484f309e495881e118fe032c2f983c112f215f42d08d0b1a1a148c3038ccf1a261f24372909d0ede34543f1860f12d225c445e889109422e2c65680f924e1333e686852318fe032c2f983c1218e34447d886e30c0e1f2c1f4878d0ff625ec4be888f113e49845c584a10a9e32b421b860d01f213f213cc1e11a1209e46898c7f07824ac40f089791faa34541f487cb1e763434303857d1a1617bc291878d0ff625ec4be88610362227c93084a1205e154c67681572146342c2f787670eea333c1e782e706460c843f98139029619ec0eb93e30176139213cc1e11e7634343038c7f07821f242fa872112d225bc4b8890311224ac42be8d0b0a4642743b788bd1a2a14f429c84a10c1e4d9c09c81d3028e10643148d11199e138c3708f47064a083413c47218bea0f040f0903f0fbd0fd640b872107e944263ce9108a40f055c07181daa403038c08f4f638ff620441b38f62a3fb0fcc3d351f98f1a43321fac3f510193d5e3058f5690870dfc42150a5a42620f27d8d0a51a29210e3af8185114a3ec40f088429fab17e48524843999e31fc2fc8f3b1a1a342c1dd835d0bde051c3ba85830a4614f4484884306160b7c7ea51df8bf2431a7d8c3790ebe06144528fb103c2333c6898ced0bea233c4b4890b205e4ac27d8c5f703c231fc6678d131a122f1c6854b398bee4d224bcc1df03c22ce23afc1850ebe25e25d3c3ef103647225aac8230c552d4e2fc8ba6927f097c49f497985a60b540ef8b508ebf0614169875f1f61226e308844d0f011d7e169889b030a22948ef875f10fe2d4c1e086e103be245c4b8889105762c145c58c29019617dc5a4487f90360f2c2fc87ef115e25942d0887e8ebf0b4c5aa818511360b4c45291df0ebe25e41bb81df030a18241f4891712d2483c87487fb0e1a1e1c3c68b05169a05dc117835692f32d4c4b2c3cb10420ab23afc18505a625e40c28609114a0b4c8ef89650ebe245a4b2c2d3030a25942fc8b5292cb0614169896516a7077c5a951eb8796499a8f1c5e10c49477e0ef8af0a3930f1c1be8406a353097c37180cb04ed45fe42d8def06a542f685e896ea2831c34874510982ee0d52874c3e90c121ff2872c0e32143027c08f4bcb87de20542034bc98a162eca5e3c3c10a621ddc434897521412e9e4109266973b191c9cd4abf8be21f82108c25f0421273e3b1852c91372f1c0c288a511362afc4e783e90c1207745ce90e11792245c4b4920f0ffa1c345d349cf830a2afc44d8bc7114a07744e74bc3878e101a4e7cb9d1396273c5e585b710362f24370891712e222449a383c10bee2f0c0658b8b174f0b045d34bc7830a226c16c81dd178d438e3c690dba5a6234a622c7c310221fea621d3050ffd310690881da9853206c9794bc58cd2223413a4abf83ba2f1244dc1dd157d21c6438889a913b17dc9a34185830a30a444e82d518812fce2fb93668b7713442dd861c97bb1c343fc489d830a30a415d82d317e62b644528bdd113a310c61dc6e10786245c061897111222e2a44ec8a517ba0f0444e496590424d1a44ec185185225944108c3f102a3114300881f18820aec1698bf3113a2b6438685170ffa26044838c3b1873178c2c7861c92cb06146148965187e07dc86d496592ca17ec9a34965830a30e44b28c3f1852438641090df8bf24d1a86cc3eb06ea101a4b2c9651246061461485e51876436462286010b1e1874286850b15b20b6462050dd8dae2e2a86cc18518520f2c40a83ef21b2101a86dc2d315b125964528bdd019625940c28c29104230fc40f8c410dc6223c5c58bf3030a30a40fb82c115b1434e2c7853c9717097c13b4965830a30a41e588a517ba259436b86e324ce31042fc8c3f03ee0b6456c4965914a2f740c28c290796223c06590d307022e2c4b285f903e630fa4b2c8a517ba032c0c28c290796259461f888f030a)) (q (ReplayFast.packedGroup 6 0x18142b850358c1e0fcc40545698d4a15a42274fb5a54213927d8c82d24dd3ebe2fb86228677483c3fc833b0cd13a5e28085c70c453a462bf923c9d170ee44264e5b9cb6140273cc053212139be37c89449cb74c6403c84fa89bb135c26e85de9c8b01fc24085631bdd0246025809121050bc609682f09c83014c21a4e3b8cee4f7a716c5d3073e2034a03880e9bff01f442d8dfe9c530c2410b4e1f85e61c12709c06b0e2d297e9328a5e9bff159481c4deb80ea061a6eec1e11a35222e46c888a9ba711a40c24dc384d603726dfc355073936c670f8e3b08ae388a005c06b00153676020866d258935e600f92ea807f19b401f4d61828e050455c4b4b8cf2013c270843495e312740c24a738ba60e7c1d285d90eca1f944054a5f8cbe4b32505c6cd10021d143974081889202024e6c0532451272633c91468c5f18bc72b49bd82ee071a470c8e112b307840f18a5e91c327d40fc8a0e91b307dc676488b934221560ef8a0a8c5f38a472044bba5f64afa1d4c62d25e90c3e0e781d124e50be63498958847b2bac0658b1883ab11c40c240eda44a4b12023c0471cb5025e22c8184808f17742e980ed09fa025c0238d9d03aa013c20881cf03a201cc242802b0c864f8a04bc0471b3a0754027841101da36c404b8deb1ac235e4019810b00b20ea411e8dff0976022c7da830f1d160be473c44bb83aa011c6ce804f075235e423b84751cf239bc3398fee875303b44b6423d839e0744103807f0055075604b8deb1c5a19b402085cb0bba138c0768db1008e36740e8823d020204746bc846b00b2022c0ea884904d6499493d80df0eae085c02581471b8508f62e585dd09c638b40768db1012e37ac0238d9d019a4bdc13580431af2042c235805903ab19b402080f39b7e4b12076c0ed008e367408c810700ee37fc72280471b3a0464083806d1af2117c04b8deb00661a5407941078bba174c0e880ff055e13ea076c0471b3a046406681d100f20ad407f40cd8bba172c0e880dd01ae013c2714097808e36742ee81cf0b960744102804d012e37fc06680ed250200ac71684e308264bdc7228101020e045c6bc803527c1041e0238d9d03a201342ee81cf01da0814015841325d103b607685dd0ba613f40238d9d009a074408c827f01ad03b603e807900e635e402b8db10216374c06680971bfe093c73c868925b6092c70940cd812e37fc066805701da35e422f847708d611d49178e451cf238b47378dd300f21a446d88dc3021600c41288fb10976384a076c0cd00e6391422e82531cf103360238d9d009a08140e781d12502041c0154097839e074406680ed1af201c404b9281020f104c71684531c8903b606681cf03a2117c2358e451c5a01fc94040cd8bba174c95b80471b3a013410285dd039e174c0e8802b082613f40238d9d03a201342e585dd039e4a0427182050056104c97b8117030a08f424c4047808e0334076823b1bfd033602380cd1af217742e580bb09d2114423583491c5903b602380ed049e39e2076c0cd1af20444017805d0116212493280470bba172c05d84e911c203b2023c0cd1af200bc08880471ac237ac0838e7908ee19841d48dff00ba40d40ea808a875337ac0668d79020e39e423b80471b62073c0e8820700ee08fc70981a704de2124932927b11c24aac7168dc308224fca083c107048637fa083cdeb020e38b41d485dd0b9602ec274845111b50ea60668d7900ba00bc088808b108e4b2c0c284831bba3912083c0cd1af200bc088846b2052236412188511bfe017404540cd808e36c42ee85cb017613a42e9888b055e0a9c7458dff09f6033471689c90d1e1cdc04ec4691379025e0e781d124b1011e04b8d7901c617742e580bb09d20ea40e783970ba6074427e841300e6033471684c3013a18bc42a802b008e0a2204ec5dd0b9602ec27480971af2174c07184fd019a38b4261810708a2122c2448e791cde027447048558bba172c05d84e9012e35e42e980e309fa033471684c300e6104c08381cf03a218bc01588551393096473c485588d22bc2317ca7304b211a473c40cd80e6012492e84850c8610c204bc0e30bba174c280862f1c26025c01781cf019a08ec1218b4b1bd639e4424866124ca49ec10b902925560bcc7168dc30c6f014c0a9462f847e025a076cf591c59025e6ff8059020e02ac42a8e8b019a2d2c9598096819b117c23b846b1c8a39e417c8e2c812f02ac08380591bfe215474580971ba608040178b4b1092211c932927b259603b46ee8e450c5e0c549a986371cf24a6c09182571b86384c066824f1bd503362ee85cb017613a4814856b1c5a03340298fae8c5f0a2c01785dd0b9602ec274832b06660cf4709800304ae39e44708e2d1eb237ac4e68731273e3a5a04bcdff005e01649178b4b1092211c93292cb1bba391404b9223062a0cac4e440978c5e1a243498e791d22216c24180971c5948be22f847708ea391473c90c51cdd272642392cb039e3774722807d245e061a42ac2950d1e2722076c20110aa488c114822701da18dc0af882e939b11dc34489cc91170744036888a9ad335d46b48184a52b078c615528d8cb61ae2676d28d19d94a4e2fa83c50fc1270e4e181dd13e14a3e44888caa51b07e40f08ae08d1b117c34640bd8d2a02f293fc1dd130d33b66768b40a4fb11b40c252738c82) (q (ReplayFast.packedGroup 6 0x18b41f591c9053e352e0ef8c0e853f4af437082bb28621c341f3829f1a9625ec4a587f928671ed439d543183be2fea983c167260d2f0e1bd8bc291831c343e586e104be0cec44689491716044c39e429f853e35348a1472b87c61caa136c3bb04da0c0c17a88c0a5371b8494d542f8dc244caa16c3b90fc150ae33592c4a853149c2ef53dba7b64db226dc6a509b54f2e4c093caa84f097c1dd8858a5371dc43ee525b877e1f8a6acd2130fba0bee447885905f609d26a6d25b0d9a50526a5c25f07861f24447885905ea4b8a64ccc991a9a326c3718d589933326436f929a9933352c64c4e6f87a239ba3c1c67d0f055096011801d01fd508e1f98615283e1c9440746af8e161abc39f54218f22160c3e1453587be14d2a0fc6150cae12b4394880ea807507ca018cd6a83f0d9c1b08cf298870bbc1a945ab8b8616aa1a1c3e318860d0a681c78f1a055076010801301b1506e01080d88e571814395428f85be0a3aa0cc44709394ff61c682dd27f9505e02180d8a82b18ec397541385da0d52147c7cb0f1e0a3aa08c6ef0fd9503e36b873aa81b25ec7f1540b8eba1e8a99ac3f326690c2e0a387750615502634d8656a80b148c29d540386c6331a9ffd20f1f6940e611a825c8da70bb481c42b385661b4a9fec353044a0a629fbc38d05ea09ca983c3e30f264c1c2b848c1918225d43ee42a1854205b214fc70d22890a6e14f838b05354fce9278fe290df17d40a3886e90a717d44299080a7e319c43bf53ed8046005406c404d809a012c18f53eb876a09d29f4c66d25514f963308216a7c30ed413b53df801e05329eec32300a20c829edc019001e036a9ecc5fb0d614bc610e92f081c303849c04d4b8dca352a9ebc6750ce20c929dac6e12769258e33b86fc916722cc4b153d5907e1cea9e9d33d0fb94f4633d86fc8e571e4c3ff47278e4e1cac32b53cf8c8a1bf29e5c70721d14ace3ea92b2a793012c0268324a78f17ec37786b08da702cc36953c58eba494c3be53c3884a153a9e0c5290bbd49ce1129272a77f1b84746c70d1d193d7628084ff095e3d729dec6050f2615c42c2852302ba42ca9dcc96910994ede18f867f06454ed61e18277267a1f8a9d9c23b06414ebe1e1884c8b7b14e42de84cc895712ac1d753ad808a05329d5c5fb0dde1fca9d3c5f3018a2ca29cbd3970fc10cee1f3889506754c160a5930482fb01d40be52eba5d609ca147c3df241e22ac1478668a71b0fbc9c652eb82724baa9d1c04f26614e861f7881923914e7698c800f26614e6e40f8406a43b1c341f3921d1f6942fe1f3870d0539217e42f8863241e240c85f87fca7331adc3a053978b661ff29cac6a50f454e4e3c885230b06059c2a953918d4e1e8a9c7c3e507ce31a29c6c81925fd4dee34b937a9653143c1f3870d16514e1e3929386a7171e3c3e14bdd87be2f7248ac141122900a600b802902991a8e351872ea7131854406880b0e4a12b29c3c7291a19340e3c68d02a707115c787538185ce0d429bec969241e15c2110c3cd04414dee34c880e851b0cb41465373888e4dbe30884faa6db010c0534221844219c4190536b8d321e8a9b4c01101fd4c8e3839322a6bf14549adc6b70e7d4d6629685de9e970f9c7f144d189421342146c3df066a0a347a5418380de060a9aad14b228a4d4e34f8b9d0f454d361f78406a69318147da53458f1e1fe29a0c2e902560c7a99cc3b90fbd4cd63ce880ea6671e1c9144bdd8f1e2f72147c28f0ff1155621b8554a6531adc3e353238f0e203a98fc5a3263b111c24b50bb8f0e42ea982c21d06494c0e36b87e504ea083419052ff8e3e0cfa97ac22501c60a5a978c14b063d4bbe3778944a5db106c26752eb841a0c92974c4cb221d173e2e185ce84cb1f5c13283ae86770cec14c52e38dc2097c13a52dd896e140219fc61510190a3e1c6828f067d03ee07e80faa5b70a5c1c68342898f1dbc2ca84c690cb224443252d98efa0c82963c77d06454b0633f877ca57f0f641ed8bfaa56f0d8c610439587460e54190476585d61d9294dc6e119211e6e174802a895b1e6c94d44ab895612b413440cd8b96177406684e8a56b01349984ca987b20f5c65452b385d60eba957c63f0c761e9a38ec71d064d4ab61d7924b04ca195a936c41524d94aa69128216a54f1d8c32b52a58c2a2022950c707101d4a760598268a5371e5c32b528d814a127a940c891114948ee36f850f24762afe36f8abea4e71c1c14c471d87460a22186c30d05111c6e38d871d0cad49764488276a4b318442804ee587ce3b92092c515024902fe2ea80be92270f14489523d88a60d2a913c05501ad44263068e969c27117470950d38d124a3284ac463244d40a62f190d28e2f117438b495780ce255a7dac3e721293a462548fb49c5317fc7484db18cd638a2317cdb10c5d20de1f99108834b11e40d2471580ba1c523e7c03920511b2e3e786ca8f9b080c41b475b8f9a1d6a172c20305c9129e20684a6a4531824914457187c615c291ac60d279948be3068faea26b17dc35848d98c2e2362505c69f14150aae03582aa97970f2c5e5478988de1e22457c5f9115d3fbe0298feea10f01f48435133877248d2188d1350f5a1ed43d9913285e30c441784e418cfa39025a9c3cb16a53eb62488fac9bdf01fc6f7466780aa199a914c3e90ff540e611793288ae3) (ReplayFast.packedGroup 6 0x1f4c3f58e851c561eac23785631cd91fae3ea87d308f211c471a8e270d57158c3d54329849e0e9c1d08351049a1aaca648329297a1fac423c46508e238823f5c24d29ce35b2194c1ff0faa1f4c19487a31b010ca642383290fd5211e3ea87d30f463762194c333032e0ca448f81551c850ca63ea87d3110e2224194936326ea02342a280350f5638d23f5c7d50fa6533a355c24d03fe093c1d383a106a21f4c34186ab1bfa35946e38df91c0611946c6884725961fac2214d8d832e1194137808d1b1a00c413f8db704465312355c24d03fe093c355869f1d0a36046ec8e4d08ca05540cb888926c6238e137808d0f7636940188ea104fe088c6e246ab849a07fc12783a707420d4435588e30666374431d87d50fa21eec3be8dd491c71a0c127824d062a221c444832926c6238ca68854529d6390c6e58d6d032e4dd4228847120623882a75c24d08861144a73846529d340c4a5e54e788a209346bb8457206235aaa72ce3908b23612494cdf51b9238244948e1aa9c7538c6b584631c41538e22a846f1ad94dae3ea87d326d55376a6e8e2708d23952a70ce0f08c23822a60d4c11c36537e3dd8ea0a9831ed4a6054dd88da11cc71254db8f6a3832a6cc7b51c0d2d0646c943b15c207845a050aba8de42aca6bc1dd03e230c2a6ace1d0f6a3a9aa5fd4c3297d534ea69845d08d23882a69ce3d08ae3892a5fd4bf1c1d53463e987a4a99f1e8c70154cd8f6a3932a65c565036e0602a64c7d70faa081420886810cad531e33f87b11d0153163dd8e00a9871efc3d98e1aa9831eb470c54bf8f6a39d2a5ece431c5611646bb4e318cbe197471854b9879652e2a5dd4bb16f61b945ae54bb8dc61b845af52e7a44a247a6a3c06d014d350634a92e6992f0c247fa4b5187220e4c42d8def06a114ce64b86e51a8d144e8d991c70a66457a286c50d16a214145ae450d8a2614346a051e1a3c247fa5a4c5110a2e2d229efc01b27bd47868f08533230152e641087eea4c717d430e926311a54b4e9699338a5df0f2c40f92eea96f0d9c91054b587d23f8a984c7cb04be4c247da50bd9b461ddc85e54b387d2076a9c9c607272542560199094a9230edca48544d87c25132369c3790da54c161bf93049b6300f46d854b18066001263fc61118fd429e30290a692cf01ac4b3517f80fa45fa7b1c3dd1ec5329e1f18ca6a95f1594a4e547b896251ea655c3dd07b20f5c65554ad9e0211a479554ab8642255418f40af83a202baa54c5010962037a4acc61712b152461e09490a94f305c2b88c36a8ef07e4a3b54a58032003c06f4ebb85ae3aea09bc149026d02be05783ae92b325640fc89f49d770b5446c410d822a043475d46038c02180c5734fc99e4e04247e454a38ba2176c28054a18c2215daa4fce410729527603e844ea937006400780d6a9331aa432b46d5809e10c2133c2670da91c7638e842ea9175224780948b1e55525e31d844ea92b0f3c3f9439b87360e441905493893210442148656a7933d6424c52f9a7924be2a48c3c51915523e80881d31f015236238915aa91352248b38459232d522e22b8f10a9131194238914e826f14a409b548782ee4e029c2c349228e24f433e83248e0719dc9c28702a90b19c433a8320843b087402983248e3b015438e41f383c6185c31681f31565520e7558f2109963bfa9acc3cf1a1a1fca175c5fb09c50ba617482eaa47318fc91c42eb874e0bac9ac5481840a081c12e547f87360c9aa3ec431002a195aa3dc04d01bd0346068802aa8f30b9c1f98350826f0ba409b50c78c76431aa2ac1e303f25152008c011001e03fa956c3cd255951de0f189f0a8eb05bc0e152e9a5d2449aa34c2d728d151ce8c491b108ca3c7294ac1f9252951c67208320a8df078c0fc81f3171125e61e68978a8db0fcc3cb8c42a8d72cf43b78b44a8d3206446c546781962b6a38cc7d305ce1c62a32c67d0ef91c761e6804f00a61c72a31c44f0c8e14b2a30c149029603ea03bc07500ee4e02a2fc3b5077228b23cdd24b0f360ebaa2ec6470c761df296cc2050416195432192d8a8b7113c27d54598b1e2b72a2bcc3d0b22314aa2ac587185d514e191875d258d4ede1b18abaa58f4edc96354518bfe153aa27c365164d5136303816703b5512e2839398a4430f749108fe2a7ff4ffc5c5544987ba0f6c63453d5a7aa25fa9ffd3ff1119511e57081dd158d51167da924f157d510e92787e0a8830b7ca13543787de2f0aa1ac6b703094da633f877e92d750944b58656a57b01b49b480a69bd744ac822854d22310bb69538dea852300841768290853f50ec163829ea54f008400d80fe9a97490495385de92d735e401280fe918313dc24a429fa876230414f862d07022f2a460d43b0c5a0a7c1f791c91a9650d446082bb053e0fbc95e943104be25ac383833e92d71b841e1896a853f0a7c4a2c1df18d114be1de852e853f0a7ca1d452f8bde14ba14fc2c7053e18b495e82bb079623044a282ad286e50c412f870d07c651024a2c6d70dc625140ef8c4aa8832f744bf8899107e0a74086873ca87f17149a5543d830a106c8b2429f853e50ea369c16f0da5210e42191d0a87707d40ef8c30a87348cc96a429f858e18b41c0829f286b077c633429f853e23060ef8be4853f18b495e9435053e23041f691c91a9523061e19431118250de0ef8c20a86b)))) (q (q (ReplayFast.packedGroup 6 0x45326c6cc4d03c234726c5c63b0c8a1bfa045c059021611dc0454d6d80b635b2079c05f006603ca6bec6610d7135b60198197011935961e186e10bce1f825d8c6770fca4cba282c505252924ee36694150df524ae2fc94b892531a9449548e39c3a1efc74448d18ba2175c2ba8d651b0235b46b983350a8e33ea443cd7f0f5a1ee46c081291ae5212e73087ad0f72399c0948e5480cb0194a0046a391aa497c3438739242d0aa63eb87d305521a8a423ce890f5a3a8a3f5c8471ada115c6b547178fa21f4c41247158c5a07cca2346ab9b1635c42328e3c8d03390c71584531cb119fe239845b1c8519760828bb08cb71f543e986a50d5509be1378e190f72383a270c7d70faa104ca4c43298f6e39b2005c23b0496002a094c7d50fa604a20d2c7d50fa64e52094c6a50ac61e82090c4711c4900b66e58e2a8017093c09081a506521f5c3ea87d3040a002c01684130cae19fc74081290ae61e82094c7b11d0900b61278121001653246fe81a5049a390ca5e80371d0a531c32d400b89c204841278dfd00ba069419487d30d0618ec32d86a50d3e390c73e802d0f4a0cac18a888926c6002c6cd802f021e0934045845129d1002e73e8e43109636bc005845f1cb100b62a285671cda06b42318129001600b40178daf1b3609fc08c93308cb7048412781a51d0a1f543e88dc484f348a4304827889c30484126824f1aed110e2b387a0806f1a5403587d50fa61e8401b87a286971f5c3ea8413281104860d28329049a04842708d65069635aa216c11926290d2e126834b1ada1efc6b98565085a1f543e9844286971a2412684570f6a36041a587bf242e1eec6b988871afe36142b381631af90d2e22b806b0695138609081a506521f543e887bf0f6a1eec96084e089b7104c26d44e18faa1f4c7188e731d423a8c700856704f601743d08e9b0d4a392c38b8e6084df1efc3dd8e7282431a040d287d50fa204843dd877d1c01048632d826f29921a040d287d50fa2197434f877d0d02015421a81210f763982090c465024224d43dd8e9b0e6e1a348698da109c23a3a32ec26f0cb6069432e94df0d021f543e8877c8cbb11949fa465b8d0206943ea87d10efa09343dd8d7e84df1a04208824d034a1f5c2ed83ad0ba21724102826f1ada136c216c7b51b0109be137842d1c8e1fac3a98e50885b09bc0d2868108221f5c2ed83ad0ba2172410284db085a1fac3a994d4885b1ed4001426f834a09bc47185d10d02081420885c90fae176c1d684db0f6a530c73a426f834a10b4a648683065237e402e87b51c9a1a7c724865b126a24ec9119363062a1c541958da90cba38fc23c81ad04de023c6ca810104fe02b4913465d8fa6159c3d2465b9b1a434a216d4c90e621fac2168e470e66392434f94cc885b532434084110fae176c1d685d10b92081426d86a10f6a3a743998002834b0ca41268d671bea10b470394c90cba382434d86a11c22385c46894c90d42385c34d8e1100fa015420882050cb624d449d922326c61c546d388e31c1e11e40d28db9025600ac05690a31b21238e24090308cb7532434d8e111b1a196a32ec65d049e384232ec24d1ace37d402e84650cba0d2c32d4667805e0444045465ba1a638543f587531c3910b66fa865b1c12093c708865f049a359c22c869500ba10b432ec7310fd6385439c8e0c8cb71f5c3ea82050826196c70886752811196e6fa8329049a359c32d8e1b0d26104c238865d0d42385c333921711a31cc439987eb1c29199e238803500ba24ec9b1808b022a383232ec7d70faa081432b821f11c5196e3ea87d30ae6110e35287a0865309343ea83a10fa60e9c1a8824f0652359c6fa8e111b920174344865b1c36234432e8e070cce24ec22193631c1213cc35281990f56158c70746678faa1f4c90b87310fd649446cb8e1488871a2402e89351276488c96593631bc6110c0ae84f28cbb532434f8e170ba2081420885c90fae176c1d6868109b638241278e110faa1f4432e8e190cce086c9b4465d8cba384c70646678cce0e643e883a70446514a468c47108ca381c70486a52991196e12683291ace37d402e8dc9049e38449b8888926c6196c468845108e240c470348d18f5a38641118db900623f9a32dc24f065238446fa8dc926e2488c49a8689049a359c140865b1c2a11dc46848e38faa1f443d693691c31196e12783291c2237d46e49371110649941268d67050209fc70a8d9111c6381c6c6865b1bea37249b89223126a1e1c34489290d7236946cbc7331c2d238e017865b1b2d0ca6127832911c636dc6fe8dd100ba4a0c0cb888926c6371c7158035011a372e2358e589b8f093c3ea87d10d0237163d8877d1d0136de3da83288fd71f5c3e887ea9b4b1a84a648e2491c7093c12687b51aed221e3eb87d10e621ccc6bd87eb85024f42194c24f074e0e841a8824d0faa1f4c19487eb272a36023f5c4130fae176c3ea83ad0ba217243e982050fd637f46e38e0300b6065c35284db29921eac33f8df70ac638042798dfb110e21223f5c05d0fd61a947428dd902aa065c444936309e638d44718d8d88a240c2279c47109e51fae02e84130fae1f543e982052992195c33f87eb29be1eac2b187d50ba21f4c2eb87a30af11fae3f587d50fa637447428e2b1d02065c3d58035011a158c4248e6d110f49943c447eb8faa) (q (ReplayFast.packedGroup 6 0x175c02b807f00f639446ed82ab1d4e15ec19b854d19f608dca7284651af219cc74442ab8faa1f4c9c8405780ae3a9c15581a51ca10aae7028e1d0bb6174421b8695055622247cf8ddb00ea13f2155ce050d2a015c7538e1d001637cc01b8d8500661f543e99363212a39dc50d8ea30ad621d491182ab1f3e376c03a85671b661eac14a869f1d3d286e3e887d32789015e70280571c3a002c6f980371b0a00cc19a8713110649ec2b58ea3143601f47288a2726c9286e70e800b1be600dc6c280331c0a015c389888324f615ac751888926c6376c6b68197010e289c50d8e50944f4ec4a724a1b80f236cc0858e6a88871f541d087d3074e0d4c1a88699088528563ea87d10ce21df2502c00b1be61f4417983030e0a3a8a4ffc04500de06bc05349f58c761e8201bce1d13ea096474494d51cd600dc1208e04806f00dc3df8e76806f002c6f98661060a39447098e9f0d3e00da4face6b04b23a2422e84731ca239dc18294d493c313a473c9276933b267492b81e117c927763e887d3104d275e861800481a3005c06780d093a73f5c75e818b1d9d271e009935693771d7462149b9937226ec7bf84c11ee526ee26484cb22b526e68d98f8d098645a24d2d2951bba312a4cec1e303f22f6a4c8c54d2299262e3c68f6280531dd48144017802e00a46dc89a492bf20b419f49598a2224be6e38fb4925b183c40448e18b921744314465387d6194a401c36f25111fae3008fb48ebf2054497465386de3faa327c3e72611192604b8f208c831b8c772462f8fd60612271c45d08ee3bf2209c46b0309104692787f0828717b429181432179005e01489a5082217dc00b8dc50e8a4d1a208c01705aa005c38f8413005226946d386490ca6104453889f5138e16842d28a590f422954271909d0f1a29b47198e350c1a17e492044139c7a18bc01489a51b4e271c2d28185013e104a317ce3d002e00a44d28da7138e16940c284110c5e1d343a5875e8c5f027c4e344e39c42292220ac78d0f81104e00b841308223a743a49165232a116479441e7849a0012014c8e112bd0096a2190e8803f18543c04017803e10540f388031faa138c3e9862f1b42193c49680291b8a3f5400b8a1b140a27fc4dc81410dbe408a00bc9c71b8a3f5432080170ca600940ef81dd13c2274c4c589d70dbe0b343b780df1376032c3be8f94925b28540ee89dc8c9f18bc3e98da11faa138c6e2860f0ca616940c2864f07de2e9c4058d950792289c4968aab14562a2454b8bc7147924b628a850716922672327c64f0a0e27fc0f08a4e8c9f29940f08a148c5f192432084130822172c61489c70b4a1b14317818489c7193c32086fb0bee138a470c2d312b1200e4c882d311c1007e20a81e7125a007c517880311c2192432084130822183c68889c70b4a1b140c286290bee289c8c6915f08ae46f2688c5f91b220e5c9334a8d951a34448fb87b1227934463d687bb22952a368a492030f6a47d2401ca2f003e24b420a81e710062a3431088e0951b1f4c92080471a22289c40988e0945f24b432786410dfa007c4708fd50829007e169801e944f289c5558a2f0dc62a32496c92d003e0b34470492d803e10540f382cd0fa6192432084130822271c2d286c5030a18bc496401f803e10526cac5a1055a4ea26c8c5f91b2924b66d08413082245948ca845723891d7e496875e882b193c32484150c1a1cbc6c882c111c1364620a860d13211056324864f0e5e104c20a82af09f91fae3f594bc83cf36446d389a50826104424b80a3014a079a4c8c9a512bf078c4af41fb87722afa0f3c1e7137207ec4c841e783d6079c4c54b49882610448c091ab08b2027c79e495f83ee264200fc6150826007c20a802512be13ea286c50d0a162d2274ec41308223a7466784571fcf119477f4e9d882610448a6847123153a6ea3492fe9d1b0dbc2034e7d86c60fea73ac5ef0eea48fa489c25f122538fe1e38e3e934b269447044cf957e1b7c4b888f3099d39361e783229c971dbc7244a0f8f1a493491449a585a626940ef8a0e9c930ee48464e47877e490c6d14e3f85ce0dbc1914e0385ce0dbc1f58350938f271c4fa81f11371138e3278641082a104427192bb09c9371e94c861c9b4f369c7018dc70c55271e0f081dd138d386e3978e8c9b4f369c3068413003e105401284fd1b720abc07f45d38ba6189a6d3ce030c92190420984111b4e1b12701cd910826104424a4a27944e2a243728a2a944f1b7c3708a269b23061471f8d911c06096470d4e3f9c06119c23684551b22104c12c918a9c7b07d40f089909c37104c2088e1b22a211cc8a64e1b88c2116c8ae4e039b22104470d82591c0538c62fc860b0c453886527841b14a9386e2098411229e364412c919708d24622701ce0322b6115c8d84e0388ba114c8b34df9a912118c23c846f22a137de30985de9b9711542308f029b2336446e54dd588da3c4a6e5c4130822372c7808f1108a63c726e5c4130822372c22f846b229d372e209841122b611648c44dc78e9236e26e2c5f71a2136e6306926c9b6f18342ef4d919b22104c2088db688e311c49c14db79b6e3bf422d8efe9b6f119c22a8f0e9b2311bc6c84da986e6521a1c7c5f5071e4a4a6d3c0a3092d36963b792629b43188430f92409b2f218c481853a9b2b1f4c30792409b23104c208847508c6) (ReplayFast.packedGroup 6 0x1c120aac1a30fae1f440d28e0f1bf637340aa888324ca49ec9558dbd12aa389c0208d9d04d6258c11fce7111aa39520d2c7bf034a002c1d38399063e1f4438241a592aa49f470341a38016377c3df8de4825301140d7806e807b0484137802d805a096401e411b9c1e0c0c739408d811a046c63b86df18f5046e37286e119c102366718c7d0dc633aa01ec02d006e048401e808d1ae6359c3aa800b0faa0e641d087d1074e090c08d8d7f27e20a4c18f86990d3625541a994e311a1046e6b987bd1acd02366b38a15048635fc221936b0f62360201ec02d006e1d5409087d70fa2090c04689dd0886285416982c726d600f408d8e191c023a847308e8f066a04545998b350dc22bb208dca150236002c1d3839906421f440948e67022a2c8a094c0330f6237d4706811505f2372486289671c11046e0058ddf1bda1ec46f8408d805a00dc3aa85d10b921f443e982aa807b19bc3a786fc805b002c090803d04ba06146bb808d140a00b410384e11c2237440cb805b001637a401983a1074e19f4740856b10fa4d8c0438e5908ea042c7368daf1c8a0a9c6df408d9c22023442d8def0aca0ca4742408d801637a46bb80331c221f44721805f140a046c0c4808d109249ec2b58e81025238ac33687aa8253002c3ea83990fa20e9c4aa867d063e1dfa08dca051aee18bc0058399074e04a408d895506424a1a08dc00b1bd238441cc83a7063e046a094c00b1bd238441cc93410256046e0d18dc0807f1f3c3d48666807b048401b803d023609040058de91c221f443e98dfd00de004c02280491b8238ac01f887524464b2c0948183034a3a14389806b0f6e390ca658e6c834b151442d85671c8639b422a8d40825337f41d083a706560d4c6f1885b1c8501be03780a705ae0b4c413411b801637a40908e1107320e841d38dd102360bcc190831f12aa38ac120866d00820d446fe8067042e21d49118713123e3a140d28e428237374401e800b1bd2048470885db074217241d3812906060c047408dc112aa0114715824106a237f4199823f014e046c08e8e591b5e366c27281d90986306a11fc04500360542094c03d024209046e88e1107420e9c1a88dfd066606545d5403d824239640058de91c220e642e883a10b920e9c01e81af036e0c7c6e08e6d0c4a0c0430d8cdf0cfe216c74282411bfa0d4c19a8cc6807b00dc01e87530e9a528c73d8e59001637a42ed85c900da046c16582bf2632366c2748113025100f62e881851ba2048472c800b1bd238441cc85c9074e08fc715803d1cda18940e3861b12aa0c847408303181e339c0ec85151b5e046c58f403d8242061411f8e2b1ba239640058de91c220e641d381bd26f20c7c6e08e81007a0c041848e43001637a41208dfd25ce15aa184c57d1ba2020c70883a10fa21f4c1d38437060a11f4742835511ce23a419b920f2426300c6668cc9199643a439a9292847f374472c800b1bd238441cc83a1074e106423386811cda0c140de8e8506aa0c7c6e083370602300c66481d90a2a36bc08d8b14824304840c24129899209c45794121806e095c11f800b07320e9c0908de91cb237f4202884b04aa27745028d77025211ac08a80331d0a38ac17c8a1b1ba23a040dc856526a23704193819d06120b5c55c484b9cb239b423a82551aed048612a884b1436048423b84691ad504860908d7090971aac44384771095286e3ea87d128c91a06a698680940b1aac72c8d7708be390a4e5c6871af9238e3a28d4c908f11dc0c247ab9c3e085a3c4c775042d166623781848557189441240578d2a01ac84f403780ae3a2412b803680af015c6c28255006d015e02b8e51046f11940c24057802e1f5c3ea82ab00ae3a2434d86730cae00549f14057855608dc73b80571d4e1ab40c28e6b08ee36149bc88468557061471c82ab1d1211a473542ab9c720aac6c2846b1cd50aae12d8036846f015c75385d107420e9c2eb857d046e38e41558ddb0af2152c6f78e0506b60cf467d846d08de3a240788d84855708dc71c80571d4e00dc3d98e89055611bc12d8d848557005c03e80571d4e1ecc74481910d3615f43eb87d50ba217242cc86570c460aaa2ccc6710f5e3a8a11bc057046e1a6c2cc8ea6846f015c75382370b331ecc7444237802e15f402b8ea7006e1f5c3ea85d10bae19cc6bc865728fa113c91785790556096c11b42ab8fa629fc53c878f0b3229040bb89ca80af06140948e7700ae08de6c284751cd5015e01b805704b63a2202bc1291cee06142398e6a806f00dc70e805726d63a9c3d88a151d45015e70e87d10fa63a243dd94d5278a3a8a01bc237055639446f780371d12238ca6a85631ced00de11b82070556394427086a900ae38740058df3006e361401983a1074e19c43398ea31c7215ac43e88d70f1239dc15194af06a90aae11b82ab04863a22155ce1d001637cc01b8d850066119433082ab1bb635b4424927b140a085a155c237069e535211bc32b1c3a002c6f980371b0a00cc1d087d3074e38141a9835110b639446f18883111249ec9b1856b212a3a8c73b8a050ace085c35a86611d11015e70e800b1be600dc6c2803307421f4c1d38057065608dc1558e0506a205ec03e8e511bc6220c93d856b1d461ad450293e51d110aae1198056846f0e841d3835300f60d5202bce1d006e36143eb87d50ba2))) (q (ReplayFast.packedGroup 6 0x184c1e583ef102a1ea43af46a990261aa24c3c99b002e261a105ca3303f2005c51a42098412082c3e983ef075d2956328864b07de4bf2521c9a110aa0af416483910ca2190c0d489b50bf2290c409860f24ce3d6c37f4a43813e192c32183f706f252043628a278b4a4ac24e1c2df260d26d64da89c2942b169431549a185a621524c3c1f91341215642a898713f729e44cd498d86c648824c3c855131a261c0f189a0930f208450a8855131a0f2c3e8864b041219541058a27135e290c4c3896513321e8c3c78ea5075e0fb4a1289fb1329290e42a81dd1319289e42a898d10fe49fa4fdc28b1352194432587f50e1a1cbc7cd8fd303a607740ec90250c56261c0d9907a90ab27ec0fb8854942318047724a078b3e4ac2500c4170bbd27ee86f882113e127b60da81c10af10f4e9ea90e8802f26d400b81e1140e16841fc8a7905ae0f4a4f4c0bb0a5d0f4e50b860b0ca2190c00a8655104e28443138f5b14021df498086fb13f61b7c8f0401783c2285c2fa801707aa0fcc4f683631c921dbc5004017940e07842d090370fa60f4c5088a170ca2192c321865504163cec2e585f714021df400b86fb13f61dbc4f48a270dbe051c80f43d39422285c1db83f90ca2190c104820b13ca1bf448b86e112ea011c46683af07a6290c0bb8a5a9487295473e89ec85fb032c17e4a0783c226d453f8a430c1e192c3218015003a195454b8a11140e2aac2d2877d1402113c36293e3030a1dbc35b91a322ea114c8e04aab9422194432186550c4a1df450085f70ede160c37d89fb0dbe4772551c50703092a5e40b864b0caa37848fe92fe936b07c40f089b48ba7172c2e94a7983c207d44c6496d86e225b2521ca430caa192c3d08207041629e41ae836706a60e4496c81e113d129e653c8a7f83c2285a53cca7914fe07845034a7f8f1a29940f08a0094f3078450e4a4383c2290c1b189ec948729e45578aa314861e445328a9a94f307841ee8a7914fd2a262d2844e94ff3f8c5034a7983c225ec9098a17107a28021fac60f07e929c61e6828894db17b47254a658bda1dbc2c192d294b7081c1b9938107224b6252cc59f0c5529561ed83d713d9293e3e5825f0e1a0cea524c56309fd290616f864e940b097c96b499788d23e820d5c9ad0ee2265a0d4d47714b5068650281a1035206ac75e4a05940a3bc40cf8ec4940b069c0ce8ff6871725c44ba8891119a4f841c583fa93e3040450281f513e128f60ef8a17145f1b844f24a2b83be2842513c015004e054a50dca1b144e40242358ffc944f116422f8ffe94373b0475f84531d85285600a802301ae39bc9f64a0583c2077c4cd49dd9056499a3ccc7990d8d25b6117928892cf2de43c78b3092c7258c89887af227d258e3d887b723b92586a5d8af315f61b7c57e49558b1e3692494cdcb1df9239e00c800f01b1235630884470f0123460b383610f220f84916488785ce0dcc191484b8f9217b444f4809876652da3e7c775214d1eae338926a8f53048440547958f321e5408d41838306004c7d4479b85f6496a393c44729411c6e307881b07de202a363c61310111aae40983cf0fdd1aa630785f91016048440646818ee20d9c969467f8e521c9408d403f88d600fa076c03300ba03b418a408780b204240d380868ccf0a7c4d0465b820e25b232bc45d0a3223dca00462f88de3fc2090c69f24ce1b3409045d18d9a1a8408d410d821a3f220b9c16f02e603422dbc615095e1c9428044e18f4e1c643d044ad809e2d2c21a867d0fe5005e00b92ac88fb005c9ac4443802e5182216c0170f350e9e00b941e873b005ca114399802e1c9a19bc017270d0cd600b8f5c8653005c38d4327802e4e2207dc01701f50c7600b84ac8613005c18e42ab802e3432131c01704c5068e00b85b68243005c94f411b802e195a015c0170055016e02d8197010d01be143842c807b042c6d540378d2a01ac092923d1af900b601b8121005a00f40d181850d5a002c1d083a700de046c42d83532996097208dc06f07420e9c1a8865b0556286c08d830908d2536a184ca1b29b10aae03783a1074e0d4432d94c080df0e9c35586ad0d024de402483a10fa21f4c037835129821f543e982aa80df06dc03742ab8d8e1e8a0d1c185006e0484016803d03460904355426fa7e63a2a11fc523034b17b485e41a38d5237bc1d383a1295e158c1aa839d0fa21f4c15d82bf104d046e71a84691ccd00f601681210fae00f4103811b297e09bc49482aa8237068c01e8207005a048400581a51bca383c71382ab09c2046c42494bf10b637346b682411ae5046e0058de500821984932927b042e046c33b823e834b00f40168121034a0aae3ea85d10fa6175c4b094be834b00b4090800b034a1efc6ef41a5807a068c0168121006e081c27087bf0cb2381c02081a505561d4c3a68e151c1a385c26086851f410aae02081a50cb21f446a282a91c2e1a143dc92171f42386449b867724f638543728d9c834b1cc41548e170e661ee470a86771c31068e090802d007a068c3b3826e8347081c0d18e0f29c2386423684e10cfa381a0d1c7bf1ce6537400b82070fae1f5433e86570d4e52fa01ec02d0d5a0484005803d04b90556469924f245104a60219330807b00f416b82d50ba217243128b40807b00b4090803700160e643e887d3074e00f40aa8129063e) (q (ReplayFast.packedGroup 6 0x25a44d783c503be2afc4d549af950626b61e289a09353031426749a18f92103c20685ed133322f49dc49878f92103c20688bd113e25a44bd93390f5e48a245dd37310024d2a345c68b0f2a4ac431585c50bc22a640f08795081e1034535881b1562160c3e586091542227c9a5897b26651a2e34589991542182c3ca840f081a478c0f08a6b130e206c55887cb0c12111c95888bb27964c2a4cdc0a1023d266634581e1130e264c3e4840f081a212c529881b1046281c54e8a950bc217dc30488bb150625cc4cac6df2525212e204840f0ede17b4425499394ae2a4c40d85c10c122a924c3c7950c5525ae36f838e929f102420788bf8ede17b46c48e8a8d17181c207840b117e1f2c3c6854f121a1a2c35448bf8c0e103c205840d117e253c3e4889f121a153c3c385c103c2294c38d8a9c929f1e5455881e114d6239640d862a917f178443bc79525611a2e43b868a8f2b15f42cf85a503ba1e522e0c5ed0b8121de930897d296921563b785ed0a71212e29c890312de20f22e0c409081e10343e4876f0b8222fa3cac40f081610344ec89d50c0e1e54486854f27261e1c3c689c113c640d438d8813138a277c3e48e8b0bda423a3cac5ef0f2920c63b3892a8f2b1034207884b13be17e40d884090d5214e43e587670eea278c35589be8b6b0f1c970453f8a7e16d42a1475f85ce3932354c40d081e227a345c5b50b661e342a7467f8e7e253c874465580f20642328c5f90fe5192e1cd93808a0b14140c246438092124494b45d18096506c0a64517876a0fea129c32504a6073227cc9491296483c909939689b718340444015802a1d7a0b9c01502e511f600a85d08887005433f4401802a1e52090c01502410e9e00a86a881a30054068434b802a0d2a1cec01508f90e6600a9492866f00542214335802a136a194c015074d0c9e00a839c863b00541cc4309802a0cda155c0150669082e00a8328840f005419340fb802a03ea102c015063907b600a830883d7005415541a3802a068a08dc015023500ae00a802a80cf019c34541ab802a1b3434f84f91a9506a659d802783c22b6a011c5fb282100761f3921a802f097c85f4015802a005c4c3889d0351005e4c38015035606a49a382c90bf2005c01140159062009c4d0801d0356005408c81a912d626d200ac027003a17ec93b8643002a06a44da93110b4a4f8a013c1ab059206ac15e8987106207ac0138a6083d7261c4188516804f261c5128a690dc24a4c321865110621bf44c3801d03d628b4534945f004e44d40f641eb92ea23344b8883f1062261c32186510dfa06ac00e8993040e08140f58a251442517c96a835d04ba1ab439d87070e1a28c430a93cd10ee046489a41eb8c86194441886fd130e00741e18027226a20b2013c971112202ec5c5820a803b06ac16981ab059200744ca80238356239415e8854803b007440981a8803b06ac15e88311056290c328864b10621cbc4cd87d11332264c2fc840124960ec41e781ab1062008c00a80df0202192c3218207003a009c32a8205136a4ac479d85a50f421b14218844f030a054ca408a1b13ae36641ae81b903d626a400181d31ed23ac417c8f4c9353051c5118a370dc628ea200c60d0c9600742ee84fb256210044da499b859206aa4ccc1ab0ca2190c16486fe932b005c0d44993930e06ac04f89b4930f0b4c0d5496b8c1a192c00e93110f02168454441ed954e07b450b48e5944a032c525487793ca07b45144855946628945348a4b04be0f0c372933f0fe120c616b81aa84130f0c3f886e511c906ae10482d503551dfe1e687188ccf20c4a5a41eb94a22a449108a9a835707ac51581aa83d721540f581ab03be285a28bc0171059100679d8a8887fb0d9c1dc913325720e2443b41eb83d608264f881aa83d721540f583c9080606ac15d86430ca21bf400a802301ae192c32a896b147a3f440828f9883d72154328864b0c8607ac1fe82bb08020824925872f058e1bf44f38a1d277e2792200c8550ca2190c2008047058e1bf2200c40107fb077c0d541eb83560ffc1f783ed07fa199c0f58517143a279c5088401858e28ba1fec6550c86194432583ed12d60fbc52a83ff0356215416386fd07fa28744f389e50e1a1b848fd43fd802a008c1fe8a210dc23f44082889d01b63e621fec0e71fa63f4438686e1146106ae4fd81ab14f2266c1fe84010efd06ae42a898713f606ac20183ff0eff26a442a89ad0ca2192c32182bb058e265437e89930dc2011c104924b1c3626ba0d5c9fb135221544d687c90ca2192c32182070caa06ac1e3840714aa0fac1f783ed133226bc4b589950e1a442c7e99145051a0f0c1638992835727ec4d48855135a194432182c70dfa264c37086430caa1dfc0d591fe93f70b544fd488b86ce392242ac85523be215416a888a975717ec3f9406180c202ac7d94b498fca38ea0c1c1b703052c5631d8430939711944e5403d88be00f2579c147047d17360a38e7488e3118c6e5446988d211c205fc5cd017d200e1f5880280cb11740324ab98c1252ca17dc3bb05f509b6138826c851b0a541464aaf87124ff219dc7cb06752aae1ef92da8523073c14843358c220cd238ec9c90e390ba61d282e8952f0eec94d43a787e60e9a53fc38727ed296e1e192e2817f176405f4a3583ee50ea3d4c37f25e10c9e1f983268ebf) (ReplayFast.packedGroup 6 0x79426989eb14ee2a842c88993141127ae4d089db8b061aa22e0c38f09a618ac2be85c114ee276c3548a8093b70e3c26985c114ee18ac2be89c503461c6c53e87870f9226bc30389f88b834d1c4d0838f0bf217044ebc94f15411706315857d0d5217024eac7c90f0e26ba2e0c5f713aa17e4315857d138a17045478a8b0e361f243c389af0c0e27f22e0c5f713aa17e4315857d0a0e26844eb8ab10b82287a4ebc9c50e364e343c38aa90f92284c30389ae93ab27141c78aa5150a141c9c68a9e938b07944f981e513aa29bc1f489c493ab07944ea8fd514d527560f289f313420e3c0f28a5709a6291c2c085c18c0e1702474d21311d126860f289a114a526be207840b13d526864d78a9d03461c6c3c389a115321f242698a75071e2a4c207840b0b12280c30389ea935f0e3c54984d314ea26bc50149d194fa28644d7c3e9135d27161c78a5709a626bc52349b78c1a21b24c3c8211139215635b87c08d531f2c207840b081a18143c693e6871f0e3c2d08855071e16842be86a9130e07744258a18930f212c4ef46a98d52182c2fc862890ab27540ee8a028d530e3c35488211342206c2be840f081a212c42a8ab111fe1f2c45e8609143125ae204840b12d521562f786a9071e16842be8409081e14ec29c81410ece24ac4ef47958812103c42a46a983ca27cc1c785a103ba27121c7d31103ca134c3548987071e291c5268a6f0a0e22bc3ca438f8c164c44354898711ca2a3c1c7886d15610e3e269838f1501261e4c3862b1357208c40d8aac930f0794531903714dd1aa6354898716aa438455484d30c56208c54a89db1095261e30581e509a6291c53189bf14d6294c4a7c59110951aa63059311129e079426986a9148e293495885070bf21e563ca8a6a90db17e441086268d534c4426986a921c227f40c2838f14311aa63e586090d5225ec43683e90c12182c95885c50ff643a43c387070af2481c2d8494f8bc2189c0f2894f104217cc526494f8bea17cc54541e5930e079243bc40f081621da0f2c94f13ae26ac0f28a8f150e0f744d78a850c1627444df8a16929f275c4d581e5129e17e44c38a8f07ba26bc54289d12561261e4c389d703c2287a4c3c987262215f40f08a10930f4c442d081e1136d253e39889d7135607941fc8827130e253c44e8a8a930f1cc41fc89d7104e22744c34a17942e2a2a4ebc1e513ae286c7ea8a8a9437275c0f289ab142f2a0c4a7c591129d27460f285a113a1275e4eb857d2621275e50b89d693e34dec36249d79faa286a4e8c1f113a1261e0f28a828d17013c9bb41e58d16275c54a84d3130e07944ed88af13e1275e4c381e5206d12de40b860f0e3e378474b862326161a9425b49af8b1226ba4dfc5f91439261e4df89d71446280c3458a9503ca134c53a85891526166c4ea86091fca3cec54c85e1130d288e2698a218b2206124edc59114f5275e34589d713b6078450149db929e07944ed4a1d903a189a4edcfe5143526fe0f2868b155a2a744ed8fe5137d276e2698591150107960f2868b13b62ab42be8a9d129e477c55849db93b628742fc9366943b15f450b8a1b83c2286250bc1e1129e280a4f5c6a9206526de0f889b693b71a2c4ebc1e1142526fe4a78ab083cb15f44df85a113ae27540f28a0293af1a2c30589db2686253c4eb49bf8afa1a2c4df8a9f13d6253c8ef8aa093d715f44f54a11937e28224fdc42f228e003ca4b47ed8cfa1fb24f8ca95129e2aa24edc1f113b527ae4df8a9293cf012403980a69357134c0c2468b83c21a2a4a9c8c312a51a2e25a84d303e226dc3458a190bf24ac42be85a11faa28244df8a1e92d71adc23d4795881210344b5438f8dbe10242068507071d1a2e204840d13f227f4283896a89a71e541fc89ab0e62134c4f2868b143e28244df8583140527962cf8a070c5627662fc882689a7183c4d587950d161024207840d1faa286450185ed129e3a2c3b7857d12de25c484d890311e627f42a086df03a6134a4ebc1f113bd26ae4d587950d16284c50189d71412160c4a781f1143226dc2d288ae93af167c81b49ab8d16284c50f868b13ae286430689ab0f2a1a2c501894f0afa160c2ca862b0c4a28244db85c7088e02849b987490939275e3ca83dd0bf21a2c5038fe5141215f44d749c184ae095424f49bf87ba26be207840b135d26d63c693c31fc526be3c68fe30c0a4f0a4d5c9af135526c61738373106d26be0fa8794935b227ca0649ab8d16263a4d0c5f50bde2a6243bc6a9121a15423cac68b10ee28642fa87951342263c204840f14061dbc41e884b12de15f42ca8903136e15040508139028e07341be89ea8fc736243f149a18d1621dc3ca89a1143126a63b78d88934317d43458409081e280c41e876f12de240c29c857d262218ac4fe882314261024206850f12d521de870879593e61a2e34585f910ed1a2e0ee868b0f2a07844d0862b1046205c53786091359268634581e10f2a4c4430689a913561f243ca840f081a18942f088bd135e25a41e289a1157e2a524d6c9ad14a526ae3ca862b0bfa181c31285c50b8e26c43ca85fd0c4a171c2e286070c1218ac4f18aa5088e4d2c9b9884f0aee03e40bb8f9693531e54958862b0b8a171c2f089ab0c12181c4d889a9151d26c640d88bb14ad26a61e28409155a26c428789a893571f24207840d117a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ea461d44b030916ee28585bb11262e2a2f2c2d328dd16ee2f28907118616ea54fc3c528892a763728d5e95370f9c3e594409533097c9da446598d61fc45f340f38cc211940794a958dbe1b8c5d14a938dbe1b8c5f44a91a64a3d0a542c0c5248d279e06280cb15fd25b61f38b828b6b2e74542430d879a0c322c2c3eb0b69050e2c28142890b121489745d7890a279a1f8c3f112d902fe2eb80be84db1f24136428d8f960a321c5c3b50715265e32f89968d47114c3514a8f879e07ac3f744218dbe50b220fc421083e23b223fc6b7083611fa545c3632152219e4338a89876a4b521c7c3b9071d2a1e64f86df194112ce3868cae84cf12cc1334a85a64a11f23c2c3bd0f092a0e34d857494f70f8c53d4a818622475a53ec3eb1d1929ee1f38b0094f33ca4834818d202929dea2e8a8c94eb1afc08d472f8d9a1a5c3a1872e94df1a542224a6b8606325a534c613100215ea531c7b50f76473a530c77518b129763e98df6832f065c8304a578b864e9252ac613266928de2938a3694a7149c26e4a519eb2527a526c63f24a5292e2238856948f125c24e804f0d8210d24a3c63b128d11b623c846d1dfd1e6639487988113082c22580888e3b451c33e871c873b17ec1ce4a45a38a1ccc8e54a438526474251fc4ed0a3928f68e8912d14771ec48e94a39839e4f020e2c04900a6071251bc4a909f63a442214a33839649c40e34a318b8a1ac209fcd61158604fc58d4a2f893a125c3398434945b4edc55e4a2b86d6513a24dc25d1eb2126a514c5a30d862896052941894474cec66d876f19a5287e2e28f60943b2b7456b8e8b15c90c361d1830c8a7b1dbc29e426584ca1bea50dcccf08d23f9c8a64a1987ba0f9c65341039e523f2c0818f8882e305d40b8416b82d6485a50bc58f1859284e30b8a03858e2d020b8c171005520ee2dc81a48c7320ec31c49e3931228244108a028cdb4e8c60c4037808219b401b48898b221dd43e348398036113a36ec31510722222099c763026614b2359c6b30dba1d024efcd330f1e33c24e8cd570f1e34124c4c98905fa077c630498994120aec5018a0913be17dc4c489df1412280c4eb89a105fa17dc51381df13c648544e8433b8e1a097c19d89689423169484d49df9412284416782fd03be277a508ca0914060bf450c8a131422143c50b4a1989aa1c1c1e28a171d2a284a50bc1df1891284e0ef8c5e94230f1450881df17f242bc6244a1183be318a504ca0903ea0bf2506c36325a9282617e81df185d280e17e89f303be31724fec91713f34cf449849f383ee0bf24f5c515273123b641c88ec93c720f4629488b9116318a4efcbf9189224fc5f14429885230620f2c7d5251501860f28060801b0794006482f83ca20ba476c1e511d9276e0f293ee8c73079431c483983ca20e24ebc9af05fa077c5c845038a0605fa4eac6b70f8927465fc8c5f18c630f4386935e938b44d48489278935f07bc17e49ab8bda1ddc92d498fa26a263c93c49a3805a13d24d0c81b1139264e25084e8931f0044848498787e625ae40b92fe929f106429c42fba4261f2417d92ce89c34acc270488b8f1e307a43fc5950ede0e0c41e48778ede3eda418c77111150bf656f896b058e0bf44a7887716da21fc4b2882116e62cbc3d2878f113a2bdc5ac80dd0e8f032c7ce42fd95be25ac1638adf12d62dc457b883116e6253c56f81e30bea2db45d384d510362c7438388cf12e220fc4c38b6f17e61d1c17e49878dc21cec35b862b0b4a2d32418c98716de2b7c0f08b3f131e2bdc15b8b0b106245024c7cadf03c22cfc4c38b6f122e25a490782bb22822c2a4c3cadf03c20b5459f42fd96b2037417e496b83c22cfa4a8c9172466145a418c83112f5253e56281dd15bd23c6426924f215121de0f18ade90970f441d34831a42620f45b147958f0e194a3b2c3b912a11aa633e914683cb07940f181f913e607dc169898e8b8302ec36b86b089a7032c5c544cd8a4e1d920f2c1e5099a29740f08a0c899b079416989a303be2832207c44709524dba090c801024110366c385408817097c00e440981c623521c7d4390fe107964d0838f09a6102c53b859108160e3c4e286a9154a068c55089a10bde17040f28409081e103444e938d150a2a7c36f84cd11e250dc4818a39028e14ea205c6a90f2a181c425894f081620c40ad89e29063271435487951096253c303840b02ce29141f58157134217bc2e08377055a25941c98ab113aa0d52205c9a10bde2714204840f0816154443b890d0f9206c455888310a71253e30389a10bde2714204840f0816068c38d87870a9e26bc48687c9036207744ef853b174e051c51f484b8b0626823cac4d313f226842c086a903ca271450f81a314321e54482938d11d625ac50946a989a6061442589a10bde160435448e98afa18aa425c9a10bde0e3c2698a770f9617044e28409081e10342c8894f154217e449587670a7223fc45e85fd0c5117064e289a1071e134c41085c113ae29da2e0c1e50b8226842f789da8b83271440d882113420e3c2698aa515022ac44d58581107a23a44b541e5938a26841c784d303ca17b42e0884b10422744550484b83ca17849a345c1938a07942f08c29134217b42f58ab1130e2a3a0f2c9c513420e3c26985c11042206c0f28aa515022ac42c0884a83cb271441089a1071e) (ReplayFast.packedGroup 6 0x25c444882c117150ac615e82b089a7512c4a986ca85630ac469c438f86fe482a158cc31056233cc69a8cb50582321c2f983c10dc62e2c449884103ae04e4447894b111a242ca258d0f071e335c1bf920b1a4a168c9c98d2c871f14c469242b1996a321c69a8c310c2a0fcc371809f06f20b042f983c117162234449888f121621044a581d7289604e468781cd038615f42d181571a4a34b429885230c0e335c1588552811f0b24047421f83c2319a047c6d91932023c6ae8d5b193a087c15e8cc4843f0ee4269408f910e1b647d886d919321c0404780c684130ecc447885905ea4faa047c101105a3a6404f8f3d03c2023c104821f06fe4adc8a1420999520bcca01820918e62544661408f83c22fec4ce8c6707b250bc047421f99d231e4a01838f194908261d992d5118e484c55f8c9b2882341a047c3f3067e081c38386590412087c8758033042e21f49b1808f0a0e472a104cce918f232943b2825f0a0e082404780330ec11b6616486d892db1e449c98583121642d2499c1e1181d23862e68c548db31b64443c1e118c91d7e466872586ce145a36cc2bd0db2078463446d9876e17cc06381e1133a2fec06586e3114a224c4478841118e252c0eb81390c2a1b8c33f92d52896303c1ae8363187e0f3c9058c21013e0fcc44381c306121de43bd833f082e0ca47a387e707611b2e28392ec8cff0d9c96a44d58292052c01544af8e4a0c24221840109990ec6257893284c3128c38486d904c21b2a160c0cb190d0ac63c3875f0612203a063c0c705822d6456083b109aa208c5d0938d23be2d549a388e1159a2ecc2be859f030a106c3b782b10a1247444cc91650e0a1c7458e42b18ede172c559883d12d225bc907890321d248a4840853f0e0e1e1c55d813f0b561614158880289ab2b041d88b730cfe2a7c4b68b2917661b7c26a82b713ad2a7e33f8ab30c1225b45b983b116522ecc36f8ba9153d2ca63058b6e92db19fc5b9882117661b7c4b682bb13af077c594496d97662dcc559860905762a7a33fcb73159a068c40d8bb30dbe0b1c26a44118e1a19fa1d8cac107620b0c1d88b8d176a275c167896d16c610425dad38d159925b61f4896c971b0ec48ef8bb287630ec4560cac103be2e3255bc771077e199a54fca9f156d0ec65b990e113122ed41d84ba9856e135638080dd163a3e621d8d0e117524d1c2f08989159a2e845d984d507de1c6c3b786df0e0e1e1c3ed896f12064b4491f90cf06ba101c1d883c71d2a04fa5d4c98916e62ea45dacba10bd62ecc36f876f0fb625a490794b51e960aec5c14bb39596077c5cb4ba990362b325d0cb8f03be2b0a5b9d30f15912b3656681df173110462088b808c671f2c3c685230c661ffa5b8c5cd204214c25b7c5f9104218a25b6c4472616281a5b1c3e9296a10444bd90a5173d2d6616982c08a7b148c29e49999f1240ac8b248bb8a462662208c4111fc50b0616084ba84df0f7413742c185ae0b023f8c6e511761fc256fc6e50fe2032c45dd28112e10b0645d82c0952b167c24a4a49918e25de0d885cc91df3f8c4bb8b3e91770b2425d4855a96a1e342c4897d25a22152433ca070b3e17142e388bb0c5518b65ee836310cd16ce5b78b8a8b3b037c08f42c189760b0431644218e1a0092160c4d1018e0b0421085b317122e945cd83c30fb22a542f8891712d2242c07c859d0b561c1c39680251781167607c92b1268e209c2be8a4911021cb45dc878709fe181c21b859c8b670b045ac842189a21f6454a842117360f0c269c0cb095b2e2c4488971122d10862f8842112e222441dc87d9152a07842698b80858318b425d82c1095a13465b18b94895b031c2d984ad16da2e945c4860907d22e6c37180c70bf2183495880f90be6032c56f81850a0e512c5d9894b0e0e23bc268850095bf15f43068a0717722edc3c68fe30a4626b44be84a124c22b7c27e4b6d895a2d660f08ac7857a2e0a256c4ad0c5b2ed40f08b8c895b12ec2d982c10bf212b45ca8b8917020ed437180cb27fe2e2c302888f1722252c5ac44ad8c5a2db41e78ac716c6097c2fc92b10afa18248a0870d1dca25ec4be897f003a141c4479261107e038c0ec81850e76028c2cf86ad023e02ec25688a509322edc5dc8437188118b63168b9517122e045c283b701961b8c12f836704ee2dbe9478a888c5b18b45b6cb630dc62b1a5b1c1e117792d6650388c28c5b18b4563c1e1173518b630481e1177a2eb41dd80cb27fd16ce2d98bc103c22e621d3c3cf074d16ce2d990df058116ce40982c1977e07845cb40c78e2a42ac16c82c1018e0b3485540c7818e0b063168ac6818f031c16090aa818f2f3c5e68ba10dc642ac5d48b59158e0a7c28780c7127e2f4440a85b317a52d6616990aa969b195428049ad8f96148c4d64b3f8b065012594d3a7170516ce77285b3165116762ce8bb6965f167c98e46f587a21bd433887f288df45748d8846f1e3d24a6a458df912512c7606280cb156929263968881256203e4524435b87e6203c939835a955f1e1c5574ab18ae205745584b1ba6ca0a62585c3e70ffd2c061b8938095ef0dbc4c24adf886e153a562c15d02b62b52299c5331aa9138634f84e095631e4c8594aad8e0e16aa554c791184d2a9e3718d3a954b2f9c3728c6a845f08bc12e4aa181962b3a2f2c5e503e516ee1e080cb0dc6)) (q (ReplayFast.packedGroup 6 0xbee13682d71a6a335c03b8d37077e321c65a82fb00ee34dc37080bb09590bee08f809f21550bd60b7941284eb0efc3e492130f3509b61368932817302e41c6811e84db01dc10f82d705920af41b3826c8423097c37087c9042109b695f83b31c8e0fec6a988c719823254370825f05f5084613a82f504da0842451c225211109d63e48bc505ee4f4c13a488785f6231a3fec46d0ff921c6009800f030d11b6438846d08dd21c6233847308ea3c0a422cf1f28e6118478747fda95a3c723f7c053086105fe03e817e85a30b2416b8700859b1a7c08d407780ee0b344bb82d08fdb148c48793928fd305bc1a042d18fd201dc16682d081a7034c37c93d88fd317ec03b80d30df21ac23b0c53908323062253c6050b06148c7f189ad12f612840d8894f05d50036253800c8e57148c2c1854e8b830f3c98145bf8bde1b642e68523017623fc4c988bc8aab078462e407785ae01da093c6111472034203bc12700ee0b4c69a45418ece2eaa1adc4a905d50bbe1128da8811f023c0d381951db5023e77b8193208d01de16982bd024e01dc6798cb505de17040c4808f18620d6c383870d1a72185402a84a90a0234b407189531a490d6e0938c3100ee33cc6438cb505de17040c4808f078217ec04f835b013e0f7c1e080551a5a1504071807e8a8334942fd9393121a1854254888f0a02047c18480bb21ba525203bc2ef0b820624047812700ee15046184077996a1c3403b8d388a83049c65a82ef190e17040c4808f078217ec04f807706b734e410486090dae1d8203bc9b100ed0bbe15e82ee8683027c91542ef824e321c65a8cd7078230c41a08d390c120bbc5208cf285df049c65a83411a721c346188609190e097c2e08189011e17ec3e884a906b6184451c82ee86b717040c4808f024e32d41a08d391862321c12f8d2d0e1a18243c6882b003a038c0ec835b02e642821add07f062e41ea1a0c127196a30c46438cd70b820624047835b19ae33cc16f83e504be0f042fd87d10c2a12a4a0183411a5a0cd451c8d2501ee03440a385ef0eea0c2c93b88a1114e106433488f50b7e15021a0c2df07ca181c0b383410f22234407188ad11621e04a1389110aa90d6e2e08189011e0d6c0bb843314aa184c2fd87d109520cd451c80f709ee034451b8a6886b717040938d2d0312023c69286d901760d6a2fec3c12351170609394d7177513a63e5920f112a19a455787f885df0bbc00e4387870e2112257c8df12fd049e443812708fb0fe44ce41279332049a1adc5fb07e61ac4748835b0dd61bcc1038329253a1fa453981e486b718549e687810bf60fcc358811f1d221bcc23e82550482310a104c3cf13b9049e15e835b03c2049c1db8c6917f63084527872a824f12bc1ad81e107f2023c2fd83b70fa231a45fd870d04be08246078c55024e3174274888d12920dcc1e785fb07f220ac93386d70dd61cec9f58a8f013e1ab41069038824f0f3c12f8c690e1a51241fc86052692193c4be897f130649849688899119a0a641fd8c690c0a20ac3f7878d23f2160c3b3812712ae1f02104cbfb04be31a4a2483f9011e0edc1048c5d09d2231433f44e997f631a43869449241e22543fe829d0bfa038c200c4a90801082612f87cb0c0a4d24327897b1306223c46683fb0412170453f44af87f242aa1adc3f9011e10a41ad435f8b9a422c185435b87f2023c257805503c20edc5c98bfb04be12bc1ad8c21181e0b7c1af8a0d118e228c1858c5486b7184c1ec81770f3a26c46078c5506ce19fc46288c7112a228c1ad82dd061512be0f08bfb04be0f645c983f9011e17ec1db8c5d09d2308425792b70f22283446288c71192225444792d10e4a30fc0508c550b0650843e287670d5a525436b837f0b664fac05d820d023e4bd412e47258b122752257c1e109d22fec0f08c21181e0d7c1ec84af0a2d13a60f08b9307f2023c03b84e88d8f0fcc44a890b05320894a3c90bb251113a60f08c0f17f60f6439281e1181e12be46381b111c23172177c0e305dd100651c82ef8c2232fc3c085b5089a0bba02ac3cf0c2617ec3e884a9066a28e407a80f701a200ac35884e51d22014c3758055095e1004363880f0fca51fa19ac6130bf61f4425493cd0f0228e42db844d01a213a474884430802149c5398a5c80ff5134438933680ef0f3c17387a9013e0dcc1f9807f00ee03d401584d528e901fe04f8379023e05cc19a807e8853185407c89d6866b12a430a84fd0b6e0de419a43558fda306219ac61509520e5c1c983f30bf60d441aa8def0de610a419a46f38dd61bcc10242ef81a21ac203fc61509520fcc2fd87d1279a13f4090829106ae0d5403f82ef01a23a44193439d8de60e724ebc72d279926661fc94d692ef062485545b3876a16ca4a9d39325465132168c2d1011d224e26a81c28aab16fc2aa472b918a2832047c08f13490e3607b802a868718241f381670f261cac1a1897f071a237a047c893011e0b244a982bd1969254e6188c871a6a1b8c30482c107824ffa449c08f057a0b240f08c65076e0f745fd8be50e1a1b8c0658b8b111a223c90788c712961fe4a1985168ecb1c343b0c25f27fe007405d9200877b13dc08f42b1823216aa047c08f018e0b24158430b877a0c2a36cc52f20421732365c97712b90ac669c82b11f6232d46438d37078617c469a86e30fc2) (q (ReplayFast.packedGroup 6 0xab4478881f00aa23d42ff88d10c2e26742f2801f030a144446f861d0b0e249c49283cf107e4b442dd92950d6e1e443e085410e81007e27580a103c60ab440f88d10bca020402a88f50a8a185c4ce85bb252a0dfc06781cb039a05240c3807d00ea007a067c1e3055a185c4ce881f11a2015427588f511e2179446482090b0e17fc2dd9295019e0202104cd65084225bc4818746819f17ec1e785230f221f4c2a2861509520ba4067815703664334191890d0612108c0d88e2d0719033e30a839d0bf602840e181490296033c7f7844901a249da067c4a909f61e0408c82b301710206067837303c60ab440f80550bfe23d447088d101020f9c7a5897d13024984483861d0f1a06142ff85450c2e23242d385231c52153c0ab8453038e04e447740cf81020ab440f80550bfe078c47a88771302241c30e850512f6484c47888e111a206144ac85e507ce185c4ce8a8b11921acc2c383cf094d02060f182ad11c208241b980811192207c46880551e9625f4930897b03621e3427580a1055a23d42ff85231c52153c0ab8437038604e429d84191a2902061b984eb0142207c46883e703c60ab402a85ff0c2e267412f85e51f6a1c34453801d12fe4a54071889913360a640678173044a070c04084d491eb1514a2a42099d76078c156881f00aa21dc4bf889912f6484c44788e111a20f9c30b899d04be13ac2f280171aca229c0718587252a266c2fd80bb04121b5c1e0827691e307e460b45418dae1502470c1f9186d23260fc8c2c90ef07e4a53481f857a13aa3f9c78d15511e6e0fc8a168bcb07e461940df90e2529493a80de8b0f07e461a44eb855a2362232c78f0f890ab615685e4860f0f0c3ec8465189a25c4372830724b90ab616981e306720ab427593a10bce35944b789030576234402a84210b0e103c3a3c1d30a7913ae0f182ad0576234402a81f715ce3d2c4bd9213107a103a19cc1f7159d0ab616982ac85871b5c1c642ad8f360df41e381e309d62f2c19c82c3103e4bbc02a82ad01ba15143d281f715ce2b6c3c687468673078c19c840f83ee2b7219cc1e30bce0df45e587f30b1e103c4f985230576234412f8339065607dc573878d07ce3ed4386895912fa25fc93088991636514219cc25f03ee2b9c56a8a7b07821e343fd870d0c9e25f44bf926111320ce4866440f8a8a0aec20747f383ee180a3cdc1e303ee0b4c56747998ede199a1c6c5fb0fe60e341ad47958c2a0fcc1b982e7079e203c1a9830927651e2e21492948bbb256c3e044ab8bba12aa3adcd3102ce33da35ec0f90d7911962328c4c8e5f2a1c64946bd8e5a16aa359c83d18590c6e06280c317bd091618d82448d5f01749548226873b18ec31e839c88e3522c4948df908e23752353c45f232d1906830854d23111866834912d031e4052309c6bd0d82046a2ecc78721b5165e3538230893b0f1c53e4055881e127402a450b8e764c8c3e0449d85a627ca207c05511a2103c16a81e305a617941be8a130bce11fc5e584eb132a07dc4b88acf112217f223fc5e70a1607dc3018acf0c822b9a222c6c30939103e0f1805511a21114169840f03ee2b6a207c40f25de13ac9d081f7078a180c5738add109a0f9c478896915aa483c0bb87950ff5103e50983c70c2e179c23f85970bd2209427582ad0bb206142d1840f0c264d4ca1f45978bce17ec2f48613030a165c28881f70c0624bc57346139426168c46a840f088e4e74358872f014a127223fc5e714260fbc4d888c9239217a4275847f0bb206122f3c1f715c5176628886b703ee2b3c56e86e110ed11fe30985a3081e111c23f939f0ae913ae0fb8ae488ff1f4c2e285d911e9111602a81f385a607ca210c25f13f2359202ac42100a910f60fc8c2e88430b5c46c44018b4610021e9c70d07a5102e37083c30841015646888d903f20152130d45d0525015602a81e31865015602a81e3185d015602a826103c6185c4168c3528de111468486190f32102c21e8185185a1adc3b78a43238911161e285e70c2e11144d2850b09d51116a37843d030a14444aa8c2c887b168c470405580aa09860f18a1680ab078c30b82611a120154205c9a50b760b245ed4261a8de30b42f489ef0c2e102c4d2850b0c3a24844938907241e0984475883f0fd630dc4d88c170a4a1acc35789db11ba11140c2843d088e168c8c444458d6e106c23f847b00be1112292c76b0a4a1e2c171875a88170cd402a879b01c630dc2058bda91c304dc200c4470142235424b80f701ea238219ac6110fa217ec19a84008f3701543cd48f58c2612a446a84470bbe4e7451b48e1885600aa46fc5e71aca144474948d191a2078c0fb82d315a123460f181f917e123261f788151785102e386840a917b03140618c7691671e344ef44a78dde4eac3b384a686730ce414c48b18f222cda2edc365271512ae2ed84aa915b05045b544ad86c612b2453c6010e1a1b8c5e4479b8bf61be410444eb9d262afa256c79114c90e363b3894e84230eec1f2821085f70b7c1ef942709d509d646888b3284109b616982c9057a0b5c1368d3500ee34dc64386e11862335c65a825f07ca0e344bd8275228234e213ac26d05ae30c465a83e5190e01dc66b82fb01c609d21c6c3bf0f92356213ac25f1a6a34dc37083bf0f9217d448b827512d2225c334933705be1c1c67983f312bd) (ReplayFast.packedGroup 6 0x19fa069c81f0d66034c3f5924503c22f8c4ba88cd03c2078c15c8bf8903f207c35980d31062078415c8be8906307845ff8c591492078a40fc6b3248a25bc48185cd248a25d446681e103c62f8415c8bf684db005413647fd87e64a82359c2c90d651fae0f08c608fbf17d441847cf857a2fe2392c0f915591a2e00a89328b9f078460944718c0a11c437740d38b9e1a2c39280d30e8e1e6e0f08c1481a71c94069878b83c23032069c01500ee17e43c580d3144e0af41ee8fe312fe20fc0f08bed1812301c386850726b51e2e0f08c108e4b1c943a3878b03c2318a3c5c79b05721e2a3cdc1e3118e06c43cac5cd03c2316a3c5c1e118011d1e00a8fd500ed1c9600a80770bf21c943c58a270e8d1e2e3928741057a1dde0f086b706ce314c5fc88891fd2078a3a3c1e118791d060f08c5e8e4b00541b383dd00ee17e43c686051fc611c44be92d10dde1c9451381848ddf078462b468b8d161ace0f08bd68d17005403b868b03c23f545f5468b83c22f8c30286b28b9f00548ef807680471bbc0118a570d16173a359cbe308e22f8233fc67f18161dbc609467f8ee22982188c67f06211abe00187b323b90c46540831122721edc8f9467f8ece247418891d90f7a44ea237c6e3185507de0c287fd03ee19fc237846b22cd19fe23b948c8c3b00542be85a30f8e1adc5a7461ba42a512a30bcc151812302c60383dd083617ac47745819a26160469446039a76322c3718d1e8c030d844e145ff8c0e1f242f688ba8bd3160c62245e78f1a0fa462245e58f1a31122f1c5831b0e10222ddd37d0fbd16e600a8b648b4f0054692428f86c20a3a25fc589265112f63c688b0881b17b43bb84bd097e10344d5458f8dc21b7c64041a58a46160c0d245878b06102223dc015102a25945bc43398b9a2cf219ac767067107ce2549316824f049c19a415183a203fa00ac01508f6005446c412f825e054200ac2c7002a07ca2bfcb6712a62cca2a0c69d06ad14f6a4d936c824f17ec3e893c709520204093453183664f5a03fc3e500fd14463c6879119f114360a3841b1b2e14c20e2c871038914163e487771ec911fe20d818488f711eca3743df943232ec1ef8cf888f70b2400a44718b06262a236c0330d5d10863fa88b2881f0f6414c44098bda14f21fec60515610f6e3b883fc8767141496443398bde24520fcc60523f107de2be846c83c70ecc33f40b987b602e2040c0f7113500a64b18002803f11c40c2401583c600542108338802b108400a81e3081d00560f18029002a108400f81f70bc62b945699459028e02040fc80a505fa106498f402980520b540fb81e3005200542f18421003e2b4c5718775028e0e0415d8bcb15a2180c573847f04be0f9c8538adb243a102417e40158b1e07dc00a8421003e11ec28681e315a6150457281471075005600a81848a1b078c56c4015802a11ee16a8028802b07dc0148421003e144423d8815002a17ec28680dd1f12078ca33447b83c6178c5718ae708f6150e15d8ad08a230bf40f185ff15a62b8c2e685110362248c61c454195c6237c572450583c6179a275c871038504860a38120894f1dd46a4447b8c0225640c2442b82e6070a210c2d300511006095818684eb1dd41b0827487331c1451191fe867f1b94553430982ee48aa159c6e11aa108be1bc822e84fb213460941f98eee368c6c385428053236416b802881730fa41f28cba805317a40fc833f003e185c4ce88d90612078c2f280f917e200a461a8d65084225bc0e98903013e02e430d8511030a30b43bb81a50a86148c20c931f056502e60f185e50c2e26740fc8029186a007c18486e1105a1dc442191ca80530cfc0fc81e30bca236407c8bf10c2e267400f830900524a5421e8c2c80531f4419f80e303f2078c2f288d901f22fc430b899d04be100430a801f061217ec3cd80290a2206140508399056630b436c80550176305c358927707e60de4379827d08560bd405c40298bf623643e881e30bd200a423d818507320acc2ff861d124606c42e68c2c88f71adc23d402983c617a448289270c3a16e40148c2c88f712a4475883f0e7e1d0438386d709f60d6c21b841908f51006684921d186d00a60a38028873b46f48ae84cb1f010e662548a3908010cfe19f88d882df05bc015433f85ae07e400f83090732078c61982bd17e21fac4bd8861073a0cfa1ccc1e3003e0c2430b899d03f2232461988e107322fc421e9295214202ec21086d90b0e0cd4159443d8a6221942fe43998f360e643c5439d817642821ccc5e50b760e3615e8bf0869b07642a8433f8a5e2322184c1f903c63012161c153039e0d32159c1e308790ab64f38b60847f419c8dc8549232508261f387ce82430d8484240cf8176424a02ac2df00a902062bf823e80ab0d841af401f8bd2007c156946e803f020400f83f31d36078c156881f00aa23d42ff88d10c2e26742f285bb252a033c0c2851111be18742c38923124e0f3c0d8883f11921adc29182c30e81033e15681e30c2e267440f88d100aa13ac47a801f0bca16ec94a80810142033c2c384210176266c41683f3040e0cfc31f863b0c7a1b0427b8398819f207c02a81e3055a007c30b899d11a223d42f285bb252a02042a2839d0bf60f3c30a8795040a04843cb86f3240a48241d884810a5a04bc1c7401f803e0b5c275401f83c6)))) (q (q (ReplayFast.packedGroup 6 0x5600a83b920e91e2e0f084708eef183c98086248ee730440f08cd903be0b4c5904015802a4afa3afc0151a0501de00a80768eb7005495b40c7802a031a160c0150581195e00a86568e4f00544b3429f802a0a7a392c01519311bbe00a938e8d9700544cf46c7802a2cc235bc01516191a2e00a8bfa8a37005428d4681802a2dd2325c01516b5148600a85208c67005462a461b802a317230bc0151a5907f600a81fc8c07005462545e9802a30822eec015181d173e00a8c308b0300546324555802a2b822a9c0151a6d154600a8d1a8a77005469a4519802a2c7a286c01515f1142e00a8be48a0f005464844d3802a146225fc01516ed128e00a8cb488e300546334443802a34e221dc01518d1106e00a8b7887b700545a7439785ea054a0aac7bb0f6a05521c5c61b03f50e260a7813f204d0ac657381f5186d02b60568117282d0a6e61a82058142077c5a240a1802a34dc15880a11a62168423840a1986a0e2400a8545014234dc39883db05360e2c1cb82e706e6106c44e8827040a0fcc6f7917f06a1106e0508d130d6e34a439882b11a3e4e14283841b229a45746f790c50d361b1433a82930c950e5e1ed8d2919ee4e4c486888f10c2181c0508d130d6e17bc2a2875b0f22128c3b3895301c60a6c4b6835d057a027c1648cb9023e322ca4880bb04be4bac0eb438b802a34dc69480a11a2617bc30685230c0e10dc1c584bf040a33dc9c98953121a038c42b84ff09fa1e049a384a11a3e200444f85071cc90e2e00a80a11a2610ec21c84371a6e183469487310c0e34fc41383e91eb618a468f841b0715081600a83db05360dcc69b860d0142344c15886b71a520e5c3cb82051002110c7ad84d31a3e4e14a3c8507083606cc2854205802a0dcc69b860d0142344c35b8d2909b613fc9028d1f270a03d407b82050a0e106c26a850ba7ae4572269c0151a6e18340508d131eb6347c9c2809f0a0e090c50d44bf8f0e1e441cb8cf68947148c158857d0aa6242c2ee4397802a0fcc1ed829b06e60b9c3e982b11a6e183469485230c0e15142be90351102203c7f583530c4232e438381b307ca0b2411d8c8b064a261412f83970d8e108c44684a90bfa347a14dc3db0142344c69486b70c0e336c51185cd0db2215447f81b1017634fc435895d0536128c3c3854d110232e41f290e503b5128e158857d0f810a6e00a82b11a6e02846898d2919b6015467b8a2310aa34fc1f985cd0362257447f890b112a183429186b70c0e15f42a8854f02ae07643c38881101e32e4383888906ba0d5c112829a87b707745df42b1802a34dc306862505620e2616b8d3a856300541588d310142344c69b85f71a3e34a42c0850708360e248ad434d927a014c4e242b1802a34dc31580150142344c69b860b2136347c6948625069a16441c487530e9a0ac44dc434d802a34dc30580a11a26426c68f8d29083634ec2838591094509e62cf8b38814311c461a80151a6e169426980a104f234c2050c0151a6e0b5c69d85a509a634a42fb8d1f0142148c303858307b632e428582c91916180c25f85fd148e046444684371f9a242c1a6450b85921c021edc0151a6e169426983db0d7a34fa1edc0151a6e169416b8d3b09a60f6c4c0914121d21c9465c4279802a171469b8a4b10ce167c393934b01c634fc0ab878704f230d2269c015256234da1c4c0151a6e17dc20c8d1f08a210bc81588db00920b2464580cb1f163ab423b8388897f005469b85f71a3e322c30180cb1f191296337885c8947456c1c4893d03a6403a238cbbf03ba30d21edc9111a520f6c5df815b03f10f6e00a8d291a6e244405085a503f234a41f486050a8a055c3ad81cb06e60d74511878d0bd10e2e2f585830a461e34533930b0e0e1ffc319897b094612940d8853b0a72051409d876b0ee623b21c4d15b20563dfa08dc7d50fae046a1afc073089d0afe00a894484fb0054a18421f89de1472069c015043e155410f878b01a6078413e828b0f9d09f62fc91df144e317c3bb8c3c81a7034c10f878b0fd60ae40f082d718bd087e06980cf002a01dc345827d043e005415c81e1057e319213ec01500ee005410f8015257e1f7a067c0d308e2033c307827d06ce0ae41af8a111faa07840c2867f18b21b2c25f435f857207847ea8c4f16e2316215cc367152e1b841ed81d3071509f630783b506be17dc5088fd50c4a15f40f08c0b180e304c33f827d0d6e1b84256896f12e20ae4601435f8e6209ac0f08c091816032c371858306be16942698c0686bf22bc38087050cfe477215cd2d1107e0fcc28540cf81a6033c1b3880903c2316c2e6835f12120e243af40cf81a60ed40f08c1507ba18147f182b9244225ec4be8c1306ba0d8c43081b124c217e4601809f181617bc0fc89ad02ae12841a081c30b4a04e430b81d7019e2cfa238c0d30b9e11c4286868103c21ace7ea8c6a8d0317d4467896f12061734377450d8c1e0fd440b903726ce2fcc9a18a150afa178434081e1030a313c62c85230a191a061b388cf0d0225d43c3879103c2233481a8a8917dd11c606985cf0d661e540f0847118d91e560f0880923be31ba359c0d30b9e49144b4896f241e240c85c87948b9f1acc3cd8fd50b9d1e6e0f08c1107ea2fcc5f68adf18111ace35985cf03c2477c60846b38f360ae63ec83dd1fc625ec90988d303c2) (q (ReplayFast.packedGroup 6 0x17d420589170ee22a6420d896912de074c334890305ba20dc3ff42ef84be0bbc25f88770ede16e2177c49d07ca0fac23d86091f6a1c3490e85b912fa25fc0ec9261113207e414c82ef05f921de24e87310fb217d448b8825153225bc4d881d312061ffe17e923f0b711ace2e685b88d4f25ec909883d0b7116061e38af6895f0f9c25787fe8aa32074718453b90462852283c8770ee50b06160855088ef0b640b582d514690ece08083b285b311dc2a98477097e0b640b5447782d60b5403b8cec816f02dc1d743b3818a11ac283416b8b0214ec0b58101076511d6359847708ea1a9c788488983263b22443c63f13e921de3b887751aa921960ee80c690bb17e403b48338bee12a46db446b8186032c32542ad84d6030c156403b8076130c23581111065214e0ce81931fbd2116765818b1dbd20ee3868f84906b0dec18f441f883e291439a873723d91aee35d8a748fdb4c2c9a34459a21e446422c8eee81131bb404481ec86771b8419d87e08f2724f4217804903911c461ec825f110e2a22387c371212d1bd68398f37031a40720ccd0451dde066489146a788ee117479544778d6611d4239845b1e2511d623b84750d4d1ace422947308f2118c8c5468183e230b2282c1dd0a09152650393e289c7151c2a4907088d317e437a4329a8da0ca2212c425143611a42714627889a11242d6457f83e207746194525a22a449c2618f6e8a3f1474a31450583e230aa0d2ccb11966328c0a381a488af34cc1e98c2e88a7183443381688867219c4f244259436109423584531e251096781845f22a1107e8fd91f10e724732142c0b903b509961428264881b42442179377175510262e38d428647034c51143078b8e4b0a17dca1f1e7508e611c83f91b1908e668e8c4d03be05ae169800c80d3078403441698b4a21520a2c4251fc5033e2c18523136901a62c08545028a033c62b85230b0617bc11c8c6d07ba1814137878d1fc626b4635897d094217e41e792610a9e10dc03487670c1a13f417480f701ea13541bf832280d30f747f1897d24c207e42c186050a461e342a7806925a225ec0d890a7188a14e43e0836302d21a1c22b816a847308e461184ad0d6508e61db85ef0b06148c2a280cf07e60dcc1d38c6b109a1dbc4b78971120622442048539027210640e982bd212e2ff45f3825f114a0c1c36b87ea828b07c45ca400d95c61a0441a800d04722dec0a2840c8473107c17e81dd15921a0441a8965047210cc57d82fb05762c3a17dc8350d02068c5be87cb03ba2b244b28b330f2600341b082fa88670b1c41a440d8bea10cc20f82fd0c0e1a040068ab716fa183c313857d16ce051c29186d90a0a103444e8b5c8867107c17e8835001a1a0440d882116fa283c5bd441f83ba2b243408835001a182c07485a116f6107c313881b16fa214c9228b3312d20fac1bb8177137a483c0e5883b2451107e0068681106a077456480e916f605165b385f716ba2f1c1638afa8277206c21940e98c161684436400d8a3e2d0c00680e912f6484c340892b10ba2dea074c87716fa1dcc1e3908124522ccc3c382e706de4ecc401400d968621dc5be8773001a03a491487870f1e2ccc329817710c903a6340800d0c161d9c4bd921303ba2b242d0886d11a62dea006c76710ee2df434082fd001a2084a5a888916f5003643b8b7d05fa1e343b383e90c121dcc24e8b3304722d9c2bf81f9121a498448881b112fa14943ff88650b06148c3b9849d166621dc5be86090f96269c8e483ed0bde2c3c91f87ed0a7203a407587110e1e051409d841f001922264bd921311a521de3b9851f16861a045d3886583ba2b22355c5f90d55217641e8b6690af013c7af45119e8e4c12210c4210a2234ca42ac62b13b21892421c1f1018d0e1e263838712b520ee3c3804505ea4a42418c15b296a109621281f8903f077c2f447d783be142a397c1df0c0519b60a889e2826b0aec09a82d304fa1ada09ad0e10cda04d415d8bfe8cdb04d416982bb21c2077c58845b58952183409885b50a0104d616982c7057604d45ea81df15d1184e2fb866d226904d609a872f05a60b1c16a82bb113a184a333d49b216204c2309c6e10fb21c0406e8f99150a1f5c5834151a7aa246a09ac81b07861cbc37082d3057604d45848b130bda1dbc40f85f715a2009433386130e0e0bf401684db246a4c44254807902a2147240fd3af12e220fc3b785ed16260f0c3708b0728962c145688613804a199c3838b6d05f904d639786e10fb20b1c16a82bb026a1c04309932b0faf077c5fa4613826a0b1c16980dc855318ec9e7413590361f6439782d3058e0aec40f8135019a238c26d923500f2054209ac7d905a617dc25493110c1a100c40d840507fe0b1c16a82bb026a1f543eb86130552136c2408e5b24f10aa60058d4d264a0aa460c894d04b904d62fb8a07095218342ef88311a9a2e74358852d128604d41d74831a622136c91a807909024c6493c481f8dc2207c65e89eb1296484c48b481f8dc24ebc4b8883f13d606123f5c5f718311cbe16a82bb05a62c3c0ef8bfc85671cbc3f586e305651fae54e8d4e8fbf2a4c5ef86e1189d1f6e5528c4c8f9f25845a9864b0a1a1b8c34041f7893e07da3cdc2df12d20aec334825f0d6d0e0e1c187da8f2f017401f47958c0a3b9229dc1e10a75154e23881e10aa5) (ReplayFast.packedGroup 6 0x38c07b80f5053a0a5c26a8707044a435c0e184fb218a097200ac2c907f211f437090ab0c2e0a2c1fc826d06fe027c16483c50b4e17b43f0801512de25c44ce890311222e2c0f080bb0eb6074c2c3811f0c3603dc07a81771125185e30b82bd0d15185e0f0813505920f142d385ed24ae128c370891712d2483c07c842908860fa40128707197e185a2d3c2d30d72169a30bc6171fc6110a27ac1c3039a04dc06f84171bfe13d408f47dfa19211023edc6731e850b363ae82cc8faf50d455191248f9f3f5405746a78ece1dd43b78b170d4e15b23e4d15d1b26457a3e1c9a91d151ee62d080d28f67031461544e189c220323d7c74d0b611ea640b8a1489bf292c95842058c120fa40f084df04091e6e23f91708bcf1bbc2f38adc8ddf077c377475f835216e60fa85b88eaf077c0f0946a83d3288c33f81e916451cbe397875722c211548db475788b643548b6472fa336455423391908e4f11745d791608e2f42c438b47219a7a34bc3b98c33138633d238bc0f50b611be62af94568ddf07d461646b983c218ca228c4510d71146e228851a8a431144290459b88a21d5a284c451259911062288440830b14240c2458b8b36061228ac5150309107620e81848b13162c0c2455f8b120612231c46303091186230818488bf117c0c2445d88ba061222dc45b0309115622a8184887310e40c2447988f20612239c4730309138e271855e855b279c156400188ba0002235c5ed08d51bb6429884485f7168417d46cb8dae1f3a067c3dd019d1b1e3a48a90806f117401b422d8d2a08b235bc48d11b502263088088828b0f740a246b38312134a094c117025112963a184a487bf32ac1ef46aba68601da2b6c0a1168904ce2b681328d4f1aac00e43a7874e0072334c40b292913a61f384e88ccf18144d6422d80d640fc11646578316067c822435b8b6a0d6a325c6730fdd119e233818483330f143e48a05122d065e0cb81988b27164c0c2461d8c3a3f0c0848f1e8c3b045475c461393c628248f589888bcf078459e438b83c22d1a0b4cad70fb21cc45a08169030a209c44e81a90dbe0e2a0b4cad7168218340f88ab30e6205a22ddc1df186516e60ef8c2a8b230a7c057457185c604dc2cf9146861701d439042e185ae1b12075c5dd0bd210ec170828f0a160eec075830a85c320ac414873105c10c2e2ee88a10bd20d8416f830b0c65138e271906b0a9a47622afd05b232e152c8d24085810a06122aac7df0fb5152698085488393072406342ad855a324a28cc69b0a1b087c22744d3a5f607c4212c1dd15ad06b60e593de834307340d080c6832f10940d68196857f0afc0c244bd89ea087ca3144af884201a44e8449989924ba223bc1dd1809116686f8076884b3c740cd8ed4803b01dc00e440b90ba17e400e43db8cf22532000c4d30cae23e40008a5e83db12f417e411b8dda07b408d942886fb294c0f642e18fb211da15fc459195a3bac22f910c84fb28ac51642338a4a3dac2608f6c826f12642128184803b1c5409b80af0fb22d04170837d026a2f2c12f82bf0466207c23b87310e1a0a7c4f185710ebe1e94302897f003a20fc071935f030a02940864233815e2d041be8bcb057e0b8409a825f026e0fac24e840b13c605ac7a5878d0c0a1c344be801d095e498407382250c66380c0ab81f8826f02bc1e787d1026e143428c827d16822f2c15f86ef07b60b9c0bb849d0ca6380c12082330f5208ec184802b0642157c2ac81d109621f9c2ef43db85c21f6440f84770e1a2f744bf8899107e4cdc9af83db01c6061446a872e8a330df451a450d851604d45a0432f8b2a0cba25fc6e10e2111d630385e688d71dbc2dd441b89521834396888109b6140407e856887a3184c358866724690bbe37c83d105de1ac2206c89d018d0f8620691f507c2480a206c40d0f5a1ee48f3440da3ee1ebc8ed43e18f6647921edc6e30a1e1cf2011c81d00464d0a11ec8bd04790c6e18d8aa115b50e1e06280c3191d0cee0ee8c2e866340c4a55432f86ca1dbc1c387c2865b1e747ab42ef9832035420642e388ea2bc2170c28f0fad0b662978632851f0b2450140eb851e04d2057cb41026a1c545a082ef01d60b6436384bf05c2205420d83810aaa1c9c914897b111e18241e587d107fe0b1c28683c104be2a6c2fe864f0a32192c16e87a90b824f6405780d685c31cc43638555026a0a2c1c082c71796143420d87270782097c304870d0c9e12bc196935481d70bbc3638b4101d60f142fa87c9058e143409a82d504be05ac48b833b12d2106c29a94370a3103ae17786c716821554075881908361a9c84040eb8e2a2d041c08b410fb220941f7871702d60f143e4855505de1b1c1f087150d96100c09a86b30a320b1c28689170dc2097c4b4896f12e219a444a88ab12164b4444882dd05c20b8c4988a5b0f5211ac06080c9041a20d419081490ece3d1c2dc804727260ebc17e83db06620cbc196800315560a6493580eb0e121c2c32c88ec87b718747e791310056164405988d507b51ace1e287c90d8e0f84922879b058e1432177cb4105de0a2c09a42ef96821c542aa8a0305de11ee16a800c88170f2c9cd42ef8d6e143412f83c107ca0fac1bb82ef0a32102c25f8bcb083618243278fb50e1a0b744bd897f0362226414c822506a205dc35982fc8817097c1e083e50f92))) (q (ReplayFast.packedGroup 6 0xb5492a840b8486200a1ddc36f078e0dc416c829f08160b9c329879f28a64f7c9fc849d0c42208c0fb94850d890dc614f85f705b213a423882d306e2031c28283ff08fe164c1dd911102f2069c0cf8f01275a4002274c29f0c420b4c2fb82d9018e14141ff847f08e24594551847d85ae15fa238c371270910ee0ee8c36877714142c583bb08fe0ffe0ee80f88777413c0ca911085b30a7c2d0837302ee3d14205829f0b4205dc2e285c30af217dc0bb83730b42072c16c87870f2626c4120824d1b520e6c935867707760b2c41385e70ebe28843cd43bb877608160ef81e10bce08145a343bb81ba0b3c51089b90ebd0b661b98e030482072a14fc015015e077c51a828f00390a16701885b100509de04b8efa81d70a144518296818744948878baf2231007628582d5026a03ac0b5829f01861b5c37086e307fe101413b84710c06007440a85fb0bba10ec285870d0f960eec12f828b02024e7416c86050c262354a1a85150e7e252429a847c85b33ed44bd886105b103ae075850a84ef1464075c2d5053e10141ff80c3026a097c0b58c3b078211c413b801d102a223421d80eb0e1a13a228cc2d502d61b84371847127b2180a23ec4e90bd111ae794809723290ea61698715018e0ea444e43fb80f214621d4c81b0a960b4c41183a910421fd44f18bb307f60f145c7846b04da051c5c38139170a380c32985971c7d0fee4108bb313c6077c1e2847d15850ea616983a905760b1c06385f7185218345b782d30bee0fec89a84f90b6a136c953817e89a32dcc16984d086ab1d743c14207902617dc81a86f306aa081a320c60d0bee1e042da84811831152e5cc852b8a5607845e0454786ba0d5a295c2d315990c7612f89fc847f08fc320854b0a8e416207dc0fb1066136c295831c90332884377480d9efe3aac23c8f808fff3dc47c0927d1efd1fc6a2e83108b7707d42dd47e79e16435478c47e1a2c6464c04b8f268f333c5c86a8f248f174abc92a42838c1a0a0c85889f6850718343c082831bcd1af618286bc8ecb07d421045098a1211023adc37f0e091cf698880c68a1323dc29044f3806a197c27980c7109212d428447258a4223f4428808a8e3309ec278863f03551c460c980c68d7b37bc1ab4509a4ca142228dc8f70a351ae62b1880e8d5707845ef43d38dc60f4a345caa307391a067f18633a14a25ea30dcf332382117c8d14617828209b22f1c6a109ee113c2d3d4a5023d140e79191bf046e463a27ccd4d0d6112fe26184cb1e41128e78f84c91d5d11f62f6879887f7271ca4d850287734e744c742cf82a230b416782c717c10b3e0a88c2d01f22b7431982cf077231641e183fb08fa315c49f8c470bee30a462d83e70e1a13e439e8515144e07bc5c7447d82a20b5461643fb877231640a88c2d0dc20b5462b43b982a230b48708632859f054409a8c2c8583111c54a41738e320dc41ca415181f207d456e40f98c2e054460583670c660b042fc87d105922f841678c5702e6316c1ee83f902a2302c1dd83fb118a232c907883f101203e46298c4713ca1b8c46142c1859e315c0a88c0b05922f840b98c5b18b20f74a17417385922f840a88c0b059e315c319817317ee0b04409881b18b230b437083670e210b06319860f05922f840a882cf18ae3d6c62386e3058230b40d1867f0e0a1c048ff42c1859e315c1648be102e62fdc0a88c0b0c660d9c25f8fd518b105ce1648be102a2302c1678c570c6649bc409881b18b20ae461641518c2e0ee431982c107f205441678173104e183c62c8c570dc2245c4b48971112a22440f88b8f08522fdc12f83d9114a296c05d820d0c350b060a882c118b105ce0a88c590c6605cc62d860f1eb60b0616083b985922f82160c2cf18ae311c0fd8973108225c441f88910dbe17c41dc83f90c6617f406588c317ee0b040eb41738b4e05461698c2d09460b245f082cf18ae0ed41e786330bf2097c23e8c5b0c5a1c3460e85e3188e07c45c7809f1e76314c9a4860512fa487496880e302a21d9408f86d702e6499c30f834082a31e3484d857d142250d40a886d70cd21d9c3e045e385922f841678c570c6617e437185fd03e2223c5c7894b144e230a23ecfd50c650b3e2f18be108fa0b3c61645e38bc6185e1698c2c8bc7178c30b8c5a8bc718cc7ea863304d6178c5f98c468c2f18cc30686ab0c2d03e625486330c1a315c3fa83f92172314c0408a3901a244d436b89e5286a1cec07c870d17ed185e1fc85e70b4f0b5c2d345e383ea2b7462c8be101961fc425145a798b21fd41fc863318ae179c23e8be1122e25c4448860d0886311c2fe84a3857a2fda23ec3f90592179a221c8271eb503e607c9235226a1c1ca0742c18582031c0a081dd0d010b0630685a525621af442a40158582005403b878a802b0b0415e844307f200544d281e101961fc4345444385820b2423e42c18592110c03b82c105a60282160c2c1026a0af425142c18592005403b82d70e4a169c2f683c30fc225c44488b8b05a60b022e7c6a12939005616980770aa6005416b816a84db178c42640158592005413686e1088509b600a82c904da110e169925684db005430b826d07ca0b4c2e7426d8c2e169c2f683c50fc225c44488b8b0176296c1068969112a483c00a82d304be09b42e790ab2282110c30a861b89520a761bf809f023e) (q (ReplayFast.packedGroup 6 0x3f5407b82f10d6e3d640e1834f04b903be00a8063011a031c04f829305ae0b4c40982d1051a0cfc07785a50e0a288c07b91c71e721adc42391e881df00540468813018e018c04f8293051a0de43f480ee85e3027c16b893d01ed03be04f81a105a20b5c19f82d30e0a288c84180ef02a6471c79c8f950486093c029910721ce1e5c8be42938b420c22146c0d3018d05468de84131e6102ae6e981d51e4102360638063002a02343dc808d013e0c24069408d811a005416b82d310aa170c958408d86f20b5c16982c9002a16942d0808d0486364c055833f104e0e62055c1510d32342c05541518d8a0a4c44380ab8ca20e4c84c408d85a60af416482d7002a16942d0808d0afa02ac05c8151051a0b0c30382f10eea0bfc17b8c831a56349c3278cb085e31dcc6518c7519a20f4c66e42c399aa1dd4691428d851a0b0c1198c851a3232cc3718456858733746908c8d197610f4695428d9a7a34bc119c78d1fc620443e04151a86a1eec11c8d3d1a4e34bc7f185230bd611fc6c740ab85920b4c04680b9015634643eb8d2e8157181c2be81510fae34f469380ab0ee5054668b8cd11a4202ae3ba85e4811b30bc6158c37186611bc5f88aa30f29018e00a80c700c60d7404685a50b420704055815105ae0af412b837f0e8e0b4c3d284210466451c81589c913f64c940018721051a3cd47c991a523de1a348e1428d8e721ccc28142338f4a0b4c210823305a650d43904233a2ee3cd4107c4132385054600a85a102a102ae0638063015602320e2c5f108fe148c3e140ab802a16842d282d305ae095c1bf8517286a02aa0bac52308fe1dbc3f1415186fe034a046c0c7011a054400a830714b20b4c229874d26e5054600a863500c6031c16982c902a20b5c380825706fe1c140ba867f03c2288a0bad1c723d211cc8ee415185ae165a046c063018e023404f825703ee27ec17140dfa5620052046c063018e270406f81c50119037e063806306fe034c00a825713820b5c169867d0cf24abc95885f90646145c19f86ae811b4cb400a4063802a031c164809f02ea018c2d2920b039604ac4388187003201d42ce406382ea031c04f8063011a037a0a4c1d9208903de38282c90e020b4c19f8a2309d5037e0e581a100fa1002046c09f05ae005416982c901be1c0404680f70c1a01fc2f18191089e1a94496820f083e12ba07bc2c90e020cfc16982c9002a183403f85e3089e1a9449684210005023600a809f081e00b46f782c90c3e188404640df802a027c207802d1bde0b242fc84590c3e023603f8191089e097432384f500a20b0c24c407f801e03dc24c406382ea031c24d808d08b200542fc809f081e0b4c16b802d057a0b2430f8813026e0fdc3d2824f1b26018c02380030842034c1e786690ef20a4c322807f0386052417882450a5a02dc134407f859201fa031c0151026103c16982c900c6034c164840f026e364c1e786690ece054409c81c300ff037c9a0811f01ee061a031c7a507be11bc21087e100c608cc11c8caf1a3232046778d210e6a01fc1a183c1051908ce55184b9098a34bc69e86671a4d054616983df0afa0b241db823303c216cc0a8847f0a7e24244668e7c84670edc0f085b318a22634624408d818e00540ba809f0936103c16b82c9026e1e2c253861f0c4208cc04f813705ae09841698827049e0b24380808d101e0e6c19185dc811b0b2416b8701008e027c09b8261049e00b47a1863f011a4c1419281490a5a177c25884f10b390236164870105a60c8c04691c68bbb09cc8e344a785921c041198f3d2356025c8c0408d826e364c139850714462a8c35585dd011a1b8425345dd80061ec429a449b82ea031c04f801503960684095818700ea213a0bac0c7002a168431a80c7002a168431580c705a60b5c41382c90e020af404f85dd002a16840e581750342126c301893d0c6e1b6e36d8f2d1e0a49f479846db8db645a423c91728db707542cc91d48c6f0b5c13080288c070b5c063801505a6114a2fdcf590906097224dc1a1262615cc2f4849b092e1b0402987768bd324f42c745dd802a17742fc85968bbb3cec00a446f97b611bc61945b39846306c3718bd88b2f0b2411940b7816e177a2c7c58f1e2a3cb422a8f048b1f163c8b4846322a5163e2cc8097233115e6209902f22d114d677a8413222914960d0893d03ed083e380820f0005145e06982d305921c041918705067e47a2275d17d1e72104c8e34499823e178ca5442c380f203d427784d50585103e217893d09d50b9600294b100823bfa139c27322aa117c784427388261e62119c33f041f07842aa40ef839606840fb812b0c6d02ae069877319ea34bc02a8d2680c744ac77c845f223d005e29284990465001e1da825f0e1a1f2c1ec8517118a231c9078895149e223c3fc8017081e1a4c0318201062a216444188850eb24d74077800701560b942d98273041e1b6c4ed433f85a60b24050858f067e322228cc519033a062c76c451991123f6a19fc6e1067e08e2270c4e11015142e8d9918d295e4192251c4a31e6113a68ed88472375101e46d900087770eec8b891bb08263cba1ddc3bb22ca40bc78643bb88ce1664794437186e20a7c2fb82d9018e10941f583c706de4e141dd817b09d2101c310847103ed13a69fc824d0b01109697d842488e30dbc1e382e7290a) (ReplayFast.packedGroup 6 0x1a46198d271912028429183c30bfe4ebc3b785ed04da12844b4896f0272242c48193930a7233d420c814709ca03043b940c9802a007c003802317e602e42fb8f3b05a61d046974023804602e400f80c901ea01a2064c02301720054003801f0bee3cec09e874080470054011813d0c1a05ba060c11d06e610aa011c0b905a6030401182d71a79008e05c8015000e007c2fb8f3b05a6008c07a8d2e804752d44bd9213036202e400a80ef000e169400f82d3020203246698d27141e008c2b640c98172005407780070b4a007c16985cd107a336c0118772818302e400a8007003e17dc79d82d3059e30cc6178c37180a0b142f7814704122fc205cc01501de001c2d2801f0bee3cec2be82d301720b3c060943501921ee46028c2f0eea17340d8895d082a30da064c015018218340fe40c1802a03bc00380b9059e1cc42d2801f0bee3cec16982c90202183c7ea8629019212a421480c105d202ec08c811d06fe14043c088050e5237bca578351038604e42f7949103ae218443488c712ea21342b68bff141a3092064c015003e17dc0038fd501de02e41678f3b0afa0b4c3dc8c05185e2bcc05040b983c202e2060c9c50a2244d205cc015003e001c05c8fd501d60af407781270c3e17dc79d82d3059202840608c851966097c48b831d122612a41f281a481830b2400a801f000e02e47ea82d301420f14075837f013e0af407781270c3e1694398802d0bee3cec0608cb118e212a4136876f0dc204e411981c31e8e011c21140c1802a02e47ea82d301420f1400a80ef000e1694a1a82d30142027c09387310afa007c2fb82c90bea03046418523109a1dbc4b7823312063d1c3b040c187ca181c370825f122e066418e896912e2080c05d80c9018221ac44a883f023e1cec071870b289a076c14b816102ca1b720d2c9690176083444a829c81d7001c04f82bd002a03bc00f85f71e760b4c16487b9014206942be85f71e76169451180eb0e0a1e14a1a82331906334c37082110bea0e0a119c5a5286a1cc42be8523109a17b42ff826d12de128409c890325a214e43e3841906ba33f403181c3055252ba075cc851a46335437094350bda08441c140b9824e005407780070b4a007c2fb8f3b0afa0b4c13982bd017209ec0758d331966348c1618cd5286a115c38685ef028e1b5c42f89e9226903ae30382d3057a02e4003809f002a03bc2d2857d059250d41198cbb191a34ac66e825f0b9a09d43ba86d911fe06c467c80bb10d622544ae8379023e1f04071878701d508ce3e58fe30f1a08cc4bd897d24c24b443e2828d1906334c65882f7284d0a3630387750ed607e49c98c7519460db40b083c10c9e1f3445a427b802a1cc4077861f02dd09ce0778015000e1ee4093861f03fb1cc40b7c00706fe0af4169801f002a110c1e780ef0b4a17dc79d84a905d20cc493c811906b5049e00a889d003d001e15e8015003e0b4c0038b89024e14ac5f984d105922e6c7ea80a10dc217dc30786290fa62e94077857d095205bc5dc859f010228e4a1a8bb701a21dbc2f6913524f20e0c7a39031069a0d741088325175905be16980071712049c2958015003e2fcc26882c917363f5405083c3174a2edc3b785ed04da074c54c412785a60b240038b9b174a097c5c480ef002a007c3fa860901ea22742688827243a038c32081270b59001e0f0800681ef17dc27c913501ee271209ec0f5003d001e00a80070a96183c0b78787027a0f541ec880f0e5a2e0a09ec16f0f0e0b245c080070a96005409e881709a2204c5cb86e10c1e245c4a8897106c61ed441f8b870ffa1cea0b7c2c91702001c2a58015027a205c2688813172e1b841da89b301de15f415e8b8307b2245c489831d12a225bc4b881d300724b4441f816f286a167c5c7826d172105be3e0873b0eda1da42b5870b0e1218e209ec015000e007c2fb92f30a95001e00a801f000e227207bc2a9001e113c26d4007803e005407b913501ea13441ee87f50f960b245c083b505a6040441382bd170616d412f870d000e038c1ae8367266e04f45c2889705ba223c2e040f7803e03d400a87f5023203dc15e85b481ef03bc00a860d003e04643c085f71832120456387f505a6007c07a882701de00543068781246a1a84a5784d105922e04080828b0c5a049c5ce8b871bde09ec2a3800681eb12a400a860d113a1d4c3a6913502321402077c0152622007a069c1d9117221cc0fe408d8ee61b8c668407f80fe435422f8f0c80ff3c6c209915880c709cc8c88f25012e458200fc063002a031c16982c905ae027c1bc8293011a0b9c00f85a5270a01fc09b8243049e364c06980ef104e0f3c334831f0d6a06cc1ab40ef802a49a425340d38b4a183ca3c83f30a6227c203fc0150b4a027c14983791bde01fc90c8def002a0b24069844f0c1a126435280f502de0d5a069c0790b4d01fe16480150322183403f401f80c6023400a80c7013e0de416b82d3243e435c1a084d50296007c06f85c30bf221541688597145e034c24f80f504861b042db832881a7031c1bc8e410bf60d3c014401f802a027c149921f21ae135438b82d70592034c49e801f1b2617a2069c0d305ae005407788af0b2d03be16982d710aa0052069c60d0029023600a80ef0c56018c00a80c7013e0a4c0698015018e1694031808d01de40d41bc809f05ae))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc33886c1000e09640068155021903be077916082ab05ac0b2802d0c4200141818e5f00c63c941fd81091f8d043635f8007001a090c12c816b0d8200b412b80690cea19cc33786710cb21dcc3348827058e0f1c15d847106421b1c52683a502de188400282e502aa085c1fd90c510ea04340b0922300ce4a0c76a416f82d64c4406e8239001a03140b7819988fe14ca0b7cf790f6e3dca0b2c16b262208e4179800506060c048b09013029e11fc077809f1ac504f6887911904b204f20b0d0ed21fe1ec488041558cea01a412b86730ce21b040aa888324f609640a3415584ae01a433986c104b204640aa8140823304647734155823a056c787918f00ba4a0c34783150fc23e7c195815520b1056e08e806b123e378c389832b0fc24abc2b38ed5012e41320aac567255d05362359164828f001417280630ad605068879119027b025c77741279b76021a08fc06b14dd047608e915b1dfe118c8a6411d823a166404b9188823b3c3c22a8f1c81bf037c8af4119a1e2025c87b40f98aba16ba07ac82d00ee2d02077cf250b3246da048c2c9012103ae0f0856c81bf19248c640c9a0ca064c7904081902618c2034c6bf0d8201a40408239030a001c00640c1860a000a040c6730d7e01a4040816a81731aac6404069800e01a43608aa30a2a1ab405c80c1015e2d5c510876f107a25a44b7920f25a21f043c3871b16c22b6c8a0813481832a8c28a81a881731b0428a80af0ce6020633787ea80d31b0455185150ce619bc3388069000e02bc49587eb16bd01a6360851500d202bc03b855280d31b0455185150ce619bc00380690fd619bc3388b5f0bf219a4318881316322d8440486131e76210a034c7eb1675008e01190d508be3c12011d15308263c5200ad06903263ca2003c0150046001c16981f10675005616b80150592030406f8701010202e416984330b2e001c03480c881bf00540408b3881a307c40ee846e8193162ca1a913104ae4752060c0150bf2020495840b9800e0b4c2bf40a19d52132478a40818102001c169847c810300542cf800705a601a4040825904ae028446d80b91dde443c0c98097208a159488c40a1802a167c39880690102095c12c860b000e062406080c901a215944e980a1029d034600a8781023249e2064c0150fb636d426d40c1802a182c7ad40b995461412040c0150b3e0204a1a802d0c16001c0c480b901824b7c4e680c90a524dfc49e40c9869a0052060c19d032640447ec845f0aca402a05cc083026e15940c98099a0c6104c8284081802a167c169943500d2001c0408ef30fae047404c89c50a09020612a80150b3e0b4ca1a8f1f154602e4310802d0c16001c28283ff0952020451c814101a2278476340b9802a167ca1a8069227a095479b40a388fe4572050c0150c160b242fb84a9010202842cf889d005a28e406892790d6227147a3821c80d3001c169836b06d201a423b408f88fe1f22034c00706d601a404740a1a6220052047c02305a60304617406980d2001c1b2836b05a6030460b4069802a001c1b582d706ba0b4c16482e700d20e44047811d0146093412c8371073652ac8658f4709ce15fc28294350d15023e16b80a1002a167c034839105ce0d74198800706d60dc41f983a1073e0af40479325147e04dc34b82e0811f00542cf806907220b9c1ae8331000e0dac1b883f307420e7c15e82d30592023c05c8119043e49e409b8d93019215fc0d38aa32905032669084b3047102e600a82c9023e496491a947a811f00542cf800706ba02e42b2808e8173001c16982c9002a13fc09b84db0232364c0d38eb31e0e12fc28240a185ae01a41f980150c160b4c42a406986ba0b4c03480a116024a242b380b9104e18ac00a40b98ace005430585f90c49028603482e7057a001c1b5835d03120b4c1648015046a090411d8243017202843e883cf06420c7c3bd81eb0192037c7a382910da2053496f82eb0ae2012c1de40df800e0dac1698015017202841ae82e7079e0c843bc877b063e17e43e882c901923d1c06f81a7002a182c6ba82ab240a0ec410f8f5481bf001c169801501be167ca1a857e81931f4493486eb0d9e390412285d31d0e360c71b859f03a902e6003836b05a61f6441380b90fb2001c1b582d30592005444e8701067e107c8f68c3302aa34f205cc2c9002a3534992889d067e15c479e91ed2396111c423406985ce0af4003836b06ba0b4c164879d14aa0e9c1a982250482090c03481dd17b501a6080800706d60b4c2b68707002a0f0c0348c33196e0f9412f8299112e484c4268d2680d30f0c37080691296484c3ee87b10f76069c79a40698e0e1ceca1a859f2831008e16b8023000e0b4c08080c101d615b41e2861701f1008e00382d301d61d1c21d801500460b4c00380eb019202e407c82bd0bde05045f883e711de199c20c84a11151008e169800701d61d1c21d806901d60b4c1648bdb07821d1c61b80070afe11bc61580cb004503ae0f880068193001c0f880151faa02ec2fc800705a60b242bf80c1186e2f6c1e087cb0c0a008c36b846f01f217bc0a085bf03ae3014431866912060cd2011c60505a60b240118bda8183077400340b9800e01a60ad83e91fc625f493081f907fd008e9ff838c803f025c82c40078192005400f85f7000e008c7ea8bf3017203bc2be82d30592) (ReplayFast.packedGroup 6 0xdbc1e3806900ee172c31083af14a2021c03d824f02dd021e1f5836f03ee0114052824101c101de16383c706de0fac17382d5015e1274410881b00ba01a43808961008e01dc0b7824f049a08ec9c093c90256289c0bf407785ce0f1c1f583af093a206c1b780770c7a221c32982a1017e09a430680b680f7090c35a880280ef0b9c1f5849d10420dbc935865306a601ec513932680d326241d687d50756002c19080690e0225846cf82ad0f1a000c443877c80d30a2433b826480bb0b1c06e405b8ede2b92011c02301bd007600e805b234243548de405b9ba62ebc8c6401da2e6454c22e915e803314540c28238802f01a400b866f0d7e472c00c80070b21006633786730fd6183400b86710c6219d4034800504ae1b0432c80191c1644a4887813d0082001c12c824302aa3bbc87690c500ba411400e88752446019c89582a30ac601e444392af1f720cac1f98b5106a2089c1d184e11646039c33f401d800e08549628dc31ed9006633786730fd619c433a8069000a1964003825904860b9400c82150ad64b146e18f86803319d4034867305ca19bc3f580170d8221d443e922326c63ca41dd814d22064314941906923a6016c1518019001e01e406c8102802f001c33a80690d82095c3398671002e10dc00e8259028e21d4911815b0486046200ec017086e1b04339806904ae04f200bc63b0d8219c4337867300d2095c016801d002e188433a8005010e1fac03b881b01021afc0468e0b2252446486283fb208a3ee40ec855501de1684078810c81df411406381930cae3bbc7fa807327f1023631d86c10ce219bc339806904ae00b400e80170c4219d400280870fd601dc40d80810d7e023407791910eae043c0f4855525f203d2087d19102130c940f440ef8c2a0fec32a84f7073e1ae2046c63b0d8219c4337867300d2095c016801d002e188433a8005010e1fac03b881b01021afc0468fc71f7e43147d18195018e16840c881e90eae239c1ca8a710aa9023600e801700ee18ec36086710cde19cc0348257005a188433a8005010e1fac40d80810d7e0964046810f021203ba087d0c50cde19c47928ed5032a076406385550b4204360e1819103d2239c07ac30d044102361728147024e3c3a043c7eb0afa011c893915f238e01042b5887d26c602348c6850b07f606547e280c7010e16840788f20811b457c020856b10ea4b2c911843701be092487e808d123e378c2a290650656060a060c0c101df0034068c1a90dbe03ac57240c183ea16e42dd80918dbe0a6a00bc077003a19c4337808104ae01a433a86730d7e1b0432c80050fd6005c060809102aa0b94077856b10fa4d8c068800712c103468af91b30c5e3c82048c7eb0102024404f80c701ea471c068912681eb07742aa40d1a2be46cc22a819b231a1ec4832885b000502464b080908183096400386c10ce219cc03480ef0cea1964060811d089a095c35f866f00ee007400b881b0102185401686ad001a2c8c192839507360f3411082b505120e94025842d0962396c383873f1296484c3ab8a1c81831b04337867300d2095c00e87eb0c760304068811d293a065c0e440d1803a0344078884e81a301a433986c101a1030633980690d820304068c65504b20472060c2570d8218ec42780f1032252740d640178fd6206c04080170182456c8db91231ca6034411c850708fe0f340b98d2706c633fa068c00504d6367443e88d710f2250489191b7060601048d98e5301a2109c3d8876f23721b9c40086c92369034636f847f1a5233941b183cd02e63402060c81b103102e651085e6802f1fac40d8101000a037400b80b904b20554060816b1efd03061388513070d005e4dc80c502d6005a048d127238e1ef48d9401d8d7e03d4003801c811b047c3d880c1231901de337806900ee18ec360808d07f2095c893867322be19d40028671238e0c0c020856b10f622dc12c82431e4243f404b85990632142a046c07704ae01a433a86730cde19c435f882b104e19a42348005224e471c3f5830303b63e0c003823c80ef095c03486750ce619bc33886bf0cb2059400280770fd60434413866908d20244087800704b2090c16d828b01a20c0c11e808d1d563d9c1b1846c81a3443c0a48f6c812319a406e80d103620c0c1808091202506c606e86692252024453540d1811a1ee406880c6811b023463a410fa2c205247c3410d880619bc35f80770ce2194441382c70d7e19bc33886c100d201dc32886730fd60434159810f0362076e00380dc821f19bc33886c10d7e01a403b86510ce61fac1598827021a001c12c813505761b2c38686c7021e3c8a0d8c827057604d4363883a80ef20944158077003b02bc14781df003906960b086ca82df0e542c241658d7e19bc339806902ca05bc41387eb021a1ab40ccc2c7026a0acc208855482df18d40b2416b8f7a3e1a0b2c0690ce619bc33886bf0d8220944158077079602bc5d5828f01ba0ecc12c8f7f1d5616647b8416183be15520a4c4cb028309c405c410d84ae01a4339866f0ce21afc360810d02821dcc334882702d61fac88782c7033208e20a0c6bf02d61b04016825700d219cc33781610c421fac705910f047211fc12c814107f643147dc8149059d058635f825700d219c4179816b256244a42fc850682ab443c89185991ddd043635f80690cea)) (q (ReplayFast.packedGroup 6 0xa7a13cc279053d0d6e1e8829e86a722a414f434d99fa0a7a1a1c9a1053d0d06986829e867f154414f433b9bce0a7a19ac833053d0cb63f6829e85f70bec14f40e981d20a7a194c549053d0c8e204829e863f3d5414f4307860e0a7a18ec855053d0c662da829e861b261c14f430991ca0a7a180ca15053d0bfe433829e85ef2dbc14f42f590960a7a178ca11053d0bae4b5829e85d3271414f42e196aa0a7a16fc86d053d0b7626d829e826304c414f42d9896e0a7a16bd09b053d0b4e503829e85a3477c14f42c987ea0a7a162c71b053d0b0e44e829e858324ac14f42bda46a0a7a155d109053d0a8e7d7829e854348bc14f429d9e760a7a14dcfd5053d0a665d3829e852f2fcc14f4293915e0a7a148c5b1053d0a3e427829e851b4c0414f41a383460a7a145d279053d0a16305829e84f7187c14f42778b420a7a13ac59f053d09ce306829e84db169414f4269903a0a7a133c817053d0996307829e84bf204c14f424f90460a7a124c821053d08d640d829e846718ac14f42258c520a7a110c625053d087e311829e843b188414f42158bf20a7a108c5f7053d083e233910c841b0b246c54209a05e4752101d311053d045e14f85f724ee045c09841fd8e7a0a7a0f8c1f103fa3c9c6e98f3483fb075410741f1a2ee3c2c423916283d7117411b8f2683b7109425d40f7853e12a42fb860d01ee0f44a4d8d4d0552516a0ebd135053d01a60f68068825f04bc2ef41cfa5620a7a03bc077053d07269a3829e836341448bb854d22a105be8269059175e418a00cc01902de009a0d6c0170d89046e2548611023506a60c8800f1ebd067e79e91cb08be46aa0cdd0d51da5065e76f81951df5060e28d844082ff19e497241738042168c052830882df2a8c00c800c82d707440a6c1cf005504b68e0916124fa46da07fc1852635008614f85a1004205dc1f5829301360de44de92b105b2054c096824106a1008614f8293013616841bc89bd012605ac0a686110c564ac442a82d902a6008436980ff0f5d05ae196829e82cb50d40adc5bb0019055623f875e829b0a7c2d08177068105261bc813d802e04f20a3d1e5235a11548c2413d82421504362413ba05e116c2338efc824f021c3a782670d75048600b9254823f01fc0a640e388fe45b2057c0c705aa0b1c0068027132a25cc42086df008a0f142f980af01ea037438080cb1f32075c40d88ac80ab0774573404588f600961e280270be61b7c022802500aa038c568805d15a6009c15a80f5178e0b3a071c027078a2afc4b888910bfa0b1c07a4055804e17cc1e286df004a2afc4b4920f15aa0f8c9a24045808a1c342a140458e0e009c1e28abf12d2483c4359229008a1e3417e404583ba031c9148787015e168402281571572038c2d84045815e077417d80c6804f2b6c0228b19004e2cec057805516c22e9c432405595b6182402a8b5f023e2cac2b7897b242620f45ab411f808a2c64013805d167501560228b19004e2cec057882100aa12745954055804e2cec0578b5715b61e3c914897d24c24e4c17e80e910c9011656d804503c22cea022cadb10ca2d5c0578055165625945af83bf06ee21344b7890312d2483c1f582f315b6173417e813b0b4205dc4de8b61039648a40228787072d015616f836100aa21bc5af4055815e03a402a82fc81bf3c6c8ca884700fe037c8d39031252e001c0278f7d0222430442391a7023e0b2c07a82710ea246aa08fc9190d2e136a06fcf1b108e037c03f410f834e067c0ca8f1b201a27fc82f40f581de03d457740ef815e03bc17e860b021e2dbc57e410f81de0bf457a8acf015e047c576813b15fe0fa4304876f11a625a490787fb0f0e043c32981dd02ee2ad2087c0af15ea2b3c08f8aed02762bfc1f486090ede234c4b4920f0ff61e1c08781dd156a16840bb837705ea28ca08fc11f15fe18cc840411f8bda02bc0ee8ab5174e0484575410f815e0f541f783eb15fe2b3c57686090f1e043c41087fb15fa25ec909883d15e9043e0578af511d20b5456783ef15fe0fb4574800d228225ec909810f107a2bf2087cacf07de2bfc1f68ae9228225f496883eb15da02bc49580e90ece176c55a40ef81ea2bbc0778aeb15ea148c2c1810f15fe049c24e811f15da0fb45748acf272649844be82d517ba0032093c10f15fe02bc4108afd0d020fa4567411f81de2bac24e91c915da0ff455a410f81de2bac05781a3174e2bf455a810d878a185a081c01713e103d60f08ace81df03bc57e924512de240c2e68af481df03bc55a80af12ca068c5768aff0c022b3a077c3690b1a03bc05780f515fa068c57f8475159d03d61b4858d01de02bc07a8aff0bb21c6a07ac3690b1a438a077c0af0ece1dc44958afc81c3134c06340df91b6469a06cd12104ee445a05fc06b0fbd02de134929d246d023623f85bc810f005c7a1407b90364d32034c6cb0e02000a02ec05d1eb20b9c1b783c728e2160202ec069015e017403d8259165d01ee057805d058201a203bc4df11822db2034c05d015e127441082d508e20b1c380896100f60a1412086db0aca158c329405d80ba38fc1b783c7130a02bc24e882105ce0fac963823b13750176057849d10420b54173836f078e0174238806900ee0b1c03dc70112c2007203bc349295501a66f7828480bb02bc24e805d1036208416a82e707d6) (q (ReplayFast.packedGroup 6 0x2d208cc0910032023c13d85a9026e19bc92a8087035a1a7437d87e109f61a0c0ff81190fca1754031857b044e278c43a92230f220c52113c2e52856001210dd19323862ebc8b1420d8e020924074408f811e083422589470d361a940f9c9e30032092414d81f30182470a0f9c24902c9023e0f987010492001c047420fa86a08e2047c0190dae27243af8165011e179a0f9c1ad058e001c00c89c903d31d7c0b280a30bcd079e03c850c8123024412781c784920eb2048c9c9000e02440e3866f24aa06b44a3831f0526038c0f389e2838f272404880070299024600389c90e9e099c0e380e701d202444f1835903cd071e3a781c683cf03043af839b0bce11fc8b741d18c0a4d2491490b717e1071e4e481f6837740245d78ffe835f374c85641999ee6374c7c5417f88fe164c8ad4171849e49520b4c74f0465039e07383928277010c1088131183201b498c866f020e03ea08ec11d027604740b48f0121aa3c42074c4d30975036694b864300a60732060c78d02bd02e6074817f02e21a7434b800705ba03640cc80c104be02e20a3c76503d902e63af815f02b61e343c785e7017211fc879914f22d61c3411640c184b21a5c16e8171128e066407480070182163a06cc2570c761a5c16e8273043e085412c914702fe517406c87b1028d03a60d781710d2e001c12c82c7037603a4154858f05ba049a0ddc2c704b206bc34c82c502fe05c434b800704e60b7416f89471312163c3c682b2835f1a5c31d825704b2073416e87ee834343641f5920c83333eb43258257034105fe0b88697000e05fc16e801882ff1a648dc919308c6096479341718eaa08ca0b4c11d08be104c8a7415f82be05fa0b0c091014a026c13b8203085d057e0ef82b082ab05a4572414d8bce056c3af80b9286a11fc8b3412782c22582072c75f0bce11fc07240b182aa179a048c091014a02c40af8277050a088410a809f024e039638280b903d245b2058c277014a0c1c03b834d013e02c41c082d50032443c8ad87bf22b902c613b80a5060e01dc1a6809b013e02e48ad80190ebe26e416580b0812309dc052830700ee0d3404f80e50122006416a8259072e13043af409181ca09dc052828504420c1c03b834d013e02440a6875f02bf09dc18f82d501c50536183834d042a0e5c3af82d50612066411c40e584ee02941838077069a008404f86ad1ba649f40b880910ebe0e0407240b181ae0374058834c81cf039c239817081cf039c22d846722a1039e0e8915c81cb46c498d9285286a1a94a05823904ce46ea054c28501fe05340f940918122029425a843f0042027c13b847f165a095412c80a901ca0b1c1b18b3c81cb12d406e8af501961ffa054d12524fa448a048c259014a061425a843f04ee06bc05281bb04ee12d421f8185015201dc0e3809f01ba039403b80a5030a457c16382cb053a08542dd81f50121039604f84b501ba09ac052818508fe49f41678fc101ca039c12090f90d1208a4441927b1b3a079a054c27700ee029425a843f030a06ec0e3809f073a45747e1941701ba107423f80a9059e057c12090fa82bf039c0728277236202948ae8455231609ac100824d000a367443a9223105e089c114815f0d26418c2b991c2838f12d427b80ad02e20e720ddc0a5096a10fc13b82850376071a0e8c4552315071e0528185013e12d413b9417035d06ee0c284b50962140405681af818a1ffa0b8c39308c249f48a641278166111c0d740b3835e1a6c13b8021035a005c1a5837f04b20a7411981cd0396172c1338749029615cc0b88291024e02cc19b84cd07ee09120d7c28504ee0c7c2ba829d042a1eac0d7837f04a506be13b828502960c7c1198577035e04b424b875501c504b6339832881ff08440e8924881c70a140d68121150501de13b8233053a08541088077075604b41ca839e80ef0a74096839504ee08cc0fb81bb035e0beca03807704ee0c7c142812d035e15dc17d86a5053a084410a82d5061205cc52683450f4501de13b829d01c601dc10880ff0b71038e13b81f7013e0a741088215004e179c02d81c70172038a0e3c27700ed05fe1c58ae6825b05fc33b83a3074204b414e8211042a071c4bc8702838f05fc1d1829d0422085410d870282ff0e840968277038e0a74108817f042a08cc1d583a7092a1cbc10787bd07250e8e1d0827704660a7410a821107560e8c16a83ad858e1c021d5c74f128e02940d643a3853a085438283a1025a09dc0e3821102fe027c1d18495074f15cc18843a3842a1c140f4831110b61cba096c29d042205fc1428277013e08cc10a831f13da0dfc052825b07022ec40f480b9025a45b46e991d6874309dc14e8211074227241d19418874b078457243a384ee095c0e643a184ee08cc14e8211042a07dc1cfc74f0cde251c98e86c4872b014c480405b8eae016c2f3420f872a0e7c22d820e873f443c22a911887371be42af8a2103c2348a1ccc3590fe2113a1cbd1d522e6119c8de4395a236448c86a911087270e4c8ad914f08ba459a1c9c39323122ebc8d84393a1aa374c8cb429f937e0a7a06fc0df053d0e463f5829e8103020414f407b80f60a7a1c6d269053d0e1e318829e87071ea414f43778a760a7a141c283053d0dc61dc829e81f703ec14f4207840e0a7a1b6cfe5053d0dae4db829e86cf103414f43618836) (ReplayFast.packedGroup 6 0x282413380c1005a08747318123041e086a091c073216212140919277057a1bc409441058376099c1688277000e070416a8a0904da051c082811906be03c4a2e80c1225607ce53191c282330a7413b8a0904da030412c821a820b051c14e81bb04ce0b4413b800703820b540de826d060a221c935825900c3041403081190bce1eec29b915c828f0a740dd826705a20b5413b800704da051c182888724d609640f9414784da09dc0dd800704ce0b440e082d5141206dc0a380c1053a09640d8c23908ba43540d84239a2ae374c8d24231818228220a3c29d06be1af4078945d0472051a0ddc2d1038209b413b81bb060a0d7c0788a76837708c400382d5037609b413b82c3053a282406085e70ebe11fc8c341bb846206ec1688007058609dc443926b129a0b54136824503e707cc11cc05b030a1d7a0ddc1bb046308c41828de084631c7c19641bb85a209dc00381c105aa28240de826d05860a740dd823928ba08c41af82950182086a14ad45d06be09163a5832c8473093419241bb85860a741688277000e070416a8a09036e09b43828239037603c4546423985a21c14161829d038209b41828259047106ee6f58a3b037508e603081190f764712107c2c3010e0b72104d1af23a6117c7a041518212062c082401384220bec26e909102a2004c007851e8327173c0c94201805a08040f589fb05f6360c4238e868403104c6e98f3683d73c344239178821f043c89041d7895209cc5a682dc837746148d690d523a1045e08b936d051505be8348dd320e504260b781bb0212412a0e2cd4702610506098842e803f0504826801f1da905060a0845f0826412a0dfc20f20bd06ee6e990d520b50426084816e8187030c0dd9119108e44720ddc23708be449203ad02b205a09cc0988075009e13649f1830f0c7e28020cdc27309f5064e8438ee113f637fc15e84170422268a0c6c1eb23863cd422f91a482a3135c4e44105848a06ea04cc10501320754423904c8283066c768411388ba044c75440d3828208e4069845f1e6d05068e29195046e3ca2069c45d0471030e7778eed08ba3bca030c06101850326264814080c3018486a8dd3223902ae133888680c3444c22e910c804702ac03082b3004502ae03080ab1e2a3c8422e8f30815702ac423845f234102ae8de823723190116573804515c90186064806101560542064c0610192034c79084671e5a087479e417583b20b3c23f8007004d034e03080c90b32104c8d9821d239503260e4869b0eaa06b2030c04701920c0c069806103ae0e440278123252e0822091c3910952084428e82fa81a739ec71786730695018618180c9031a457c8b98579218a05d427784ed1f7a0ca4181915f021645ec2bc80c922e643148298def032243d410082950326034c8028031024601847bb800711cd034e06491730d360c0c8af8579018e06b46f790f502164314829902f037e0b5429a800705a2282419981d90ebe034c57281c50bcd05d60c6830322be15e40649173218a09cc1948b4d02ea021c0e441758606457c06491730caa3ef40858579218a414c81785e1042a001c0ec8ae5004e0bf416783c502e90ca613b8193018d06360c689fa860f48946d8418d860603242258307295e24f417288db20320634837430791b6082610491bc860703247828f31056719cc8a386730cc6075a064c0c91e0a0acc79684731e410ace1598565060624f428c82e486070acc2ab8d7b008e0cd2159cd7b008e0bec4fd40c9908e0acc19480c913f6011c18140c9860e211c2b280c88653211c23c91b2860f11e442391b3108e011c1728e5d060e0c562ab8334860f011c17283039cba0bee0eb8335009e4f8c31f863b107214b2172c0c704ee27ea159c84722bd064e82981931e090a76247843e84af044c013421380923eaa01cc43704b2090412682551fda40447f98ff908b6091434a901726f201247d4901b1a8e3f6433583031f3e220c93d856b042600e41358f4902624f6a129c461175e11747ff900f26f2095480987bb1fe90916122845d1ba63ff2122d00b21aa400a0f5c1eb1e32211c8c94097a30e46bc04b8f40847b1f843f3841308be455a11cd1a7108e3c6a116c22d04723c6c22d8f28847340bc2319194845b46ec797845f233d08a634d81ac835f06bc86842278d2e06b2107d05721aa41a20e3caa3287902460418a79108e1bd2047c753038e1d4c0478091041a09dc0db89c9000e00644f18227026e19bc92a81ad0fc2083c4a34227939206dca5790c510b6251c0f8820f85360302106c00701d1023e3a9808e828f051c8c191f31ba6473a08cc11903e707cc6e990d5234507ce8aa845d22e906ee0dd90108213117482841059daa3b446e98ed6811f2724003808f012209ec2d48019020a364c38086ff026e09243f2867b02320014084936100da4fec12a832514d6059411e8f8082130414380824901220a6c04786d709fe0834383827702ca056c336815e820b023c08484ff010e00640f9820f1f7650d40068105050e3dc2107cbaf20b23efc0ec82cf08fe083a0f9d0631f8645740ec82cf08fe19741438f8082334704393919082130a041358119012201b4047827b044e042400c82c7169205948e04109811e024413d826b023201b49fd8227056a1d9c05a8a0b257a09dc0e082c703e60422113c2b5010e)))) (q (q (ReplayFast.packedGroup 6 0xa41018051039e0c042e485cb03ee0b8c2028449039a072c095805302a6061c528858480a301440258203005227ec0fb405185c600a6003802900a2005c15d81cf051e125c008828c80a3018405c81ac8053012c030869b04660c2401487a50f420fac32682c704e6073c2e584030576079418b80b680530dac0308203075a012c1c081cb00fa073409581870466100c1c081cb04060734095836b08161c14841815300a2090c0b68289000e01840d280288097012c030806504ee0c7c071405980b22c8a032c381014a09dc0e6844701bd012e0b08381009501660ef867e809709dc10182770a4a09dc512403d8492093c16280688067149c2d6403184e60c72017c03120ba1a1c330802f1dba123c82a80410066265c228809d096a24dc49a8f4f24f64b2c6ce806504d64d847d24033806200bc76e848f20aa417402086a300061a1c330873720fe41e41209041024a00cc7d2806511ba0864932927b20fa1e242cd4033848241040358183096a130c7a7828726c100be82e86870d5a020c0178033007a04dc39887390e6e3e94001907f20f20abc3668b4b0cf2001c7a7811101e609ac16d82490df900c61368dd71bb2121c244848120e2419c76e90550cc200bc019873720fe41e410e827b09ee3e9402c808b09e600fc42480a11e9e49ec025821709da0bcc097402f908e00bc056903b019203147d2810b0e4900be423826d0d5a00bc01980311e9e40ec7ee814f062602aa064c115127223ec2908846818b19844e5845120ba1a1427b9078815b1ab41259071108e09d41369049034e0ea40558f4f0222001c13e823b06ad02ae82490710f7e1eec836907d20fe08748338007049a09fc11d8edd04460d5c0d38115108e070c13e82d30751028676e819d1fb901de86392390f410186030838300c20ddc03b80a1020209b405580c5186e18143c6836d186a03244bd890d0fee1c1c1a080ad0ddd0326909883d0bcd031603b81df014102b621b872a815701dc0fa80a080ef018403b8377000e2822050c00700c20e0c05680ab00c21b0c13680a503ee10641bb80a081570314055843700c20ddc06486050f1a52d44be92610e56179a064cad704de2b72062c0ab086e018405683770ada03145bf8605019e2da2062c38300c102b60308269060102ae030826d014a1112030c0ab00c20b8403b823304ce02b4062875505c503160038a0906f206d412d87a501b102b603080ab00ee031412a80ac818b08cc32a8087052102b603b806103ee080c4fd40ab85aa01dc06480ab1bde02b41a481a904ba012458a835e815b018410140ab80c202b406280aa81b3138c11f845d08e603048ce40c584221ac416e8745054102ae0648061018a0b8c02480770155031606280c980ee018405680c901ce096408e40c9800e282413982d905160a7c06c81f706b20d7c16590c7049a0394156855f250a1e340d780c9000503963ff819908e6119c7ba40d981e21d541dd40ab886219f40558310818b018406c40b38c3602cc11b845d1e4902ce78b8847232102b603080b3015a039c101902a815b03140219297015a08440b48a57044102b6062804300ee001c47380ad0505031603b80b3018a0b8c0828232818b047442b82e2816701dc101800711ce113c0c8863b0daa07dc0568043050501de142827705ae01dc51486a904ee236c0598267000e10bc164801107c20bac40382aa81670b2c514802100ee451c526800701ca0c6c03b8a290d52236c13b83e1049e09a4815843f000e02cc062805a81cb01dc51486a911b609dc0109147149a0f841278269087e2724011902b000e0394062c75f030a031440640e5804e03d437280ea81673ad47c784791f2101de13b807702c207da03bc27705c201dc1c8833f1452001c05980e481bf0b8c24b8053025902ae443830d255d02865b58b4716fe160c29188be80c309dc13682730142037c19180610e962d32030c27704da028406f83230226072405582d105aa0182089c2731bc21c7c35292dc80c3062413682e5086e09dc003898900c215f406081f10d4a113c03c85e702be16ac2918605019e1c1c391854f24c208144be8b0b17e1037e050818904da02ac172843704ee001c1688989005a09cc030857d049e099c10e87530182008c3aa81f10d4a1e84227876311ce1d7c2f3815f0dd2148c2f587cb0c0a177c2a784a1121d02ae13b800704da0b0c10882cb0ea60d6a050c277000e0b444c4806104da028410882970586083c16e824f026e1d1435880c1009e063444393e2814302843aa824481430184003826d026e451c4e486a9127a40ac05580df08ba211c08980a1004d037e01180df0946095c75740df822a117c01384c91ef502aea47806104da09dc06f82371e4a1eb405580d281bf0184136827723221eb406f80ab81560632082c08703ad018613b826d005a06ec10e810500c20d7c0398485024649dc021921080c304140dd821d000e01841ed81310d620b7403687232631018600381bb020a01840a3826704ee0b540db826d041e282406081b0828f0874133826d005a09dc1828887129a04c42548c1905ba01b408381aa80c304140dd826705a2070416a81bd04ee001c1368147060a221c4a6926b041e01820a3c1050376099c13b800703820b5450480c12256051c9bc864303e5051e136827705aa) (q (ReplayFast.packedGroup 6 0x410a01fc007003209cc01f821f0b8e0854252870103360a1c14082430906122c7a8903d2086415c3cb8ede807f19bc003801904e6014c24384930486415c2d48edf03fe1bfc14382811ea200fc81e40538026123c1b3848d20e6120482f90691dbe0454376805305863d6421a903d0cf23d4c39c907680fb08cc00982c3000e174203cc0af166901de1428275054501560f7805480531b34014406d8262031a02cc06100b210dc03685ad04b2039a036c059087e0164003843700c209cc3c0806d1a8e012408b4059886e01dc107843700f201a402c407b94120b044c4407991b601de21b806905c501d61838de280d73f845184069802616b2031c4050449016624b811c80a34f7c9fc404781020bd437f40298cee0b3200dc2030027001c00e82771412011c014825f00c209b402c8013003603040d9815702b6179c0af8165028a07e4930897d296a0744a538ad7056a08bc30e8515256a523a014c047042a072200dc06104da08a400d820f11b5006e030826d008e00a4114801a8053097c0144047802609b413b8047000e01440318871252d018e009827704da01640dc8047000e01440c9903104ba018c438814080c70a9c176405180c2004c136805903720144090822904c208f415f87b100c5014600e8061002609b402c8047005a09dc09b8def1bfe01f477094af082e18ec322818702b6059419a86fb283a1a2c3af404780c20074023882704f6004c02c826d07e6040c02881371dc252bc42d863b064d014600e8013037209b413b8061008e209c13d83f30206016400381b32062064c117825d01860d3c16d818d0e1e1ec438280b2808f0c8c023805904da018413984fb044e034a023c01303720164136827700c24314a57885b058651744a382011479007e1c3838d06a9004e003826d00260184113822905ba236c090805904ee00745048019047a007c05889908037048402c823d003a09dc1184013802609b400e8061000e0592009c06104da01a40038019005a09dc009801b058604c416e809510020c5c19a80fd0cb5006e009801d00d2001c030826d003200b402c82770d4a006c13982c3089e0cd407f800f00f2373c17480d7057a18746d6815b02c620040ec822b02a9004e00e827700d2001c504806104da00640168059002603040f88e8300a20632009c01d00d2001c030826d0032016414d815b0a2a220402d8013026e04c4059801126ed004e00e805b04da0994016805904ee37bc0239031002609743ad8e7e80d309b4016805904ee062472b8f1f00d2418c6f790fb00d6470c03a807704e6004c17c803522b901de03a8211031209dc1368059003a00b4034806b2386395c080861d1412030403c84bd11024a9a03ac18904da016400e806905ca457403a8101016101d6136805900d209dc0c482e522ba3c7c01a802d00d6470c6f790fb05f2418a035d0631cae1a9400d844f066a01e4172861d1f8605d48ae406980d2462c136801d04ee001c50484391e3e04dc818902b1392451c0028f8100461964138806b23864abc19580ed21f60d1c034826d026e451c13b806b23864abc00389c9004640c4002902b1f0209c478f918b003a282421c8659065603b487d834f127a070a035c26d026e01a435491c1000e462c00e82771412153483181b90f624492034c2771cb2395c19a82dd00d202541614069800e01641368277003a01a45044059836e0162034c1311cae396419a918b026e0634060854d06c2418c008807505d1006e2b4801b139d011e00e85e700ca016c023806906e651e2034ca09013201a40f083a5095a2b52023c70522ea3ccc209804680d32c9c0b38ad680cb029412c80590406027c00e8061087e053202cc09f00960874136827700ca016414e8049090a0f6c09882e906b601b415a931880cb09ec1368277003a018404380f10242075c0498019016a220408c4059813e00741368061005a012c10e827700b204240b28065003204c493b839100da041c021931902521bdc07d40659412395c8ae918b01621534098839105ba1c648e1405984da09dc04f804b00c20d7c03990b10136484402c801900c90166136802d043a09ec15e9277066a4cc498c836100b1019604f801d04da01840f4405985e2084400e806105de209a025c09f058608cc136829d00c200740ad85e7038e1d7a014c121044e4a9200ec0650702001c014826d00c200741328235053201ec38280590792089410880190e02049c8e3401d858e01a40328007005209b40258061003a06b41138149055206dc01181d7024d007600e806b00ca0e0400382bb005209b4025806101ee00643808127224e1ed48de401d80ca001c15d802904da012c03082c701ee0b1c014804b110e09b4030812100d201941c0800700ee049c8a38023036e1af400e406b80ca001c15d802904da012c030806a80d3019400382bb005209b4025806100d21e94035c2c701ee1c04093800280d307b40ef87f31115019610a8249039101461398012808f01648e0402980520184101809f008e029400c4047840608cc201836b0612012c014838100a20a4414780f1008e4a12028c20306d6012c0148381014a01b421f82590732039a023c06100a21c0434f80290096027c03283ed054a1e943d081e5024e011a032c04b00c20c5a028c04b00c20adc18b40298096) (ReplayFast.packedGroup 6 0x200a015c00700562da44188ae480570054003800d0dc20f0c3ee8969241e4d2409a401b802a001c006820304ea00b4a1a801b049200ac01ac01504ea0dd409e837504ea007c1e382e70ca6380c1988563048204da00fc007003a04fc00f402b84e609d40bc817b0aca159c2ad80ff0056001c124801d058e00d409f820f003d00d600a837507d60f1c17383f127ba0cc42558f470699007e003801d16461c140a7901a8037001c00a8275003a12740028567029e04fc80e81ad0d3a00ca007c015000e003c13c83eb001a2dac00d849d078e0b9c1b7824906622dfc3b785ed05760b1c09a84ab01ea2a6405d8352803709cc0038b6b003a152c59283690035003e1398007003e001c17e801d0a9604345b540038006003c1398007068600742a58b3706ca000413c8b6b0037006c00fc2f716fd006e00a8007003a152c006943510fd003e0038b2700362af400f82fd02ba000c5a38791053615b459e8365001d007e13c8015000e006c0018b4704fa2af40069435167a1f3c43f856c802309cc254801d04221f441248a3900220a840be801f09f9004603b8004800709cc003803d0006004417881da80230054003803d00062c0c0068ad7228225f49688b27040615f4009827d286a1192001c7f5003a000413c802d000e005413982790952080c01a80111a8e0ba472d931926a613dc001830a806b09cc00a80070952084427e831918fe155c31386b1019a035401a403d8576001c101801303b500ee0038ae503ba2b2a01cc00707f2006c0744001800e07b40004037826e07dc01b8e591cae147201bc0370a3a35bc0ea8e22806f35c40ea8e24806b0844054403386ea0682017c013071d007e00993ba802f005c0b840098026002200ac00700c20b54074400f865e0e14263400980ca072a001c007095209cc27e80fd001e149c16e801304ea000c9f182c301d2093c11a9324800709d416e81370d2e12a41a68137011206b2000c001000e00a400181ef1589000e00389ae800300040f7802880031e9400e81810052000400f8edd002a08441398dd9000641c40788491000e04ec1454003a0ce0934110802f2075000600387a5003a060483382d5001a002483887390e6e00040019079049200f415b893a803f09cc3d280290422018c0d39048802b162c2d6906c80131e9400e818120ce005412c8008802b001c00e81810f4a0004163803c8013045476e4005800a01941b38007000a019411980090002062c0ca801f04b600cc03993fb002900ce032805102a1007e7fd9117225a4fe486a8073021d005680390151ba64072004c007000a012c0028255000a012405380710bae000400f80090a8a190c9bb8015006600e488280bd227900ce002800108ba094c89680bd2205005689091ad0f76469a004c01f000a012405380711a8e175c00a8001001208cc9bc807b006618640ae8035201a117401c4035831e44848a4807521dd00ce6a3806c803f24f40028049003d005600283490092005400fc5d7038900560258005806a004c00286ad01a600547948dd31e1a007c063893d0dd9007e6c186ad003e034a00ac0130d5a00b40ea884722ca39a400a80130075007e009802d002b0c542d64005806a01a40028f37003e3ca401a80331e36236c7868013002a00042b18f41032e1bb41238251029e3ba477182f300ce01049f44033886e236c03f401f800a3cdc01a8d831e5200b400f807f0ce600ca00fc0350422004c0214015800a00d400980c7042200540218f1a802b001479b80350002004c0638015035a360c794802d086e016403f828506fa19cc02390311fc2067c00f82cb1dc63adc138926b17462e7c3b78f3e802b1a7434d86991dd23c6c104833d0a9a015a002c035005a000401b8e69238a0054348901514f21adc01f9195000a474c023869d269e440a023c03f12320164142837d00d615ea002c02d1cd21adc01f91950ce6004c34c812100b20a141be855926fe40c48e5801f1f120b2c002827124d62e8c5cf876f23a100fe10880130d3600fc07c81e72799005601a811f0452004c07c8e6900a600540634037806a000401b80470026047c07c8229082638dc38880538d3608441c884a90e86046c5a6404788be00d4016867311b6011c727803380260b7419a82270066082a023c01311b60844021c0f9044900fe11482110e863f843584037882600d400981eb006e00ee063893d012100de01a80130b5a3a1c069802d062900d611683bb006a00dc01d91c5205e3cda01dc47908e63ca201bc22d077600d42748f2e806b00d4142821f0422236a01ac2a1035100a600e83a8800341a41618233000200a476f8847082641cc46d905680530004014821320ae09640b74029a0be06fc22e8fad20e5000613a805320ae00d4249848920e6417c01480010982130c83b8f510086001c143806f01b612c419d4029a0be1a1c13987310e721cdc83b907b0b5209340038241207a410c01b80bf05fa0cac3c8907f0d3e1e9c3d28029255e3b344038046806b014c82b8013018e3b7c01a848720e600ec39c873720ee41ec00384f71f4e042c01384c31ea20a1c06e403b8cbe3b7c01d8f5100fa1bb201acedf00a6417c09b803500be090c8218695022a142201ac731000e006401f90770466014c243849320ae417c76f84c10cca00d401381250486))) (q (ReplayFast.packedGroup 5 0x1c00180190012009c00691bd0dbe1b2c5b4801b0145003e00a8007001e0034a1a80030032002400e80c700161fd42b28229006a418c022815900f1008e00780050aca159c00a8007001a50d40058009000600740638023035a236c34e803300f20d943c7914b04b6025a011c0070016002400e800323ee007c3c7805d00f1003e1398007002a0024001801d018e0034007821f0b161714071943523b5003e00a800700160024001800d001e00860128b68801f001c00a8003011e0064004801d018e009c006800f0d9650d40bf801b8012000c46d871d003d003e0038003004e11fc004801d018e164c011843f22d1002600380090006003c21280c6801f005413980130056002e003800f0006002c00e8055018d003e00380150016068c11a8003001e03bc4b08701000e000c06e802701963e62007c2c70017001c0048b47000e1f3c00380090016003c59e85830035003e003800914422cf2005c007002a00242b6800d0006009c4ca897111e625bc481800b000e00240078b170036005400380090ada00340018027132a25bc4818338801f00540038009001e2af4009856d001a000c013899512de240c052802f0272052c59e8a2f0b0e0082007c015000e00242b6800d0006009c4ca897111e625bc481800f00172cf400380090d4e002a007c00700120bfc007400b802a001c00180270be2003436f8019011900260058273002a0fe401c8015000e00241fc8013001a000c0138293076e0e9406881fb0be225bc4ba8903119a078401f8ad30bce016c0208a0913622b541eb8363141a254401e4041802a48fc2c181d31f1e38ec7c6403f802a001c0f0800d0006009c0098293074a07ec4ba88cd0572078c01ec0f5056a2b42004c1e1001100e6009831c801309cc00a801307f20c7400a800700122b4c05d8013001a000c0138293074a07ec4b988410a5e0b3a004c00700122b541b183d707f2179c009803905620a4c53683a4807309cc00a83f9002600ae3fa831c8013001c00183f901ba0f34a0e88e705ce0dcc2f3804d00124bdc131815702ee1dfc17e814502bd00862238a0880370bfc504400b800e000c1fc80e0800700e400380030016006c5a3802105fa080c0098abd167a20c456b402184220b4c003800300160084074401b800e000c005801b02e61acc55e401b8406001c001800b040e15b40098abd001f0bf40868b3c80170d0c1398007003600a417e858d001e0bdc005835d06de2c8c23a8ad3059e050c572400b84e6001c17b801b00520bf400782c7000e09cc1f5801d042203d40158767164638fc1e382e7057612ac190800b246208ec2ef83510266) (q (ReplayFast.packedGroup 4 0x1c00f401184060014003c013041900160058029000e09d400e80c7058e0012003c00b003a07f2002c005005a084400382bd005e005400c8020800f0aec0034005805a12a410882490542001401180110ac215940bd801a804701a415040218952084413a80130516009409b80370a3a008c6b48021004d005600a802b09fd00be00984a907221ac40988c7f009e189c0b54015802a08a2015c015044d00063d98000804f00542684007800e0dc2012c0070a79008e28a800080430214000401f802a00c200dc0070cb5006600a9320802f48ec000400f8a1e0002006c0151865002e0f780008013077c000400383ea000600a80070012000c005800d004a00240008249003a00ea000c273000e000c004801d018e000416f800f00ba01e41b280170b2a0dec89b4017802a09cc003800900020b7c005800300420032000c27300120bdc00380030012000402e800f800e00245918705003a0e22000c00f04ea002400587f50001003e139800905ee005400380030012002c0068021002a001c006800f05fa50d403480030012007406385890016009c9de847f00f2017400f813f029e101a007c015000e151400180190012002c013800d286a008c047800f0036005c0d688db0d3a00ac23f80208057002c8b1914d21e21e3c02b401b802a) (ReplayFast.packedGroup 1 0x58009000a000c5c48013001a00440008c2b001e001c61a83c5002e133c356943508324a32003c29b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37832 : (runProg 6 (evenMask 217) (s37832,get4 s37832 0) p37832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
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
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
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
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3242,Z7250,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4226 u79 79) u106 106),(R Z7848 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1643 88),(R Z5234 u79 79),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2385 45),Z6440,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z139,Z3498,Z7490,Z139⟩,⟨(R u88 Z1134 88),Z4587,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1846,Z5455,Z1846,Z1846⟩,⟨(R u113 Z2558 113),Z6664,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z3708,(R Z7610 u104 104),Z353⟩,⟨Z1321,Z4814,Z1321,Z1321⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5691 u106 106),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2784,Z6841,Z2784,Z2784⟩⟩,⟨⟨(R Z561 u79 79),Z3885,(R Z7762 u64 64),(R Z561 u79 79)⟩,⟨(R u84 Z1456 84),(R Z4922 u79 79),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2244,Z6024,Z2244,Z2244⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7010 u104 104),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3306,Z7285,(R u65 Z28 65)⟩,⟨Z927,Z4314,Z927,Z927⟩,⟨Z1730,(R Z5253 u79 79),Z1730,Z1730⟩,⟨Z2473,Z6536,Z2473,Z2473⟩⟩,⟨⟨Z185,Z3563,Z7518,Z185⟩,⟨(R u88 Z1175 88),Z4687,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1871,Z5508,Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z6704,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z406,Z3758,(R Z7704 u64 64),Z406⟩,⟨Z1355,Z4834,Z1355,Z1355⟩,⟨(R Z2055 u39 39),Z5724,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2822,(R Z6858 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u16 Z578 16),Z4030,Z7782,(R u16 Z578 16)⟩,⟨(R u93 Z1492 93),Z4961,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2275,Z6092,Z2275,Z2275⟩,⟨(R Z3046 u124 124),Z7054,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,Z7330,(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4474,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R Z1788 u39 39),(R Z5273 u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2509 113),Z6578,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3596,(R Z7538 u64 64),(R u14 Z255 14)⟩,⟨(R u88 Z1235 88),Z4742,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1936,(R Z5567 u106 106),Z1936,Z1936⟩,⟨(R u84 Z2670 84),Z6755,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u14 Z472 14),Z3813,Z7725,(R u14 Z472 14)⟩,⟨Z1383,Z4854,Z1383,Z1383⟩,⟨Z2161,Z5757,Z2161,Z2161⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6883 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z611,Z4075,(R Z7805 u104 104),Z611⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5011,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6212,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7145 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,(R Z7370 u104 104),(R u1 Z99 1)⟩,⟨(R u29 Z1057 29),Z4538,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1826,(R Z5301 u79 79),Z1826,Z1826⟩,⟨(R u49 Z2526 49),(R Z6620 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3647,Z7554,(R Z299 u78 78)⟩,⟨(R u29 Z1266 29),(R Z4779 u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1969,Z5621,Z1969,Z1969⟩,⟨Z2749,(R Z6798 u104 104),Z2749,Z2749⟩⟩,⟨⟨Z525,Z3861,(R Z7745 u104 104),Z525⟩,⟨(R u60 Z1417 60),Z4875,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2222,Z5935,Z2222,Z2222⟩,⟨(R u113 Z2928 113),Z6955,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4116,(R Z7826 u64 64),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u29 Z1565 29),(R (R Z5215 u79 79) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2329,(R Z6370 u104 104),Z2329,Z2329⟩,⟨(R Z3182 u64 64),Z7202,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3258,(R Z7257 u104 104),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4231 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5238 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2398 45),Z6500,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z163,Z3505,Z7494,Z163⟩,⟨Z1146,Z4608,Z1146,Z1146⟩,⟨Z1853,Z5460,Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R Z6672 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3715,Z7625,(R u16 Z358 16)⟩,⟨Z1327,(R Z4819 u106 106),Z1327,Z1327⟩,⟨Z2043,Z5708,Z2043,Z2043⟩,⟨Z2791,Z6845,Z2791,Z2791⟩⟩,⟨⟨Z565,Z3975,(R Z7769 u104 104),Z565⟩,⟨(R u29 Z1473 29),(R Z4926 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2250 60),Z6034,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3000 60),(R (R Z7015 u64 64) u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3313 u124 124),Z7307,(R u65 Z32 65)⟩,⟨(R Z959 u20 20),Z4350,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1750,(R Z5258 u79 79),Z1750,Z1750⟩,⟨(R (R Z2485 u80 80) u104 104),Z6546,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z194,Z3570,Z7522,Z194⟩,⟨(R u88 Z1181 88),Z4715,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5527,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2617 113),Z6722,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3762,(R Z7709 u104 104),(R Z429 u13 13)⟩,⟨Z1359,Z4839,Z1359,Z1359⟩,⟨(R u109 Z2122 109),(R Z5736 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2830 103),(R (R Z6862 u64 64) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z583 16),Z4034,Z7789,(R u16 Z583 16)⟩,⟨(R u93 Z1496 93),Z4974,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2290 u106 106),Z6136,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3050 u124 124),Z7082,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,Z7351,(R u65 Z65 65)⟩,⟨(R u84 Z1025 84),Z4516,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z1798 103),(R Z5279 u79 79),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2513 113),Z6588,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3616,(R Z7542 u104 104),(R u14 Z264 14)⟩,⟨(R u88 (R u84 Z1239 84) 88),Z4747,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z1940,Z5594,Z1940,Z1940⟩,⟨(R u49 Z2682 49),Z6759,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z488,Z3826,(R Z7731 u64 64),Z488⟩,⟨Z1396,Z4859,Z1396,Z1396⟩,⟨Z2198,(R Z5800 u106 106),Z2198,Z2198⟩,⟨Z2871,Z6911,Z2871,Z2871⟩⟩,⟨⟨Z615,Z4081,(R Z7810 u104 104),Z615⟩,⟨(R u93 Z1528 93),Z5019,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2316 109),Z6252,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7150 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,(R (R Z7376 u64 64) u104 104),(R u1 Z103 1)⟩,⟨Z1091,Z4546,Z1091,Z1091⟩,⟨Z1830,(R Z5306 u79 79),Z1830,Z1830⟩,⟨(R u49 Z2530 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z314,Z3653,Z7559,Z314⟩,⟨(R u93 Z1286 93),Z4799,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1974 u104 104),Z5645,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2763,(R Z6817 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z533,Z3873,Z7749,Z533⟩,⟨(R u60 Z1429 60),(R Z4887 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2229,Z5990,Z2229,Z2229⟩,⟨(R u60 Z2947 60),Z6966,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4202 u79 79),Z7834,(R u16 Z785 16)⟩,⟨(R u29 Z1569 29),(R Z5220 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6380,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3199,(R Z7207 u104 104),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3292,(R Z7266 u104 104),(R u65 Z20 65)⟩,⟨(R Z904 u20 20),(R Z4238 u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5243 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6512,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3531,Z7499,(R Z167 u20 20)⟩,⟨Z1165,(R Z4650 u106 106),Z1165,Z1165⟩,⟨Z1860,Z5476,Z1860,Z1860⟩,⟨(R u49 Z2589 49),Z6682,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z366,Z3722,Z7690,Z366⟩,⟨Z1343,Z4824,Z1343,Z1343⟩,⟨Z2047,Z5713,Z2047,Z2047⟩,⟨Z2805,Z6849,Z2805,Z2805⟩⟩,⟨⟨Z569,(R Z3984 u79 79),(R Z7773 u104 104),Z569⟩,⟨(R u93 Z1484 93),(R Z4931 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2256 60),Z6060,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3009 60),Z7024,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R Z7312 u104 104),(R u1 Z37 1)⟩,⟨(R u84 Z968 84),Z4366,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1761,(R Z5263 u79 79),Z1761,Z1761⟩,⟨(R u49 Z2491 49),Z6560,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3578,Z7529,(R u65 Z227 65)⟩,⟨Z1186,Z4731,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5535 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u60 Z2636 60),Z6726,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3773,Z7713,(R u65 Z446 65)⟩,⟨Z1364,Z4844,Z1364,Z1364⟩,⟨Z2145,Z5741,Z2145,Z2145⟩,⟨Z2840,Z6869,Z2840,Z2840⟩⟩,⟨⟨Z594,Z4047,(R Z7797 u104 104),Z594⟩,⟨Z1500,Z4992,Z1500,Z1500⟩,⟨(R (R Z2294 u106 106) u124 124),Z6150,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u60 Z3056 60),(R Z7087 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,Z7356,(R u65 Z69 65)⟩,⟨(R u84 Z1030 84),(R Z4526 u106 106),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1818,(R Z5284 u79 79),Z1818,Z1818⟩,⟨(R u113 Z2517 113),(R Z6600 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z286,Z3632,Z7546,Z286⟩,⟨(R u88 Z1243 88),(R Z4770 u79 79),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1948,Z5599,Z1948,Z1948⟩,⟨(R u113 Z2719 113),Z6769,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z509 u106 106),Z3830,Z7735,(R Z509 u106 106)⟩,⟨Z1407,Z4864,Z1407,Z1407⟩,⟨Z2211,Z5816,Z2211,Z2211⟩,⟨(R u88 Z2879 88),(R Z6931 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4087,(R (R Z7816 u64 64) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z5049,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2320 109),Z6272,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7166 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,Z7386,(R u65 Z117 65)⟩,⟨Z1114,Z4552,Z1114,Z1114⟩,⟨Z1834,Z5420,Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z6636,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3674,(R Z7589 u104 104),(R Z323 u39 39)⟩,⟨Z1304,Z4803,Z1304,Z1304⟩,⟨(R u103 Z2019 103),Z5657,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2776,Z6832,Z2776,Z2776⟩⟩,⟨⟨Z542,Z3877,(R Z7753 u64 64),Z542⟩,⟨(R u84 Z1441 84),Z4892,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2233,(R Z6000 u104 104),Z2233,Z2233⟩,⟨(R u60 Z2959 60),(R Z6993 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4210 u79 79),(R Z7839 u64 64),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u93 Z1590 93),(R Z5224 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2337 45),Z6396,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3208,Z7213,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3299,Z7278,(R u65 Z24 65)⟩,⟨Z908,(R Z4247 u79 79),Z908,Z908⟩,⟨Z1712,(R Z5248 u79 79),Z1712,Z1712⟩,⟨(R u16 Z2444 16),Z6524,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R u84 Z179 84),Z3540,(R Z7514 u104 104),(R u84 Z179 84)⟩,⟨(R Z1170 u24 24),(R Z4667 u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1867 u104 104),Z5499,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2603 113),(R Z6687 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3737,(R Z7697 u104 104),(R u88 Z382 88)⟩,⟨Z1351,Z4829,Z1351,Z1351⟩,⟨(R Z2051 u39 39),Z5719,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2813 u39 39),Z6854,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z574,Z4002,Z7777,Z574⟩,⟨(R u93 Z1488 93),(R Z4936 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2261 60),Z6078,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3042,(R Z7030 u64 64),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,Z7316,(R u1 Z41 1)⟩,⟨Z988,Z4447,Z988,Z988⟩,⟨Z1773,(R Z5268 u79 79),Z1773,Z1773⟩,⟨(R u49 Z2505 49),(R Z6568 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3589,Z7534,Z244⟩,⟨(R u88 Z1230 88),Z4738,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1927,Z5540,Z1927,Z1927⟩,⟨(R Z2651 u20 20),Z6742,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z459,Z3795,Z7720,Z459⟩,⟨Z1374,Z4849,Z1374,Z1374⟩,⟨Z2157,Z5746,Z2157,Z2157⟩,⟨Z2852,Z6875,Z2852,Z2852⟩⟩,⟨⟨Z601,(R Z4056 u79 79),(R Z7801 u104 104),Z601⟩,⟨(R u29 Z1504 29),Z5006,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2302 45),Z6192,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3066 60),(R Z7120 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3405,(R Z7362 u104 104),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4532,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1822,(R (R Z5296 u79 79) u106 106),Z1822,Z1822⟩,⟨Z2522,(R Z6608 u104 104),Z2522,Z2522⟩⟩,⟨⟨(R Z295 u78 78),Z3641,Z7550,(R Z295 u78 78)⟩,⟨(R u88 Z1247 88),(R Z4774 u79 79),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z1957,Z5604,Z1957,Z1957⟩,⟨Z2737,Z6774,Z2737,Z2737⟩⟩,⟨⟨Z518,Z3854,(R Z7740 u64 64),Z518⟩,⟨Z1411,Z4870,Z1411,Z1411⟩,⟨Z2218,Z5864,Z2218,Z2218⟩,⟨(R u49 Z2908 49),Z6950,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u16 Z729 16),Z4099,Z7821,(R u16 Z729 16)⟩,⟨(R u29 Z1555 29),(R Z5210 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2324 109),Z6288,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,Z7182,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,Z7393,(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),Z4570,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1838,Z5438,Z1838,Z1838⟩,⟨(R u113 Z2554 113),Z6654,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3690,(R Z7605 u104 104),(R u103 Z336 103)⟩,⟨Z1315,Z4808,Z1315,Z1315⟩,⟨(R u103 Z2023 103),Z5662,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2780,Z6837,Z2780,Z2780⟩⟩,⟨⟨Z554,Z3881,(R Z7758 u64 64),Z554⟩,⟨(R u84 Z1447 84),Z4897,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2238,Z6010,Z2238,Z2238⟩,⟨Z2979,Z6999,Z2979,Z2979⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4215 u79 79),Z7844,(R u16 (R u14 Z793 14) 16)⟩,⟨Z1606,(R Z5229 u79 79),Z1606,Z1606⟩,⟨(R u109 Z2358 109),Z6416,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3233 u64 64),Z7242,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3245,Z7251,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4227 u79 79) u106 106),(R Z7852 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1647 88),(R Z5235 u79 79),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 Z2386 45),Z6444,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z141,Z3500,Z7491,Z141⟩,⟨(R u88 Z1135 88),(R Z4595 u106 106),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1847,(R Z5457 u106 106),Z1847,Z1847⟩,⟨Z2575,Z6666,Z2575,Z2575⟩⟩,⟨⟨Z354,Z3710,(R (R Z7611 u64 64) u104 104),Z354⟩,⟨Z1322,Z4815,Z1322,Z1322⟩,⟨(R (R u103 Z2028 103) u104 104),Z5693,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2785,Z6842,Z2785,Z2785⟩⟩,⟨⟨Z562,Z3886,Z7766,Z562⟩,⟨(R Z1462 u124 124),(R Z4923 u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2245 60),(R Z6026 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7011 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3310,(R Z7286 u64 64),(R u65 Z29 65)⟩,⟨Z934,Z4318,Z934,Z934⟩,⟨Z1735,(R Z5254 u79 79),Z1735,Z1735⟩,⟨(R Z2482 u104 104),(R Z6538 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u84 Z186 84),Z3564,Z7519,(R u84 Z186 84)⟩,⟨(R u88 Z1177 88),Z4690,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u45 Z1879 45),Z5510,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2614 113),(R Z6708 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3759,(R Z7705 u104 104),(R u1 Z408 1)⟩,⟨Z1356,Z4836,Z1356,Z1356⟩,⟨(R u45 Z2084 45),(R Z5732 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2823 103),(R Z6859 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z579,Z4031,Z7784,Z579⟩,⟨(R u93 Z1493 93),Z4964,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2277,Z6094,Z2277,Z2277⟩,⟨(R Z3047 u124 124),(R Z7060 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R Z7331 u64 64),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4510,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1789,(R Z5275 u79 79),Z1789,Z1789⟩,⟨(R u113 Z2510 113),Z6580,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3613,(R Z7539 u104 104),(R u14 Z261 14)⟩,⟨(R u88 Z1236 88),(R Z4744 u106 106),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1937,Z5579,Z1937,Z1937⟩,⟨(R u84 Z2673 84),(R Z6756 u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z475,Z3821,(R Z7726 u64 64),Z475⟩,⟨Z1386,Z4855,Z1386,Z1386⟩,⟨Z2162,Z5774,Z2162,Z2162⟩,⟨Z2867,Z6887,Z2867,Z2867⟩⟩,⟨⟨(R Z612 u80 80),Z4078,(R Z7806 u104 104),(R Z612 u80 80)⟩,⟨(R u29 Z1509 29),Z5012,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2313 109),Z6214,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7146 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,(R Z7371 u104 104),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z4539,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,(R Z5302 u79 79),Z1827,Z1827⟩,⟨(R u49 Z2527 49),(R Z6622 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,Z3649,Z7555,Z300⟩,⟨(R u29 Z1267 29),(R Z4780 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1971 u104 104),Z5623,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2750,(R Z6805 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z528,Z3864,(R Z7746 u104 104),Z528⟩,⟨(R u60 Z1420 60),(R Z4883 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2223,Z5954,Z2223,Z2223⟩,⟨(R u113 Z2933 113),Z6957,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4119,Z7830,(R u16 (R u14 Z781 14) 16)⟩,⟨(R u29 Z1566 29),(R Z5216 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2330 45),(R Z6372 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3183,Z7204,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3260,Z7259,(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4234 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5240 u79 79) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2409 109),(R Z6502 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3506,Z7495,(R Z164 u20 20)⟩,⟨Z1148,Z4615,Z1148,Z1148⟩,⟨Z1854,Z5462,Z1854,Z1854⟩,⟨(R u49 Z2586 49),Z6674,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z360,Z3716,(R Z7629 u64 64),Z360⟩,⟨Z1330,Z4820,Z1330,Z1330⟩,⟨Z2044,(R Z5710 u106 106),Z2044,Z2044⟩,⟨Z2794,Z6846,Z2794,Z2794⟩⟩,⟨⟨(R u16 Z566 16),Z3976,(R Z7770 u104 104),(R u16 Z566 16)⟩,⟨(R u29 Z1474 29),(R Z4927 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2251,Z6046,Z2251,Z2251⟩,⟨(R u60 Z3003 60),Z7016,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3315 u124 124),Z7309,(R u65 Z34 65)⟩,⟨(R Z960 u20 20),Z4356,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1751,(R Z5259 u79 79),Z1751,Z1751⟩,⟨(R (R Z2486 u80 80) u104 104),Z6548,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3572,(R Z7523 u104 104),(R u1 Z195 1)⟩,⟨(R u88 Z1182 88),Z4716,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z1905 109),Z5531,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,(R Z6723 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R Z7710 u104 104),(R u65 Z434 65)⟩,⟨Z1360,Z4840,Z1360,Z1360⟩,⟨(R u109 Z2128 109),(R Z5737 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2832 103),Z6863,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z584 16),Z4035,(R Z7790 u64 64),(R u16 Z584 16)⟩,⟨(R u93 Z1497 93),Z4979,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6138 u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3051,Z7084,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,Z7353,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4518,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u103 Z1808 103),(R Z5280 u79 79),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2514 113),Z6592,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3617,(R Z7543 u104 104),(R u14 Z267 14)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4749,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1943,Z5596,Z1943,Z1943⟩,⟨Z2705,(R Z6763 u64 64),Z2705,Z2705⟩⟩,⟨⟨Z499,Z3827,(R Z7732 u64 64),Z499⟩,⟨Z1401,(R Z4861 u106 106),Z1401,Z1401⟩,⟨Z2199,Z5807,Z2199,Z2199⟩,⟨(R u88 Z2873 88),Z6918,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z616 u80 80),Z4082,(R (R Z7811 u64 64) u104 104),(R Z616 u80 80)⟩,⟨(R u93 Z1530 93),Z5020,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2317 109),Z6260,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7151 u64 64) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,Z7377,(R u1 Z104 1)⟩,⟨Z1095,Z4547,Z1095,Z1095⟩,⟨Z1831,(R Z5308 u79 79),Z1831,Z1831⟩,⟨(R u49 Z2531 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z317,Z3656,(R Z7560 u64 64),Z317⟩,⟨(R u93 Z1287 93),Z4800,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1976 u104 104),Z5648,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2768,Z6829,Z2768,Z2768⟩⟩,⟨⟨Z534,Z3874,Z7750,Z534⟩,⟨(R u60 Z1432 60),(R Z4888 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2230,Z5992,Z2230,Z2230⟩,⟨(R u60 Z2949 60),Z6982,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4203 u79 79),Z7835,(R u16 Z786 16)⟩,⟨(R u93 Z1580 93),(R Z5221 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),Z6382,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3202,Z7208,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3293,(R Z7269 u104 104),(R u65 Z21 65)⟩,⟨(R Z905 u20 20),(R Z4239 u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5245 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2420 109),Z6514,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3533,(R Z7500 u64 64),(R u84 Z175 84)⟩,⟨Z1166,(R Z4651 u106 106),Z1166,Z1166⟩,⟨Z1864,Z5480,Z1864,Z1864⟩,⟨(R u49 Z2590 49),Z6683,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3729,Z7691,(R u16 Z368 16)⟩,⟨Z1347,Z4825,Z1347,Z1347⟩,⟨Z2048,Z5715,Z2048,Z2048⟩,⟨(R Z2808 u39 39),Z6850,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u16 Z570 16),Z3990,(R Z7774 u104 104),(R u16 Z570 16)⟩,⟨(R u93 Z1485 93),(R Z4932 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2257,Z6062,Z2257,Z2257⟩,⟨Z3018,Z7025,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,Z7313,(R u1 Z38 1)⟩,⟨(R u84 Z970 84),Z4378,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1762 u106 106),(R Z5264 u79 79),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2493 49),Z6562,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3579,(R Z7531 u104 104),(R u65 Z232 65)⟩,⟨Z1190,(R Z4734 u79 79),Z1190,Z1190⟩,⟨(R u109 Z1917 109),Z5536,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2639 60),Z6727,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3774,Z7715,(R u65 Z447 65)⟩,⟨Z1368,Z4845,Z1368,Z1368⟩,⟨Z2150,Z5742,Z2150,Z2150⟩,⟨Z2841,Z6871,Z2841,Z2841⟩⟩,⟨⟨Z595,(R Z4053 u79 79),(R Z7798 u104 104),Z595⟩,⟨(R u29 Z1501 29),Z5002,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2297 45),(R Z6168 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3060 60),Z7088,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,Z7357,(R u65 Z70 65)⟩,⟨(R u84 Z1031 84),(R Z4527 u106 106),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1819,(R (R Z5292 u79 79) u106 106),Z1819,Z1819⟩,⟨(R u113 Z2518 113),(R Z6602 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3633,Z7547,Z289⟩,⟨(R u88 (R u84 Z1244 84) 88),(R Z4771 u79 79),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z1949,(R Z5601 u106 106),Z1949,Z1949⟩,⟨(R u113 Z2720 113),Z6770,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3831,Z7736,(R (R Z510 u78 78) u106 106)⟩,⟨Z1408,Z4866,Z1408,Z1408⟩,⟨Z2212,(R Z5843 u106 106),Z2212,Z2212⟩,⟨(R u88 Z2881 88),Z6946,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4088,(R (R Z7817 u64 64) u104 104),(R u16 (R u14 Z682 14) 16)⟩,⟨(R Z1552 u78 78),Z5050,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2321 109),Z6274,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7169 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3469,(R Z7387 u64 64),(R u65 Z118 65)⟩,⟨(R Z1116 u24 24),Z4554,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1835,Z5426,Z1835,Z1835⟩,⟨(R u113 Z2551 113),Z6644,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3675,Z7590,(R Z325 u39 39)⟩,⟨Z1307,Z4804,Z1307,Z1307⟩,⟨(R u103 Z2020 103),Z5658,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2777,Z6833,Z2777,Z2777⟩⟩,⟨⟨Z546,Z3878,Z7754,Z546⟩,⟨Z1442,Z4893,Z1442,Z1442⟩,⟨Z2235,Z6004,Z2235,Z2235⟩,⟨(R u60 Z2960 60),Z6994,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4211 u79 79),Z7840,(R u16 (R u14 Z790 14) 16)⟩,⟨(R u93 Z1592 93),(R Z5225 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6400 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3209,Z7221,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3300,Z7280,(R u65 Z25 65)⟩,⟨(R u84 Z920 84),(R Z4248 u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1723,(R Z5249 u79 79),Z1723,Z1723⟩,⟨(R u16 Z2453 16),Z6528,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u84 Z181 84),Z3542,Z7515,(R u84 Z181 84)⟩,⟨(R Z1171 u24 24),(R Z4670 u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1868,Z5501,Z1868,Z1868⟩,⟨(R u113 Z2604 113),Z6692,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3739,Z7698,(R u88 Z385 88)⟩,⟨Z1352,(R Z4831 u106 106),Z1352,Z1352⟩,⟨(R Z2052 u39 39),Z5720,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2816 103),(R Z6855 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z575,Z4006,Z7779,Z575⟩,⟨(R u93 Z1489 93),Z4955,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2262 60),Z6080,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3043,(R Z7033 u64 64),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3328,Z7318,(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z4454,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1774,(R (R Z5270 u79 79) u106 106),Z1774,Z1774⟩,⟨(R u113 Z2506 113),(R Z6570 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3591,Z7535,Z247⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4739,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1928,Z5541,Z1928,Z1928⟩,⟨(R u84 Z2661 84),Z6746,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u14 Z466 14),Z3799,Z7721,(R u14 Z466 14)⟩,⟨Z1375,Z4850,Z1375,Z1375⟩,⟨Z2158,Z5748,Z2158,Z2158⟩,⟨(R (R Z2862 u24 24) u64 64),Z6876,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z605,Z4064,(R (R Z7802 u64 64) u104 104),Z605⟩,⟨(R u29 Z1505 29),Z5007,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),(R Z6202 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3067 60),(R Z7129 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3422,Z7364,(R u1 Z90 1)⟩,⟨(R u84 Z1035 84),Z4534,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1823,(R (R Z5297 u79 79) u106 106),Z1823,Z1823⟩,⟨(R u49 Z2523 49),(R Z6610 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z296,Z3642,(R Z7551 u64 64),Z296⟩,⟨(R u88 Z1251 88),(R Z4775 u79 79),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z1960,Z5606,Z1960,Z1960⟩,⟨Z2738,Z6775,Z2738,Z2738⟩⟩,⟨⟨Z519,Z3858,(R Z7741 u104 104),Z519⟩,⟨Z1412,Z4871,Z1412,Z1412⟩,⟨Z2219,Z5865,Z2219,Z2219⟩,⟨Z2916,(R Z6951 u104 104),Z2916,Z2916⟩⟩,⟨⟨(R Z750 u13 13),Z4107,(R Z7822 u64 64),(R Z750 u13 13)⟩,⟨(R u29 Z1556 29),(R Z5211 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2325 109),(R Z6292 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3179 u64 64),Z7183,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,(R Z7394 u64 64),(R u65 Z128 65)⟩,⟨(R u88 Z1124 88),Z4575,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1839,Z5439,Z1839,Z1839⟩,⟨(R u113 Z2555 113),Z6656,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3691,(R Z7606 u104 104),(R u103 Z342 103)⟩,⟨Z1316,Z4809,Z1316,Z1316⟩,⟨(R (R u103 Z2024 103) u104 104),Z5666,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2781,(R Z6838 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z558,Z3882,Z7759,Z558⟩,⟨(R u84 Z1450 84),Z4899,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2241,Z6012,Z2241,Z2241⟩,⟨Z2990,Z7003,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z795 16),(R Z4218 u79 79),(R Z7845 u64 64),(R u16 Z795 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5230 u79 79),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2363 109),Z6424,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3234 u64 64),(R Z7247 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3246,Z7252,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4228 u79 79) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1650 88),(R Z5236 u79 79),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 Z2394 45),(R Z6448 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z159,Z3501,Z7492,Z159⟩,⟨(R u88 Z1136 88),Z4599,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1848,Z5458,Z1848,Z1848⟩,⟨(R u49 Z2576 49),Z6668,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3712,(R Z7622 u64 64),(R u16 Z355 16)⟩,⟨Z1323,Z4816,Z1323,Z1323⟩,⟨Z2041,Z5694,Z2041,Z2041⟩,⟨Z2786,Z6843,Z2786,Z2786⟩⟩,⟨⟨(R Z563 u79 79),Z3973,(R Z7767 u64 64),(R Z563 u79 79)⟩,⟨(R u29 Z1468 29),(R Z4924 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2246,(R Z6028 u64 64),Z2246,Z2246⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7012 u104 104),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3311 u124 124),(R Z7289 u64 64),(R u65 Z30 65)⟩,⟨Z936,Z4326,Z936,Z936⟩,⟨Z1736,(R Z5256 u79 79),Z1736,Z1736⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6540 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u84 Z187 84),Z3566,Z7520,(R u84 Z187 84)⟩,⟨(R u88 Z1178 88),Z4691,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u45 Z1880 45),Z5516,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2615 113),(R Z6710 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3760,(R Z7706 u104 104),(R u1 Z415 1)⟩,⟨Z1357,Z4837,Z1357,Z1357⟩,⟨(R u45 Z2089 45),(R Z5733 u106 106),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u103 Z2827 103),(R Z6860 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z580,Z4032,Z7785,Z580⟩,⟨(R u93 Z1494 93),Z4968,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2286,Z6096,Z2286,Z2286⟩,⟨(R Z3048 u124 124),Z7066,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3341,(R Z7345 u104 104),(R u65 Z63 65)⟩,⟨(R u84 Z1023 84),Z4511,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1791 u39 39),(R Z5276 u79 79),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2511 113),Z6582,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3614,(R Z7540 u104 104),(R u14 Z262 14)⟩,⟨(R u88 Z1237 88),Z4745,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1938,Z5580,Z1938,Z1938⟩,⟨(R Z2675 u124 124),Z6757,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u14 Z477 14),Z3823,(R Z7729 u64 64),(R u14 Z477 14)⟩,⟨Z1394,Z4857,Z1394,Z1394⟩,⟨Z2189,Z5784,Z2189,Z2189⟩,⟨Z2868,Z6903,Z2868,Z2868⟩⟩,⟨⟨(R Z613 u80 80),Z4079,(R (R Z7807 u64 64) u104 104),(R Z613 u80 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5016,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2314 109),Z6228,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7147 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3455,(R Z7372 u104 104),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z4540,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,(R Z5303 u79 79),Z1828,Z1828⟩,⟨(R u49 Z2528 49),(R Z6623 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z305,Z3651,(R Z7556 u64 64),Z305⟩,⟨Z1278,(R Z4782 u79 79),Z1278,Z1278⟩,⟨(R Z1972 u104 104),(R Z5636 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2754,Z6809,Z2754,Z2754⟩⟩,⟨⟨Z530,Z3866,(R (R Z7747 u64 64) u104 104),Z530⟩,⟨(R u60 Z1423 60),(R Z4884 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2224,Z5980,Z2224,Z2224⟩,⟨Z2942,(R Z6958 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z783 16),(R Z4194 u79 79),(R Z7831 u64 64),(R u16 Z783 16)⟩,⟨(R u29 Z1567 29),(R Z5217 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2331 45),Z6376,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3195,Z7205,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3261,(R Z7264 u64 64),(R u1 Z18 1)⟩,⟨Z883,(R Z4235 u79 79),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5241 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6504 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3527,Z7497,(R Z165 u20 20)⟩,⟨Z1160,Z4616,Z1160,Z1160⟩,⟨Z1858,Z5463,Z1858,Z1858⟩,⟨(R u49 Z2587 49),Z6676,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3718,Z7688,(R u16 Z362 16)⟩,⟨Z1341,Z4821,Z1341,Z1341⟩,⟨Z2045,Z5711,Z2045,Z2045⟩,⟨Z2796,(R Z6847 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z567,(R Z3982 u79 79),(R Z7771 u104 104),Z567⟩,⟨(R u29 Z1477 29),(R Z4928 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2252 60),Z6052,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3005 60),Z7017,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨Z35,(R Z3316 u124 124),Z7310,Z35⟩,⟨Z962,Z4362,Z962,Z962⟩,⟨(R Z1759 u106 106),(R (R Z5261 u79 79) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6550,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3574,Z7524,(R u65 Z221 65)⟩,⟨(R u88 Z1183 88),Z4719,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z1906 109),Z5532,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z6724,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z3765,(R (R Z7711 u64 64) u104 104),(R u65 Z440 65)⟩,⟨Z1362,(R Z4842 u106 106),Z1362,Z1362⟩,⟨(R Z2133 u106 106),Z5738,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u103 Z2833 103),Z6864,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z585,Z4042,(R Z7795 u64 64),Z585⟩,⟨(R u93 Z1498 93),Z4980,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6146,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u60 Z3054 60),Z7085,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3355,(R Z7354 u104 104),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4519,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u103 Z1809 103),(R Z5281 u79 79),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2515 113),Z6596,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z270,Z3619,(R Z7544 u104 104),Z270⟩,⟨(R u88 Z1241 88),Z4750,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1945,Z5597,Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z6766,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z3828,(R Z7733 u104 104),(R (R Z507 u78 78) u106 106)⟩,⟨Z1404,Z4862,Z1404,Z1404⟩,⟨Z2209,Z5809,Z2209,Z2209⟩,⟨(R u88 Z2875 88),Z6927,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z617 u80 80),Z4083,(R (R Z7814 u64 64) u104 104),(R Z617 u80 80)⟩,⟨(R u93 Z1531 93),Z5024,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2318 109),Z6268,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7153,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,Z7381,(R u65 Z115 65)⟩,⟨Z1101,Z4548,Z1101,Z1101⟩,⟨Z1832,(R Z5309 u79 79),Z1832,Z1832⟩,⟨(R u49 Z2532 49),Z6632,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z321,Z3665,(R Z7580 u104 104),Z321⟩,⟨(R u93 Z1292 93),Z4801,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2015 103),Z5653,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2772,Z6830,Z2772,Z2772⟩⟩,⟨⟨Z536,Z3875,Z7751,Z536⟩,⟨(R Z1434 u20 20),Z4889,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2231,Z5996,Z2231,Z2231⟩,⟨(R u60 Z2957 60),(R Z6984 u104 104),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4206 u79 79),(R Z7836 u64 64),(R u16 Z787 16)⟩,⟨(R u93 Z1581 93),(R Z5222 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2335 45),Z6392,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3205,Z7209,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3294,(R (R Z7271 u64 64) u104 104),(R u65 Z22 65)⟩,⟨(R Z906 u20 20),(R Z4240 u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5246 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6516,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3536,Z7512,(R u84 Z177 84)⟩,⟨Z1167,(R Z4659 u106 106),Z1167,Z1167⟩,⟨(R Z1865 u104 104),(R Z5489 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2591 49),Z6684,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3733,Z7692,(R u16 Z371 16)⟩,⟨Z1348,Z4826,Z1348,Z1348⟩,⟨Z2049,Z5716,Z2049,Z2049⟩,⟨(R Z2810 u39 39),Z6851,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z571 16),Z3994,(R (R Z7775 u64 64) u104 104),(R u16 Z571 16)⟩,⟨(R u93 Z1486 93),(R Z4933 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2258 60),Z6068,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3037,Z7028,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,Z7314,(R u1 Z39 1)⟩,⟨(R u84 Z971 84),Z4402,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1763 u106 106),(R Z5266 u79 79),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2494 49),Z6564,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3581,Z7532,(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4736,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1924,Z5537,Z1924,Z1924⟩,⟨(R u60 Z2642 60),Z6728,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u65 Z452 65),Z3793,Z7716,(R u65 Z452 65)⟩,⟨Z1369,Z4847,Z1369,Z1369⟩,⟨Z2151,Z5743,Z2151,Z2151⟩,⟨Z2843,Z6872,Z2843,Z2843⟩⟩,⟨⟨Z599,(R Z4054 u79 79),(R Z7799 u104 104),Z599⟩,⟨(R u29 Z1502 29),Z5003,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2298 45),Z6178,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3061 60),Z7089,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3382,Z7360,(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R Z4528 u106 106),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1820,(R (R Z5293 u79 79) u106 106),Z1820,Z1820⟩,⟨(R u113 Z2519 113),(R Z6604 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z3635,Z7548,Z292⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z4772 u79 79),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1950,Z5602,Z1950,Z1950⟩,⟨Z2731,(R Z6771 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z3833,Z7738,(R (R Z511 u78 78) u106 106)⟩,⟨Z1409,Z4867,Z1409,Z1409⟩,⟨Z2215,(R Z5848 u106 106),Z2215,Z2215⟩,⟨(R u88 Z2884 88),Z6948,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u14 Z688 14),(R Z4095 u106 106),Z7818,(R u14 Z688 14)⟩,⟨Z1553,(R Z5208 u79 79),Z1553,Z1553⟩,⟨(R u109 Z2322 109),Z6284,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7174,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,Z7390,(R u65 Z125 65)⟩,⟨(R Z1117 u24 24),(R Z4563 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1836,Z5432,Z1836,Z1836⟩,⟨(R u113 Z2552 113),Z6648,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3677,Z7592,(R u103 Z330 103)⟩,⟨Z1309,(R Z4806 u106 106),Z1309,Z1309⟩,⟨(R u103 Z2021 103),Z5659,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2778,Z6834,Z2778,Z2778⟩⟩,⟨⟨Z547,Z3879,Z7756,Z547⟩,⟨(R u84 Z1444 84),Z4894,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2236,Z6006,Z2236,Z2236⟩,⟨(R u60 Z2962 60),Z6995,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4212 u79 79),(R Z7841 u64 64),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u93 Z1594 93),(R Z5226 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6408,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3211,(R Z7240 u104 104),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3304,(R Z7282 u64 64),(R u65 Z26 65)⟩,⟨(R u84 Z923 84),(R Z4250 u79 79),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1725,(R (R Z5251 u79 79) u106 106),Z1725,Z1725⟩,⟨(R Z2456 u64 64),(R Z6532 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u84 Z183 84),Z3553,Z7516,(R u84 Z183 84)⟩,⟨(R Z1172 u24 24),(R Z4671 u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1869 u104 104),Z5502,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2605 113),Z6696,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3741,Z7699,(R u88 Z391 88)⟩,⟨Z1353,Z4832,Z1353,Z1353⟩,⟨(R Z2053 u39 39),Z5721,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2819 103),(R Z6856 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 Z576 16),Z4016,Z7780,(R u16 Z576 16)⟩,⟨(R u93 Z1490 93),Z4956,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2264,Z6082,Z2264,Z2264⟩,⟨Z3044,(R Z7036 u64 64),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3333,(R Z7319 u64 64),(R u1 Z43 1)⟩,⟨(R u84 Z1019 84),Z4456,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1786 u39 39),(R Z5271 u79 79),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2507 113),(R Z6572 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3593,Z7536,(R u14 Z249 14)⟩,⟨(R u88 (R u84 Z1233 84) 88),Z4740,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z1931,(R Z5544 u106 106),Z1931,Z1931⟩,⟨(R u84 Z2664 84),Z6753,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z469,Z3800,(R Z7722 u64 64),Z469⟩,⟨Z1380,(R Z4852 u106 106),Z1380,Z1380⟩,⟨Z2159,Z5749,Z2159,Z2159⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6877 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z606,Z4067,(R Z7803 u104 104),Z606⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5008,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2306 45),Z6208,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3068 60),Z7132,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3427,Z7368,(R u1 Z91 1)⟩,⟨(R u84 Z1039 84),Z4535,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1824,(R Z5298 u79 79),Z1824,Z1824⟩,⟨(R u49 Z2524 49),(R Z6612 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3644,Z7552,(R Z297 u78 78)⟩,⟨Z1254,(R (R Z4777 u79 79) u106 106),Z1254,Z1254⟩,⟨Z1967,Z5607,Z1967,Z1967⟩,⟨Z2746,Z6777,Z2746,Z2746⟩⟩,⟨⟨Z522,Z3859,(R Z7742 u104 104),Z522⟩,⟨Z1413,Z4872,Z1413,Z1413⟩,⟨Z2220,Z5868,Z2220,Z2220⟩,⟨(R u113 Z2921 113),Z6952,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4108,Z7824,(R u16 (R u14 Z778 14) 16)⟩,⟨(R u29 Z1557 29),(R Z5212 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2326 109),Z6358,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3180 u64 64),Z7186,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3495,Z7395,(R u65 Z129 65)⟩,⟨(R u88 Z1125 88),Z4583,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1842,Z5441,Z1842,Z1842⟩,⟨(R u113 Z2556 113),Z6660,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3696,(R Z7607 u104 104),(R u103 Z345 103)⟩,⟨Z1318,Z4811,Z1318,Z1318⟩,⟨(R (R u103 Z2025 103) u104 104),Z5667,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2782,Z6839,Z2782,Z2782⟩⟩,⟨⟨(R Z559 u79 79),Z3883,Z7760,(R Z559 u79 79)⟩,⟨Z1451,Z4900,Z1451,Z1451⟩,⟨Z2242,Z6016,Z2242,Z2242⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7008 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z802 16),(R Z4219 u79 79),Z7846,(R u16 Z802 16)⟩,⟨(R u88 Z1637 88),(R Z5231 u79 79),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2382,Z6428,Z2382,Z2382⟩,⟨(R Z3235 u64 64),Z7248,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3255,(R Z7256 u64 64),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4230 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),(R Z5237 u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2395 45),Z6496,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3503,(R Z7493 u104 104),(R Z162 u20 20)⟩,⟨(R u88 Z1137 88),Z4607,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1852,Z5459,Z1852,Z1852⟩,⟨(R u49 Z2578 49),(R Z6670 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z357,Z3713,Z7624,Z357⟩,⟨Z1324,Z4817,Z1324,Z1324⟩,⟨Z2042,Z5700,Z2042,Z2042⟩,⟨Z2787,Z6844,Z2787,Z2787⟩⟩,⟨⟨(R Z564 u79 79),Z3974,(R Z7768 u64 64),(R Z564 u79 79)⟩,⟨(R u29 Z1469 29),(R Z4925 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2248 60),Z6030,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2999,(R Z7013 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3312 u124 124),(R Z7291 u64 64),(R u65 Z31 65)⟩,⟨(R Z957 u20 20),Z4336,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1737,(R Z5257 u79 79),Z1737,Z1737⟩,⟨(R Z2484 u80 80),Z6544,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z189,Z3569,(R Z7521 u64 64),Z189⟩,⟨(R u88 Z1180 88),Z4702,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1894 u39 39),Z5521,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6712 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3761,(R Z7707 u104 104),(R u1 Z420 1)⟩,⟨Z1358,Z4838,Z1358,Z1358⟩,⟨(R u109 Z2121 109),(R Z5734 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2829 103),(R Z6861 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z582 16),Z4033,(R Z7786 u64 64),(R u16 Z582 16)⟩,⟨(R u93 Z1495 93),Z4969,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6128,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3049 u124 124),(R Z7067 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,Z7349,(R u65 Z64 65)⟩,⟨(R u84 Z1024 84),Z4515,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u103 Z1796 103),(R (R Z5278 u79 79) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2512 113),Z6584,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z263,Z3615,(R Z7541 u104 104),Z263⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4746,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1939,Z5593,Z1939,Z1939⟩,⟨Z2681,Z6758,Z2681,Z2681⟩⟩,⟨⟨(R u14 Z478 14),Z3825,Z7730,(R u14 Z478 14)⟩,⟨Z1395,Z4858,Z1395,Z1395⟩,⟨Z2197,(R Z5798 u106 106),Z2197,Z2197⟩,⟨(R u88 Z2870 88),Z6907,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z614 u80 80),Z4080,(R Z7809 u104 104),(R Z614 u80 80)⟩,⟨(R u93 Z1527 93),Z5017,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),Z6244,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7149 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,(R Z7375 u104 104),(R u1 Z102 1)⟩,⟨(R u93 Z1088 93),Z4545,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1829,(R Z5305 u79 79),Z1829,Z1829⟩,⟨(R u49 Z2529 49),(R Z6624 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,Z3652,Z7558,Z308⟩,⟨(R u93 Z1281 93),(R Z4783 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1973 u104 104),Z5643,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2759,(R Z6810 u104 104),Z2759,Z2759⟩⟩,⟨⟨Z531,Z3868,Z7748,Z531⟩,⟨(R u60 Z1426 60),(R Z4885 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2225,Z5988,Z2225,Z2225⟩,⟨Z2946,(R Z6963 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z784 16),(R Z4198 u79 79),(R Z7832 u64 64),(R u16 Z784 16)⟩,⟨(R u29 Z1568 29),(R Z5218 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),Z6378,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3196,Z7206,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,(R Z7265 u104 104),(R u65 Z19 65)⟩,⟨Z901,(R Z4236 u79 79),Z901,Z901⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5242 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2411 109),Z6508,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3528,Z7498,(R Z166 u20 20)⟩,⟨Z1161,Z4619,Z1161,Z1161⟩,⟨Z1859,(R Z5474 u106 106),Z1859,Z1859⟩,⟨(R u49 Z2588 49),Z6680,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3719,(R Z7689 u104 104),(R u16 Z364 16)⟩,⟨Z1342,Z4822,Z1342,Z1342⟩,⟨Z2046,Z5712,Z2046,Z2046⟩,⟨Z2802,(R Z6848 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z568,(R Z3983 u79 79),(R Z7772 u104 104),Z568⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z4930 u79 79) u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u60 Z2254 60),Z6058,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3006 60),Z7019,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,Z7311,(R u1 Z36 1)⟩,⟨(R u84 Z967 84),Z4364,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1760 u106 106),(R Z5262 u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2490 49),Z6552,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,Z7525,(R u65 Z226 65)⟩,⟨(R u88 Z1184 88),Z4730,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5533,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u60 Z2633 60),Z6725,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3767,Z7712,(R u65 Z441 65)⟩,⟨Z1363,Z4843,Z1363,Z1363⟩,⟨Z2138,Z5739,Z2138,Z2138⟩,⟨Z2835,(R Z6868 u64 64),Z2835,Z2835⟩⟩,⟨⟨Z593,Z4046,(R Z7796 u64 64),Z593⟩,⟨(R u93 Z1499 93),Z4981,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2293 u124 124),Z6148,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u60 Z3055 60),Z7086,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,Z7355,(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4520,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1815,(R Z5283 u79 79),Z1815,Z1815⟩,⟨(R u113 Z2516 113),(R Z6598 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z277,Z3620,(R (R Z7545 u64 64) u104 104),Z277⟩,⟨(R u88 Z1242 88),(R Z4769 u79 79),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1947,Z5598,Z1947,Z1947⟩,⟨(R u113 Z2714 113),Z6768,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z3829,Z7734,(R (R Z508 u78 78) u106 106)⟩,⟨Z1406,Z4863,Z1406,Z1406⟩,⟨Z2210,Z5813,Z2210,Z2210⟩,⟨Z2877,Z6930,Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4084,(R Z7815 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),Z5047,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2319 109),Z6270,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7165,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,Z7383,(R u65 Z116 65)⟩,⟨Z1112,Z4551,Z1112,Z1112⟩,⟨Z1833,(R Z5312 u79 79),Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6634,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3672,(R Z7587 u64 64),(R Z322 u39 39)⟩,⟨(R u93 Z1293 93),Z4802,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2016 103),Z5654,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2774,(R Z6831 u104 104),Z2774,Z2774⟩⟩,⟨⟨Z541,Z3876,Z7752,Z541⟩,⟨Z1440,Z4890,Z1440,Z1440⟩,⟨Z2232,(R Z5998 u104 104),Z2232,Z2232⟩,⟨(R u60 Z2958 60),Z6987,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4209 u79 79),Z7838,(R u16 (R u14 Z788 14) 16)⟩,⟨(R u93 Z1583 93),(R Z5223 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6394,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3207,Z7211,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3298,Z7272,(R u65 Z23 65)⟩,⟨(R Z907 u20 20),(R Z4246 u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5247 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2435,Z6520,Z2435,Z2435⟩⟩,⟨⟨Z178,Z3538,Z7513,Z178⟩,⟨(R Z1169 u24 24),(R Z4660 u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1866 u104 104),(R Z5490 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2602 113),(R Z6686 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z380,Z3735,(R Z7696 u64 64),Z380⟩,⟨Z1349,Z4827,Z1349,Z1349⟩,⟨Z2050,(R Z5718 u106 106),Z2050,Z2050⟩,⟨(R Z2812 u39 39),Z6853,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z573,Z3998,Z7776,Z573⟩,⟨(R u93 Z1487 93),(R Z4935 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2259 60),(R Z6070 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3038,Z7029,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,Z7315,(R u1 Z40 1)⟩,⟨(R u84 Z972 84),Z4434,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1765,(R Z5267 u79 79),Z1765,Z1765⟩,⟨(R u49 Z2497 49),(R Z6566 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3585,Z7533,(R u65 Z239 65)⟩,⟨(R u88 Z1229 88),Z4737,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1925,Z5538,Z1925,Z1925⟩,⟨(R u60 Z2645 60),(R Z6730 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z455,Z3794,(R Z7717 u64 64),Z455⟩,⟨Z1370,Z4848,Z1370,Z1370⟩,⟨Z2156,Z5745,Z2156,Z2156⟩,⟨Z2846,(R Z6873 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z600,(R Z4055 u79 79),(R Z7800 u104 104),Z600⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5005 u106 106),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2299 45),Z6184,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3062 60),Z7093,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨Z88,Z3385,(R Z7361 u64 64),Z88⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4531,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1821,(R (R Z5294 u79 79) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2521 113),(R Z6606 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3639,Z7549,(R Z294 u78 78)⟩,⟨(R u88 (R u84 Z1246 84) 88),(R Z4773 u79 79),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z1956,Z5603,Z1956,Z1956⟩,⟨Z2734,Z6773,Z2734,Z2734⟩⟩,⟨⟨Z512,Z3840,Z7739,Z512⟩,⟨Z1410,(R Z4869 u106 106),Z1410,Z1410⟩,⟨Z2217,Z5859,Z2217,Z2217⟩,⟨Z2893,Z6949,Z2893,Z2893⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4096 u106 106),Z7820,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1554 29),(R Z5209 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2323 109),Z6286,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7177,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,(R Z7391 u64 64),(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),Z4567,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1837,Z5434,Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R Z6652 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3689,(R Z7597 u104 104),(R u103 Z333 103)⟩,⟨Z1311,Z4807,Z1311,Z1311⟩,⟨(R u103 Z2022 103),Z5661,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2779,Z6835,Z2779,Z2779⟩⟩,⟨⟨Z548,Z3880,Z7757,Z548⟩,⟨Z1445,Z4896,Z1445,Z1445⟩,⟨Z2237,Z6008,Z2237,Z2237⟩,⟨Z2965,Z6996,Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4213 u79 79),(R Z7842 u64 64),(R u16 (R u14 Z792 14) 16)⟩,⟨(R Z1604 u79 79),(R (R Z5228 u79 79) u106 106),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2357 109),Z6412,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3232 u64 64),Z7241,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3305,Z7284,(R u65 Z27 65)⟩,⟨(R u84 Z924 84),(R Z4251 u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1729,(R Z5252 u79 79),Z1729,Z1729⟩,⟨Z2467,Z6534,Z2467,Z2467⟩⟩,⟨⟨(R u84 Z184 84),Z3555,Z7517,(R u84 Z184 84)⟩,⟨(R Z1173 u24 24),Z4679,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1870 u104 104),Z5505,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2612 113),(R Z6700 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3756,Z7703,(R (R Z401 u80 80) u104 104)⟩,⟨Z1354,Z4833,Z1354,Z1354⟩,⟨(R Z2054 u39 39),Z5723,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u103 Z2821 103),(R Z6857 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z577 16),Z4029,(R Z7781 u64 64),(R u16 Z577 16)⟩,⟨(R u93 Z1491 93),(R Z4959 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2273,Z6084,Z2273,Z2273⟩,⟨Z3045,Z7039,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3335,Z7323,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4463,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R Z1787 u39 39),(R Z5272 u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2508 113),Z6576,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z251,Z3594,Z7537,Z251⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4741,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1934,Z5547,Z1934,Z1934⟩,⟨(R u84 Z2667 84),Z6754,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u14 Z471 14),Z3801,Z7724,(R u14 Z471 14)⟩,⟨Z1382,Z4853,Z1382,Z1382⟩,⟨Z2160,Z5752,Z2160,Z2160⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6882 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z607,Z4071,(R Z7804 u104 104),Z607⟩,⟨(R u29 Z1507 29),Z5010,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2307 45),Z6210,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u60 Z3072 60),(R Z7137 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,(R Z7369 u64 64),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),Z4536,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,(R Z5299 u79 79),Z1825,Z1825⟩,⟨(R u49 Z2525 49),(R Z6618 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3645,Z7553,(R Z298 u78 78)⟩,⟨(R u29 Z1255 29),(R Z4778 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,Z5612,Z1968,Z1968⟩,⟨Z2748,(R Z6778 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z524,Z3860,(R Z7743 u104 104),Z524⟩,⟨Z1414,Z4874,Z1414,Z1414⟩,⟨Z2221,Z5871,Z2221,Z2221⟩,⟨(R u113 Z2927 113),Z6953,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4115,Z7825,(R u16 (R u14 Z779 14) 16)⟩,⟨(R u29 Z1564 29),(R Z5213 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2328 109),Z6360,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3181 u64 64),(R Z7187 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,(R Z7397 u64 64),(R u65 Z130 65)⟩,⟨(R u88 Z1133 88),Z4586,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1844,Z5454,Z1844,Z1844⟩,⟨(R u113 Z2557 113),Z6662,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3707,(R Z7609 u104 104),(R Z347 u79 79)⟩,⟨Z1320,Z4812,Z1320,Z1320⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5689 u106 106),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2783,(R Z6840 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R Z560 u79 79),Z3884,Z7761,(R Z560 u79 79)⟩,⟨(R u84 Z1453 84),Z4903,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2243,Z6020,Z2243,Z2243⟩,⟨(R Z2994 u124 124),(R Z7009 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4220 u79 79),(R Z7847 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1641 88),(R Z5233 u79 79),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u45 Z2383 45),Z6430,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3237,(R Z7249 u104 104),Z3237,Z3237⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37832 ok37832)
