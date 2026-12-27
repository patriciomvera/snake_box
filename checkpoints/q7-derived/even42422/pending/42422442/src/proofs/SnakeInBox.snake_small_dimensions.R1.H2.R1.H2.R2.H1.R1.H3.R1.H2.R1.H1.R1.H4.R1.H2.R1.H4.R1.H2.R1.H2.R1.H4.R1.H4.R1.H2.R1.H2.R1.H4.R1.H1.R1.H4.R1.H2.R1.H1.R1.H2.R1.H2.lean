import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s32020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 8707908152260916215888) (lf 57349)) (node (lf 128104447402149) (lf 1080981565829988419) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 9371846808334429126708) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980484331) (lf 936823495189987336) (lf 16980484331) (lf 16980484331))) (node (node (lf 13356032135) (lf 3342711) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852390) (lf 1008905279020367888) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1513262256791027728) (lf 137998775836694) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8892402629997261095088) (lf 792716007721582612) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161207443) (lf 1008895937332641822) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 8265042151815214858270) (lf 1499191) (lf 1499191)) (node (lf 8523620447) (lf 1130534359360454692) (lf 8523620447) (lf 8523620447)) (node (lf 16443580601) (lf 7231871364596804927524) (lf 16443580601) (lf 16443580601))) (node (node (lf 303139) (lf 963869287243235380) (lf 303139) (lf 303139)) (node (lf 1548469) (lf 1080958476085624876) (lf 1548469) (lf 1548469)) (node (lf 15906676933) (lf 138004547862616) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 891820490170613828) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 6789194545579406164104) (lf 1144037459110920259) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933703852041) (lf 8265042165009354391606) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574767) (lf 6051207673089068548108) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 963880277192015888) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16443400389) (lf 138001058430984) (lf 16443400389) (lf 16443400389)) (node (lf 68727329300533) (lf 1062946279015677972) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3691175943) (lf 963862690173468712) (lf 3691175943) (lf 3691175943)) (node (lf 135802102669463) (lf 7379481348182792060968) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457348696) (lf 12349472795) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 68727329366109) (lf 882806693040783396) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88255274414891845003001860) (lf 1008906383028650038) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 6715425586424339398702) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 1152998479547695112) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 140753461706862) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 900806791724777488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560226109437932765320) (lf 1144024264971190336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943791) (lf 936845488912203788) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155205) (lf 13086752784) (lf 1155205) (lf 1155205)) (node (lf 3691421747) (lf 6715371534432717832222) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 138001058463756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 9076536757075279380502) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870385950048390) (lf 1008900885470511148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416622761) (lf 1144006672785080360) (lf 12416622761) (lf 12416622761)) (node (lf 1892581) (lf 138001864130628) (lf 1892581) (lf 1892581)) (node (lf 141304358953183) (lf 9076680879959936892964) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 30239724216359) (lf 123156241842240) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 1080959575597252654) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 7674584199774221926408) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424553) (lf 140753864425588) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764803079) (lf 3211631) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577765) (lf 1008900880973791248) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845521) (lf 9298167929425630068808) (lf 16040845521) (lf 16040845521)) (node (lf 141303419363565) (lf 7674584203072756809742) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11745353871) (lf 139651063988240) (lf 11745353871) (lf 11745353871)) (node (lf 11363716799950764785700) (lf 7379508364282998194206) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6510288969) (lf 140754333892628) (lf 6510288969) (lf 6510288969)) (node (lf 17114783927) (lf 1107986673470193686) (lf 17114783927) (lf 17114783927))) (node (node (lf 12617678988) (lf 963865988708352046) (lf 12617678988) (lf 12617678988)) (node (lf 2056381) (lf 783720897457799212) (lf 2056381) (lf 2056381)) (node (lf 1876069) (lf 1130531062973005892) (lf 1876069) (lf 1876069)) (node (lf 1157564759124345056) (lf 101166882275366) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 6715398561535624495238) (lf 1008916274136809539) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 819754092523339828) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 936849886690279432) (lf 7449960491) (lf 7449960491)) (node (lf 3506491) (lf 936857580050448454) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 140753058463832) (lf 155659)) (node (lf 101716168335497) (lf 1144031964036055126) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874311) (lf 8855446060660679245876) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057823917) (lf 1153035862943596552) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 4899086345) (lf 3375485) (lf 4899086345) (lf 4899086345)) (node (lf 97318524510375) (lf 100059853537296) (lf 97318524510375) (lf 97318524510375)) (node (lf 1974481) (lf 138004682096667) (lf 1974481) (lf 1974481)) (node (lf 1990771) (lf 8559964871516177481748) (lf 1990771) (lf 1990771))) (node (node (lf 12147925139) (lf 1080950779504255006) (lf 12147925139) (lf 12147925139)) (node (lf 65425170161703) (lf 8855401012569777553438) (lf 65425170161703) (lf 65425170161703)) (node (lf 8523603999) (lf 138000521805862) (lf 8523603999) (lf 8523603999)) (node (lf 140753999134904) (lf 8560036937906308562980) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1351843) (lf 1008905279020490804) (lf 1351843) (lf 1351843)) (node (lf 2072765) (lf 9298059827641410191404) (lf 2072765) (lf 2072765)) (node (lf 15369543845) (lf 1130533264412213352) (lf 15369543845) (lf 15369543845)) (node (lf 3293453) (lf 1107994371796418630) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123400) (lf 1135039060579942512) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614661) (lf 8265105215404137693238) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503521126143666995246) (lf 828752500785184780) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11476770955) (lf 86865915133968) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 1144024264971190288) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16376283332) (lf 137997836812296) (lf 16376283332) (lf 16376283332)) (node (lf 1675407238955302964) (lf 140749837598740) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 47832447049751) (lf 1080956280485314600) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 8264952085320225423400) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321425) (lf 138001998282822) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513900345131196) (lf 1044936279626416164) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125905692598437) (lf 1135007172595253302) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 8855247898978539700270) (lf 17114325167) (lf 17114325167)) (node (lf 15638257831) (lf 828743704423596040) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 108863999901766) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 1134993975837704208) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906513093) (lf 1144031961552699456) (lf 15906513093) (lf 15906513093)) (node (lf 17114718383) (lf 140749300662284) (lf 17114718383) (lf 17114718383))) (node (node (lf 25839664226311) (lf 117658683621392) (lf 25839664226311) (lf 25839664226311)) (node (lf 12282405043) (lf 9371702681051725103134) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 1130493675953225742) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975260727) (lf 1153012774138593302) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5972877321) (lf 1080971124496269356) (lf 5972877321) (lf 5972877321)) (node (lf 499755) (lf 9298059825442386935848) (lf 499755) (lf 499755)) (node (lf 1876131) (lf 138004280049768) (lf 1876131) (lf 1876131)) (node (lf 9445881521099733975230) (lf 9076689887159191650340) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88859811120685952419553314) (lf 131948912074816) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1459221259681833026) (lf 8265042160611307880494) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 132506789404873) (lf 7674593206973476683784) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457325) (lf 8560181070686570725444) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617434119) (lf 3375473) (lf 2617434119) (lf 2617434119)) (node (lf 130303739076749) (lf 810743593928343568) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040648847) (lf 9372081006510169096264) (lf 16040648847) (lf 16040648847)) (node (lf 132507191877809) (lf 8781388847497343172622) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 44531361898505) (lf 783715955963707422) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916265447589) (lf 819741997895434270) (lf 103916265447589) (lf 103916265447589)) (node (lf 1007709) (lf 1130531059885998102) (lf 1007709) (lf 1007709)) (node (lf 140204310421687) (lf 9002902903167637831702) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10551960965571011592206) (lf 1008913530592428078) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1466539) (lf 810742495222071340) (lf 1466539) (lf 1466539)) (node (lf 7047258149) (lf 138001997561926) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 891803991590617126) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707295297670) (lf 1080973874818842696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 9297978767246163886132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1126030764565946538) (lf 140749837500424) (lf 1126030764565946538) (lf 1126030764565946538)) (node (lf 3408193) (lf 1044943972181147718) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 97318121808009) (lf 1080987066810892384) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 9372026952319524274228) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590573) (lf 140746615881736) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 110512261111943) (lf 3473789) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403519221927) (lf 1080963973643681808) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206729) (lf 1130480481410842632) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 7231862348601457147924) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220741) (lf 1144003926154002462) (lf 1220741) (lf 1220741)) (node (lf 11437512784544503578646) (lf 9298167906335885885470) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827031) (lf 1130517866820010022) (lf 1827031) (lf 1827031)) (node (lf 2056315) (lf 936845490522816548) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 1135006070465912884) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 9298122878036193493036) (lf 4362592287) (lf 4362592287)) (node (lf 7986815079) (lf 140754334580840) (lf 7986815079) (lf 7986815079)) (node (lf 3244303) (lf 1107999869354557520) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 7181017131) (lf 1144052854756982908) (lf 7181017131) (lf 7181017131)) (node (lf 114912455614601) (lf 9298167919530025418806) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203907735783) (lf 738667310608580620) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 24740152582149) (lf 95660598910992) (lf 24740152582149) (lf 24740152582149)) (node (lf 132503030849705) (lf 1144031961552699408) (lf 132503030849705) (lf 132503030849705)) (node (lf 16376168596) (lf 1130537656016338952) (lf 16376168596) (lf 16376168596)) (node (lf 139104664576181) (lf 792723704437309462) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782145171) (lf 878297596391964716) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 7379517376979811090472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 138004548419692) (lf 843877) (lf 843877)) (node (lf 2089087) (lf 1107986674409717796) (lf 2089087) (lf 2089087))) (node (node (lf 125906229502117) (lf 1144021519950659638) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028284) (lf 7896026214343152943150) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781959) (lf 792716006916276232) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 1107999869891428432) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074183301) (lf 3260777) (lf 11074183301) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 963862685005709328) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15839396036) (lf 1135039055815114816) (lf 15839396036) (lf 15839396036)) (node (lf 62129856946257) (lf 6051198666989325418510) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9961448981879765196806) (lf 123158389325840) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16308953267) (lf 7379472335485979164702) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 1130531059349127182) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975031351) (lf 96767090294806) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 153937533648904) (lf 1144008874291871788) (lf 153937533648904) (lf 153937533648904)) (node (lf 516123) (lf 8855446054063609479208) (lf 516123) (lf 516123)) (node (lf 1892515) (lf 138005219573878) (lf 1892515) (lf 1892515)) (node (lf 141304359002353) (lf 9002947946860493013028) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 100617059377319) (lf 138551552344128) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459221259480481796) (lf 8855401021365870575662) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638241481) (lf 882802293115224072) (lf 15638241481) (lf 15638241481)) (node (lf 3424565) (lf 8560226106682844512324) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134560903) (lf 3178869) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488486540) (lf 963865983540641808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130856783577230) (lf 9298239994716249522262) (lf 130856783577230) (lf 130856783577230)) (node (lf 141303419347121) (lf 101166882078734) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1225023080250851336) (lf 819744752982736926) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 103915996881045) (lf 9371765731446508404766) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608356753915930) (lf 1130494776941264932) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249001717) (lf 1044917583902081046) (lf 17249001717) (lf 17249001717))) (node (node (lf 12819095703) (lf 1135014320159031342) (lf 12819095703) (lf 12819095703)) (node (lf 1548349) (lf 9297969755648862617644) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 140754334302278) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 114361558761552) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 1144024264971190307) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 1008905279020466228) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792478765) (lf 8560172030501967134728) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522881) (lf 9076843028238220197958) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 101716705222793) (lf 1135030259721961539) (lf 101716705222793) (lf 101716705222793)) (node (lf 57730333745221) (lf 1080963973643763766) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 6051171644292049518604) (lf 1957999) (lf 1957999))) (node (node (lf 900812293645844612) (lf 3383707) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384971431) (lf 123151745286160) (lf 131403384971431) (lf 131403384971431)) (node (lf 1990867) (lf 1130494775062216712) (lf 1990867) (lf 1990867)) (node (lf 16309182643) (lf 8560027921910960783380) (lf 16309182643) (lf 16309182643))) (node (node (lf 2080563219) (lf 92369916002344) (lf 2080563219) (lf 2080563219)) (node (lf 101717107957911) (lf 7379472340983537303592) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826975) (lf 1130534359494672422) (lf 1826975) (lf 1826975)) (node (lf 2089211) (lf 1071953479344177188) (lf 2089211) (lf 2089211))) (node (node (lf 29140078338053) (lf 100060054945846) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341879) (lf 9371954890327439704108) (lf 8523341879) (lf 8523341879)) (node (lf 7449927751) (lf 140754334629998) (lf 7449927751) (lf 7449927751)) (node (lf 3522833) (lf 17181311064) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 774706000279355408) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 963880277192015936) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735727) (lf 1153011673955860492) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11610988683) (lf 100066497314832) (lf 11610988683) (lf 11610988683)) (node (lf 131953275027628) (lf 1135039055815114768) (lf 131953275027628) (lf 131953275027628)) (node (lf 65426915254295) (lf 1130484879725854732) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007269) (lf 7674584207470803320854) (lf 2007269) (lf 2007269))) (node (node (lf 118209782145159) (lf 107213926957100) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 963862685005905960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843843) (lf 135251742343195) (lf 843843) (lf 843843)) (node (lf 14093884496544902398014) (lf 882795692824231972) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412490009117514285188) (lf 117658683621440) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 9371765740242601426990) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 675614716802023432) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 17181376600) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 810742494416699408) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756332327052) (lf 8855401035659521736776) (lf 129756332327052) (lf 129756332327052)) (node (lf 1657386792662171728) (lf 792723703900438542) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11745222795) (lf 138546787147792) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412517) (lf 9297933719155262193694) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 138000521658388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 891813891356016662) (lf 16577880279) (lf 16577880279))) (node (node (lf 221195) (lf 819750794189783086) (lf 221195) (lf 221195)) (node (lf 94905178124558540946620442) (lf 9372026945722454507560) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990851) (lf 1130517868833275972) (lf 1990851) (lf 1990851)) (node (lf 141304358904033) (lf 1062939679261392932) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 127005875314855) (lf 963880277192015907) (lf 127005875314855) (lf 127005875314855)) (node (lf 15369576645) (lf 9298167915131978907694) (lf 15369576645) (lf 15369576645)) (node (lf 15638012073) (lf 1044931879700856840) (lf 15638012073) (lf 15638012073)) (node (lf 3506487) (lf 1107993268392230980) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 1144009971319816208) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750363153) (lf 9372026976508780085344) (lf 53331750363153) (lf 53331750363153)) (node (lf 132506789224625) (lf 140749300678670) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10134659219) (lf 900806791725080606) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 1080950779504230430) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16779034834) (lf 138001058660388) (lf 16779034834) (lf 16779034834)) (node (lf 17249001657) (lf 9076897045045469675542) (lf 17249001657) (lf 17249001657))) (node (node (lf 14966841503) (lf 98960341893155) (lf 14966841503) (lf 14966841503)) (node (lf 4094074925) (lf 8855256905078282829868) (lf 4094074925) (lf 4094074925)) (node (lf 16443580645) (lf 1130534362313244752) (lf 16443580645) (lf 16443580645)) (node (lf 3514795) (lf 130854233178222) (lf 3514795) (lf 3514795))) (node (node (lf 1333122667058069512) (lf 1008923975214694486) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 15503777927) (lf 7896107282434980642868) (lf 15503777927) (lf 15503777927)) (node (lf 13429734148749317144620) (lf 891787498916200456) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227973) (lf 1044949469739286608) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 9076843033735778336848) (lf 90117)) (node (lf 101716705222823) (lf 1135024764781297750) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259987013) (lf 8265105214304626065460) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127639725) (lf 8560226073697495678984) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 11142328842320922066958) (lf 1080962874132037648) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1513271052884049936) (lf 137999715434523) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 9445818464107209818288) (lf 828744804740546580) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161436819) (lf 1008893184392585246) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 8855337962174994251806) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338079) (lf 1130537657895387172) (lf 6510338079) (lf 6510338079)) (node (lf 17248886969) (lf 7305658340891777351716) (lf 17248886969) (lf 17248886969))) (node (node (lf 319523) (lf 963869282075697204) (lf 319523) (lf 319523)) (node (lf 16980091061) (lf 1144008871808335916) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 138004682096728) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 107763951403076) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3539287) (lf 1335435) (lf 1335435)) (node (lf 8560118009301034123428) (lf 1144037463741677664) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874249) (lf 8855337975369133785142) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324271) (lf 792716007184711692) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959783715651750) (lf 1008916274136809488) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14161584277) (lf 1130511267736879112) (lf 14161584277) (lf 14161584277)) (node (lf 1675407238955417700) (lf 140749300727828) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5838921751) (lf 1008898686447255592) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 8264925063722461151272) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348688) (lf 12349472891) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347516) (lf 891813892295540772) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414894044026257412) (lf 1008906378532118582) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 810743594733699118) (lf 12819292319) (lf 12819292319)) (node (lf 16040927463) (lf 792711608869699592) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 140753864360052) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 963857187447488528) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 1008923970718318656) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718439) (lf 96766419206156) (lf 17114718439) (lf 17114718439))) (node (node (lf 1417357) (lf 109955995164688) (lf 1417357) (lf 1417357)) (node (lf 3557187603) (lf 756691603112132638) (lf 3557187603) (lf 3557187603)) (node (lf 103367511405016791359471638) (lf 1130531059214909452) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980549813) (lf 1153011674626949142) (lf 16980549813) (lf 16980549813))) (node (node (lf 963870386419851398) (lf 1008900880973979692) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717040857256) (lf 7896107275837910876200) (lf 101717040857256) (lf 101717040857256)) (node (lf 1925349) (lf 138001998348358) (lf 1925349) (lf 1925349)) (node (lf 141304358887615) (lf 7674737337554715590692) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 56628540153895) (lf 123151745310784) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630403) (lf 1135002771931004974) (lf 1630403) (lf 1630403)) (node (lf 13282128667113555558440) (lf 1153011673687425032) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457321) (lf 140753998643318) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1543626759) (lf 3244399) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511117) (lf 1080958476085461008) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730767) (lf 9371954905720602493000) (lf 16040730767) (lf 16040730767)) (node (lf 132507192107185) (lf 738668410120208398) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 783713206178758790) (lf 756694358199435294) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11363716799950764785684) (lf 7896017198347805163550) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1549291054346977352) (lf 1130494776001740822) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577781975) (lf 140749837615126) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302559) (lf 963865983540813870) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 7895990184446622285868) (lf 1564851) (lf 1564851)) (node (lf 7315726437) (lf 1130533261996294212) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 1044931881714122790) (lf 3162371) (lf 3162371))) (node (node (lf 8486322024707362447522) (lf 1008916280780783688) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736550504451858498) (lf 7379517383576880857140) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040960235) (lf 101164197281800) (lf 16040960235) (lf 16040960235)) (node (lf 3522875) (lf 8560226107782356140102) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 140753326932056) (lf 548875)) (node (lf 128105521160359) (lf 1144031961552699459) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453641) (lf 9298167918430513791028) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980517101) (lf 1044909887320686600) (lf 16980517101) (lf 16980517101))) (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403519221931) (lf 900819985864507408) (lf 131403519221931) (lf 131403519221931)) (node (lf 15101206729) (lf 138005084799003) (lf 15101206729) (lf 15101206729)) (node (lf 7986913395) (lf 6125057704176870785044) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220755) (lf 1134996726899245086) (lf 1220755) (lf 1220755)) (node (lf 65424633159703) (lf 9298122870339612098590) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321431) (lf 138001058676774) (lf 15101321431) (lf 15101321431)) (node (lf 135256306679992) (lf 101166882258980) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1368227) (lf 1008913530995081268) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 9371846803936382615596) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 1130534363923857512) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326221) (lf 140750777352262) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034107016) (lf 1144046257687216240) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147973) (lf 8855401025763917086774) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203907735787) (lf 7231862344203410636812) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476787339) (lf 92369915805712) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1008923970718318608) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14094467220) (lf 1130531058946473992) (lf 14094467220) (lf 14094467220)) (node (lf 16980549875) (lf 936830092259754004) (lf 16980549875) (lf 16980549875))) (node (node (lf 84023517546408279781031942) (lf 1134999476013858856) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 9297969753449839362088) (lf 135802505322663) (lf 135802505322663)) (node (lf 17248821471) (lf 138002669371472) (lf 17248821471) (lf 17248821471)) (node (lf 1153060609606975676) (lf 1062950678135930916) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 99517145063557) (lf 1135007169977540662) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325151) (lf 9297969756748374245422) (lf 17114325151) (lf 17114325151)) (node (lf 16577847527) (lf 7674512142180183867400) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 1107994372333289542) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 1144001175226662928) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027366541) (lf 1080987063388209216) (lf 14027366541) (lf 14027366541)) (node (lf 9372026984762366017710) (lf 140749837533196) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 25840603766799) (lf 117653516083216) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148170899) (lf 6420241643651337650206) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 1130494775464869902) (lf 122609976533143) (lf 122609976533143)) (node (lf 65428660084791) (lf 101166882144278) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5972860937) (lf 1135001675037114412) (lf 5972860937) (lf 5972860937)) (node (lf 499739) (lf 9371846801737359360040) (lf 499739) (lf 499739)) (node (lf 1925351) (lf 138004548485228) (lf 1925351) (lf 1925351)) (node (lf 9445881521099197104318) (lf 936838888352776228) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88859811084653856798556166) (lf 131954482479168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1459205866317692932) (lf 9298059828740921819182) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15638257865) (lf 747672310840082440) (lf 15638257865) (lf 15638257865)) (node (lf 3359023) (lf 9076689904751377694788) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764917767) (lf 3408241) (lf 4764917767) (lf 4764917767)) (node (lf 6936768500368374268044) (lf 819750793317302288) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130856783577286) (lf 8855446079352376918102) (lf 130856783577286) (lf 130856783577286)) (node (lf 141303419347177) (lf 9002749776382260445198) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 44531361882121) (lf 878297595452440606) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973625493) (lf 7379517371482252951582) (lf 101716973625493) (lf 101716973625493)) (node (lf 761883) (lf 140747554906134) (lf 761883) (lf 761883)) (node (lf 140204310323383) (lf 936831191771381782) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10551960982613777399830) (lf 1080959575597277230) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056371) (lf 7379508371979579588652) (lf 2056371) (lf 2056371)) (node (lf 7852630117) (lf 1130531063107223622) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 1107976775717814310) (lf 3293443) (lf 3293443))) (node (node (lf 1384489) (lf 1135017068199903304) (lf 1384489) (lf 1384489)) (node (lf 14430052551) (lf 9371765743541136310324) (lf 14430052551) (lf 14430052551)) (node (lf 1941613) (lf 7305793433487435923464) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 1062958370959065158) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 128104984289445) (lf 1080987063388209219) (lf 128104984289445) (lf 128104984289445)) (node (lf 48933703852101) (lf 9372080995515052818484) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 9076842994153359736840) (lf 15906676909) (lf 15906676909))) (node (node (lf 92368171745412) (lf 3506557) (lf 92368171745412) (lf 92368171745412)) (node (lf 105015240155279) (lf 1135007169977434128) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948553) (lf 1130481580922486792) (lf 16174948553) (lf 16174948553)) (node (lf 16443662547) (lf 7305649324896429572116) (lf 16443662547) (lf 16443662547))) (node (node (lf 1482901) (lf 1144001175226966046) (lf 1482901) (lf 1482901)) (node (lf 11437512780695877238806) (lf 9371954882630858309662) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17114587351) (lf 137999850078246) (lf 17114587351) (lf 17114587351)) (node (lf 1024123) (lf 96768029818916) (lf 1024123) (lf 1024123))) (node (node (lf 29140078370853) (lf 1135014320561684532) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 9371909854331165917228) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 1130537662727225452) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 140751448440912) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 3154468875) (lf 1144052852273938499) (lf 3154468875) (lf 3154468875)) (node (lf 128106595147913) (lf 9371954895824997842998) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194343) (lf 8560027917512914272268) (lf 16175194343) (lf 16175194343))) (node (node (lf 1206973497100812292) (lf 95668450738192) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 132503030833321) (lf 1080987063388209168) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 1107960283042897928) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 828752501456273430) (lf 16980549861) (lf 16980549861))) (node (node (lf 100615985488007) (lf 819749701120606252) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 7896026211044618059816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 130853695766555) (lf 876645) (lf 876645)) (node (lf 69826975227967) (lf 140749837729828) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 125906229436549) (lf 109962102112320) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028284) (lf 8264961095818015064110) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781927) (lf 828744803935240200) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 140751448506448) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865973856059404) (lf 1008898681950502928) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13960249484) (lf 1144046255204073536) (lf 13960249484) (lf 13960249484)) (node (lf 62129856913489) (lf 6051207674188580175886) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9961448981879698046982) (lf 131952334995472) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8929043885775664726162) (lf 7895981169550786134046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 1130533258372415502) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 65427854778423) (lf 1098975076168925206) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 153937533632520) (lf 1144008871808360492) (lf 153937533632520) (lf 153937533632520)) (node (lf 1007679) (lf 9298167911833444024360) (lf 1007679) (lf 1007679)) (node (lf 1990891) (lf 17181376539) (lf 1990891) (lf 1990891)) (node (lf 141304359002337) (lf 9076734923155465437220) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 96218610196615) (lf 139648916504640) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646789) (lf 9298122879135705120814) (lf 1646789) (lf 1646789)) (node (lf 15638241449) (lf 891809492369981448) (lf 15638241449) (lf 15638241449)) (node (lf 3359031) (lf 1153035866970128452) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3195253) (lf 11208302727) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 1008901980485435408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783495310) (lf 9372026971011221946454) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507057660081) (lf 936845489046421518) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1225023080250834952) (lf 89620801388574) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702322458773) (lf 900806791725056030) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 96768029392923) (lf 1827027) (lf 1827027)) (node (lf 16577896681) (lf 1098960780235833366) (lf 16577896681) (lf 16577896681))) (node (node (lf 14966579351) (lf 1144009973803499566) (lf 14966579351) (lf 14966579351)) (node (lf 4362575925) (lf 9371756731943835041836) (lf 4362575925) (lf 4362575925)) (node (lf 7852564517) (lf 138002668650576) (lf 7852564517) (lf 7852564517)) (node (lf 3416479) (lf 12349472856) (lf 3416479) (lf 3416479))) (node (node (lf 57727112224777) (lf 1144024267454660680) (lf 57727112224777) (lf 57727112224777)) (node (lf 118210990497927) (lf 1080962874132135988) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930661) (lf 9076680864566774104072) (lf 68727060930661) (lf 68727060930661)) (node (lf 3547567) (lf 1153049061244076102) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 128105521225897) (lf 1135030264486920288) (lf 128105521225897) (lf 128105521225897)) (node (lf 48933166948361) (lf 1135007169977516086) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574827) (lf 792711609138135052) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 109962438189190) (lf 3408255) (lf 109962438189190) (lf 109962438189190)) (node (lf 131403384971407) (lf 131948912050192) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728659) (lf 96766150270984) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 1153011674492731412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659603) (lf 107213658521640) (lf 5838659603) (lf 5838659603)) (node (lf 105015777091751) (lf 8264916056523206393896) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114587295) (lf 1130537658029604902) (lf 17114587295) (lf 17114587295)) (node (lf 2056435) (lf 1098975077108449316) (lf 2056435) (lf 2056435))) (node (node (lf 55528894341157) (lf 107214598045750) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 9298239971626505338924) (lf 4228243487) (lf 4228243487)) (node (lf 7449927719) (lf 140754334679156) (lf 7449927719) (lf 7449927719)) (node (lf 3277079) (lf 140753059053672) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 783713199668314128) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 1008916274136809536) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175194287) (lf 792724803277864972) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155211) (lf 100060054863888) (lf 1155211) (lf 1155211)) (node (lf 131953275027624) (lf 1144046255204073488) (lf 131953275027624) (lf 131953275027624)) (node (lf 65426780905495) (lf 1130494775330652172) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 738672808166719510) (lf 16443547829) (lf 16443547829))) (node (node (lf 819742003734659206) (lf 963864889196724268) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107974313) (lf 1008898681950699560) (lf 101717107974313) (lf 101717107974313)) (node (lf 942187) (lf 138005219508342) (lf 942187) (lf 942187)) (node (lf 14093884496544365527102) (lf 8560172045895129923620) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412526037914533249156) (lf 117653516083264) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 900815587818078254) (lf 581699) (lf 581699)) (node (lf 62129453998121) (lf 8559964864919107715080) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227943) (lf 140753059119208) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577771) (lf 819749693805658128) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966988999) (lf 9298122893429356281928) (lf 14966988999) (lf 14966988999)) (node (lf 1657386792662138960) (lf 828752500919402510) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 96217938911367) (lf 138551552344080) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412501) (lf 7379481342685233922078) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348809) (lf 138001058529300) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880247) (lf 936849887629803542) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220749) (lf 95668450885678) (lf 1220749) (lf 1220749)) (node (lf 1564861) (lf 9372080988917983051816) (lf 1564861) (lf 1564861)) (node (lf 1990819) (lf 107758045659163) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 1071946878650351652) (lf 17249050865) (lf 17249050865))) (node (node (lf 100617059360903) (lf 963880277192015939) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490495621) (lf 9371954891426951331886) (lf 13490495621) (lf 13490495621)) (node (lf 8855486620552901755048) (lf 1098975075229401096) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359035) (lf 140750642413636) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3162487) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 819754091852234768) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843385361) (lf 9372081019704308629600) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419117745) (lf 140749837549582) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013707411) (lf 900827138461597726) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 1134993975837982750) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389402717) (lf 1130512369127571492) (lf 8389402717) (lf 8389402717)) (node (lf 16577798329) (lf 1153055655092715542) (lf 16577798329) (lf 16577798329))) (node (node (lf 999903581552427150) (lf 98966985769012) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8389107765) (lf 900814488306450476) (lf 8389107765) (lf 8389107765)) (node (lf 15638241477) (lf 1130537660848177232) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 134152768061556) (lf 3547567) (lf 3547567))) (node (node (lf 97318121824421) (lf 1008923970718318659) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466154191170060422) (lf 8265042163909842763828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944845590572) (lf 8560181037701221892104) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260741) (lf 1062963868517204048) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 1062977062656868440) (lf 155653)) (node (lf 97318121824393) (lf 1135024762163740739) (lf 97318121824393) (lf 97318121824393)) (node (lf 40136939708425) (lf 8855401024664405458996) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726061) (lf 8707800026287440527368) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140924421) (lf 3187075) (lf 1140924421) (lf 1140924421)) (node (lf 11142328850567594852366) (lf 1135006070465789968) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1712329) (lf 16845766683) (lf 1712329) (lf 1712329)) (node (lf 9445818464106941382832) (lf 7674521155976508391444) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 945853788350218387) (lf 1008913529518686238) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 65424633258023) (lf 9298059819944828796958) (lf 65424633258023) (lf 65424633258023)) (node (lf 8523604055) (lf 1130538757407031332) (lf 8523604055) (lf 8523604055)) (node (lf 140753999134952) (lf 7674593222366639472676) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 352291) (lf 1008905279020367907) (lf 352291) (lf 352291)) (node (lf 1548461) (lf 7896107278036934131756) (lf 1548461) (lf 1548461)) (node (lf 16443547845) (lf 138005219033176) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 140750643134532) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3211609) (lf 1597579) (lf 1597579)) (node (lf 8560081976655523119240) (lf 1135039058432458864) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57730333745161) (lf 9298059833138968330294) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438291503) (lf 6125057699778824273932) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2885804043) (lf 109962102112323) (lf 2885804043) (lf 2885804043)) (node (lf 8781442908838841073806) (lf 1080973869248479248) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443400341) (lf 1130512367248523272) (lf 16443400341) (lf 16443400341)) (node (lf 1675407238955417652) (lf 101165002588180) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 47830836371475) (lf 1008898681950724136) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968418983) (lf 6715425583125804515368) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585320401457315920) (lf 16845832368) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050675216444) (lf 936849888569327652) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517413531813) (lf 1008913531129298998) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 7379508373079091216430) (lf 17114325175) (lf 17114325175)) (node (lf 16577798375) (lf 639585919782993928) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 140753998577782) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 1008893184392282128) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249747592) (lf 1080981565829988416) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 140203773452463) (lf 1071953477733564428) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171471) (lf 109964249595920) (lf 1171471) (lf 1171471)) (node (lf 7717953587) (lf 7379454321087469649950) (lf 7717953587) (lf 7717953587)) (node (lf 103367511432038389123694614) (lf 140746883817484) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 7305658333195195957270) (lf 2023543) (lf 2023543))) (node (node (lf 1543675913) (lf 1008913530458210348) (lf 1543675913) (lf 1543675913)) (node (lf 516157) (lf 8265042157312772997160) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 138002669437008) (lf 1990885) (lf 1990885)) (node (lf 9445881521099734106334) (lf 891802892078989348) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 30239724199943) (lf 123158389325888) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728707) (lf 1144009971319963694) (lf 1728707) (lf 1728707)) (node (lf 13282160193960348811304) (lf 792724803009429512) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3375405) (lf 7674737355146901635140) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 130304812916909) (lf 1135001672419213328) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040845511) (lf 9298239987019668127816) (lf 16040845511) (lf 16040845511)) (node (lf 141303419363561) (lf 8560027918612425900046) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9346855575561) (lf 774706001822973982) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 8264952079822667284510) (lf 101716973740197) (lf 101716973740197)) (node (lf 778333) (lf 138000521674774) (lf 778333) (lf 778333)) (node (lf 16577781943) (lf 8560172038198548529174) (lf 16577781943) (lf 16577781943))) (node (node (lf 52228882882575) (lf 1008901984982138926) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564843) (lf 8264925065921484406828) (lf 1564843) (lf 1564843)) (node (lf 7852597349) (lf 140754334285892) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 140749300875302) (lf 3187075) (lf 3187075))) (node (node (lf 8486285992611741450374) (lf 1080973872671359048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664485213765386246) (lf 8264961099116549947444) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906726059) (lf 1062950676256882696) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 8707800060372300988486) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 1108019656671527000) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 1144031966183538774) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745223) (lf 9371954894725486215220) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177901) (lf 1062924286098604040) (lf 16175177901) (lf 16175177901))) (node (node (lf 4899282953) (lf 3416479) (lf 4899282953) (lf 4899282953)) (node (lf 105015240155303) (lf 963870381587218448) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174948553) (lf 138005219033115) (lf 16174948553) (lf 16174948553)) (node (lf 7852679219) (lf 792723704303091732) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147925139) (lf 1134993975838007326) (lf 12147925139) (lf 12147925139)) (node (lf 11437260579116744491030) (lf 9371909846634584522782) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843423) (lf 1130511269750145062) (lf 1843423) (lf 1843423)) (node (lf 140753999036600) (lf 882802294994272292) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1400995) (lf 1080962877555081268) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 8265105209906579554348) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 1130537662458789992) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 114361021169744) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1144046255204073539) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 9298122883533751631926) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194347) (lf 7305649320498383061004) (lf 16175194347) (lf 16175194347))) (node (node (lf 93468018966667) (lf 94568939094032) (lf 93468018966667) (lf 93468018966667)) (node (lf 97318524526761) (lf 1080981565829988368) (lf 97318524526761) (lf 97318524526761)) (node (lf 16376283284) (lf 1130533257969762312) (lf 16376283284) (lf 16376283284)) (node (lf 2007283) (lf 1044916484390453268) (lf 2007283) (lf 2007283))) (node (node (lf 100615985488019) (lf 1144006675268616232) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 9371756729744811786280) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821457) (lf 16845766744) (lf 17248821457) (lf 17248821457)) (node (lf 1153060609606910140) (lf 1071957877390688292) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 125906229469349) (lf 1144014371850010678) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926223028284) (lf 9371756733043346669614) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911047) (lf 8559955857719852957704) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 140750777417798) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 11074117765) (lf 11074117765)) (node (lf 11068316684945203691532) (lf 810740295393411088) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15906513037) (lf 1135030259721961536) (lf 15906513037) (lf 15906513037)) (node (lf 1974385) (lf 7305793435686459179020) (lf 1974385) (lf 1974385))) (node (node (lf 9961376916589078724614) (lf 123156241842192) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308936883) (lf 6715389548831227346974) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 138000521609230) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162455) (lf 891809493309505558) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 153933104447496) (lf 1135001672419401772) (lf 153933104447496) (lf 153933104447496)) (node (lf 516147) (lf 8265105207707556298792) (lf 516147) (lf 516147)) (node (lf 1990887) (lf 138004682702958) (lf 1990887) (lf 1990887)) (node (lf 9408965512754617893054) (lf 8560226089090658467876) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88859811120682653817520134) (lf 138549404860480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940559313576148996) (lf 9371846805035894243374) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257833) (lf 1153012773199069192) (lf 15638257833) (lf 15638257833)) (node (lf 3457327) (lf 1153030369411907652) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488486564) (lf 95661806960656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122059750949006) (lf 9298167937122211463254) (lf 122059750949006) (lf 122059750949006)) (node (lf 132507057856689) (lf 9076536752677232869390) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1224988445433233416) (lf 810737553727979550) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025317) (lf 8855256897381701435422) (lf 134702591025317) (lf 134702591025317)) (node (lf 1007711) (lf 140747555692566) (lf 1007711) (lf 1007711)) (node (lf 140204310192311) (lf 9076734915458884042774) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551960982613777399822) (lf 1135002774548742190) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056363) (lf 8264952087519248678956) (lf 2056363) (lf 2056363)) (node (lf 7315693637) (lf 1130533262130511942) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 107764488994884) (lf 3318163) (lf 3318163))) (node (node (lf 22542605918217) (lf 1135017065582231619) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 900818886352961588) (lf 15503794375) (lf 15503794375)) (node (lf 68727060930667) (lf 7674728314962298044424) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473729) (lf 1098987168514900038) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 1080987068958376032) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 900819985864589366) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980484269) (lf 1153049057083326472) (lf 16980484269) (lf 16980484269))) (node (node (lf 109960357789828) (lf 3539325) (lf 109960357789828) (lf 109960357789828)) (node (lf 131404458762415) (lf 109955995140112) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 1130485978969063432) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 7674584206371291693076) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 774711505823563816) (lf 12147925125) (lf 12147925125)) (node (lf 11437512784544503480342) (lf 9298239963929923944478) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14967038111) (lf 1130531060959739942) (lf 14967038111) (lf 14967038111)) (node (lf 1040507) (lf 1044931881579905060) (lf 1040507) (lf 1040507))) (node (node (lf 55528357437477) (lf 1144013272338382900) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228309039) (lf 8855446056262632734764) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 140754334613612) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 127555160834136) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 7181033515) (lf 1144052856904466556) (lf 7181033515) (lf 7181033515)) (node (lf 128107132035269) (lf 9298239977124063477814) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507192058031) (lf 8781388846397831544844) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887652990688889487364) (lf 98966985670672) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318457409704) (lf 1135030259721961488) (lf 97318457409704) (lf 97318457409704)) (node (lf 65426915254343) (lf 1130538755527983112) (lf 65426915254343) (lf 65426915254343)) (node (lf 2072821) (lf 7231862349700968775702) (lf 2072821) (lf 2072821))) (node (node (lf 118208171532423) (lf 94568939257900) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 8264961092519480180776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 942181) (lf 138004682637422) (lf 942181) (lf 942181)) (node (lf 14093884496544902529118) (lf 7305793448880598712356) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6641602578041397330052) (lf 109955995164736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 21475369022) (lf 8855256906177794457646) (lf 21475369022) (lf 21475369022)) (node (lf 15503777959) (lf 7305586267904576503816) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 130854232637528) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 11068532865973856010252) (lf 1134999473395925008) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15839395980) (lf 1144052852273938496) (lf 15839395980) (lf 15839395980)) (node (lf 62129722695761) (lf 675618015336906766) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96217938911371) (lf 131954482479120) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 8264916051025648255006) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 140754333843470) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13798700558169410289718) (lf 1107982275423682582) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 253979) (lf 1144021519279570988) (lf 253979) (lf 253979)) (node (lf 417835) (lf 9371954888128416448552) (lf 417835) (lf 417835)) (node (lf 1925315) (lf 17181925560) (lf 1925315) (lf 1925315)) (node (lf 17249067249) (lf 1153035864822644772) (lf 17249067249) (lf 17249067249))) (node (node (lf 127005338443943) (lf 139646432993344) (lf 127005338443943) (lf 127005338443943)) (node (lf 15369576645) (lf 9371909855430677545006) (lf 15369576645) (lf 15369576645)) (node (lf 16175145161) (lf 936845488643768328) (lf 16175145161) (lf 16175145161)) (node (lf 3408183) (lf 1044942872669519940) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355786375) (lf 3228021) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488437388) (lf 1080959575597105168) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 9372081014206750490710) (lf 1712209) (lf 1712209)) (node (lf 141303419314385) (lf 96766553423886) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1204243) (lf 86865915412510) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 963857187447767070) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 96768030105636) (lf 2056415) (lf 2056415)) (node (lf 16577896633) (lf 140747555405846) (lf 16577896633) (lf 16577896633))) (node (node (lf 12819095695) (lf 1144021519413788718) (lf 12819095695) (lf 12819095695)) (node (lf 4362575917) (lf 819749694476828716) (lf 4362575917) (lf 4362575917)) (node (lf 6778560549) (lf 1130531063778312272) (lf 6778560549) (lf 6778560549)) (node (lf 3449251) (lf 127555698294888) (lf 3449251) (lf 3449251))) (node (node (lf 1333088032240467976) (lf 1144024264971190339) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 15503909063) (lf 1135006070465888308) (lf 15503909063) (lf 15503909063)) (node (lf 68727060930605) (lf 1153029265873731592) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 1153051260267364422) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 128104984289417) (lf 1144037459110920227) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 1144014369366474806) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929839) (lf 6051198665889813790732) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 109962438189188) (lf 3441023) (lf 109962438189188) (lf 109962438189188)) (node (lf 105015105872015) (lf 138546787123216) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309215443) (lf 96766151057416) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 101166882127892) (lf 2007157) (lf 2007157))) (node (node (lf 3691241495) (lf 900812295390167080) (lf 3691241495) (lf 3691241495)) (node (lf 101717107859607) (lf 9297933724652820332584) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 1130538757541249062) (lf 1843297) (lf 1843297)) (node (lf 2056427) (lf 1107982276363206692) (lf 2056427) (lf 2056427))) (node (node (lf 88255274414894044227608610) (lf 900819985864613942) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341871) (lf 9372026947921477763116) (lf 8523341871) (lf 8523341871)) (node (lf 7986798663) (lf 140754334695542) (lf 7986798663) (lf 7986798663)) (node (lf 3424537) (lf 1099008063262589036) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 819741997224149008) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747652) (lf 1080973869248479296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 17114718443) (lf 1153012773467504652) (lf 17114718443) (lf 17114718443))) (node (node (lf 11610988683) (lf 10939269136) (lf 11610988683) (lf 11610988683)) (node (lf 131953275011240) (lf 1144052852273938448) (lf 131953275011240) (lf 131953275011240)) (node (lf 103367511432038939215151174) (lf 138000521592844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007221) (lf 8560027923010472411158) (lf 2007221) (lf 2007221))) (node (node (lf 963857191810515078) (lf 963864884029186092) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416639157) (lf 1080956277062369320) (lf 12416639157) (lf 12416639157)) (node (lf 942147) (lf 17181311003) (lf 942147) (lf 942147)) (node (lf 115457101795695841518534718) (lf 8707745998485074772004) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526040113556504708) (lf 117660831105088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 963865983540789294) (lf 614467) (lf 614467)) (node (lf 13282160193960349040712) (lf 1153003977105915912) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309863) (lf 140753327554668) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543577607) (lf 3260781) (lf 1543577607) (lf 1543577607)) (node (lf 95119232770189) (lf 94562295316496) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730823) (lf 9371909869724328706120) (lf 16040730823) (lf 16040730823)) (node (lf 1657386792527921232) (lf 7231862345302922264590) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10671480967) (lf 139648916504592) (lf 10671480967) (lf 10671480967)) (node (lf 64324987297813) (lf 7895990176750040891422) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288983) (lf 1130531059751780372) (lf 6510288983) (lf 6510288983)) (node (lf 17114783975) (lf 101165136805910) (lf 17114783975) (lf 17114783975))) (node (node (lf 1548437) (lf 95662008434734) (lf 1548437) (lf 1548437)) (node (lf 1548467) (lf 6641611587432091074604) (lf 1548467) (lf 1548467)) (node (lf 1597603) (lf 107760394633284) (lf 1597603) (lf 1597603)) (node (lf 17249050849) (lf 1107975676206186532) (lf 17249050849) (lf 17249050849))) (node (node (lf 127005875364007) (lf 963880284506996808) (lf 127005875364007) (lf 127005875364007)) (node (lf 1876165) (lf 9372026949020989390894) (lf 1876165) (lf 1876165)) (node (lf 1925227) (lf 1107982274484158472) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 9076843027138708570180) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 98960341893136) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192721) (lf 9372081028500401651824) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818464107210014928) (lf 7305793436785970806798) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14161191059) (lf 963859941058854942) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 1144001175226941470) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 1130517866685792292) (lf 1826911) (lf 1826911)) (node (lf 17248985321) (lf 792724804888477732) (lf 17248985321) (lf 17248985321))) (node (node (lf 1843359) (lf 107214463828020) (lf 1843359) (lf 1843359)) (node (lf 8389107757) (lf 963864884029161516) (lf 8389107757) (lf 8389107757)) (node (lf 15638241445) (lf 140754334384208) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 135252279689334) (lf 3178761) (lf 3178761))) (node (node (lf 101716168335525) (lf 1008923977362178134) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 8855337974269622157364) (lf 1646665) (lf 1646665)) (node (lf 16175177963) (lf 9076689871766028861448) (lf 16175177963) (lf 16175177963)) (node (lf 3293509) (lf 1107999865461997648) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548871) (lf 3260743) (lf 1108013059601662040) (lf 548871)) (node (lf 128104984289447) (lf 1135024766928781398) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933703852103) (lf 9298122882434240004148) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177957) (lf 9076734907762302648328) (lf 16175177957) (lf 16175177957))) (node (node (lf 2751602697) (lf 3219847) (lf 2751602697) (lf 2751602697)) (node (lf 11142328850567594819598) (lf 1144013269854748688) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1843409) (lf 138001863180315) (lf 1843409) (lf 1843409)) (node (lf 9445818463007429755056) (lf 675621313871790100) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1220629) (lf 1080953531370700830) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 9371846796239801221150) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376054815) (lf 140754334023716) (lf 6376054815) (lf 6376054815)) (node (lf 1153056760913526968) (lf 747687704002871332) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 417827) (lf 1008905283517022260) (lf 417827) (lf 417827)) (node (lf 16980091053) (lf 8265042159511796252716) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 17181925464) (lf 16443547813) (lf 16443547813)) (node (lf 3244301) (lf 108863463030854) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 8560118005452542083208) (lf 1135039055815114819) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135164195684672269221896) (lf 9371846809433940754486) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 110621361578709332567834670) (lf 792723703766220812) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9597722763) (lf 89620801110032) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 1135017065582231568) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443285653) (lf 1130517864806744072) (lf 16443285653) (lf 16443285653)) (node (lf 1675403390463279156) (lf 1062950677062189076) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 47830836371463) (lf 1008913530189774888) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968418967) (lf 7379508369780556333096) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585320401323098192) (lf 138001864065092) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14020088513050138345532) (lf 101166076330020) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 95119098552453) (lf 1080963977066709046) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 8264952088618760306734) (lf 12819226783) (lf 12819226783)) (node (lf 15638257863) (lf 792714907404632072) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 140750643200068) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 1080950779503951888) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044949476249731208) (lf 1135024762163740736) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911023) (lf 1098975075497836556) (lf 16040911023) (lf 16040911023))) (node (node (lf 25839664226315) (lf 117653515821072) (lf 25839664226315) (lf 25839664226315)) (node (lf 7717969971) (lf 8855193846986918133790) (lf 7717969971) (lf 7717969971)) (node (lf 135804116164807) (lf 140754333827084) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975260759) (lf 747680007421476886) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5972877333) (lf 1080958479508570156) (lf 5972877333) (lf 5972877333)) (node (lf 499763) (lf 8855337967672552390696) (lf 499763) (lf 499763)) (node (lf 1876163) (lf 16845832280) (lf 1876163) (lf 1876163)) (node (lf 9445881521099734106302) (lf 8560181053094384680996) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 56628540203047) (lf 131952334995520) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 7896107279136445759534) (lf 1613893) (lf 1613893)) (node (lf 13282160193960214593576) (lf 7305658325498614562824) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3391789) (lf 891820484265033796) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764852231) (lf 3342703) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577741) (lf 1144008871808172048) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966907023) (lf 9372026963314640552008) (lf 14966907023) (lf 14966907023)) (node (lf 141303419363505) (lf 8707601871202370748430) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 44531361898509) (lf 878296495940796446) (lf 44531361898509) (lf 44531361898509)) (node (lf 99517816152213) (lf 8855247890182446678046) (lf 99517816152213) (lf 99517816152213)) (node (lf 761939) (lf 138001058545686) (lf 761939) (lf 761939)) (node (lf 16577650871) (lf 7674737329858134196246) (lf 16577650871) (lf 16577650871))) (node (node (lf 10551816850382935736334) (lf 1008901980485607470) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056383) (lf 6715425585324827770924) (lf 2056383) (lf 2056383)) (node (lf 7047258181) (lf 1130517868967493702) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 140749837746214) (lf 3195139) (lf 3195139))) (node (node (lf 8486322021408760414342) (lf 1080973869248479299) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736542807803314182) (lf 8855256909476329340980) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943787) (lf 1107986672530669576) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 9076734941847163109446) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 1153056760107286632) (lf 1106053)) (node (lf 101716705222821) (lf 1080987063388209187) (lf 101716705222821) (lf 101716705222821)) (node (lf 48933166964745) (lf 9298239976024551850036) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980484325) (lf 1107960283043397640) (lf 16980484325) (lf 16980484325))) (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318524477583) (lf 1008906378532012048) (lf 97318524477583) (lf 97318524477583)) (node (lf 16175079633) (lf 17181925403) (lf 16175079633) (lf 16175079633)) (node (lf 7986896947) (lf 828752501322055700) (lf 7986896947) (lf 7986896947))) (node (node (lf 12147925125) (lf 1135014319085289502) (lf 12147925125) (lf 12147925125)) (node (lf 11437512784544503578662) (lf 8855446048566051340318) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17114603743) (lf 1130512369261789222) (lf 17114603743) (lf 17114603743)) (node (lf 140753864818872) (lf 891809494249029668) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1466531) (lf 1135006073083625524) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 8855401020266358947884) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 1130538761970434152) (lf 7449944167) (lf 7449944167)) (node (lf 3211535) (lf 1044949474571255888) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 1144046259834699888) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035271) (lf 8855446061760190873654) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507192090799) (lf 7674584201973245181964) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1155085) (lf 107213926793232) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 1135024762163740688) (lf 132503030849709) (lf 132503030849709)) (node (lf 134154513055892) (lf 1130534357481406472) (lf 134154513055892) (lf 134154513055892)) (node (lf 16443662517) (lf 6125057705276382412822) (lf 16443662517) (lf 16443662517))) (node (node (lf 118208171532435) (lf 783720897659125804) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 819747495453573160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752589668560) (lf 138004279984232) (lf 140752589668560) (lf 140752589668560)) (node (lf 1139548161054703804) (lf 1098979475154960420) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 99517413499013) (lf 1144014369366499382) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028284) (lf 819750793988456494) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911015) (lf 6124994647185017716744) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 114361558040656) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856059428) (lf 92363272028176) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15906414733) (lf 1144037459110920256) (lf 15906414733) (lf 15906414733)) (node (lf 62129856946281) (lf 1153049057351761932) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9961448974183116652550) (lf 123151745310736) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 774706001621647390) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 138001058480142) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975162423) (lf 936845489583292438) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 153937533648916) (lf 1135014320024813612) (lf 153937533648916) (lf 153937533648916)) (node (lf 516139) (lf 9298122875837170237480) (lf 516139) (lf 516139)) (node (lf 1892547) (lf 138005085356148) (lf 1892547) (lf 1892547)) (node (lf 17249067261) (lf 8781587017975575740452) (lf 17249067261) (lf 17249067261))) (node (node (lf 88859811120685952352403462) (lf 138546787147840) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940559313576148996) (lf 8265105211006091182126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175145189) (lf 101166882029576) (lf 16175145189) (lf 16175145189)) (node (lf 3391797) (lf 936856480538820676) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 8707655931444491223180) (lf 900815587817930768) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130855843971214) (lf 9371954913417183887446) (lf 130855843971214) (lf 130855843971214)) (node (lf 141303419347153) (lf 1153011674090078222) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1225023080250851340) (lf 810734798842003486) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702591025301) (lf 9297978755151535980574) (lf 134702591025301) (lf 134702591025301)) (node (lf 778267) (lf 140754333909014) (lf 778267) (lf 778267)) (node (lf 9372058511608756486326) (lf 1153035863883120662) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10671546511) (lf 1135002771931029550) (lf 10671546511) (lf 10671546511)) (node (lf 1126004373065187498) (lf 8855247897879028072492) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7315693605) (lf 1130534361642156102) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 108864000622662) (lf 3326211) (lf 3326211))) (node (node (lf 57727112241189) (lf 1135017070347386952) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 963869282075672628) (lf 13490512007) (lf 13490512007)) (node (lf 62129722712109) (lf 882780299661443080) (lf 62129722712109) (lf 62129722712109)) (node (lf 3506497) (lf 140750776631366) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 1597573) (lf 1597573)) (node (lf 128105521160357) (lf 1135030262339436640) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 1008906378532094006) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007368016167084) (lf 1153051256106614792) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 900812293645844612) (lf 3359103) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403519221903) (lf 117653516058640) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761491) (lf 1130493675550572552) (lf 1761491) (lf 1761491)) (node (lf 16577880243) (lf 738671708655091732) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 783718705078321192) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 9372026940224896368670) (lf 101717107957927) (lf 101717107957927)) (node (lf 2089183) (lf 1130533259983028262) (lf 2089183) (lf 2089183)) (node (lf 2072827) (lf 1062946280089419812) (lf 2072827) (lf 2072827))) (node (node (lf 29139809902597) (lf 100066497396790) (lf 29139809902597) (lf 29139809902597)) (node (lf 4228309023) (lf 9298167914032467279916) (lf 4228309023) (lf 4228309023)) (node (lf 7986864231) (lf 1130537662861443182) (lf 7986864231) (lf 7986864231)) (node (lf 3490065) (lf 135251742343256) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 756691601501437968) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 9372026953419035902006) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114734831) (lf 9002749775282748817420) (lf 17114734831) (lf 17114734831))) (node (node (lf 1206988890263601156) (lf 98960543219728) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1080961229026328744) (lf 1144037459110920208) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106488855) (lf 140754333794312) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 7305649325995941199894) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782210711) (lf 94562496806956) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 900812289283194920) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 827459) (lf 138005085290612) (lf 827459) (lf 827459)) (node (lf 14093884496544902529086) (lf 7674728330355460833316) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526040113757855906) (lf 109964249595968) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 21475369020) (lf 9297978763947629002798) (lf 21475369020) (lf 21475369020)) (node (lf 9076870068535266164902) (lf 7674521149379438624776) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 135252279214168) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 783720896249823248) (lf 97318390292645) (lf 97318390292645)) (node (lf 15839297676) (lf 8265105225299742343240) (lf 15839297676) (lf 15839297676)) (node (lf 1657386792662171752) (lf 6125057700878335901710) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10671480971) (lf 138549404860432) (lf 10671480971) (lf 10671480971)) (node (lf 29140480991253) (lf 8855211861385427648542) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553853078) (lf 1130494775867523092) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114783987) (lf 140749300744214) (lf 17114783987) (lf 17114783987))) (node (node (lf 221203) (lf 819750800632234030) (lf 221203) (lf 221203)) (node (lf 352283) (lf 9298239969427482083368) (lf 352283) (lf 352283)) (node (lf 1925283) (lf 1130512371275055172) (lf 1925283) (lf 1925283)) (node (lf 17249067233) (lf 1044925280483475492) (lf 17249067233) (lf 17249067233))) (node (node (lf 100616656707719) (lf 139651063988288) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490495621) (lf 8855446057362144362542) (lf 13490495621) (lf 13490495621)) (node (lf 16175145129) (lf 96766150770696) (lf 16175145129) (lf 16175145129)) (node (lf 3424567) (lf 1062957271447437380) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3277173) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 1135002771930857488) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 9298240000213807661152) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419314353) (lf 1071953477867782158) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1543675923) (lf 107212987432990) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1008893184392560670) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056403) (lf 138000521789476) (lf 2056403) (lf 2056403)) (node (lf 17249001705) (lf 1153049058022850582) (lf 17249001705) (lf 17249001705))) (node (node (lf 14966579343) (lf 819754099167117364) (lf 14966579343) (lf 14966579343)) (node (lf 8389140541) (lf 8264961094718503436332) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 1130533262801600592) (lf 15906709733) (lf 15906709733)) (node (lf 3482023) (lf 129754721550444) (lf 3482023) (lf 3482023))) (node (node (lf 1333122667058085896) (lf 1144024269602144328) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14430036103) (lf 1144013269854847028) (lf 14430036103) (lf 14430036103)) (node (lf 68726792429613) (lf 7674737322161552801800) (lf 68726792429613) (lf 68726792429613)) (node (lf 3195205) (lf 9076897071433748742214) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 128105521160329) (lf 1144037461594194016) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333810761) (lf 7896107283534492270646) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826572574823) (lf 792714907673067532) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 139646432968720) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 138000521560072) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415221) (lf 96766956077076) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5838725143) (lf 900812289283219496) (lf 5838725143) (lf 5838725143)) (node (lf 135802102669479) (lf 783718698434543656) (lf 135802102669479) (lf 135802102669479)) (node (lf 12986944728738600517712) (lf 140754334040102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072701) (lf 140749300858916) (lf 2072701) (lf 2072701))) (node (node (lf 88255274378863047984037892) (lf 963870386754863158) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 9372080991117006307372) (lf 8523341855) (lf 8523341855)) (node (lf 7986798631) (lf 792710509358055432) (lf 7986798631) (lf 7986798631)) (node (lf 3490073) (lf 140753327489132) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 86865713807376) (lf 15772016811) (lf 15772016811)) (node (lf 936859236700815496) (lf 1135017065582231616) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203773485231) (lf 101166882062348) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11610988677) (lf 4496818192) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 6346436652957855711262) (lf 1466419) (lf 1466419)) (node (lf 103366625961301253300994070) (lf 101164465217548) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549861) (lf 8781388851895389683734) (lf 16980549861) (lf 16980549861))) (node (node (lf 963870386419851410) (lf 963877534184423468) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416639145) (lf 1134999473396121640) (lf 12416639145) (lf 12416639145)) (node (lf 106994141370981130044981282) (lf 17181925552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358953199) (lf 8781532974780047196196) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1368103) (lf 123151745286179) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 1008901980485582894) (lf 680003) (lf 680003)) (node (lf 13282160193960349040680) (lf 792723703497785352) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326247) (lf 140753461772398) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3162479) (lf 2617319431) (lf 2617319431)) (node (lf 97318390243469) (lf 963864884028997648) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027382927) (lf 8855446071655795523656) (lf 14027382927) (lf 14027382927)) (node (lf 132507192107241) (lf 7305649321597894688782) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222791) (lf 139646432993296) (lf 11745222791) (lf 11745222791)) (node (lf 11363464594523139899412) (lf 8264925058224903012382) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5973401673) (lf 1130533258775068692) (lf 5973401673) (lf 5973401673)) (node (lf 17114783959) (lf 1062950677196406806) (lf 17114783959) (lf 17114783959))) (node (node (lf 1548429) (lf 107214061174830) (lf 1548429) (lf 1548429)) (node (lf 1548459) (lf 6715398563727063498796) (lf 1548459) (lf 1548459)) (node (lf 8929278100447367282850) (lf 138001863344196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952545) (lf 9076843009546522525732) (lf 17248952545) (lf 17248952545))) (node (node (lf 127005338427527) (lf 1008916278633300040) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613957) (lf 9372080992216517935150) (lf 1613957) (lf 1613957)) (node (lf 7449976939) (lf 140749300629512) (lf 7449976939) (lf 7449976939)) (node (lf 3473723) (lf 1153049061109858372) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355901063) (lf 3277175) (lf 13355901063) (lf 13355901063)) (node (lf 11142112669538808283150) (lf 963869282075574288) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1513271053890756680) (lf 137997836312584) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9445818464107210014896) (lf 6051207677487115059220) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013723795) (lf 963857187447791646) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 7896107270340352737310) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510338135) (lf 1130531060825522212) (lf 6510338135) (lf 6510338135)) (node (lf 17248985273) (lf 828753601907441700) (lf 17248985273) (lf 17248985273))) (node (node (lf 1835166) (lf 900818886352986164) (lf 1835166) (lf 1835166)) (node (lf 12685058221) (lf 1008900880973955116) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 138004279394392) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 17181376688) (lf 3211529) (lf 3211529))) (node (node (lf 92919941079177) (lf 1080981569252753494) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 9298059832039456702516) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057873069) (lf 1153030365385375752) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342661) (lf 140751447720016) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p32020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41128bfc045012945f63738334a2e702848b95179828e45e28bdc21f013545e674a9177808a024a8b9d173228145d61f39173819e45c68888804a2ab1fdc443806d22a945be0218092a2db010c04a516b82de41828b4c5df0bf1459e1dd830b22324514898d131101145960b7813ea2c7144427c4f4f9e9e45862cc83e6a2bf221c3fb912289af135c3df515d8dae157a195c06122810c96192832b06dd456e21585daa2b3221c420853e83cf062c0f35157806a448c351876d8eda1ff243dc6d510e2221443d5155900643628a9c1491e95454618f81e6a29f0ee48a644cb899613e28a6c035079d3d563818f54a29708fc1b75149806a448a8a3c1830b3e0c2c0e65145830616840e6420b8b52082a8a1c1491d7145061dd859d096a0fa2846c291211944fe10c809aa27b1a2c36a513b8306193415d8f5504ee073c18586f91ea544e6131825906dd44de0a58e94a26b048c1f45133a08e200a88fc887223d44c641787bca25f20bc3de8853039e44b62de82770c9a0aea2a9c5530c9544ae2b185c2a25344942e1512787ce449685f884aa2470ee42b883ce89af1f9440583e687cb0eec1f244d589aa13cc26b5121892e134a88fc7f7079d4476185879aa23700cc0178e2ea233167425d83e8a22f20bc3c0511580e2026219bc5b100ea0fea19ac33506c60cda3cdc1830f35444e02380750131444643e8790a21f003c09e479b8b2a01a40e642ff90ca1e6a17dc2ff06ba0bea886c1550e2a14041cf8739202a05aa885c51107d6133a822c0812089442628b86370e8941561d49054a20f050c5fa837d16d1050e1bb837306ea2dc209fc143003604fa882c189009a06d23e4c86f0f91440e2c985c2a20308bc14250ff8b1206f287ec32d0642088a87dc4a309f143e61d0832ea1ef03e409e50f58a82150c325489f850a1c5444f50f38fca2152878c581111d43be442880107cd067e0c080390496067a876c11305f143ae05380e283d316cc0f447e391460d643f987e2a1d3145426750e78622439644e87d791061f5a871c10b095941de0859076a1c3126434d487390e6200a86fc6a3109a21ce4438872a1bb063411c802aa197018486550db803a157a86cc5a107cf0eec1f350d7852a1d0c32550d5877601b41f447b18f6221de4328876a1a7062c2d7855ea1a31fc43be50cf841216bc03981e4a19b1fc44254817905e205a865c3bb07ce023c40088850ef943262118409194921ae389886aa18f157c38d869509f143161ac87e711321f6a0d1c1812082068a445c38f075d1dce445877310661482861c3770e450f361dc83cca1830eec1f150bf910a200285ec181033d1c8e3898722a17701c404a50b98e260dec39146938e361a4a85bc3b90ace10541e650b584b60dba349c69309f142ce2b384190b8542c6361872aa15f146c1d5874aa147428c29050ad87a6114a376c7190a261bb43a450ab82aa0e5c08e816aa1530e3c83e50a786ee13ec27f90a58a46428e1d990a1907220ec3f7509f8e2e1ad4397476989821cb63ba87a48d231c5c395872d0d2215fc2af400580120014059409d8312011c2c382ed042a06ea04dc09d001e026a3b3c00d0ed21d9a84ec7190dae1d24279869aa137148c39d9099a02620c23cec8830f39425e1d4874c8417062c18e820b03cd42562b4819ea127062c101831d03cd424633d82baa11f128427c508d831616a410381e4a1171b5429a85c2a11305bc09e90878202421623384f8a0e3001c0009070a1070b441b750818d7a1c2a83fc2c9066141ee0b7907b01c541f61bb83b2a0f7008409e507981f205023a6c7190e9941de1e0818900aa00aa839c49709f121e683985c290bf221442f476d8eda21e283ac45b099213e2839c7af10991ed60b7813b0042038a3d7c8870f5d1dc63b887b4851b0a34144836ea0e3159c2e1906fa07e0f3a413c865104d41b627c836102c141ae2438452a0b7117c83547a1a0b61e82835c45d054d41a638c81e90b5e16cc3a650678b66079a832c18b03d1418e1f58f86a0c303e409d505f846e0ab4153505d81c20a9a82dc89910614166088810b005520864108522a0af121423850558e32145c324874aa0a7062c2da81e8a0a31214229504f8922114a826c7570e9e3132825c5eb049d1e1e43e878690b721f442d50498e2e1cb2823c8870fed41162da81e69033226440c47c7911a1f1a410d01d1065207641d88208eeb1dd440e5043904220ec3ec50418ffa20bc3d948258fee221c41247478e321d1a81fc7f7110e213244bc0871b7d223e2f1861690d321a432c47d18fa2220c447486d846e0a8a434c897113221a23bbc77710d90d1e1a38310a07b0ce481dc369055540e60c6818f06dd40de11b8270a06b1c5c1c386150e5d40ce1c69020a063408c1d7502f818a1e5e3f780ef0ef31de43cb502d86ee0dd45c447cf911a1f3a815c3c509f140a62fa8252a04f0b2411b837f06dd4096083814ea04740743f4502185820c4241fc7ad0fe322143db477b8ef61fc23b2c765107e14fa44fc73b113e1f3643787cc8f9722643e5501f892e12b2435c6590e4e21ac80ec88d1115406e0aa8391076605b480cc7e7202f22643d0501591421ea641d87a8a027226444b43b787660ed644b88990fcd0d161db83450769149e0aa8503072205aa292c52709ca1492808c38d0769) (ReplayFast.packedGroup 6 0x14fa416c8470a7d20ae422853e9053210c29f44f1905a13c23f0c82909e11f7e41584f086b31f841ac47dd8fbe0d623b1c7dd06b100363b1800c8ed71dac006476f8ede003279bc06722c13c96038916e9e2301b48a2433787860cda195c40f06553c160c490fe9d73062c8674e958e3643820cfc56f033d398638c91089b8301b486c469b8e361a6a120c18d04811d1638c87448e931c643a4474b8e321d2a0f2c18b03c9078e0c581e2837b06240de41bb831206ea0dbc189036d06e60c481b883c3062c0f045e98e3a17a2395c7170e551ca638b872887f70f0c1fd42d3831e0b4a0dac18903691cbe38b872e865b01f41964cfd8a2e3d52430c5b110c1082e03e820a8ddb0e9437648018e3242ba3fec08120a51ef62ca919e84eb019c0368e56839b0da41b2833080b3016413a80710f7a024c7a6913b039a01642dc88008f7b07347a187bd00da3c148a8805887c7164c1dd912907c51fde24b84ce839b016413a81cd230e3c923dbc78d0fe9073678281cd1e2207ac02c913b085a3cdc1fe827500e233f41f58eb90fee3a543db8065211239823dbcf4d0ace16540c1911f225e1ff20e6cf4d00b244ec2168f371e960ff4782859504ea37048598e95109603e444287b71e9a16540c1805904ea01c41f58eb9027a07340b780651cc144ee89d8f24a33f10646e051998d6a1d828c3c209208945e62ca818310aa07323fbc05904ea01c402287f69d7301642168f371e960ff41f58f4d0b2a0c0402c827500e2050400980f91d2a1fdc6e042759d723c92137c26f06be09d275ccf4b00b2461c104807322f23ae28c3ceb91e0a3c947a581471d2a016403487bd00ea011488d8f10a2a7193c2de513b9e2244fc02c5135809210b404c51258142033a88fc03f079d44662c888552239409e104809a9ea7058c0bf480980e6447a3dec0591e9a16e478887bd1d7201c479282190136024c400c04908791fde0f580928f7b3d347a18f4b081a164c1dd80590b7212dc0a3880107d23a540f58809105e026c429843d0f7a46842de47bd9e9620040f58f111e9a3d0c2c983bb081a12dc1f48809105e1ef4792913b0fed20067a68f431e9610343fb814710023a542b28567233d20060c185930776440c42588850f6e200489a81cc9c5f0e8481347f79e9a3d0c02c8f0500e61fdc1fe84031e6e01248a880988fef3c143fb80591d2a011403991248fef016478280731e9a3c941048f531006221c3fb916f1c5e00dc1e78f3720cf01240494f5380b245347a9820900e63d347a1859307760fa488c84b31d720c748335151840a3c428a6c07304121e023dfc7e50f7d450e1d3817ea26f0c5c1b751259e22447e1028092a2370864049509380de0252837d0cd0b81135e2c984d6a0cf01647a7c1410026024a6e0c03f223e42ca42ad0cd0b850cb60c5832d20cd1e4689285c080b3370402c81eb1e4a1e4403091991e851e4602c81eb1b823d3479281f11e0a1e448a18f4a8f233d346e0805903e23c140c58f2503d63d0c1dd859308223d3c25983e9100a21f43c888551d2a3d2c0a480871d720c7403e906102de07840b18e6104ee03427a8c277019d21566e08f4d00b207c4782818b1e4a07ac788885521263ae27a7cf4d1b823d0c208805903e23c140c58f2503d63c448c3831d00fa07847a7880510fa1e447888f4d1b8201640f88f0503d601f40c58f25063a07841478e6104ee33f409f814102c603fc068828d01ca057c717431f83160c7c2d981e28233046406648818a3211aa42ac1451b811e060c5915080b337047a68059084a3d2a02ccdc1226e3c1402f8f4d226e3c142ca8f5100b212cc7a58dc1235e3a548a98eb9099a01fc7a98881060241848378f3710aa214c417878102de446c730506f9e9a0ee42b3803520de42ca89bcf511e4a3d2c7888dc10406450a1e7c3b90ace0f3a7a8c05909663d2c6e08f4d1e860eec2c9806107d2200c4048887105e1fdc42991971ea2052c74a8f4d094e453479b48559e9a46842e140599e963c446e08f4d1e4a461c02c8f530b2244dc8d8807f234e41e478283010306017c0e687bf0fca21548d151b1a26e3d3402c8f530b223d2c6e08f4300c24504404882f10a642cc8cb919fa33e3cda89bcdc1226e3d2a8d3c203208901668c38f251b820c848d78e9520f2016403f80771e8639848d3911b82b6446a8d7cf4b029637028cdc3bb233546b613382bca23f21341dc8567223d45362b3914ca357060c0e65093863a01f484981e10b5e0a3c237511b9c5e446c8d4c0e5011d07a603e818b065a07a27a7c2911e9d469e3c187e510163d34845c59307cd22062ca8183039a1efc3f288551102422a8a1d0452285469629985c0a34742cc2e18f37234315948cfc4a71ea141160c59044a33b0364015519b896e0fa28ccc05f2332062c782519980be01747828eb9208b0c7482251978aca440a893c593224d45462d99150a32b0ee401a906ea1e71e0c87985c09eab192484b4f4d9e9a3d5479251938f7e14fc3f2884890c30f0c03f84cd07f521062ef86290a7e21844438840a137140484d4859910e21628c8c16302791e36442878c90c721f4431518f808a0262433c6290f7e1f94433518d82de04f28c5c0490129462628b902a8fb722643ed8358a30f3ae48a9d1531b814616286852ea30714c41f351818316)) (q (ReplayFast.packedGroup 6 0x38ac0738075109238ac050859500ca024c009813d0282058c18080cd0f1a444442587bb039e09dc13e8f3f0576193433185bd0ac63cf2747c0650306171c2168075000a0ff402c8f271e423a3c8b78e331e5e3af407b91771d313cbe01d8eb38772039c0508f2e9d1f01940c18093008601147148e8f216203dc75950b18ace1654747803f0fe61fe48238787109a16f43268f251c520af407380a11e5b090c05a40f7807e02841dc80f7001a3cb2798cf3120f7011488d4f319d223ad2797ceff1e5b1fd41e54eff8f1a003406680f5232111968978e1c800b171c2ec80051e2a001411185c708ca07ac1fe8eff0d2b3bf478788450d293bfe0f583fd085a3bf4786856722321a5678e86f91e3d119600285c7012207ac1fe84651d623bf42ca8f0f1b8242c485f884b0b8644ac2b38f17089e3c32232c09103d60ff421684651ca6395c7318e5d0b2a1a52232c1eb1dfa3c4c786859500ca159c8cf917906023ac483c8e8c800b001410c8f28824b049400640058432396c00285c708ca3bfa3c8c3e70ca61e4277fc2191dfd119679782191e42159c67c859500c607ac1fe85c322f2446442583011e621fc485f81cb1b8209f47918f2d20f616c42324f2f843207ac1fe842d1e463c9c4228dc11e6242fc42588471e5e1bc47994005800a438288fc84b20e342fc6e04695a33e394407c8141060241c48de400584320014759446588ca13e434a86ef0e7e129438740058b8e447c002843c9e57164c1f385672251001688f80050432171c794821903d60ff402c8f231dfe164c6e090bf1096113c79585630caa170288fc2190b8e02440f583fd085a3bfc7948f2100ca159c83d80f902820c048bc507b9e5216548da4e8b82b63a2a3c7c2671eb1001610c85c703d60ff402c80051e463bfc71480650142039c6e0907b100a0c04888813f0a63058c06640058432171c04881eb07fa01642168f21000a03e487b814102c60c040f5853101ce46fc88f4531a3823c247198065014200ec066878f2222411c3dd83cd0a6246aa8e0c0372382389201bc0a1007643fa002c0051dfe3ca43de8e8e800b0ee47838e971c623d5c0c18065006e039c050912f0fea1fe400687870009470603291bca37f019471991bd8ace45e23dbc0cf0f6e0f2a8a8ce8f028e3c9a710ceb71d6a388403380a1227b454406745c78b8e026a748ce91028e3ce22e3c5c704120814785410d821a0412897c03b216d39b637d8e6d061644f22e3c5c7225e026c10f8f0aa25f46ec2e3486390c62bfc08e8c1e90c7048c08f8aea8b8f171c72c85c710c5438610c8e5a90c744fc72d45c78136218c2e390e1225e3ac411181eb1e2a3c3c77e8dc1108a42fc78e884b0dea3c6c4238f12a25f218c87091bd0432171c8df912f03d62bfc0918f2320f63bfa8dfc163113205fa8dec2191d65218e431809aa34b3c4c0a38e8c95173c4c25c8f1c90c701d41fd858d2112171c870805903d6218c8d2807521120fec2c681eb10c60cdc19a916d1516039c7144a8b9542048c54551a5843201d404a804322762a84091811f1516290475fc519074605ea431cebd1d5e3afc032827d0ca6072c3dd87f110c6212c8d28628a3630d6c19c488d8446026a2e3c0590b8e22348d891bb843a026a2e3c5c72373012403a8094a36f12ec7ae4ec19d7612d476051b59e423a3c794919f1e4d46ce1658104a3633c4c2038f0ea35f0b3c08250d7840a01cc7a54f49896e12e47a44f43902a1fe22e3cf4300ea221486b8f39082a3d5a2e2c5c70a6217128d1ce21096e38c28d0c84b0b79460e2c08454a2cf01d444251618a3605ea67dccfb09f140f61d0903ca2af019c7128f01014203348a8c78f2222411c4029183079945162bb865f0bb544ee0738e26a213019c8848dc0a263081472c50e1a1c201c485d8013027a44be28c846ca23f039c71382051c4944264029111019a028471350ffa16e1fe43c380b2a1c301c485d8013027a422486cc51908e1435e20f84131e75433e82383cca1633bf4858907b1d1a0c0483c50b184ea0eec72c8efd1c4e060c6e0907b014200dc40583010ede03d40a050afa02e05aa40bc81710a542562b385c0a11316b41fd507b9b8244c47885069806e1d9a829c593233d40a6279846c9eab0cb47364f4d9e9a3c4a446c88d1e8a10247ab4f4d896a3c727a5c2911e8f16bc0f24f439e863d141ff8f389e87104c2038f3491331434236488d883e101c7a348878b6a0fea442c5a707f5220e20d91568f6b01dc3da487f80ee41ea43ec18b20d121be38e84f890cb0df481448498086446a423c40d232d211603691669077199c86b483983024252417c7172161059e0aa816682db05540b6419d830206720d0c18103410f261dc83c887970ee41e543d187720f420b5c15502d505a60aa8168839f060c0e743e987760fa20e5c183039507260c181c88e6f1c5439b473d8e2a1cf239cc7150e711cd638a87348e4b1c4c39247278e261c9a39dc7150e751fce20c911e8f571fcc3d547998fe61e623f2c83b10711e7e41d879e8edf1f943b7478b8fca1e2a3c1c7e50f051dae417876a8f1320bc3c4480f90de203a3e1c86f0f851e5643787948f83220c3e047df911a1f7a3b1c88d0ec51f8644c87e08fa722643e9484390ca21fa40ac87d10291e164438784801b2214006453f9092) (ReplayFast.packedGroup 6 0x3d1a031cec1096e46da01bc02b025a038a016c3a3066500160028037005a397c03980631ca6398c8988093008a051c7284063a30e396a016c037000a01cc2e383fd00c6024c01680491cba39647a58e690b32398c1e587f5217e430403384b51eaa394a033c06b2335018e01b9131000900de00280730b8e0ff402c80370866083421c916f00c6039c89d80931c5a38ac2b6802d1e6e200c82383ca80c7001401b820d00e645bc2d481e504ee171c21c843307fa1e14033853300c6033c71880a1007644f2067c073041a16a40f2827722de018c033811b23460f944018805208e4444067800322461d9a08dc067014200ec0678e21222212dc40283e480c7019c08d806322e20f92299c78500ce001401b820d00e645bc2d481e504ee171c21c83fd04160cb42998e311eba02842ce91748a671e3471480670a651e360338e2b22e63d023c2c005006e171c219807308de4234787411b9e7212dc75a4037800a01cc2e383fd00b200dc1f08067023608248a6916f0f0a3d7c719859d01ce02841f388052222033c13b8eb908dd1e1608d800500e608248b7803700ce01642e383fd0b260f9c40190470f0a039c049802d00920f3c7154785806e171c08d800500b2019c1fe859307ce20148888073041245bc8a683e1087a012488d878500ce164c1f390bf1096201c4218805222201cc7a68f1d1c4e16f40508535019e1b5413b830103c11e162328e271d7202847a840a98bca02a234ac5210fbe20ca299c0a100761eda08dc11b1e1511963298f18823700dc1f0800500e608147a5846e8167056c17d403780b200dc00280b3041201cc8b780930092046a18dc2d11d29018e75a8e2b00c6449207ac23f0abd03462798470816700dc7854009a33e002201bc00500e6171c1029177006e446c8b78049087a469c8c0831b05fe05fc286852f02c20e143af82bc806f00dc002805901ce01cc102916f1c5100fe25c86d4806f00142e38059006e3ca40028073040a3d2c237800500e608147a585c707fa01642da853303ca45bc404804508ca1fe43c380b31c6a09dc32980f5090500de01b803f01a118a618e813e8adb01cc7a5916f1c6914ce2e3842d1e410bfe28c817a81eb163c408881510be213c07a42758bce02a6054824082573d2475b40f58c5214cc2de40d19e8a10cc7ab403f80e60ff478982051e9645bc7ad8e310ca600fc897400da07e16f2002c00d1cb200340028efc8013056c74640058b8e0ff413a8059001a001407a8eb1001244ec0ad91a480130034789800d0b8e0ff413a8059000a03d475884b707fa37040338f0b100e209c17f880522220f8434a84e30a62058c06880cd0382002409545318a3a05fa07acdc11006060c03383bb00e23c9489d91091c4e058c05090f7027a3a3407a906884eb01642e38005001a3c3c2198075085a45bc08dd13b1e1a389c050803b21fe3c5208cc075012500fe7a18482806f3d142168f38801b00142e383fd001a10cc21c80371cae398c72f8e5d04ea168401f8e53096e0fa440388431cb639b43808e6a807f073c0169155079500de2e3800d087210cc00283fd00b200dc7818f071e02019c01f8eaf096e0f944018785016638940a38e8a807f01c479281cf1c4a004c01680e7027a058c8ab40378b8e003400283fd00b200dc6e08803208e1e1408d8119016638c40ad8e970a6200fc33683cd0ada3d62298ce97007e0f3415e856d0f1d02ce07380b2823301642e383fd023637044018785208e1e3408c80e70a62056c71487031c7114c62e383fd1b82200c823811b0f1a1f040a391510e063a6a08cc5b9010602cc298815b23460462298c5c70b720ff404185310f8339fc01f83ca8f1b200c82381cf005a0f2a3b3ce370dfa38e208dc5c707fa01646e088052222019421c811b01ce38ac7928eb502b63a4208dc5c708723ce42dc808302363ad4298c4b70231046e0388f25039e38ac00980a10a6204f207bc277056d00de2e3800d08663d1400280371e4a03dc75b40378b8e003421984391e6a0ee47a28065030616e400283fd0106016471680e7014200ec3c68f231d6e016408c80370902204c08d87668f1b00ec032818300e23aca132c3a506dd02ce050803b016507e633382ba839f01c4049411994a22a5c0fc87c10fd60d1207bc15b028e3a4a01bceb70a3a05fc0a38e930a32044c0bd83a3068500362e3800d07a610f2006c0050b8e016403a842d001a395c7848f0122de38940738036801b171c2168075000a0ff402c800d1cca398c72e85950ace396c4248e19225e411c42685bd0c9a194c32a8e691cde399c2d685e3107603dc83d8e5081ef332488d82bb057a004c145826506de03dc0a38e5281ef0c640a0400d8306171c2168075000a01640328e8f01ee3d5c79c83b9109238c407380a1225e00ec77f87f51d761e3408c800c81ef171c03a83fd00b23c9c0e7907b00ea212403281831c3a3af474c80f71c6538762ca84650ace3872232c7f308c93876823884d0b7a193415e838502c1073e03a907b00ea212403281831e5e16542b38f3101ce024c70e80130fe605043fa904706021fc4426912d039d3cc62b388491dfe446c70e80130fe604f43fa904702c61e34426912d01a13cbe7978e329dff0ee4050912f00763bfc3fa4f278b8e10b403a83fd00b23cec79880751092))) (q (q (ReplayFast.packedGroup 6 0x454e2c79152a48715948df51ed8ae647b275ac37f1d6938c62bd8e30a31b01dc8c64e3780be38da91ac50924693a2e1cc8e8aa45b1434916521b8a1a486a905c5172415476e03a91daa3c716ac8f14e6b8b4e39aa8a4c41b2291490681890b8a4531464914478d80aa1e32443c081110d3c1602a8f04a47f1c5c1c4872f0c1e180427c849d0abd48f61cf90172026142491a816b0d8a045c269523b82c2129c22b4f439e86093291cc2690b0606ec91bc11102c1471e1648113238d48d61cf8738a467074487c4e8b8a0a3a2a918c6db0dca468a917c50f074a1d22916c48708e148ae1ba83aca4530e9c070817aa44f3e340a48ecea44b16c426383faa447140429052218226487e35e84aca307460c229521d83aa18d443646398c721d544004ebf826e3afa90dc4870a5d1da63b4816aa433404c39d873709de0c143ed52178a0e047c0b5521589ba14921a3c3470759484e062816ca423148484c87389b8f0e846e3520f8a360eac3a4520d8c6e2002748c37f1d220bda905c6430dba1d12904c48708a9481e08e8166a40b123c2975203890e48028fcd1f908e1480628787570a5d47fe30a9048a3fb18f42af51fb891211528fcd0eb00f611aa8aec6dd22b918c61d5851b10021d24318915ca2c30eac8b051f7871a0eb28fac57f23850c562b3919522050c4e18a834d06250f9602f83e4a3b710c48ed51f3a08e14ca8a9c56322a547c643c8e6ca3df01c483c51ed85ba06828f5c06d0f2147a61e98446a19f0104867506fa0de072a42ac85503952046242846c8aeb15d440848498aea010442451e780de11b2408c0411021212689182dd1091436e00f90daa3cb11a415051e38bc61cfc330864a904320843934269809a09a27aac0511ea9478602a8f54a3bf21dc35342698b0609a40dc4f5584c23d52728c5871ca147762be86790426176a41fc83f2179476e0218096a3b307b404751d780fa0c740f051d59ca206ec17584aca3a714240b651d18ac607c42e051cfa0320ec2712c0811c4938e6211856903e638e28e6c7c90fd9472e2bb85daa3930f0c2354e978a123a5a8e3c33d05f1471603083e8a387178c86951c187820f0c22151bf8b22170a441c571110546f63b8853ea36f193c2df41a383460f328dac049008a12aa433c867039543be1fe90eea3530e441d851a5885a10ac112515fa2be1dfa417c383105d1f062da80810f81468e2fe86070abd466e27d8f20a3231d6c79e51758a2a1b9c09b84d2a2e70e34186917187621f5c3f55167831a062c1504115822a1af4258515b825e04d401546c1892e12aa358c6b10d82157a8abc08701e5455627f850118911e861c487170c161224397908f08a11e663d085248b931e6441e43f18b920fc421e51518182058212ac7a10a41094612a834904a144f62888472a21b125c28883eb221613443628117221944ee2448470a26f3f4470184051fc544c63ae912d8d6a44a61c4872aa24b0dd479f51198b0e06f2884c649054943fe1d482a98dbe144c3a442a585520d9415250f38dbe33f2872c60b08a143860e88334a1631d6431c90b0a1a3143c3ab90b187521d2a846c3af20f70ed439c5069854e080c15550678f9609fa821c5b303c5410624f8104a0470fdc2364f6380f207827afd18108dd3d76430888706613d6e3108f59873e142439d4f57815e09327aac5830371154e2a685529ea30c7403e90609cd31a5c7344f4d80fa07827a4cf1f1f3e06de2c181b69e8f13943934f4386aa0b827a0c5870b061cba79fc22f04a53cf61c490489e771d744174f398c321cea79ac1db21f13cc63b5882c8bff18242ff855e9e5f0e4c39c481d903a1302794c6210e753c9e16482f89e4740c439241d783ae0cba790c3af1e13408c3934f07a0860c42781c31121ca1ce23e8c37b0fa21c92780c5af03c53bfe809873a9d8b0b3c760c49b02093af60f68f629d7309ac75bc58303753ad60d282f69d67125c2684eaf83820c3a74dc6211d31147e44987e50a3d3a66434873a9d2f0e7c39c8e93a02a05b23e8c7d105c53a461b4826c9d1f125c2544e8b8da21ce273fc2c10fb5207640e88a09cdf161c0db41b580a206d26e3c1d1054136d63ca87a69b5f0e8489b82aa80bb01746da806d00d636ba6dac05d1b8e01a46da405d80ba017c0308ec49cdb10cc8b34e6b8af6456a734c0fb05a5046e03c811a9ccf165402f83e523560b041ca87dd850a1f343ee4e658a1e1d22067c079019d398e3ed87c504a51e163c288389cbf01340dc4e3580a238d2299c5750a651f062c480550f81397603e831d03cd0bce028858705e606ea72dd11710a6171272bc5e704810ade14782b69ca700bc02d91a89ca3083c17681ba9c7300bc2c780eb0ca643cc0474e3784fa0f92233c46721f51e462c787909c6b085c2be8e3385d606ea718c679086a176a716c2c906651df6838877c9c57166c02f80e904fa023c714d0d10395202603e88089c4b16d40f24e21879a40fc2e04e1d8b0e06ea70cc2c907420cca664c57d037121e624b916290931ffc3b881a0907701bc8b64811a17a41041e648098b5215f43e0c1e703ca06ec71781b88f6f16240dd478f8cf2176a3c6c58903711e162ca88788ecf144423845c78a22133a2cec049223515b603790668a6701041e643e58b2a07c40e5411b853e16bc83240cf853e) (ReplayFast.packedGroup 6 0x4bfe3f38344a5fb18ec82e52678912499a97dce4901ca39e2187c30f0e6d4be61648e2f07421c7492d434986920eb2964d2c904994bde8e792a6a5eb03946f446318d7606b417d462b900218ac31852e3a24a0dd43e392e2a5e740ac34852f183560bd2977c19105ed42763628cfc8a8b151484e929ea5ab18dc96a52ed96a607045ec52eb87e61352974d23525cf40540b552e58a3218ec97052e38fd20eca970c0e122754aee0c792baa0bf192482f52df8e3a08ec1b752dd86fe06c435d82f6a573055480b87cb25721f6a96dc51122754a9e28492a6a433486414052d98e7e44ea3bcc77901e13d5e1c087130f8e1d8c15f8f56a5af17d4117824ea5ab145c3a54f5785ea06447ab8160a5a7175c15a473f81ba1cfa968c5eb0e4526964d283ac861f0d5413d830ea59f0e6c0b652cda03a1c9a8cec0df23394b1606d92c4a597043c8a852c983220bd2946c0cb07364a3295bc0c522c14a560bf927b255e03ea926c3d30d8143b615a8f7ea0cf0e3c854822f20ce1f9a780c49321593a46084810f0055269680c816690fb1e342584741870243b22a1d01902d903ee07d927b0a861d023a1cb6525862dda3a0d295256e1bc4934473f81ae00aa2a2c1e910fa01e48b04543a4f603ec90387410a861d0c39f861906ee151415c8e91255a0ecc3f68777134a42042dc85d90cae3c042fa8b6516ee4b0c58d509d823621f403e817a934b269435e81bf25923ad62ec870a9d230b2419983310b5e01f40f285d9210126965ca8bd7071e08bc854924d050115163a1873f0c320ddc38c8545134a4ab41d987ed0eee1af484085b90bb2195c15d85eb1d220aec940825d250926961648333066216bc03e81e50d7a3ad22a2c37f0c322f5c1c790a90fce1f2c2a286bd0e16176415d8f01259115161648331037e0a04116836e8a8726942a385490a861aec2a249a5934a223c0bf82b90756483c84e85ab25963e7c2fa863d257d4b2e31e92bca5932f5c6178b51258707047b049a582fe0dfc38c83ab241e40e484e85ab0dbe1b8431e90db0abe00a44d289fd0282048c7714741a58649ec67e874102fd4b1e1b4835f05ed4b1606a802a8e8341543a080e120ad1a6e166869aa587192493d52c185ee0be402881b8a57f25044a2855ea57b284450a855ea13b0b34357909ca0bf0ea494f823701c248a482f832d05554aee165802aa57309fc1818166a56f4a7c0bf52b5815e0582375c26905f91ba637586e88ef31de43f75207a4f6481c07d52b3809e111a07ad03901ea0dba664c04d19914ab61c792aca56301e40f352af8eaa4832956c38d17654aae08982fca5530f041e1843ca54f032c0b652a5a0564372951c06f22c14a8628d817ea53701cc0f042e585ca0dba903d29b0dfe49a218fc3450fce1f2c80b82bd172a2d446178bd7071a08bc0e09207063e0a0458786f90c324a7e28d83ab0e994a76353887710554a6e0bf920f0dea49a294cc381252f044c0b05263824631aa18fcf6502fe0c7c90746458c8a157a07dd27b24c603ea94ac80102fd1ba6374855ea52348340bf5287a0aa0ae231cc4851f6503ee6058bf106ee03ec9488ba7250e18e460452878bd62fc41bb8987131642a43f487ed0f8e40743bb87230d3a0f4c25484f3250e2db479f80af20a14a462f58c0b06ee33f436286df0dc2300c5f2838d07661f9c3f487eb103240743ce87270e461394273869d07a612c40838123098a05341f08083010e110c2ec8b2881f72fc41bb863901f549fe3aa905481f72fc407d8ba721521fa480e927f252903ee5f8837701f64a4494acc0916da17d45f883770e461a74949c3d30962056c22b45458e1e1c242e8915c81f708dc1d4871925020e1406182ad06de09cc0b0805103760bcc07d85450afa0b4c370870aa52322543bd83b3071a2f94947c6e119f9498e605926324f540c61c69030a51b141c0b6526397e20ddc93186398eaa18e2931cbf106ee261c4c58c09068a1fa43f687c7203a1ddc93185eb0e461a741e984a909e64a1c5b69289174e3cfc057928b890a42b2944ccfd0df24152943c5eb0c0a184c061915d02fe42b41d584750e9a186432c526397e20ddc60483450fd21fb43bb87c724c61bfc37c927f16da17d41e984a909e6115c22880af08ea3cfc32c8ba70c32425a942c48508a94a0e421882aa5030e140618270a4c72fc41bb8c09068a1fa480e8987131649fc5b685f50e463e7c34e82bd0572086c107926302fe1c14400863f22b949fe242927d81861152903c0cb240d18e65f886391cc21b845f286df18060eb43f39017241a49d45724639871e0e445d3863915c949ee9358c0ca4f30e8c1b7527787a6114293ac1290a0e05aa939c37f022649c60618160a4df1c9c44a926d8ef60d12935c6bd24d3044c9305267815e1152932c6190501498e1ea858aa4c30f4c258525f8702471a92ec11305f5496e2af925303ba0cc292cc5f51f79495e0d6855ea443125c910525584de09cc11b82baa4a71b6c372855ea4a3064415f82f6a49f0a14926c7cb0fcd18b631686330abd00b6164802ca49712343425249847e17a231ac62f0c6a157a923c39d1d35426e38a909aa48b1434902431588060c528f5c40923d547462ca91d0a3370ddc8cd479188121e42404c20110113cae2018f2aa38f1af48e34f29873a3ca290ec2af2439)) (q (ReplayFast.packedGroup 6 0x49cc1ce8c4d06ae2e5c1ba83b30fce404c50d8a171d1631b435e81aa81674d1c0bf91b3045e412c627838f0d7a02ca825d25f20954c6e1d1931aa09705fc9a391b3276a08bc1be83812442146435e929702261d0405782fb031e0dac1658191009a40ac126873f0f8e412c3f493b6a09714641be822f0e2605ec9c587c50912412c23682cb27614ede9cf8c16a76b0d8c9d7c6bd0e814e2e90c8619227546ce1c091c72365397e9488e5f05e946ce9a39273173225044a2817f06ae2ddc5bf91b321521f9c8098e8b03562e329a3c381238e2f649398b6506ae05fc1be8bbf12ca25a435e8bdb17660e641d987e720263a2c5e781ab8d36145424481ab0cc24e2a0d5c489070247ec228815b05f606ac3c650ed82aa032c9538e970f461e9c3b187cd060a09fa1abd27306ae43b2948c2f50b0e0be21abd291105e0d5a96cc6c509b10d5e939817f268e1af41ab8c7b189e4b6487652ef87464eaa96cd273173208bc1c780b38a320ddc389927317320e041d687e90f8e02cc05781610912412c229836b21f50d5e939835721db0ae47bf4cbf8c424ebc87a8fa086af05fc9a386bd21da49cc96c835681671f1c1c092ef049a32fc0c880b2a767471c61852d986ea08bc1ce8715273e1fa43e38d530ec60afc825c38105ee4b240c8904b23f543b60bf86bd1382271493990ed0702044c0d5c51905f60be431881ab059a0b2c31692d8a76301fc0a0435796fe2e5c1bb939f0fce1fa41ce90131282251438a838106ae3dfc6a982b50ec6175c15f870705ee0be4362805103f6042439b8f670e7e09f473d4357873a404c38a8381045a0d541ab8d551efe0ad42eb87070d8a1cdc187827b16ee0c947b352c9870202bc0ad92c8a75f17d43108f9f111e3e828d9c69d07022dfc5cb894512822e641c7837721521f9c3f49013203a1c9439184e50bd6146439d8f290c322e542449297022611c422880c102de1cfc25091b2a68f05fc5ed86bd268d075e1d181d6a68f49cc5b28bbf06ea4e7c3f687950fce404c1c093151c964eb4062816f268e03b293cc2c924f14eb64b489650702056c06080bb05f20d8c1648bb31d162f3c28a915b02f54bbe3e392ef0ec50d661ac92a6a7570bdc1b78191045a093a92bc1130e820bec166925686b31ea41ac53a985ee160c9605251a4a2093a9d3c7a50f3a05329d2c08716a54196111822b00e641929d1c38126294e8638b8878a71f4e3c3935219873a1f2c90c539f87260eca9ced2ad07613cc60e381c51e610c3e1ca90130fa60c3c3ed52ef857e4bbc126539ba64a21e45c6539980de024a9cbc08702994e5615f82c90fb60e5460b53938e2a1c4c63d52d389121a0e34192d30cf94e4623d80f2a71f139439d538d8a2a04dc0bd538ba3460fd42355389872a0e7461946878912175c34353878b0a11429c2c4f709554e0e5d98bdb1d162f3c70d873f26614dce6e08faca6a3168c9a847698a0e1da2358c63d0d613af69b98f151d7a37629b9d37303e207cc77e5381815e020c04d916f00ea03cc23a843ca54b05cc099812d25494dfe35b9034a6fb146481552f38e2e483c400851b0b564bca9bdc0e51b9d4b0e9618c16a6f31b0c3975377810e39ca988c1cf2622024a9bacddf1eca07b478f53739b7e07bc6e25371822e48a29b7c5af0c951ac632186b0a5d31b1408b92e8a6db02e4056536b8c323d629b4c0871b9d1a6e24e86d90d5e1a6a9b3c5ff0bd2157a9b2c7611efd4d8e32482aaa6c3200437c929ea5cf0e7c28492e71eb14d7e07082aaa6bb100c6fb533d873e4cf29adc2c9065d4a8e03892a2a6b3377c0378e789b87021c6e18e738382371270dc73f05fd368e6d18e1b01d639ca9abcda31b3e039c6ea535580e204ea9a9c5d901294d462d2874c9ec70fac6e6c51108d5370e038931083c30cf40f0807d1ec60bfc0bf41e59b86373203cc5b300f207929a7d2f51c95004600880e2a3fb145c90591fd0e9504a6283839f1d1604a4973533787364cda9a6c879179d4d2e173836ea69308b414253479dc605247dc5345909a21642fc534385921b841985341811230ea99fc07102810c4e3eb8312a67b08dc150886d018a186480ad01523a53d3e0388f4ea677390c6eb80e51ce94ce61fe85c28cb716e432d53378c424a9c80ad0151eb14cd696f855f24a6076419841d78266075a08ac1cf00920452999c6e1241d4cc6056915aa65f021c6f4532da62a03ca995cb5117ae30bc994c08703824c9e6ef929b1ec94c962828f28a64718142af53219bd20874387531f8616053297ec17f074e4bf298ec0bf04d54c6e373813706654c665a98bd925da30c474582c718da31840fbc09b03ed4c5e08e8310a62b02bc94b531180de0bfa8d0c117067137267459221179d07de0fb8dc9261a3732757c50921550b1e1fe864d1d1607040fb81f5030215a498882c7120612344fd42c7a6261cdc7578625058e4682989c6c90d9e46863b291a0a62308d431182809b934c346e4867b1b89123628a85d5091a0fac222843d0092024c03880dd261f40a4268530da0861ff40f0807d09a94c2e28c913aa613021c0448b449b93372420f8dca9b87370c0f78e14a5f30b2496e8e2f0e364be23d8c7b10d4d151628d83ab0a894c1e3f490a8a60b0b2c07c82f4a5db4bb4618527ba4f60224631530386ee1c92980c4ef0e71) (q (ReplayFast.packedGroup 6 0x121498441159ce605fc0548ddf24520d0408a4db59b6a059a7afcf5f05493d5e1e984aa821f3d5c1648f3507020be4087810902b6412c2a392c1246605bc0b98dc706da40aa825c02b258a397a7abc3a10316459c0b7935a9e6b04cc79a4e739ce602a49d7817f1eae19241b4905d01513d5e7ab93649ef715fc30b4f57a75e0da497e80a89d2740ac96241b3821e06cc17d4e77876e1cea739d1430151397e11e80ac9caf06340c582a29c833ddc785824b1c7d38ee1c092970226397a6eecf59073e14247494ddb8b06185a6e2cd9f05ee06b495e4dc38da21cf26d1c2c90d761abc92d4d9f8e3a452a691c6410c8e157a367c6c90d9e4a725a6c49707a612a259ac54b0c2d2c8e099812d005516be1b480e1245216bc03e82a0860f0e642849235060e05aa58dc04b009a0bea2d7c2a70542079e2d781e6902f47cc42640ab8156395a1abc087167507860438b1a81672efc5bf8c4d182e313c57b9389045e1c4c1be90ec815302cc24680a9067a0782181d3571b4603940748e4083c30d5c9c480b324e60e0c05486b7068244a439787030eb6205c11781e1010e2cec5aa8b3516a20dd4915871506050786939835701661adc894875b01520d041c1872f0e06205c9c4931501660e0c35b872f0bd649cc0548341056a0d5c9718c17167607840e08d9f253638ea0f0c34102fe056c13482fd06c60d0459d81e11b8645bc73948178bd60ad49c48b9916fe2ddc58d8b95068a021c0e086210fce1fb480987cb0f2a1ddc74582870cb22e34073930d1c7639cc227938086af02cc24683568e873cf497985e31001123635b874f22510d5e054833d06ad02ce054833d01650c7e08b92b6858f4a8c04a41f787024b2a059c17f03ee15141d59273070202a41a082b501662f645a992ed1862021c6e18dc522ee45bc95a8e3a816749cc0bf80a906820ad40fb85450e620b54389920701360b1c0598377255a0eb43f387e90f8e123411793091b8a326c6ef87db0df21c0c3aa8ddd1bb20c7c18292d703de2cd2246c09b16ee2c6c9848e72816702cc60b42c796ca2efc5918bc906fa4ab41d687ed0eee4abc9b08bd70c3217d42dd865683ef49cc0bf816301520d041ab9389091a1bfc3b086f90e0607dc1638c7b189a2d4c1ba83ad010e1f9c3f690130f961f4c3e19318858f0d5c93980a902c60d040fb822f27120ad4389837d058e2cec5aa8927166a248c1d687e72026486428c84891d1618645a6868108d61a6c1fa91a2858f49cc05483410c9a0ad40438489058e37746ec8ddb1bae37542c88565083e11fc40b85bc858f49a404d41f7a7122e5c5cc8b7f16ee2c6c1bb83ad010e07043f387ed20261f2c3e987c31d160b1c5c681f7170d123693980a906820ad42468b5325da348a246c17f06ae49cc05483410e8608bc9c482b50e260df473b8b3b16aa2cd41d687e7202648647458621169a4cac24693090136377a73bc17f24e602a41a082b50702021c6ef85191b920374722d17722de05826e4c09b090a3e4c73c846d01ce0fbc8b78e489a47021c9934743856a2ddc9948b1a86af2f6c5df8bb3068a1f9c8098dc881674ddc59d40a9816602a43a783568dc7127c27c45e58702043c97840a98702471c05441d7876a48aa054c5e503ae08bc05983810d6e1cbc2f5927306ae1d6c15c93890152313c1ba922b0fce1fa46918d210f8e49443ed40a9845e05fc05983810d6e1cbc2f5927306ae1d6c15c87170e2a4ed4054837524561fa43e393ab057e34843b140a987021c5c35b872f18964a5c4e28381207217ac05780a902b60dbc17d82cb0322013470d82510f8a404c9928c430176456a181c62124321f9a0ebc17f0bca02cc1c086b70e5e17ac93983570eb60ae438b894512822e645bf8b95073a188437182c907464c6c17c93a906de0bdc5c6810f0212056c0eb81ad0a0a00ac1818e99015639140738e768dc72e645ca86210bd62ddc8088f7b1ef21f9c3f685e326de192c2d185ad20261ddc3a18f751ede4c9432c856508f60f8a2f2c0b307021adc39785eb24e605fc38b8b6517b62efc1c9837524561fa43e385e505924bba2f2c17f24e62efc5ed8b6506ea02cc28c8717072648ac3f487c709f21f9c809896912ca0e0435b872f0bd62ecc7458bcf093e48fc37183f50bca4eac1b48f5702c2043c9c14f5792d22594060873f275917960b884d4860717942a991e321a607320d5d0170f96059c13f8117037e0cba07dc485110d02ce1ab9273016606ac8d982b901f62e5c626822f071e0dd41d987e70fd21f2c0bf851b07560c0c37093430e9a06fc93243038f8e0dd41c08545186234847b08d230ec64bb415f830506064b247be8ecb1c7e1bdc36f92b523de08a207dc381238e02cc0d591b302fe412c93982b901f617d41be822f0e260e042a29297275e3d5c057872710ca13ac3e287c7260e4e527abc37d045e0e0444888950f921dec43292d7215202bc0c892c302c22cec087822104464a8c9a940fba09608bc39882d5189603ec854838f0fd2317c044837d1a42373c7ab92a3021e0252825d2730e620e0416a8b9516fe03ec8548b870fda11ec044904aa36749cc5b28bd903562f5c1be80b30e620e0416a8bbf252a2f2423d80892366471c9ce51b387021fb4825c795265906ae1ab875501670d5c3b0817f268e02cc63d83812766) (ReplayFast.packedGroup 6 0x310c28291f30056416406083df02c2114c1ae835f08ea0cc415586c50c3221a439a4cbf96fe31346258c4f177e0ae465f51ff870e47fa2c5c1a90ba6184c2c5538b870e0dba9c4c46308a94e0e19f8330a70306a4111537b804600740715357874a145c9ab863d0e994de636f9120a6ef1b843a6535b976642a460b4e7f872a39fa9abc5170abe1ba4321874ca6a7185484f5347820e0b7a2f2c39f0bc9487615685d7261207441d0932d267a088c90e862f120a06a42af925326870b44198533d855a07441d0933ca65f0b04170532d855a07441d0886c9cef0e4c73b50e7886202526e1c3991b861b4409190e6a6570b048b95329a6a60882993c33f264d15662ac802905a54c9e9298b2321c14b2e08b92caa6430b0490351e98bb247a26e1c5051b854a36946887918dd30a643c8c28a6330fac22253158d6a40d2987c6c50dce1ce42828bcea61b1a7c8ac53098312062c111428186aa0afc14042878aa64b7c14353078a82192a982c12323c50a1e325854126690a0e1ce87cb202631dc9828621271a04dc0628287037e0a0a982cc77264a31b297ec39d0e721cdc282862118d53abe75787e6a5eb48a443c8117171a1b4481952f398f23a2c63552f1871a0e4c61952cda02e404c31c8f59018a4b323cbc797068940be8178344a5df09243ed40fb852211cc07d8470a233088c88c8228a5db0e4c284901b076603143f39017202605ac91a8f59022e1b1430c903ca59b186415552cb81120532964c4890cf94b0e2d3855ea583139479452b78c1647ea95ac74f26654a5e8098f28a52b17ac84f472b8d6a1caa93dc87918d949d61d99019163549962ec8228a4b342a480d87e909ca4b3292bc24705c149463aa9332a47f126c24c82d285370e3491540ab853602aa88cc04722310a0619881bf0501481e3e987db045a48a40708117054206fc18651e387321b448738e8aa3a715f40dd517185a2412e3568e949ef70a240e64f5f9c92441478f4f358e1215e43864eafa02e18e2749c5f51e911cf60f98f74869f01149884287866a45f43628c6d0a0a1cf2141c287069e0a0a738d2310cda1c320d5c39b0355162e1ee858a9c7f45c48194e1d8d721ab42d74dc5892e1b142694b1b872e49d23dbd0130d8a3cba375c0550f6d1aa6009801b01251a9635c855e8c7f013470e4535878a0f0425442fb8c323a620bbc6a90a6a1a92084c519015a4942054c109070602a494b410f86ea093a054c1090e2e05fc9be8109070637140ad810f068218c4054817f074e0be41b4871720720b2c58d81770c7e48fc17d463f82120e0c31f92968c8b38fc9bd8e708c7f04246e2810f015205fc0ad83830e5e1c5c1d39039068218c417c8b1b06d20b341658177054e0a849be91c28b5f18fc322410f821202a40bf92731d260af42d786b7067a043a2d7c10901520e0c9398e93252e0e0c35b872f057a05fc1d385af02b61baa749ca1502fe04241c180a924e60384914863b1b8a1cbc338866f054a3d7c18e810e84a70dd41294e3b85f2014417b417782ee3a4a6e2c6c302112856417810894234bd473d49278a120e7c0b546bb87064de231cc39f23a517961d890191d5d0456288902a821318e419e80a90c720b240bf8f35074204241c08d9f1436285c08a92330bca04b4825815b1b460be208ac639059249cc71d4109870218e419e817f01520e84164811524e604240e89233056205cc35d93430ec11aee19e83a10592074419886db0dca367c35d82f71b8a06240d68ddb0abe4afc81585f51b291aee19e83a105920cc436d86e51b3e3dec35d8a1124b24afa084c0a905920cf479a83a124e6478c50a8927258206cc17c85470211249e1d0833d23c60b246cf8da30de2005c49383310126021c650828c942b02a41d0833d05923cd48f18a15002e249c049932ea3c7005481c89230126021c6504a1581520b2419e8f35074249cc6cf8da3258206cc17c81098212056c8254a1187422854508925aa0d308b430c90688c73481c08a817f23c6022405493a5056231349398b9706ea30c41c0834103ee4a6c626838d075a1f9c8098c7b0ec23a2c31c51e3a4e602a48f182bd06824a6c50b87611bd2355410892568c730e9c31c525783ee0e0407092290a3247cc038930524a340ac0155207822a02a493982d5240e0ac49329251182e022461092950e621d8495b5251815204540bf920705624ad408a9207068202a40bf838124ca494435e83a705aa4b0c93d87190a36483c400903920561b7431f9256a5870ddc1c683b303ee1f9c80980a902fe0e9c1c08e8b011218e66aa90391aaa0384914851923e639ec815915b01d218e462b52b7985e2ddc2fa837706820e4c9cf87e70fd2404c80e86bd0e4e139439c86c502261c1c10982faa4cb02a408a817f240e0ac493292b58ec24a6e28d80e12452192467e926988e211cc2428860a4cb1af41a09320a4a302a44e089c506820e9c07086bd02264ebc17d863106d248fe16681fb1a460aaa903c17f24e604548f182bca3e708f405d80aca3c74b9405451c789be310a8d9c2470e45459e1f58e738a224c3a08ace73067a04526e4cddf01c214646e4514b8bd618649c741159ce6045437c80a919fa39cc08a834102fe02a43b080e10a3218ec152918108e50456739834102fe02a408a80e11cf203a4876cf9320bb))))) (q (q (q (ReplayFast.packedGroup 6 0x194c072864f1f66392c2268fbc8c5f0d143f3901301520ab40a18c2f25e602a460483450fce0b041568b951426283c3e983930e2a18bc10c820f043621e46478d87196e341c6c887db011205240cd823126260c421acd12d06b1196e1b9837516d917ce167923286b302cc051833f03a202a41ac8f7f068a0ab43f387e90286404c80e92ed0cb6302c5b68ae50bea3d1c2f9465b872607447b383450fce404c32d87e9203a3dfc1568d53060209dc38a86cf1622240c56a85f50d0d1b3e1a287e9203a1f9c8098f7f055a07447b38301072617cc27285050d9e31b439ac13724511b3e16287268be70e840e883931e5e1cec362861921c23dec0b782aa858b09dc809865b03921eec8888d530e2a17cc2f685f5128603842fe8e7b058a019406980a50fb50d660e88f6706020e4c38a80a9181231dc1b983b10fce1fa4809865b04ee07243dc901d0f9e284c0c18d531efe0ab45ca83590d0f42e4350869f197e08c42fe43598bee17c41ac91588cb7166c2cf87368bfb060c8c981c886b30b1434f92570fb5028e89680a28507099c15c40a38166028c69f8283068a1f9c809835917663a2c9a64359815202cc14180a3068a1f9c3f4901d06b21fac3ce87ed0eee404c1c986211e523e8439b84fd09ca154c2fe868718160ddc32d4687868a1f9c8098f2909ca13f41c986210e6e1fac3ce87ed0eee1fa480e83730cb70e147d08d3f24e2030c81581071c9213e432d85eb0c26470c39386591eca30c4075931e8cb7128c22b45fd8c423e848098d3f02861cd47cf85fd0e2a30c45cb822f243117f62fa939a86b3404c69f8c2f10f24bca051c0b3050602a41a287e701461a1c2fe40a381660d143f487cf0fce404c15c838505060e4c38a80a906b22e9c5d9837305823a2c5e7887924e2030c6478cc7020e1f6c05182de86b302cc1a287e720260e4c3f4901d050602a43108f290e6e13941ac89851312302c5f283770e4e1c942f985ed0d9d0d6605983450fce404c3108f2909ca1fb43bb87e9203a0ae41b983590bd6099c393865908ea11ec8568c6086b302cc1b98393068a1f9c80986210e6e4c943f6877705720a0c1ac820f0fce0e1438a80c304e608b41b6921918510d661c280c324fa11d432d83588d0f404c1c98c0917ae30bc1b982c125e6145424b862f04360c3c3628705099e1ae435683f510de4af2187d0130e2a4c04187462f9aaa21e2141d12d050517f61c980a918122f5c587837325ed12761b983b2850702cc19f80a9068a4d943f387e90f9e4074141817e850f0ddc393428387260cfc80982870d8a0ae46a985fd057e12742f5826104ce3ccc72582830c5e0ddc3938ba725823022317c3930e2a0dcc3ed80a3814602da141c3a305062f6205bc039070a090c93880b7020e1e2417187b30ae642f224ec33f05720e4c24e82868bfb0e8c6aa913906620ccc725820502de284224ec6c5070a0cfc0618359040e084c0e6827286b31b1491d8706850f3f0c37392fd261d02ce8968287016618ec15885d70bf907661b684f8816702a41438bf1189a07643178c170582313c1ac86191b86310c059868713822714319851123461c6c24e84f88d0f1a1c14346938db2127426740b381522fc460b82c1189e18646e18c430566198c33489c1138a02cc2888455018202ec8ad90c706ce13e424f873f204600aa1acc5d706b217f6244868486b32efc0548bf106f60b041cc8715056608645bf822f09120d6428c85d70cfa02a45f889c1138a17f4303846b0cfe32cc62183f50e0a1a4c8d14cb385820e6438a86d102460c443ea91e9271e4d04659462f8c5e4b940bf462fa25a313c7bf80a917e231341bd8bbf0bae305c16083990e2a0acc5bf822f0c5e0d6657b815506b118be0548bf1182e0b042448e710c32198c6e18c43138227148fd80c10176456c31790c78a2a386c0ad849f020a0dac27c4e718cfa181c2fe89c1138a1464235870d0cff16c4863462f86ce21e20ecc33f050e175c4e089c5189e02a40ec82b103a20e841148223008e19fc11b932d03520a84317921d01aa4c9a33fc5d7067e0ac40e882290446011c0de85830cfd07661438e7102fe0cfc2eb89c1138a02a434392310c1a17f43038707260e157c16881d89ce305fc143833f1382271473892d283b327144e0923107460cfc19881d90d5a468a969c287067e175c3878287056627044e292d30cd24e1c28c86930c594e5624484508cff18ec33f538f845e0de43b153358c1a4a0298bc2c1262d48ce19f9232a66302fc0b04287a25a0a1a983c33f0b9a07641148223008e06f2143c28702fd4ba61d081d1073e142491992e90661478e80e8723197f1f1c3b182d9049d21a627587268e6b223c2f19306850f02a45f88735050e0ab411b8c4f074e27044e2922901c2371c1508c1703a60b049828c43025e21a2143c38524e2030c4e089c517e2313c1438c1705824c146218111021621e439f836706da4cc417f4287870a312c6278bbf0c4227044e283a3067e32fc143836b0b1532fe4e089c51b32162e1c292710a3213e407e833f0746044425284991c36162c384832726691cd665f8c4f138227140548bf12452038408b8735182e0b048f18c43271b04bc09a8869a3e621e4015905907be4e1239ac0e1245231346258b7f0bea27044e283a3067e07440998137025a) (ReplayFast.packedGroup 6 0xa5c1c2836f02f628541ab424987564ccc154814081672854051871907561ca41c290390e860ab412181eb241e20042d586190a364ccc15486d70a8a0924107821b04321bd40599161018a1a6412d855907a2118c23484450f0a11ec0918c568f0b38240a48ffe87a3305c5d98c3126b64ab43f383d10f964d222acd263185d096e77d8ef51b7a3bdc7648ec30aca00cc21287848167028c1d58a150e320e14907835706de096c059424981461ca415693330a8a28541c282490ab2089c2e980a3241e1b5c38c83ab2072146c81591fc8ab3483c36b93330e320eac81c81a904ae0dbc2ac91fc8493028c12491610e520ab4999854503d62004108821d08c611a47b38fbb1e663eb47d985950ad2102488f85c28d3344e4169c4f902060b4a124c0a30e520ab49998545241e1b5c1d582a9142a1c641c29039100216ac1ab836f25be095c12482270ba6457486d802902810926051920f0e520ab41d58a1506ae1c6489c816f2666151415481eb043a4a8c8f7933f0026025412484370d310d5e19383568e534a1c05146cf8dae457486d802702811aae9a78e7a8493092473d46999ece3e9c7dd8ea90f7a3ee234bc38d1c7d006e010801b01c51a1e86d802501c5195e2348463087917760c78027003a04f419c43d1a0720dbc13985590c264c8a1abc0ff05a71a5c169434f83262cea116c3b71d15028e051817e832b0e1493840a3845a0e140ca80a316aa313c1a287eb0f3a021c9388107029a045c914822d032a02a40518b55010e0aec2c58ddf07460d3a116c19501462d540548c0d1732064c15e8357071208b478f4357981a2d545cc819318f23a4c63d419582fe02a41ab80a31652065404385dd05760f441d1858a86af05fc1ab91ff032917f60f88f648b170d0c7bf434f870a4c441a7933086af162c05181950bfa0d5c9d2839306e60ecc3f387e92026407428c80e120ba49f48a584708bfb06542c580a3015217761c29271074e08dc28c922901c20d3c07c8cb706de40e4059902b09f21a6430982d31a460c8c155458b8146065405482bb0b160e8c1a193648b170aec1e8c385018649c4724834f1bbe03ac87642c5870a02fc91b42499c96039c7d94245873a4a9a0dac5152241065605180a9058a0af40da8c0916520654605838922523cf41168f1f0afe02a44c586ab1efe1c047cd81ef0b763d945fd91c3090a3e843298f92832b0e4c0548b6d24561fa480e87e720260dd45948989130a17d47a487270e4606542728f2f0e761a2c30d861f253906d616280a3225a06d20f0cb5103262e520dac37307260ecc3f487e720260af469f871501520f440da939b16ca05fc0f08dc8836b34f41228b5303263c7c7a48f5f1cde06d41248fa31d460b6c3b14245a03a34f42fa8f490e460b7465f8ea3048a056c72443d1857a02a45a88b9503263c7c1acc1b7220a3c1422b42c581522fc405180a916760af46258b7f03263d242f585f51e7a3132119d017242d08b673781b70e51071e1cc8509023a04869d3816a814707ac05140d384fa3d9205bc37305c502ce1c280c324e21464058d0fb08ad028e89680b3014602a4606837327260d143f387e90f9e02c49788c33058202dc69e87db045a05fc3c48b99045e2f6c1d39206816f02a40518c0d016230cc16080b325e231ec63c83450fd240741b987cf0fce405c9c980b70d0e0ab45cc85f50e4e1c8c27284eb0d3a1a8434f87db0462034c8558b1281a709dc05983450fda1ddc069821b015230341b99229022e38fc362870481a7288450e8f67058a45643dc81cb00ca048473d816f1dc502de1608a21143a2f6c15c8243070a030c938810705be0b8c2b9869f01a61f6c1198235016e392c10c82030436368471e8e4f0066071c8de883881a70e14938810705be030c0ac80b7198902c605180b30152303463d8c79068a1fa480e83730fda1ddc3e387e7202e2884180833f26ca034c13b8687055a3d9c5cc85f50e463ef4350869f058a07242fe87b90bba08c4823861710ca160405883d11f4d0b162ca859b0cad034e19f8d55143e288c5ed82b9251a162c58940a3a25a02cc1ac80a307261c5405480d3068a34fc69e87e70fd205fc3e783a7058a0e1411b836f057e1b3c6058be506ee481a367c23706e61e22162c7bb07260d143f390131efe05fc1d387e91a7a1c540548143058a4c843678c308f7702a46048c2f06e647dc3f390130c5e4bca3d9c51124791e261c280c324e209ac083870783220b7a317cd3f10f1034e0bf80b30152028c1ac83450fce404c06982c59316261c5f28e8b245203849c68c0281a702cc05480a3055a050c1ac862f058a086410d83450fce404c0698a17143630c4745922901c24e3463640d3868a1fa480e87e720261b3c16081630fa6404c13b83930e2a48a4070811722e61c1c6478cb71b2233543ed805f07ca02943dd911101a51c1e28c80e124520e4c43c84f925ea04042fa93b10e4e11cc2728f388d9f0e9c80e83930e2a2ddc2fa80e10e4e1c8c27284eb197e41a439d42c58d0e3d9c6aa80a9055a050c1a287e720260b146188e8b24f50b161a287ed0eee1fa480e87e720260ab416287270e46139434e8f2f0d8a1c1c2dc821d0cba37a407480e11cf50b166aa8163068a1f9c3e983930bea4bd4162468785220a3c1018207040a3efc73d8fbb1bd2)) (q (ReplayFast.packedGroup 6 0x15f479986f70de61bec2be857b009602340cb8193009615ec2bb85610df61bcc37b8fc11f4e3ef41e687f90ff6216c43b86a30a7617ea046c5611f823e9c799804102ee1db41e6404b811a15ec2bb857d0ac21bec37b81a30dee1bcc37d85d10afa15dc2bd808d21420ddc2b086c5014a012c7d38fc11f7a3ccc1c983b90d3e17b40c083af0a661f9c3fa90130eca187c39b40a59f4e3ef479985f50ae9012e025808d0dee169437986fb0ba215f42bb857b0ba615847bf8fa71f823ef479983b90d3e17b40c085330fea42fc3b281251ece070c05284b320b904969589181208639ec7d682911e6e3efa052c1ed0b4237a47368fac8097023437b86f30df617442be85cf0aee15ec2e9907b214215242a386c50dce1b8405283a3024a049c7bf8fc11f7a355479985f505ba2e2c75484570952012c12c8263057613cc07e92c50165049e36286f70de61bec2b085d10afa15dc2bd808d20f6428437386e1024a0ddc1c9812713b2276c1d78fa71f823ef479987e70d3e17b480985330e6e1fd430f8764824f1bdc37d85d10aee15ec04690a10d8a374a052c6e10dce023437b86fb0ba215f42bb857b20f6428436280a5024b30046e98bf8814b174437086e706021bdc37986fb0afa15dc2bd85d3011a42841bb87130d8a431c5a5905d13ea27c458381550722141c1a28fa71f823ccc3f387e9032e0b6480b85330ec605ac0b687f5014a049c09250c786ee0e4c6e98aff076e48d2850cfbd0bea2dec84cc0c308ad41ee16a856103473e9c7de8f330bea01040d1505da0ba1b9c3708c5ca0bb307c36f8c269ba70e4c282907b14391ca6039918e811b023437986fb0afa4972046c57b0b9e17440468bfd0e431bdc37d85770ba63ee47d384130802106c7d98fad1bd2476c22b408d8dee1bcc37d85d10afa173c2bb857b0ba63cf40468dd3168e30f47e08fb906f61b147d38fbd0e424174799819722461fec41387292132308c3708c6720a70e4c282908c8e531b1482984e30a021ca47975099871a0dec1d787e70fa6048c8194dd38af61bdc37d85d10afa174c84c8fb91f4e100420d8dd2a1331bdc37986fb1f81374e6f48f331f5a0b7403a918f1d5107860f08c08811b174c2bd85cf0ba21bec3798c6516ae02346e9809b1bc5374e26f8e8f18e137466e884011ba541a60c98f0aa0bb11d4228505398ce1b7c62c502389e614ba7ffc8870dce46027e1c41b1f4d3eee1b985f524813e8e16093049d5f3abc1a24c298a020ddc6144f0986ee17d4784922a9ebf19643bb88368e8f0ea43a34f5da13214927a4c60b23213d1e2e5843c9e871d6c8ff4f238c0217a235fc60f0d7e1cba3f1c715045e1f8c7944efb873a1f1277bc51925c100f601e91ec9cbf036472f4ef58c824922733c1f11ccd3b0e1bc8f42806f01dc01b482189f6208274fc07f1eb93a461c08e9125760bf2749c399175d39c637384ce998f140466385209cdf2d04597812915852ee61c9838f071a2ee2727cdef082a382a71fc37d0e4938f61c892168f7b1ef451d4e0981964b3a6e4c4f508e1371e28884d09b8713cc2394dbd80fe0fea6d0c5b50abd354e27084dd154134f619684ce8477157c11d93668e531ca44504cc79dfe20c2662c5011e5d32ce1b1835b05ed32763fe8ebf110d326e280839306ea4292647c50118530e4c8524bd98a4a2e9e8508344895f0f141e086bd095d2ca60c48b2897333af41728d2f193e07c46844b9789ea11aa5b6c49b02192d96044815096ab10747e74ad595aa3f542028fe896a7380477581451d552ca60c6826c96272b546f784031bf12b56208841d1f8d28761bb939e942b327c0a48ce494230e4c35649858a3205fa3e2c50124210be61c092bb05f20bdc0c48e90859706240c58226821b0b2c08647bd94d62c6c53847bb8af612a22a1cfe11ff2104470042558a0609540b542e98722150a172c2e905c9099638c82c904c91e2680b92fe8f0b0dd41bb894a8ef313ec9814743a02e42aa394c7e50a451b3e306848924f91ab61bb8f228d4b327464d87da8d333b446eb81451d3d1a1e7b98dcf02963a7232bc37506ee2992318c4e1011211e4213458b8ef20d1213cc39b02aa09e22acc6ad0d490f4623884f90932348a169c2d31e7d02ce059817a86af1f1c12742d3a52e1f1213cd0170fa61f6c0b38279061909be24b923c84b715dc44742498bd649f2120d37b0d0e157a008c06f002202520e6c33f03a207346e341e98b0606f2059c35706dd006600c817e81470d043184019814602cc50a80192666162a0d3c1a72639006605980a3100207a48b08ed71efe0eac38c851b205600649078f990df6031436b8719070a40e412481491d464d646ef815b008a085413780950cae16048fe41e981460eac154933300320e1450a80b3241e20042d5851b0e320d5c96f836f046e07a481586cf0352174c11291ef24e1006605980190482057476b8ea30493051c7cc424181464ccc400801922c202ac90783ab0e32146c50a82d306dd00861d58719071240e43a1401982de02cc0f580a307564ccc154801902be057473c92fb1c923a8c6ef80e725464cfc7c98013012a176421884371f363e647c590531f090066051801907562854907835710021c641b785e720aa090200cc01900420922059c0a30756146c400920f0e3202cc15d82bd046e) (ReplayFast.packedGroup 6 0x83c1758d088b072134823858289af329c1e7c41f19510bae1088213041e327c4f88cb905d6104402f84d685d732e43f8884b0f72411c4f885950426083c0f582eb079e33241e4c26319a60f221e7c3cf05d70bac66b8d271a5a452469b4cd78dfe160c6b242eb999211241b6836109ee112c256827105d5334e2b28d36879334ac21183c90b810f3e1e78423083a35621e7cd27006a0f3a65cc9f10426083c65c84251a59333e2b185651b2611246bd4cb983d6084c10789f11972165469385670b86159c8ca4cb993e2084c10781eb0e3a13d40c483c10b1232e4667867f1a76490c69b86ff1a7d333e65c8d29232e34dc664c4a719b2052c6964cb984c6017c42590bf197234d42d6908b1a5132e671b8ccd109642fc2c483c10b2a017c8d5830107ca09dc38e84f503121ed4672911d024634ec8e2867f1a512fe68388d2885d70bac78249f18426085c1078d2e93b3052c66e47ff8a5a35ca3fdc71d0e360f0c96147f58822018489345838ace10748a745719a26052c66b44cd805e00c465c42138fea08440f5836706d606246508d0b00be084c6a082630b06350c26685a70b5a0cc41148d491a9a1fec13185ad1a9a169c6a4858d00be15c413185ad1a9a169c6a4858d0ffe108c6a284490d56352a2c1c2131a82098c2c185cd1a91160e1098d4104c608446508d0b00be07ac2dc84110452160c89387fe908f00bc075808e8fff4744130cd4b04c219c46aa478f8822017c89345838b1a19341308d4b224e44aa109cd0b0b06350c1098d490422328402f81eb1e55084e1098d248b071c7438d81890786160c6a4857d2585160e68581890fea0844650805f099a35442cf836b06ce0cc41e181eb0b72107411485830b5a35343c790950ff7193432782611a951e3e02f857190961fc40e58e3704ee15c22c1c5670b3e084465080350772017c0c181eb0e3a1c6c38c81890abe160c2c38d4b1a9e1e3c345884d1096456482387f10bbe42dc0e58d4d1a8a09dc334864a899b0f0c0f5871d0e3613d438c8861099a16c433f83fd0dde15842e9830122f235223fac21119421fd467347f9908e351a3fac1491a8d1e3e2b3841d0b851e2e22f8cd28ee3344468684491a2d098638e871704c11db62068ca88e6f1c7438b864d0c9e32b4130c2611bb51c8620d8d7e8de7104420e8d568d57158c8db46a3884a35a2344cd7f082232a231fcd0b19ce350c4228d508c3f1b446a845fb8bf632a46b484051abd17ee2fd8ca3081e355a2fdc401083632922f4c5e91abe10546b945ed9a8e10346a145e98832107c6ac45758aea102420a8d568aeb359c2018d588ae31ed4667453b9a8601b46854211842a084469243cd9a6a194c69543c98ca634a42d68d3484c71c7438d8189078216242af425f8b26165468742599ad635842028caa84af16542e1421d8b2a41ba0e1c39106e60b041d682790fcd06ee310909a82ef0df42fa8820824f0e0c79d412585da18fa050c071231d027e04f80a11bfd03de02290ba814b21e41fd40a19f9a106c7f7409f813e38442028fda813f10042078df4811b023437d85a50dee3ee46aa809f014237a48f88fad080e3ecc0528f7e81430ff42078fad10c2049a04fc6f70df603dc04f8de90872026c10e8f7e813f1bdc37d8fb9024e03dc37d86f7013e3eb42158860813f1bdc37d80a11ece027c838887081431bec37b832d040e3dfa04fc0f70df61bcc37b8fc11f7202342d2877d013e202c6e0409f80c21e2c04f8e7b1efe05dc7d980e90142392c0dc8f33042604920dcc03323b1065e12f878c814303a40178e53014207ac0f68f331e5a1e320bbc44b1c62392c0f58e52813f01dc3c587bf078205bc0bb81eb03da3dfc7998e3103121e3402a91e11f66090c12f81bb1f7a392c16a856b01d600bc35380b50d12027c2af8ef501c505de0a58f111d520c0483040f78df61bdc7bf86f70df63ee40e18de901ee049e0a48ee2824b097c66440f78dee1bec0cb8fb31f4e3ee43798fc1038637a48a487ff0f061fd485f8035024a02342d28127087e17542ec83c300fe0cb47b3805f01ee3efc2348e7b01d2023c0f6814b1e663aa40c4805101f206e4015825f04ae02b207bc05f1f4e3ee47e091490ff621dc3fa87f10ae218642cd80f71e6606240bb82d50d4e1a242af814b1d523d5402882f105ce17a40dc836525bd05de8e980510961049e4308fad02ee081c09341978dee1bec7d38fb90de63f040e18de922921ffc3b887830fea42fc01a8125011a169433c81970bb647740f582071e6600f47b38ea900be023c0a48ee302b6218407c86ab1f5a463425981a2832f1bdc37d8fa71f721bcc7e081c31bd245243fa90bf024a10bc2ec8fad032e068c7b38149065a3b8a0cbcde922921fd485f819681ef07b42ba81cb048603da0e1c1250dee1bcc37d8fb91f4e3f040e18f7e814b10ec05241c3843a15c40e184b31cda3eb425b8ee3065a3d9c12c8803208e0f2212cce6d26e5070e10e857103863eb41e487f5217e068c7b3832d00e63b8c8bb81471d51070e21991ba8347168486a4197896e3b8c0bbc32d024f37047b341258df61bdc7d38fb9011a16941fe841b082637a47d98f7f014b08743c7404b8dee1bec7dc804b0af61bec37b8fc31bd10236025857b0e41012e02585d30aee174437b808d1e7a2d22046c6f70df6))) (q (q (ReplayFast.packedGroup 6 0xe4480a411982323e1a3fcc50b09a11e3e3788800813f005c1fe801f012a027a0cbcf83080a3e1a04fc3c10786065c3c7809f0dfa14d23c7cad5081e109420d8fc88bf71ad429a419787860f0429a8197162617ec705419787860f0429a8197080210646fd85fb8dfa027a2e3c3c3078a171a0cbc3c11bde0f0c6f5840d1be2065c0468df3096a13841e183c50b8e27f20cbc78f032e0f041e185fb041d1e3e1e083c30bf6083c1e183c10f1e37bc6fc83ff1c011e3e1e183c10f1e102c20b8fc68f1f0f0c1e08fcf080a3f823c6c3c3078a39c239bc50d23911bce337867b04d9065e0cb83c307821bca390c41d26b91bce3798deb080e37b2379c413080237da0cbc41b032d19fe3ff8d868bf30f0c00f80170782170621f843d079317640494261879214b413043c987823f4c6ac83c8899b2344054898a879314ac81542ed8e32143c81542638e3221e2130c3c11aca083e294902a840313744ee419787860f04210840f1f89049602192b282333e5c25d8ed0801b44bc20a800c80b7016c0748423011d02762b485c080630df42fa84fb0e4d00be3e0800b801600bc6a282010cfe1bac2c484f705da3322005c00b040219fc35e86ea8017080433f800b0b121c8427b84ac801719fc13182010dd60b540058031086e10d42148ca11a92351c6a78d430aca018408c8d510b66342c0f8878f0ff100c6100867f0dd60d84131878d00160db4224844b04e200c404d8d491942352c840870f0b5616cc33d8d4d1a16193c0f88b468063080433f84490136098c2c6820f0b4616942d48ca11a86352c6a38d4d1aa2342c1dd85df0656060c4018d4f0ad61a2c8ac402f8cfe098c01785b108ea16ac5cb402f805e00c42dc867f04024204375402f805e19fc2c4820109ee027208cc68b228221cc353409d813a3322018c02f0cfe00c421c8201024a36248f08d2e806311d433f802f0232080402a84f523ce0262017c1250cfe08040178031032e083c2fc91e11b11065e33f8201032d00c6100867f005e049401881979ada4784694403184c2333c0c4867f0b120844684867f04c6080437584cd0312162410885b91732065c13082ed005e049423a858d0016017c018808f222e214c1e444cd840219fc092873684c334940928260805f049433f8201005e47846678d4a805f0f8423a871d0cfe0f0438d858910b2327c0cb81250cfe098c2c682010dd6002c6988269197a00bc3798b992195065e092820101d634c41348cbc806319fc2c482010062065c1348cdf0e42352a0cbc67f0b12080401784cd0e423302092c5eb08ea19fc2c4820109ee065c22a8d25024a3322667c67f0b12015410084f723a9332639084ac9733020c1b6836717323492658c6550ca2362a654d1531add30a63289168964313d48f34aa1851e372208cc201008e04624f8c67b0f0d2766891903f21652176039809290b3434c5cb48298baa4aa2334c6690ed91e2e36491588f0f1c5c38c87718a5a1d823b6c71d0e320a449b7472180a238ca379cd250e0634fa351cb4b168e18845904689896a2d0c0438aa08cff32e410082f32709002e005867f040201448e9836b1c6a0bcc3a045878b0e32946b384211ad1161e2c38ca7080e32a22c3c40b081e35ca005c5870016080434486eb0bf51a2627b921e8cff19fc2c3800b195635ac20786888cff002c2c3867f0eda329233fc4110d4517163798ca50806328a2ddd0c9194e10446b3458787fa080404d43cf9ad635841ff8d74816b107c2038d6a80170ff400585c5079d002e2c3820f040216ec6b085f923c2065c6c4800b0ad6363405a8d7e8bf3083c6974197840247840cb8454801716ec10785871ac2098c2d68d8b09ea0f0c0c4871d0b1219fc6c782111a2a1634100878d04861bac224844b1b12330c2ef8d7f016a002c6c640b584020bcc4ec400b805e060c16a868b0d4e022443888750eca1e1c00580b48b77161c21184250e4217e42dd81f11abe0f0c100871d09ea062402a878d0b121bac1318243042219fc16a85ad1a121dc46858d1d1a3239448b48d1b10ba1a2c8ef45f9840206246af878d0b12098c12182110b1a16b44148d8304c6163410085f90d5627c48f08d808bf308043c68243109a212c42c87f11c6e1e2c2ef864f0bf11e2e100878b1aee4784695478b88921e2a414c7711a32177c32793450d551c862c38d5f04021bac35e8cce879f161c10782011956328c37583cf0aca1af465843cf841e32ac26b83cf0a7a161c65182010dd60b54390885d10ee1a9c65082ed19610f3e0c48587194616241088c990306098c2d68caf09ea0f0c38e867f196a1634100878d00aa083c655836d06c20f3c653844908961c841388cad10b6177c414868b196239446504737995a478464f472184c616b465782010f1a090c1078cab06da0d84224844b04e232b439b91688b0f161c20c841d07fa32a42e2c2012225161e100820f0e4232ac1fe9112841f06242be87fa840306241078c290b0e084410085c49853083c61485b504c632e627b84a89853080410785c583f634a2108c71d0e360f0c6d04201841e07ec1088201193d084e27d8c288403084c10781fb040234ba109c20f03f607ac38e871b0b26104410983c10b12434c3fa912b0b8a0bac4f8cd31089234aa175c6531a69084e10781fd03d60c546a0420f8426) (ReplayFast.packedGroup 6 0xf1603f918a878702346ce83c11b2216446aa84f509ee109420f8cb71afa01d422e844908be0fec6cc8d9519aa134c35591871096347c3f8827d00ca072a1e0c0171aaa1c7438d857b0abe486c18a84e10552248a18acd55123a0aa610d8d3e811b0aa40468d90855321846778d551b0e002c6838315196e453468f81ef0b2a01a4154841f083235f46b2845d0892117c6cc8d9519aa177c327827d10cd0aa66aa8315196e453468f800b1a0e07bc03a856904ae21343d786f51b3600f4154431590c233bc0a48d86855345fc6704259802e062c38e871b081a10046c88d650b5215ec2af4251909a095a122cd55002e07ac0058d070e3a1c6c27b809b196e07cc0f68d911a3e062c2d4855f0e021eea107d0fb08a5080685490190489045623e90a48213169402585da813f1604229402983260942012c013221d007e1c9922a802f083c29a82a90bf61a74266802500520f0c1e284dd002e264c51a8a0706e614041c983b10fce404c1e48f2f121e1b148744017899a009427d93031112224c44a90130fca1dec39b801709fa14043b9878d1361005e0128029013e0f0c00f80170782148c23a81090b820802084c475099a027c18a88e113ee11f44148108804b00a426e84cd137a275c91085fb0a6a14044be89d10d3a0dec27d87251112224c80b87e5004a148a084c4cd145d00a62a784cd0ffe274427d898b1062405c0148025804a0f0c23a88db08d500a62a784cd0ffe274427d898b1062405c01489cb022a23dc9be854f0052272c3ff89d109f6262c419901d09ea09640848d8684b313ec49c8e3f0d3a14d208ac7ff13a213ec4c58833203a0f0c00f8017078214448158d87021217e42f58451092619d404a8259136d0426815836d001600941e183850de611aa014c4cd0ffe274427d898b106e1e544189013202e275c280851d0c9a05dc79487611272257c0148d87022900a611b89d7118200942ae8029003e005c4de88f71d16266c99680931236021c07880f3196e031405781088fff133446087ff1e92272c23e85251062405c46dc5110a3223da2a7c54f11b613344708f49145e239e23e8bd891b7153c2668a3509f62e9c4c5454f8726153c2fd89c511b5153e1c9854f11ce48ac4ee87ef0fca149423a847d08f217ec514882913dd239e47389dd129d239e3ff8f49129211f44b48393202e144428c893f242e239a2a7c3450fde1f942a7852493bb0e4c4e2c501128b13ec4a2498b804a0f0c290852509fa11d4235497588fa14921e4d0172026149c1e48f2e91ef275c47b88eb137925c62878744801b159c0064799873e485c26e879892d320c42924905818624122a7c4750a9d25562808f28926311f447dc39d0375034e73c80d31f4123ae1cf9216915f13ec71f425384a63c2a3f1c39d0fc51dce28084ff1419198628f80308aab1dcc393426d86da09b2230c409084637aa129cf6103de3dd2012c025041f083c1294025804a11841e0855508a219843318f928aab122423042ed9bea15546ff4025878211d422888fb08c2197c30685eb08ea0bb401283c3078222bc4708479087a27da457c46111d622843d488af121e236c122863b12e122be47588a10f52226c80e846109f61c9c1be88e7115e091431d893091d7140423086191eb21cec1ce863b11d523ee23a83c108c20bb42f5860d08a602bc01288fb0bf228d44a7863b12e227441c992e28bf313ec2fc872691f711d41e084610bd6183422980af004a222444890130f9223ec4aa89d7224a4b944ba48fb88c21864280873b07260e7431d895e8bf30ddc1be89388b8b0e449154555880638522a3cf5f0a4909b6005826c84b3171412c4461841e094c2a3855508c2186404f87ff08ea12144f789f709f6426c1c989b68aab1c642a384612055153e1e080c308a5151e30c85550a9e1334325820f04a6262c266809f0bf227dc4f4854711f60e7c4b4498b87861464070846c92d314041e08e990bd611424a2c3772145235671e90192351234619f90e0918b13fc339c4dd2145151e2a388d508f227a22a3c47d08ee2312257c4111bd9095626e811f04a90aa608984ae81c70eac15440258786007c01285170c6e11cc957927f01c5094e46882530eb644b4129c253003e005c04988d1013e278c2ea91c0899b1c648c44253899a234412983c10c1a4262129c9450a8e271450d88d1056225a485489c511a20f043f487c704a602bc22b867308a5094e11788d10782094c2f593948a8f0b5400b8547037a23441e083c502fe262c4ee86ff095127764ee8d3f205527764e28a1b0786146c0b98515144627f476b8f8b0976374a4c5c94513160f0474e815b1c82114c3378f7e920b17ac22b48d191a2271400c83450fce405c4ee8a230ec20e4c3ff85190a22241490b89fc93bb1c64950902a9317041c1e083c5095521ce1c4816090b312ec77947ff8e2e40aa39bc37723ed171e1ce8cc68793045c36284d4862b3cbc36285c685db0f04872420f85da122c1e183c1087e083c00f801707910bb6286820f013e0f0c90d87570eba1bdc29689f7136e27bc2e3846d02fa0ddc4ee80c511f6141480d420f87860f041078261891610f2107c09f136e027c1e1801f002e0bb423a852d041e09846b88d91012a231465b808706290bb604f83c30a1a1cdc2368619018a05f417688fb13ee)) (q (ReplayFast.packedGroup 6 0x46c02e800b006e340468c856900be45e201bc001037202d4025800b013e017c01c80370df2341204fc1b90b1e000405a811b0096002c38e871719e2344468480330ca6027442687af1072090c09b8cbb033e027c68b4137823604dc00041c9801633c471c8cbb026f056c2b840398b1e002c02f91ab0fe2212c92180370dfe340a01bc56922f1000600b81cb037202d4025808d023601740058711193e329c64c8caf192e31fc0c185950ca615a40f7809d23d621344258ca5208e1ebc3f8885f00ca324c03d8039015e029c1018007000201a40d08839192a0de44308cb5043a072413d824504ee43ac09b83fb0aa214cc01b804f194509163888719184e30543998623075e45643f3868f0fb508761bc80070306071418482c1043a1e2c313421d8bc2177c73142038016325c0f78595013a21343d7803900f6212c3f88569043a09dc37c90eb196a44740b78c948073002c64b871d0e2e324401c819f107232b4121809f8ce2027c30b41cb837202d4025808d023601740e5913f001634246958cf71a6a3334175856903de019613e80650439072e89f806f001634246958cf70b2a0bac0f7809d012a21340248043208e349c8978cbc8373023469781b9227e32aa0dcc08d009602d46ba811b1a2a01746c58d7f001633fc0f680331c5633440dc8077079106e60468d750096046c02e8d8b001633fc68a81ed016a00cc7158cd11afe1c5c38c81b90ec21be41018d8f067e072c613830b029633a48b58cdc8397023438c80b51aea012c08d805d1b16002c67f81811a2a166c0f6805f006638ac66887170dfe36342b986f91b1e1a2c1228cc30ec2080c19f81cb184630f41858eaf19d205bc58141cb80be002c67f81ed1b16166c0c08cb10c3618846c481cb089e1ee46b083b922b109160758847154a2aa4461877f0c364562101c719166e2d2c757817d158906e6046804b023601746c58d2f0ce236242ef800b19fe15bc3268d751a2a07b405a80331c5633442cd81810e321bfc37c8d8d1b1e1a2c0dc8b37123e2d2c7578765158a215c8b48ef704860ad20dccd7f067e0ac43da83c8816b02341018d2f1aea35fc0dc80b484070aa489f820280d74e3c3f4405d80ba34bc695825900ba34ac697800b19ee15a468481ef0b2a186437f86f90b8634dc69d884d10961ebc3f8803d223a336467280f710a6445c42587f1109a1ebc697800b19ee15a468481ef190a1c4438b8c9f044a00cc1f28b4900b620e40d0822f06fa399a02ec4f509ee199c37f86f9227e01ac14b846905760f1426782b903d621fc121805d048a0c546bf83c9829233a218ac00b09ea13dc14f8315109a212c3d790bf211633ec01990bc853f002c2b485651a0509166528cb51932211464a406b89ea11b4005871d0e3216b43258277037201ac1228cb5192e324c64c85910ad201940f78854848b09142b4803303e60c54425829f0fe20f94688431584ae170c2c88d1c853f212c42987f1222e0f9402d8cca848b002c6788d031a0a07c41f290cd248501ae0058cff1aea34546c78cd10b3e019465581ed01d201aa0dcc2451aea35fc20984211ac206e465542458bd206e4101c4d7084610946b941b980ea167208dc08d0096080c08d86670ed9046e69781b91a5a0914067811b04120c7450a42459a5634b427a8ccd048a0c542364245883e002c67b81eb0412327c0198e5b00b506e600b800b19ee34ac38d871d21a613d438c864d0caa4dbc698829f23ea16042368ccd1a6e349c2298415008206e418a8c9f03d6457c02d4203811a091410183cd1a5d091604682450407080c5cb4245972e002c67b81811a6a34bc2c78569048a062c38b8211062a07ac104809d193e21343d783c90066068469385850b0234dc69886810bbe31944f3930c8793002c67b858301390c56040888709ea13dc822878109a509161228315040634bc69584151a4d080e10183c0862b15d41e74245862a080c1e08245078b16ec6ba8cab081635aa1e0caa11c490c5669782a99a56096620f8d2c848b0124039911a837345b403a8b208347433c426408d8e06012a035ce290371012e12283151b2202346b88d5509ea13dc02586fb00d6133c6c381a3081e100465b8d65043e012488a41a399de36741b3836b081e096465b8d1f0672087c1858b3280970c546c8808d1ae23554025806b8df6367425a8d8680970c546c8808d1ae235541e0804b1b321664035880b0f7e068c68f806d039634fc10d827709ea1c64351867908d5068e27a84f704161342035c1a307d2347c035820b19dd012e00b83c1062a36440468d711aaa002c683871d0e3613d427b85a305522474380855f1b3615842bd8d651092338486788030346347c1058729009613621e0c3151b2235541548b42862b02346b88315196e10440058d07078215a43fa9102878335540058d0703e60f02046c245011a361a18ac3151aa90f0665b8315a27e34fa046c3c11aca02346ce8d55078a364418a841b22f632da18ac017011a36741e083c51b22169c38e871b07920c542af43c989ee15e425443c58016341c6b285910832205c85943c3809242ea1e0c08d0782169c1e28cef028e0f221e0c08d1b3a002c68384f509ee0f046c88569078646fc42587f108be33bc269911d110e347a22fc08d07820f161e28cb702960f2667084a70e09) (q (ReplayFast.packedGroup 6 0x408d8017007215a4000803d006e1c6c38e818b000e01742c2855f0b6601046a88d43096a0f8a02ec0170072000401e8007031616e438e871b00ba16042af85b30e1501760008d4b000200e42b4803700ba350c0469103109a1ebc0cf81b880bb002c1b5836100020bdc01c8569007a00dc2dc8b270e161b1402e819d16d61ebc13682b3109a1db48818ca880bb1c6401b8c010e2e2ffc02585f517fa1d7c5fd8bed0a020e4c0eb8f2e808300046a340078002351c01b803d007200040258007023635042b487170e32350c2c9804103d607cc6928ca121ae353402e85bd0ca602d202ec593109a212c82390bf0fe6019c66d80a119cd01062b481a32205001e000811b007a062c108803700720004025805d000e15846a08ca1008207cc03281090cce027a084c04100ca15843b6809f9a9a163c71040658c9a1db46a6858f0c9e27646a5857f1a9d00de00080391a8e17b404f841900ea462c6a040078e2e1c640038036807b00e4000803d00ca027e6a384251941019608480390b720004005803d044e1c6404f8b4b0e2e2d24025836106d61d7c5a28b3709f6019459382f70d3a2842084c04b0e2e1c643b080390b720004005803d044e027c0848b3680cb00e42dc8001001600f41138719013e2d2c38b8b4906ce0dac0328b3106621b9c3628dd31685019601c85b90002002c01e82270e32027c5a583930e2e2d241bb8065020e0b043e88d4719420ebc34e87e70e161f4c36281492065042638b80010072027c2dc800b007a089c5a483770e322d2c67c8ca11a1615a402f917902fa17945624065807216e4000800b007a089c38c809f16961c5c5a4804b06c20d9c1b582f5164e023434e86f106622cc41cc8065168e2cdc7dd8195163101963af8b45166e016e27d86ac807b0194025803d00b613d433d866708e1027e005809f19f1016e000800b007216e4446403d8002349401c8001009600f402d80f707864e1202dcd470236027c673805b028e336a02dc045094e350420c80950de201d431f403d8002046c01e84f701ee12b201ec0010072012c02d810900ea027c14f8d4f1a16095c42687af007a45fc66d41098e2e1c640038108812f0ab404b4109a37217a202dc00106ce0dac1978039013e0a7c2dc804b0e3613d438b871909ee13443b0870b0dde16ac2f6825f0b86212c85f81091a86016c036867f0f22360a084cd1300b6343a04fc1ef1a15016e0338dc119c500e601c805d237600046508001001633e401c805d0096000404f820703d6042409b81cb1a8e169c01986770e2e1c646a78d0b00be016c3bf80070392351202dc0170ae61c7438d8717208e1ebc89190bd1a82090c2bd805b0abe352c4f285f513d5072e4f88d471a8a350c685853b0efa07260a5884719b606e60ad8cc0826f00e437e804a8213017402580011a8e1c5c38c84210169027e33b81090dfa027c23a81370b0e108420b8e6b1abd04de27b8d47026e39ac254413789ee13d42678d510d12350a08dc00b19f1027e00587170e32027c0038058813f19dc084809f0af639ac2ed85a9026e046c0f68d0a826f1c5c38c80070b0d046e1b583670b520cc427b84f5099e1c645a58b430c3e2cc205ac0071a89027e37e8cb8811b002c67c8d4f05ba336a02dc57700b501960378095008a01249c2405d8002349202dc66b0c2d00e60008d48806f081486b83c0800f19ec3b840018002001c046804b13e234ba003c001011a012c01c805b1a12001c8138c9e800f1be401b800703e634ec1b684f506ce13dc6968425237e212c85f832b1a52221c269905b063a1ff202dc0370302001c0058719037e16540f7805b193e089437f86f91a6e34ec696868b084a247c5a585c3109a212c8ac87f100ca0f943118d3480b700dc0f78595000e016c2e1884b00ba019622e8bf880bb001c01b81ef0b2a016c2e1884d0f5e34d402e8d310cde1e1a02ec1ef0c9e067c0328cbd1076333202dc1ef0b2a34b420684191a52349c03a845d089234d469886ab109a1ebc0cf916d197900e602589f1000100de00589f119ed000602581b90002001e37f829e80030004025811b011a017405a81b9007200dc003800b0e22016c12b884d10961ebc3f883e5072a1be46828c8d0066068441c82c1271e1f5418881491b09016e0dc804b0236023402e80b5000200e40038251026e027c0dc804b0236023402e80b50002001c2ca81830f5e016c8ac4137802e012c08d808d00ba02d40dc8001007200dc36284f50e2e1c6427b89f513da229436889db136a1bfc1bb84cf09a601fc2f288f9203e372406b9058813f012c08d808d00ba02d40dc8001007200dc00383050612165438887170e321a2c36485c318d2212c37f87f11916365c62083e504f60ddc04ed0c5075d016e025811b011a017405a81b9000200e401b8007060a0c240e5800b0e221c5c38c805b18d22d2c1128c4106ee0ebc3f387e9203a02745c582ad05662f3463382350c3a32243ed409d846217c443487da80b7165400587110b86212c42987f1222e0f9431182351af234046448033034220e402d83791ccd001e01c800b0e2e1c646788d111a3234240c085690ca607242c7809d000e213442788150df2347404f91590bbe345c33887610a3a11fa04fc68b0dfe346a01cc00b03e207cc6784037800206e405a804b011a) (ReplayFast.packedGroup 6 0xd042b7817f067e056c0ae85c30bd224cc4d089ad0a020d143f4901d0bda092c84f91290a9e17ac3ad83a7134e255c23e9246849726b44d089a913ba137412545ed8d3a1ad445789a88bd3167c1a0856f02fe05742e1815b020e062c0c485e90d3a1ad437a8701028617b4112808323ee1f9c3f487eb202640743ce8e8b029a045c0da8a03127622bc4fc45e98b3e0d042b7817f02ba170c0ad85e9028617b48fb87e720263a2c2cf83410ade05fc0ae85c302b6092e2ab85490316005400e81890496185c2eb82251e020252125c1890bf21d847248f1f1f3e34fc1258879127517e60c58015003a06242eb82250b7602522f6c38d12a2287c51884fb23363c242f591fb145517a62cf815b002a062c00e818922521c0c112928b0129178e3a991288bc310fc10f843c8b871c641d590388b5f16bc7ce45c19d1a387c1258ea08b77124c93b45b38e76194429145af9c8e092c78d45ab9e16373c0f68f608b53285c2fa89408b4b14342ac459f8316005400e818926524c222cec00109f1161e00088788adf486c2b7852d0b0b125c43c80010aeb3d5c2b8c15b215915be898818b003a009c0c7817d027a486c3ab875f0ade15c445e88f31372274c4e38129266e265c4ad83a121f21be419c4571804e007409e818b06e6157c1d887e7202e404c2b888fd14123d6431c85e5246a1864062899f0d8a280c81e88c9040225822b8c55f06e60ec43f390130316235448889071f46141499288f11e5e23a436283a10bb915be4bd88ed131e26042b4c37711a9158636890208abf0e441c989108abb0dcc46a45598ebe48120f2c33f1d6904ae04581e480c7018c0958f448aab1ad480f44d192160e9c4b644cf899e134436281171e05144e28993788a9f1c5c1c490388a9b1f9c27290ae8a9714241e842e985d20d1229dc3a1055514d60e8907e89eb02a455142a7854e395c0dc44d78a220fac40844d3a39e05aa22cc3d3209d0f8e30a928087a30e448e78e08847f08fc791401180222a42137c7e7093900460088c2f07a230d427d8c1907c62bb428c826f08b212842f58455250a11d400090a709f2125c615445987260e3c61b929b17690f461f18aed08b21f9c3f790130fca0f4461b845f8e9e00821e8cc19002230bc2808cc509ae1b1422f83d088b30d1460c43e380223d4a137c01104de05fa1e4c4790a4909be0ad815f002230bc60c826f09ba30ac1a283e308b2407c3f4872b0d3a40749818c3484df09bc0088c2f17b23062137c26f02e605bc548815b002230bc60c89a708be11e46118195018202ec4088b79013e4ec41ba8c2b020213fc26e84f921461c641c98c3684df2a440ad80af002230bc60c9229176a0e3c137847508f2308c0ca8b7925c60dc62f5927684df306454880af205e30640088c2f22c230dc2808ba709ad004600891311869004660c817d15da0e441bb801117ce0dc461b88d5093a30ac3f3850b04dd0dc62878c1906ee05f4576839115221d5c8e784d2802305f45768c19244230ac008811f186e0f241b844d3872238f461586df21e61d145da84d30196045c0b3446f9ce611bc08b861925cd136626e852089af149422c852289a7143426a845d0a5d12861bb8f2088ff1afc38b851909f21264238846d08fe0bac250872e899b0e24088915088ff11c423682eb08a1117e27d8c3507121afc38b89a708ea11e4611851907a60a7c27c84510932126c300804b03920fb4408445989f630d41c484dd18561cac1f18c1887a3148426e84e107a230aa225c3eb1b8d11261c9849c87cb08dc05c80d901590f8e1f28c350eba1d3c6178c370a020e4c9108be7093a0f8c3db87e687cb125c1f28c370e32144c27c43e5892e0ddc38f873107261d841d8850b0fce48f40be8aec87c713841e8cc23079f125c88543cd891646121b8c509073e05ac80b87e706e241f461a43718a120e7c0b590170fce1cac1b883b0879330dc60c8e3d202e1f9c3ae8a1d186900463ab850f02c612cc09f811f0a5e122c82a8c2315222ed404484df019636e40088e5480bb143c3a4805d0e950f16321863d00950f0601981ed00be20fc8d5436b8032233218ac15f20710c262a5833d059215342a0810880bb16ac82485e300b90be6370922e85eb168c8a242eb8bc616b402542b788b23c1402c42b386ee46a2154c50904b10a7e1eb80c108a5097e2f5920884b30e7c12bd017202618e439d8251818a186491642458a161fda00bc01705f108ee00b8e90846b005c11d4231802e0f4210ec0170ab1084600b8b22840f005c9ab4205802e368a101c0171a4507ee00b85ae83e7005c70e41f1802e1ac20f7c0170c59075e00b8e1a8397005c8ce41c9802e1cfa0dcc017258903d600b80f48347005c315419f802e4be20cec0170dd104de00b915c8237005c2ff4109802e496a05ac0170c69028600b9252813f005c8ad4079802e468a033c01720b1019600b90dc80bb005c348404b802e157a015c0170055010633691ac807b01d421680a480730cf483f403783f61f02003c4fb0a021552000c03703d6001c01e80390b72000402580410e163ffc0f584f500ba033c23686691a4901760f584f508e601e41478d248083005c0f5818b00161c741b6871b06c213d42c2821121a611cc2358449089609cc692867b056d00de003803d031600dc1ee8210806f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8442f940478452011c111432386520c8c1b746a3859e410234bc879110d1a4624c84f8862f0abc81b401387121cba007c013001e0502082c31d062e0412344c37d24dd15361c8922b0a9a3c22340c5011ced19fe10892288cf33a940a28de28cef058c2984205867a081201bc00b006d19d620a87208cbf002c404459f8dc2167a12dc65f04b50d8602281ce85f31d5c17c426d86c209b2337c00b19ed19b60058d068cd3002c641464f86f232fa325c1831e610d361ca92b8861f0e541874281869a0a02322c715243104261d08108840b0e84102463f871e4b8a11ac1ef046918d61b986968c5b0dcc99540fb851e03ea315c37d25ad067e19e819e85cb002c1724627872e4c5a0d1c755034518561c490350c2a030c0ca82f324a917763a7872a8ae733f4324823f0339113e258844f10e512ae25585308a9744342c344ab89f6295427d8b3f174e13ec2558b5708fa152c5ad851b0e3248548398b4e8a9724ac1c9854b163a0b1493981951656042c24e87ef0fca0724292921509c22d3c26b8b488a97147439887610726090c91582bd0fde3e4c3f284850ae61492255c4fb167e13ec9578b5b072612ac1d9922b06e62c749398b2a895713ec9578b5b072613943f387ed0fde404c3ca87e50e76186425585250a9615ce2708b488a97124c2ea83d3088e020c07980af215912ae27d892b08ea11e45a483d30a3244ec06e80d7053e019c015849b09550f0611b93348717062c2ee405d8ea601721c3c71727150d6e1d4836e850715cc1e0424b872249d205bc027074e22cc4aa84e9119901ae16080b6804f1c5c01383872072009c1c3818d031201ac30a827281a71404923406b8c4e0e9c1d1817102ea092c069806b004e13a431540d380d6155c2a8864b1e7a44a414180d30dea3dfa069c18b1eca3b5c7d280d30616255a125cf43004d05e64c389c1143e152c480406b804e0e1c2e18626804f009c313854f02f21e82013c54f09d2009c8a182b8804f153c274914309d205fc013801500d6153c0ad815f0e2e155c2a8801d0b8605e40ba80930c9613e4068844d20921cbc37f868680d744b42a7824b256e189c0c5801d03120e9c0ba83ab0572009c439806b22ee245c75e87030c89092e95b862709d2153c1ad838b074e0e8c1d5824b12c9189e274817e8c3f0e2484f454b86e6152a30dc09326e914ee1c9838f12e513a6093856e85c7062c0c6853a8497155c2a882770c9615240c6855b03121d744e092bd1342287c05486210e2a261c1b982c107661f9c3f487ed202648643e787950eee4c9411789f91282092c32c85eb0e5e09cc34e86ff015e0b8c7da814b01e5092e23a847b1ec6277a035c54f0716155c2a882770c96092c274806b1456140430f851902ea186a30fc54f0746187c4d344e9938e274c0ddc47d0375092e1c484e5213e17ac12589c708fa491c4e9424b8a9e0e241d186b5049613ac274838b00d60d144d3898d0fd240d4160938f128d01ae1c4847d0c4e139427484eb00d64a54923406b8a9e0e8c1c789ad0c5a265435a8373058240d41d9806b12a1189e23e854f07460e3c0dd89ad0c4e13fc9d08a088c5b0e9c0c58015003a062435b8cb306821c0c15d80931d7a24b2315c76106b64d4a313c47d0c3f148c30ec83d0ef6404230dc47508e114fe350869f0a7d185e2fa838d094114d619d85348b83143c2e045fb8a1e42c22fcc6c5221517b636f83ce8bd30ddc81887248b831d64902459f8316063c1d29382844b009c2cf85e9067622e445688bd044a1a742f688d70e6e1f9c3f49017203a38fc27284fb2156170445345ed8bd21b0c11245e9804e22b4112859f116a22f434e833f0ade22e4466838d093a1fa480e88af0d6a235a2e0c17d119916be27d852085bb0e04125c18f03124aaa112c59f068215bc19f8027117a22b445c88cd02fe0e3411288d709f6466c78485eb0bf2234a112c8bd071a22b41ba91290a9e1d6c3a783a70762234c46e88b30fce1c5411786212431009e2cf83410ade05fc12589c1044a0d044bd833f132e0b042b789c102fe062c0c4802702ba170c4e9850107323e8c4dc8515092e133c25491a50b39009e4cb801d004e062480f89b90282048c26e8e871de60b7475d4225868225ec19f89970582062c00a801d03121a7437f86f50e02483c11289d3012a14041cc86b5139a13ec3e88fa3020e26e428a86c1092e10b4267424b8b3e07ac0c58015003a062412585af0dfe1bd43808225012a0f4c7518f991f363e947c28591233d16be125859f068215bc0bf833f0bd2050c2f685c302be17ec80f85c1255e4d8430c85af134e24cc4d4899f0bea11f426e85468b5f155c2a4861703120e3416083ad0fce16bc49d894b128e11f485345c1828625dc4c78981071a13ec46245af8b5e170416e8cf519e6389c9778f168bf7261c80f89a1003a009c0c4814113f2048c7408eb105ba3b4a2f6c59f06820cfc2b7824b0bd217b42fd89ad12a228c41c684fb23363c242f585f9145517ee2cf83410bd2050c19f839307621f9c80985fb1d1626a42ffc4dd13b917ee2cf83410bd2050c1d887e9203a092c80f8a031276466c01885eb0bf227fa2f6c9871342287c1609305203e27e22f4c24b0b3e0d042b7817f0aae1544894854f07121d6c3a7817902ea0e9c39781610c961134238424b8b3e) (ReplayFast.packedGroup 6 0x25c50e87e72026008c00b863b25ca1224095815d052605e447e8dd31d161b141c588f082f33d8c2c3415da45a0b8c3b3890111e223f43688cc48257008c2448097143a1f9c8099017072604ac00b863b055e0ac40c5818d0a124b340b5923505520e84149876702f204a40ae893a82f326844cf84b913b9057650e87e7202648d41c98509202e05ac31c81550fde1f943f687c306ee1c4c0948307061627e449087db09f6148c8cd824701d207d2095c023002e18ec05b80970316063446e8a1d0fce4b9424488a7259a0e8414988b90ece04a446440b7804649fc00b4097802e008c93f80b71462005c01180b7139a0e4c15787851296062c0c6922b0fce025c0d5890b259a17941d089a8812f005c01180b7139a0e4c157894b24561f9c809818b031a140439d8619012e4b3415580e11215025e00b8023016e27341c982af129648ac3f390130a021cec30c827707420a4c26889a902524b6c5014023802e09dc05b85510a92062c00a801d0312057428e81bb11ae28944e6821b055a24ac1258a310ec2008c0bc83a109a226a414a89eb012e176c09540238316005400e802282f3235c0bc821a849706ec05b801702ba235c512821b0e320ea40bc421b939a09dc3c2824b1216134414d8a3101c2086a14dc18b031a14041c983b30fce03848098f390555092e4a5878508fa140c80d85c5018a1f9c3f7901720261f942938525043628c42a592350972280a10dc18b031a0ea49b141bb837614c40ae41bb837622f44e3815d043606ec1258017074e02dc0ae821b037614740c58015003a1d8448c829b2072008e33680231a3d0a6e1c282bc8497005c156893513a61404358421b8376057400b89c7117a086c15689350d6213fc87989b88437086c00b905f0579086e0dd88bd0376271c0ae801704360ab449a88f30a061ac210dc01707521c640bc82bc8377057428e817f06ee057427d851d002e02dc0c58015003a0e9c0dd876104360ab40bc80930cda347c65b81ed115624b4125892884370d141bb84fb0fd24074143821b0bea22b44a8824b88fa323a10dc7e720260ddc27d8a2b0a020e4c647873b08ea186407090d883774a6c00b418f86ee13ec23e85f510d505760dd821b031e154405b87610e3215242ad8017075203d446680a9130e285c4e083770aae4af400a801d02f2057495f82bd0b52167c4d0829b071a1fb47dd87770d3a407c93089f913be092c23d89010cb2197430c85b9012a4d84165421b8ade1af416e41bba4360daa011c1ed0435005e1878023065e02dc3b0836b037614ec00b83450fce404c274919b0bd60c520ddc023061e274c18289c7117a256c1ce84fb037513a64b68a3112aa2892197c32f002d0c3e00b830f065f49cc2b74315818613a2187c01702fe0e142e14241823a26920bcc3852071008e00b80c30c1a13a200bc0170a620ae42ad85490aae154400b8241016e008c46b88bd114e22cc46690a90fce1b0c15488dc8047008c15c801702f2491415c417992ca02a42a7817880470ae42ad85490aae154400b82410cce008c4b280a90d8605e2011c55b0a92155c2a882412459005e00b802302fa2702011c017060a008c4ad4305816e2732011c017117a008c27d8017057224d41be8305061e05d496a91fb0912274c2f5800709c242b44d9430f8a3247ec331913a860b056c0af85c313a614641ce83052276186484d84791366198c2dd4305802a00740ba816f207233bc6708145043732dc88d8d54802f005c187802305720ad405b878512da483429d89730766140410d87e70c323bfa00bc30f00460ae415a80b70f0a0e3c1d987e72026005c4a5920d12a2140479c821a802f02dc3c2838f07661fb4407830f00460ae400b8305062a13ec25085eb0a32483446e848908a211b41e383e10c6216ec4f94315a41a28c2182c38f07661f9c80985010e7618649854017845e02dc3c2838f07661f9c3e59013061e008c15c82b50316063c062817502de09fc1428619002e1c5466286c50672086c4d48305061633ac3ed421b89f6128464785eb08ea175c33e401785724b541c782b5016e2374518801709f6086c25085eb25910c3e05b817d05720ad43c281ab119a25944a090a9045e1f9c18a80c502ea05bc833830f255e287a187c0a9130e404c117838f0e260cbc4d08e8b058227e43ed830f10f20c2c640432f8316063c19f832e862b146424486c32276287c30c86630c8a16ec22a89a100020e8c18a41ab82fa285a011c2b90ce2199c01185192276057c0ba90390b760002046c67108a9008e15c86710cf6115200bc713016e1e140c78017004625cc48890a9045e032c3f381ab069a26b2011c55b0a92155c2a882410d85005e0be92af002a0074011853b143e13ec35684a10d3a17ac00b899523f6057c0ad808d20711b0e31b86c28d9314344c246c3a2761464916817e8d6311f40bb454f8aae15442a4855b0912415431b8517048211c2132c37f04c90ba630c8f62852b14240c5818d068a04a417487e71406031480b9013259a14441f589271e5e0a546e1811725b113a60c68189070a09ca05bc0270a9e22f4274817f075623741a287e7202602dc7a488d28d57142c6e24685831606242d545f386ee1792194c4970a220fac88585d5088a3acc34283610de2407a114d1811a79036e06d80d50056)) (q (ReplayFast.packedGroup 6 0x63225ec51b0e3205a41df83bb097e12f408b86c522c24a7c062861919fa259c27c838f09360a140c4822f058a250a213c169241a00621c5c1690a76270a172c1690a0a0b941c5890285cb05a42138a190a0a0efc1dd82331386233c4c4839305ca12744d187e70fda0e8c80988190f2a3cbc25f86c5022e0bfc91480c501ae03744b3802b09d2058405780ed010e0514492833f1d4913a60b4835d070a0ce44a181bf20cd11663b08018884f05a47a48a130a0a05a41df83bb138614ec1c98903046626241b9849d1cee1f9c310881909ea259a172c50507321b44091845905823c1a119c1690152233a0b4c55f09d208cc2a489b51376275426f817d117e23d4283811f05ca207c411880f0f56109c0b4847b018a1b0c4e445498abe13a411983bf077626d44dd850502fa23d41cf811f09be152490b457387ee02522a7c395023a153a171c3bf07760b8a2abc50b2241152639684be89d316942ab84e902fa15cc11988f9090e11ec044854909be000443c88fe8b3f1b9c17545738466121c90080010ade27d423d80890a92137c43c8a0a8adf0aa497f454987720eec2a4455f8466161a274d20311be13a41c982a90fce127445b8127143a23622adc75d23fd155e0be9203145a486c3ae8a271212096628482590aa31f9c50e454f819636d407845499c023f848dc8fce884f0ee41dd8089084d14ee28382e50e5a38f202ec3a900b9134e36284c5824618d2119c48b0466134c262817d121914ce1ed86c08a4f1d7429744f5a6e212fa278c2c92635134e119920102fa244c0be823309a624242ac84f30ae9134e269839302fa08cc93588ef07a6134c229815b01864984472869d1f7513a60be88a885c70b8c40d84be89a708cc0be88f4846708cc262c75d079911661df83bb0da21312119c3cd04661d5c5198459140a047c3af89cf144e38f42ae812925ce405c4c889ab0c421f9c4b785c50212253222cc52d04661d5c5198509073e0f161e280c502da1ea4450936b09163d8a119c75704661394284848b13aa0e4422c875f14591346089901e88b33c24250824912a508ce119815b0a5a42b2119c75709a227541cf8459249a222411989ba85671f9c15944d187221d5c26887a9242e0acc3f3924d04b2282a268c39106ee1fbc1d944a986ee12661c884d288b3116424883d3018612c449b869d24ee0df4968447f80ea0072237c92702d60e444ea444f8972374a20ec713077e0ef4278877b14390f161f5846e87170b9441187ab11d50dae1d2805c85cb0efc1dd811f097d07360e8833f074207347bd82aa84bb097417243638d3a40743bc432f826e05ea18ac1f706290ca60548ab4862b2db40c6409d87261c54117837501390c3e1878fdf080a3fca187c41d08223f3211fc3890d7e133438b84f90d2206e411f849b0046062c8f9847307f20072185c8790a32038491484f90d2247cc24d81b904364ec423943098d6a113c009430587d6161a175c4972216161a171c3bd077e1f7a16ec48711310b2e35a84a908a21264158c60100450a6e2ea8493088d07b603d8884834307b40d04295801e4452149c4b9096a3b62129c4f517f5092e02891d284770d8c81d42358fde1f943f390130726140427d85b3233508c6286848708d5089676c8ee1096a3b7201fc68b007d036e3d881a0802b005406d421d802a15ca10dc0150cfd084600a847e840f00541754205802a0f1202ec01500b9080e00a830883f700543fd41f3802a08ea0f8c015046907be00a823083af005410e41cb802a08420e4c015040d06ee00a82048373005410141ab802a07ea0d1c01503e5067e00a81f0833b00540f7418d802a075a0c5c0150395062600a81c8826f00540dc411b802a068a084c015033d02d600a819c8143005409b409f802a046a04cc015021101e600a80b480d300540504067802a027a025c01500f100ae00a806680470054025401d802a00aa00bc069228d005604c802303d606ac0c4818b002e005400e80930e063af204cc0170316008c0c48253037607ac00a801d0d0a3dcc7858f611efa026421c843307fa3db40c6853300da44cc8a041bb802e062c011818904a61bdc0d5c02303d6005c0c58015003a062430d418d802e3dba0bcc1471d9505760a3814b1b61008e00b8023044a06340c4817882571b7c94f4027873a227a011c919025624b401185c3004e05f449184ab12560e140af8915068a1fa480e8287006217ac8fd89288257009c011891902fa248c255892b06ee005c1c9850102562454784922b13ba323c49487e708ea404c39d88ab0c3211e426e891d06522482011c023004f009c45540239256238c48c83770722008c1d987e7202e38f40ae892082f30e14061826a82bb0e441bb83b30fce0aa4131892c8047238c495891912460e44255812b122a3c24494850306ee005c0c583b30fce405c809816d018a22ac1e8891700460a92095c017094217ac1c28b28816f42ac80c9010812f070476440238c3218dc7ac892c802f005c01180b70c76057404b88f313a6122409580c5052618e474b87a90d8a22840bc89b91d160e2c4cb412b82ba23cc1718767132e04a44dc4097816e005c011863b02ba157c04b837707661f9c80b812b122205e45048507163605b44d680c505c505e60118489002e18ec0bc415d831606341d3935e8257) (ReplayFast.packedGroup 6 0x44c4c48107077e28641f8890301ca259c1dc89fb092e14548ba89a321521fa43e784c300d50ee60b481250042137c94589e081cb05a40928111021600841dc83bb026e0e9c8f9802b083a27ec26f89e107a6133c51091612546233c03f8deb1cfa039472644cf824a05a40108111021604dc1d391f3083a27ec26f89e10e62233c7808458883b1454033817a87e304940b48113131212742ae87e713f6125c13187b314410efe0b4812507121c5c0108879059627ec26f89e0877b121493b4353892e15d2174c2e90e750d4605d80c100390b962bc85770025084e1fb8dc6824b0494010821305ca28cc27084dd13da17b450242e58712177426e82e484270494010821306a10b2e1e986bf090a0b2c1f68f46842713742708f49043a4e8410989db140226ec28c835324d6260a1a9c50106e639dc310823f12c50d462808351121a273c1c984dd140a125c910851522ea26444d582c1060a133a1a8c54b09ba281216bc13500ce00ac29942478bea1a22109c4dd11fd04960928021043a138426e8213122623e42f688fe8427008409284dd09c213ec10989f51416275424b9175135e17a434e8b4c8427008426e84e10426008427084dd09f6098c4ed83450fd2407498182870d3a17ac949421d82c60b5a109c9b50bda26ea092c1250a0213ec01083b9048e13744dd88cb07260ddc10e811509c228044ed85d5042611d41e98519087a1144643869106970fb4025424780421374092850109f61c4c1dc83bf07760ef447f8155073e1f843ef880d1062226c3d185230e7618e423a8619018a034446586310aea276a10ec50109f61072092c02109c2140427d8713077e0ef40928523106220cc41e87e1203a1dec1a8834b0e4a1a7424b84ad0226087428084fb0a4620c480983bd077e1c4c3f083510bf21ce210ec97f093a26d20dac693087a0f540ce412588ea1612013c22f004d00860108125048e06d438a84fb06a614041df83bd0d2a0d443e286c5043a13ec45f8521106e203c24b83b9077618c488589b4843b13ec1df83bd0e2a140434a834b0a4220cc80e8725107a1dec1a887c50a7a14e429b821d0e6e21ec35343538e2a140427d83b9077e0eec1de88cb0d2a148441b880f0c62276c1dc8352836b0b5c01081b5140a091c09283f11e9228021f8c3890d7e133438b850107e220c48098f290616258a1f8c975119506d609282472742273c1c9838b020e044c4c8849d0fce1fac809879d198a053c36281170a9606d44864247824a00840b489fb048e0b5a1c5d24d0b0d0b8643c84890e3600042dd804b07a60fc2123c169138608cc1c98247020e14540b48a1906ee0ec43f5879d029e045c1828eb2848f05a44e184970e2a05a41c98555203e488450c869d22ea26241bb89a3076217a416087e909d61d8c3e7901d032a0b84391824712850496010838b09ea049413189ba824b04941318a04824b049413188ca824b14ec092854911fe157c9578a008abf049447f8975106620f480e877b006242a449e905f12c5152627d83bb0dbe0b5c907929f0eaa33f42a487e90fde40743f282870a4a25d42f5847508f249f44f382b920c5152630c84fb06ee42a44b5847d031e21ac1d9892f0bd60e34061895927123afa29dc16904c627ea27ac02114160e2c519849702d2288427d89d5024a244c28a9175135e17a4261c69d169a1672086c49f025e04321c5d12d0e9e0b969d08a0a8467145438b9072824b140c0aa83bd077e1c4c27d87df106616ba010c233004213fc16b8125117e0b944e7871309f60ee41df83bb077a148434a8837101e18c44da835387a6356a172c3890d7e133438b909f1e9217742f589c913aa11f406982e4824b048c1a984fb0246045c1c584f511b226ac1d1925f1322239c51383b907761d545198393093a1fb43f7880f0fca18c429289ed08ea0f4c2ea84531abe049426144f58246045c38b8f4909ea22ec1d184cd098513d638b8117099a239c00883a30987146425ec2ff05c70b8c27c446f8a321e821c5d12d0715109e3f2897487170e2c46c899113560ee41dd933314660e4c24e87ed101e18c44f683d31fb50d4e27f83528717497c41789aa86a70ee41dd8521043a20dc40783530c6222ec92f88b686a70d4c92f926b13390d4e10e83b9077e0ef44bf83d306a6356c34a43538772357210ec37304390b5e0b4817e843b0efc1de90a306a20d4c34a4021846608741dd83bf09fe12fc3ba88350a4213ec16b89cf07760efc27f84bf0eea20d4292852109f6008447a83890e2e13fc1dd83bf097e1dd444e89d5099a1afc1c58f4913910e2e4aa82e586162572010c9cf11ea00843a888bf08fa2722171c49b03110b6e1c485dc85af08cc27f83bb077e12fc9368822843b0eec1df84ff097e208c3d581550a7605ac58d835305c613ec0b5839b08de273c4cc895d07121afc10e423382d20b9451081690716240c46784270eaa05a41c589030756270c1198989119e0d143f5879d0fce1f2c40c84bd09d213bc27684e50fda1e543f487cf0f8e0efc1dd8a1309ea250c2a4855f09860544362929f19fa18644b3838f045e4e3c14282d705b60394761455f82d2045c0a29161245203144b380ed071e02bc7848873143115260a9814f0106045c91482b90d3113a6083811109d113d61628195020e13a6085814f022e))) (q (q (ReplayFast.packedGroup 6 0x146438c853917a202c45c74539807e14ec47384e10a7114ee29d88e709c2133c5e3453b8e321464058c38f233617ac06180b1032914e61a68b848a6f323c6394533871e2f5218ad29f0dc22ec20bac03f02aa05fc0ba92e5188a0c545be86b12536455218acc4508fa146482f915524e62fbc1bd882104fb17ac26780c3032a115c12bc00121f505d60bf8155007e13ec5de8175188a095c23e831517de0dec13e8b7d057200c42fa889110d61f243bb86190c56197494f93610322064c2dc86dd0dc2419459c427d82fe00fc0aa84fb02ea095c1d58719177a311423e85190186065427c80fd058a133c17190fb031a30e416384570a0602242708da50bd615146e5827d0a8d0ede1ca9020862b2ef40ba8c4502aa0c54117803111221f249d18864862b49cc5be417582fe4abc5de817f02aa146401f915518920e740ba837d09120edc23c831518710ede27d8523213620cc41b8619203a1e5489d8727018a17ac93380ee82eb1b3c5be415582fe00fc623817518e2055463a929b02fe00fc623817518e20edc1a287ef0fca25d427084cf18b5140e0e592a526d9133e061928a876f311c5e9838f007e05fc0ba8c71172248ac3f787e512ea138462d834d890a0c562b883ba82ab140428c831517a60e9c070922902aa2e4411b83e5032a49cc0158c0700fa0dcc15583498c3239da0aac3930a0248ac3f387ef20261f9439d89750c3213840aa8470862b140407f837306ea301c9398b9082eb311c0ba92af18e90c1e1a4828485df0e3c117924f245505d60ba92e517a505d63678b910726140438a8375245608bc3f387e920261f2c28c8f2f0e761b1430c913b018a05d406e816f01ae09fc01581bf062a301c17784eb0ec60afc160833918590bbe1c98501214a11e41dd8c5a84af31245de893118890846108847d171d08d60109013073a08bc3ed873b0e7209340c3868f0c4a0b6494e421197262d8c47d8b8e812f1d5404b4155890a316a05bcb0b17a64cdc638403f807e290c0be803f1486055422f80b683e30b8c10840b79556055455781f1016e08d453840b7955a2abc05b8155152e139401f8a4320be4a3c52f8617151908d605b8a9702aa07c455684e5071e42a4784919b0fde297c2f587e5018649f494284751aa614920aac0b715621404555803f02fa290a07fc393076e3ca205bc03f148602dc0be8aaa816f02dc0aa931514bd027e07f809e82ab02dc01f8a4302aa117c5584155952e055455680b7007e290c1c9922b0fce14648098955047e29c20aacf49016f05545588aaf09f600fc5218a9706ee07c4556929b14e20e3c05b8f09233611d41248a5e83e300fc9578a4282ab2abc0aa8a970d9e078c5564165846a42a20aacaaf09f600fc5218a5f152e0e4c7848aad02aa4b945384155804213ec1c98f0906fa231c5088c8f2152466c4ee856b0fce17c48098f2f0e76165c34591591026138424140b7871e429204fc07d0281025e73086370dae482c04f81f10b9e19f201fc0b7007e19dc5558097152d02de01f815502c6297c54b839106ea095c5578389016e13b42818aab0ea60dac02e85e31e7a2a3453885eb045e18fc91580af0fce21cc3ed834d0582059409f8a7f05de3b8a05bc257155e0e2454b803f0cee2aac1b580b71519095e52f8a9706ea0e4401f871304ae13f427285031e122aac55686370eb217ec3a58a71074a08bc8548a8d0fce0d3406286c284af1c4c52f8a9706ea0e4401f8155060e2aac12b8aad245617d43f4901d0e46133c53884f58eae4152267c22f0c7e193c057929914fd095e1838aab152e00fc2fd825714e10c1e52f8a97072200fc27d8f09155a1d541838a7120aa00fa183ca970722297c27d8f09155a095e1c8803f21521f9c80b92130d8500fe01f8257262a2aba12bc25714e22ac41838aad1eb6228c3bd90a9152d0c1e367803f9562095c5388a5f045e2a5c1ba839f02aa1c5491587e70fb60c1c80b89270c721424809873b0e72165c34786231eb62ab40628619007e3d24557403f804248ac3f4901d118e48b455588af13ba466c01f85f725050c1e1cf871502aa405c80983070fb50cee164833b25d1099e30586ba84af2ac41338257155e44b433b875d15550f8e11b8615055a0f8a12bc8c704ee29fc54b84cf155614241cf83730766095c3f344cf804214241cf837307661f9c809873b0e72165c02d919b046a1a7c35088408987042c7ab4267956219dc5558267024e2aba133c509073e2a5c50e83770bca1f9c546901720260e8416489270e72045c362833903b64a645b6835083c708d450e409782c60e1404b8aaf06d601743a985e3151a29c479e813f023a33b477181c31dae29fc13382ef02c1025e0b184c314fe0be43ab8a8d027e0474771834114a241549058a7103c6025a261c2d506ee1c4c1c8816305f21d5c54682c123521f9c80b87d3027e0474771830d02ce09e41a181bf018a1ef4156910887e3126c9d843b98d7a2d32174c71909f108761ee83df040a0b8c0c69269253d05a61f584851b99049680982e881cb145424284d709f20a7c24f8188804304940b4821d1206039401083b913f6137c1dd89e0877f141473b43bb9eae0f4c242849b08a60a7c1a8818907de40a21dcc38b01cb056c0b48125138605a409283bf07720e441c7890301ca259a1dcc169024a) (ReplayFast.packedGroup 6 0x3f1209ac393073a3a4a097c1491f5d02fe2e585d1004501961628065017d019e1d3832e80cb04bc09a816f00ce01949b6430f8a4a172407942ed861e0bb21f1c0650159069e11b82ad034d01160228872868f0d1c0094221867e08820d3c385034d0c1611a83e2817f125c1828dc6817302e405f43c1859e0e1a1a6c6c505d50c4e03a90e68383070418643078326225a17dc49107a610fa161c0af05b1080605b91310401027e04f82a08483055c161809c840309047a480b68337397c00e40bf817e00720ccc19903360802120c241007e31ac05b82fb18de0c1c0bf847508f60c4c62b4307988602dc0bf83450fda1ddc28c8307047e2f3a183c389060d09060bf803f016e090423a847d08f23164189c5190941090605b831307820bec1c48241171e31cc1c9922b0fde1f9429284e105963162120c0b706260f0417d83d1007e02dc29b824124561f9c3f790130fca25d4270853b12aa0d345e3453b869a317229bc38907a22e4c5b1929501a5130e24d84c28a6747cc0e544a1853e07c61c4871703e10f060bf803f016e0bec1e083d18a3208fa1e0cc45189211f45de80d30bd63cf48cc8012875b0f94162821a8737021c0a843478c22180c01143078c420c1a18ac45f02fd0c4e98a80b6860f4a5432c42fb82fe117c05b42518626227204bc489012d09061c98532843b1c6428d84f909361a441d5821c840314dc29e40db8dd6115a06cc6f70ba6081494f40b781b2311c05880db161602dc2b78c74816f02c405b850f0e32121c67e864908d648b403d85b107360fea05bc0b701b22f4c01f80db161609041008c750a120f4436783751721080605885c1016f03646388bd3007e036c58580b1016e080463a424181b2311a100c2fb05f2316c18a8c2c81bf037c0b386c50f4e405c4b887cd0fce186418340df872204740b387a5202e1f5c3f3834681b302c4078820101be036c27a80d9075905b61b6908481b3143401f824124561f9c06c855918e60aa458440d9890e1434120922b0fda1ddc3f4901d0fce404c80b85f51e12430c272869d01b2186439d8659161a11ec0b68c5d018a204414f825123e60fbc00e40d9890e08c4916807b01b200ac25684b107be0db21d6cb93143a0eb43f3439b89f20a7c1b640df8162037c10043718ad60a1635388770a75097e38d908281bf030c286848701be460c0dc82498e361a4206fc19507ca48b406f802a84830e4c1c88b0c840302c42d2824901e202c406d820117a22d8c56e85c50a9a1f9c08e8bb105520be45ea4201848200fc854825f04021f9c1b883ac8403121c01f82b90401097e01f90a90fce1f2c80b84870a1a09045c78b09045e032c704828509ca186425091f904bd0dc685487e90f8e08bc2fa886502aa0e6c1e0420184021d5c17d82f91f2604fc23d88631dad092636780b101e20ddc286824902fa090456e83b30fce0aa45ea871906e1092606d80b1049203c21b8c37109f10926243803f0402480c12490a90fd240741bb82870736139407f8b0c8043008429f454780421dba29ec021105914ee010882a8a7300843b2453780421daa281c23903950f06057929915c50e6e1bb80cb24b109061c8838f15b908061bb8b0917a20e6c065820118e60be41208010875b2b4c1548b9285f7124490042d981124e42128c49b0ae903c605885a50162036c16c803f188a121c1288af509ea3124154888901e211ec61c90ad24d6056c5f792610d3a42e2128c5eb0bea49f45be40f195ea13d462482a90f2614241cf848701e20a7c2ba82fb06d903c661c80891d320944078437181860654251906a86db034424d818a862b022423d854e85b3311457a803f177a4cdc9018c4881b705f4058c03f02fe02c406d92e505b10a6e1e9829a85b34a6c22c40db816231b401f8bcf02fe036c28c8c4306ee0e3c0548c03075a1fa43678b8d045e12240aa85eb031f47ec93b8451018200041ee84f90d220b8c0ce80d082ab4074389828702aa430a06dcc6d18860ddc1c780a918060eb43f5879d18d611641d58175171a065408580da82eb0ddc1c783ad0fd21c4c78485f5045e3eec0aac4eb0c9d036e0ca82c5099e041c0c692cb18ad02c60aa817f02ea02c406d92e5031d08d615783c0831f00fc0c7847908ea13ec28c92af062a1f9c3f487ed0f8e40743ca82870bd608d493b8bc6846b008427d82870bd647ec05785f70be21de480983770e260e3c117824d03020db4280873b0e721864312868b046a44ec415815702b20314421906701da0b6436a436da4ee317218ad0a9143a2f5216cc0850c95063e23c84750d9e2e140c78b6281b700fc18a92e509f6326c1bb8713255e2f541c790a9045e1ab4852919b0fce1fa43f684ef0bd617dc3e387950fb647ec34680af22ae03cc126808505b2036a18ac37709f64abc3678c8f1725091e1d182ff0a06072c1b6936c816305540ba8377007e05fc058847508fa11e462c8519031e2f44070929b08e231cc30c8680831f0e3c1b8919a816305540ba817f016213ec64d821118e64a6c0c7421189f6091a0c7c03f09f6326c0c78bd121521fbc3f2852509c20d3462c418f89f63c240c7838f071a186418a8bd4816305d401f815502fe02c494d8211171e078c5c9421186ee13ec29b40b186ee00fc27d80b1042214de29b81e311ce13842678c5c8163)) (q (ReplayFast.packedGroup 6 0x46c55c8a830e2e2a442468abb0732061e43c820082373d24549811b255e2af20c1d26b154d046e28083990402172428a86571cee1864244857120e503a6028811b01d2303c5f3851d03060c546084183873206069d0820081d306049bf848d01d22ed45ee839904660802074c1830fde1f94119820109fe137413292150022139c1cc80e91739060e80881bd16f1060661a90110fde1f94187926b18c9039607282008237046c0c08f49175506061338bb70c3a099c1878bcb069a0e641dc820081d311d409181bd0fce1fac40c879d097e05441f080e9110218641774125891206240c1913b08da181c103411b8236049441e877b202206f45f48f4316cd049608d830f024a13fc26e826509ce3d245f48355255e304a092c2011e9206d45ff411b824a2e9c26e84ff04ce099418784e7030240441aa81230fd61e740c38553029e046c30184aa830f49ac6344181a4d63092092c2010a2a0ee402dc4970b390146028812500b6497c5d4405b871e13ec38f851d2152016c8cd87e70fd21fbc80987cb0f8e1f941328181016217242788ebf0a2a2dbc60880c50bf61864880412580a20ddc27d871f0a3a49440c3812514f2170453488b109e202c413284dd1066001c3e28cc7203a1b3436385df06e21de2092c18700a2494492f8bad0bfe0e4c280837709f61c7c28e80b10b922d7464d83b308ea11e43f381251749061e028838f24a213ec38f851d2152016c8cd87e70fd21fbc2f590130f8e1f941328181016213c4142405180a2061c0084051a55e2ee4028837709f6231438f851d0162466c2f583c8890713fc1c6837709f619ca1e4c1f7021a12240c14187830e0142187c4e10791061e28e871f09f61cdc3f787e504ca061691080b0830714540c491fb08da0fdc1a841818ad60ddc27d85010e76331491185230c4a188c34584e10d4e21c443a853910b620540c28183030230a4241906701ce0932028c4fb0e3e14740288ba117ce42a43f787e504ca02c495781b517d62f8c27089dc80a31c7c28e866700a21d8460886630732172415c8d3e80a30e341bb84fb233647dc2f487e70fd21fbc80987e509f609942e4851d0e3e02c40c380511759061e1c684fb0e3e147413280b1030e01445b941878ad617ac1bb8713045e17c414285010e7633140c386250d161d8c35388710a7206043348878850b2a1c0da91fb180202bc270808908f20c3a0c3c68d030e140439d86250509199e38c8663871a0ddc27d871f0a3a0ebc3f787e504ca21e405845fd85820de43f485fd0f9e4cba2fec7130fce1fa43ed901d23650ade7cd85fd1bbd06de02c81b7056d19761bd871323c5193e22a90f108a505560aa87e88c57157c315464b86ba46c2322c8010dee4a7a2afc6450abe14ea322c413083e10846f846359c06150c2068df68c57393c700461b80fe04f20aec69902ba3a040a48da68c2f471c61d4615818a072c8b045af8b5e008a308c11f25cd17362e680228c1b03143ee460b8bd611d432c410f845e06f48e6810e89db1f9c2768742808b0e247a080448c07041c051422d83263c62115c393045906a62e981a9045517ee1d2937684f709ec7b045f98dc207222f1c1ed08e116be1d081d1067e01a49a1453b9fa23fe420d8e02878308dc1d083c08a071d5c87f44d9822e155a260c37f0bc50ede5d385ae8733137428083990da20d5427387c486ab3a2c0918354872b1dec22443578246047c57441a5845e0b041bc8193034a0d5c3ea42f186fe0e8c19e82c91e4e38ec17b92df25ba0bc4034850284cb13fc26c40b58d7a099419e80b5258d08e61c7849c8383048c1db41b18d8a13020d7c1070222042c0a7811700cd06961ca81c0816b069438c837f24f208e41d282c925be06c40d780b503964a7c29d91608bdb08045d39214870f13fc26e8ba70a41095616483a3070e08e41bf92df04a9178e0d284ae8a07140c01645dd848e14c22ddcfa31512091e162824702de037406b818900563b122b9c11f02a1154e091839a86ab1b4440e424f81ae072a014c379032600a412780af06aa16ea12ac33d0d6e4b7471d8069039638b2101c39f04a906ee39a817e83671b9c1d08381067a080c164869b0aa615cc6cf8023026206ec94881b3003a0bdc11e82f08baf0dd41b98a588b9f074411345bba68e21ca2a9c33d1c3112862a985ba85e30bc425040f18e3e03c22b0c3990ac1172603282008b8f10b48dc45c380de45ba29ac3a10a69080e1d082028ac3048c2b042a7874e0a9a2e0c38f072629e213dc27b0ec50d369578bde837b0dd44454051869a3312026c6ff223101160de8051009a21ca021c043008916ee87a82068b671be426a45b18c42331a2d4c6210b8d155628885548af3125c2bc910a8b2f125c8da809500e201d475945858172056c09886a28af31bc4256457587b2110a2b9c1db027245f22b8cf630001112e22585731b8d157e21284191bd91556371818a8a9f0e341c78a6a81a711f4069454d892e45d22a5c5d32701038e3aa80e28a93122423541b5891214441f585d5036a05a21f1c189017b0f8c05e801c86b71c6411b835a8a7f0654061820e8a7b1a742f4453b819e14ea278c33d09e1019628e806502fd14ee16483388a6f184c302802287c70f8c00e40db9d6e036a257c237055a09aa250c00b26950cbe89b8675095e) (q (ReplayFast.packedGroup 6 0x114a018c263040214c422f92af00622a6c62884fb06f6099410e8833106e40743ca87270bd60ef422b8c3d015e03ca018c531040213fc22f821d006211f405080ef09f60dec3588523104220dc2f58795077a115c1618b7a81df11f422f821d075613742928837106a1e543bb879d01de306c0918b6509d20eec61f40a1843a4a6c28d8249035a0eac0618247058a115c2a283e3031a184c302853700fe0284102812a80632a7427d837b04ca20cc80e80310e4e241452e40ef88fa0c2c30c86590bd6115c06080af01761854077437d86ae08021bac183016d0dc626e80e486d3122431b8e6124161a0c36b804a86c713742b943558c76492a14dc5d509260a6c1e984c3087a0d4e03a835121590d36038813c855f0abc436434b871e251219cc37301fd0c2e28d85fa836b1b440da411b8912046a178c50506a907c628c81f085c7146417141f1899a07c2028c4ff00a10bbe0c98f1282872be43588afa822b00cc0a18b6f16e213ec08a42ed86a24a2a0cdc35103350b261ae8160856f045c24c428581a212848144267874a0ce20dbc193036d095625c8ece834709540d1929e84ab068c3c742518a32092408d834b08d5093e7768ffd096e3f9a028c4db00a1093674583b50689084623e866083e7311c0188c4483d341141058442836b094474541ad8936034a0bbc7e70b8900ce019853081cb060c10040a388fa11dc553409fa0321712019d27301ca0b54019809f02260af493581f701460004185409f836a060c05b82d5006648a4070929b0d7a0e9c28e83810226497c93581f70ec2027c000830b0e820bf42a083dd035a15f488a8e5d1b7a0bb415b8176836b0b541e880328343102c7f4419d9c1e36e425d8df882ef2cc41cc8b4a826b1464408412ba6a216da086ceeb09763f82072c2d525ca00ca04fc369013d034e38c851709f102c661a847d15250196053801c80a313ec01884770a3d00ce298802d816200b40288ba30066098c5e0820109fe29b422f8bc30d6249cc5b04033978a0194019820080cb2f042808a6d08fa019434d84f116c204d40bb8bc30d7607dc08685eb0c1e180474c80e5004502c6957802d00a22e8c5e2851d04ce060c05880338732497c5d7402d81a600b4028803314fa030c0ca8065040213741c2851b07561c6427c82c5048e133c87d82e3058e48fc22b90b52675034e01680510066117c53e8b69220e2fd427d92af17e611f435885f509fe21ac5f78619025500ce01680510065011e111804703d100ce5fb8a7d0066172426e86cf17e6255423e8f5c806729f45fb8b6900662fcc06985f50bd6187c5fa403394fa2fdc5b48489045e0e744bc846f220e2fd427d818317de13741328cc70f8a001c4188833106e186431186250d8e17ac2fb87cb0f8e1e54985853908aa03143d680af04fe09340768033034106167218e752676039c07b84851f1900b6016821d0d7a044c258412592aa3a2c60c402d80a200b2072c61903120fd489e402d81ca06d40fb802d024a02dc1cc819d09ba0e7427d8cc70c3207dc93580010a320b8c985402d836a14740c2839d09ba00b454e8a9b09f616c2016c4dd03ee0e6401684fb033b497c60d402d873a24c477d8cc700221b1430c83a3067a00e4016824f033906d628e81f7036a07cc05881258d36043428a812483e72a7c62a86cf09f60994419901d170608bc1be8e3f0e4e1a742f58837101e20cc3e381f70a32122422891fb078e02bc05d824d032207cc06e846d07c20fbc3188c40836b488454f8c5318aa455435892731705067628c847108e6121464e40f3811211e4079418390f200040b2c48506a5046e3198249033a012c1ee845081d3087425840e583ee146435d9299089a07c205ac6db22e1014602880b501ca03a4534838326fe123452b85c124561fbc3f293a1059608045378477242903a607280b500a203a498a838f0a3a175c1d987e72026255418a8a8681d34dfc24686bb0bd608cc10080e914ce4e8c31f40e989fe0e6407f837524be296a072c05108fa02d49d085ec816b014405a84fb01ca03a4534811b14ae1724241826514d620cc1b182f0823713ec28e8f090062153c44984f10fca099405840e989f605941c790a91e121fbc3f28265040217241318a6681cb014407480e500a202d4108851d16ba4884058848324be2d7a072c051016a11f4326838f214e08042e482b904c614743b0862e816b014405a8a8501ca03a62e484dd11cd03965428bab08fa441c074888b0e321fbc3f2830f242a03945ff40b580a2046c53b81b5157a060c2e480b509ba2a4c80881230fd6081e0ca879d2049060e1c7851d0cae0ecc3f787e5244202c490a8477030506d628080ff24e6195a08dc05108fa2e9c90a9221040103a628e864d0ec20e3c23e82b91f2603a45cf8485245631a43f787e5061d03a623e851d0c9a1d847c985011e5203fc45087e5090a0c3c816405180a203a41d1811b036a2ae45418a750e2e0cf416483830d6e09543978a630bd60dd40de91cd275506d67a4925f1509046e02880e9023606d41038ba907124c545b781bd0fde1f9418782cb17f9081e1d1833d05920e0c35b86bb1c760bdc307860100d20ccc83f865f0e1506d602880e90236497c607411b9e92497c5d58489174e0c3c5ff928b24ee133c05785eb0c7e2dc2074c05101d2) (ReplayFast.packedGroup 6 0xcfc2a581b8822b1c6c38e802281e30ea473240d58c3203143b340b18c56157c058853b082e3f52058c42316a902a60038b7f069e2fc2051c0070cb501a6156926480a3143427c404b86f60ebc35684eb0bf900ce00383288063001c054402d800e006454c4007805a14c4972837100a2012c0188531005a01a41e883930a02001c0198115245627743f78427181d01a602580310a62001c019802d0b920c141cc824717ce078c5f44051800e00cc5418031009614c401681e307a22a12018c02d006214c401480070066014426e84e10402300428a924d09860b5c088806680a3001c0198031150e3044473804b81ca01441cc804b0a0214c40038033005a2fcc5f085dd16d21ac41e88bf480a3001c019803117ed012e003803314f9001e016853125ca060c003402981aa47ca003c677000e00b410084ff09ba00a41c984491f4625143f587ef0f3a1f9490a80f101620e8402580a3040a2ae2025cb1511ce2922014c4dd09fe001c018802900960edc63e404b89ba001c01888e702562af2014c0070cee137401483d1005900a60188b1711ce292a003c04b00d21c7c0f980690e3e0dec01484fb0a0200cc0168521000e20cc2f5901d040e01440c181ba80a300a428080690e3e06c4016803306f6001c2f584fb0a42081c41888191f46080c0a183bd0002038428c922923e613e41248117092a12fc1f0847303720f7422b80c10436305460c805116e9050e0a18ace840f0e1411b80c3058a09cc13882ad01b506c6034871f036207ce26e8374837707cc5be41b180d20dec01480070a3a2a6c2fa8a5d0b9216ec0bf4069809600a403480f118360e64072406981ca01a40148501005a13740788c5108fa1e642928afb106220d440c879d036106de1d081d1002a4e0c0608111059106c61d080e10a3248a48f98117026604b41cd802b06a22cfc0b0906d03a20cfc1ae849503620cc2078c02d07a214c2034c0690a622a74119803e80d300a47d18a8909ba00cc01680f1153a0c1452e8389008a133435f909f0c0201a400a8a4f057a0bba078c029147e2a7454d8799071211dc1658a94805300a40db81bb05c203c20ddc031005a00a40db8a9f09f6099441a829b0f3a3104044836325ca2bf20dbc0290062314c0db8c1d153e06ec27d803109fe13741328123042220d41038b82836f00a40db81bb830603c20dbc03118a62a7c27d851d09fe137410881b7170500a60188029074e3152014c2510062314c62a847d005206ec100867704662bf20ddc031183a13740918525106a1e740a78107061100a6016851d005206ec1004029871200c4629847d005a0c145c184dd0a4a20cc3e387cf0cee2bf426686bf213e17ac300802900d200545a0425180622a7a0dbc24702fd005619f80150a664382092c1eb036d02760948a88805b00b4025c5310a32122408d8249009500b601881250a6200b428e818304023e8c26e82510ec2027415c8f98813b14c40c18201013a091c5d7812b176d0946298818304021374092802d1f46094404e931503e20ae423a8525107a1dec2248baf07460b62128c53100620494280809d005a29b42e084490fde1f940c1803f09ba48544a2847503e229da092c09d00622f740188a79178a239c26e818317a902762988519024a09240c1820109ba149423a809d0236012a04ec531024a02740c1820109ba149423a81f108fa099427d8251005a3e8c0088c5107460812092c5310a320274128839d0a0200b4418883d20261dec39d84490c3209240c1820109ba0494244804ba276152413e804b07da0004171830f81820f7c229427d88a20ef41ef827c824b060c10080310a3a04941d1824705720b643b08f9885b31c5c1c481f1099a427c22682e310e6061417f409d81ca14c416c846f0d9e122428c82510a0200b47d184dd0236220489d83e100f60c3c27384eb09f62a745498a65089202741d187e7057e206414d84bf00024214912869723410c3e298851905b200b4128846f09ba046c89d86cf0912099441e877b0892297454e829b06f2001c00085eb05c6030422a42d981ca14c41288501005a0c3c27d82d9153a0ce455c42d98a6200b4128850109ba0e741c481f1213e11d42f585251d360b62187c4dd04ca16a416cc83d072a2a6a13ec00105c5094613e8531005a09441bd84fb0e3e146408d8183261602dc1328833203a0a6c39380010bd60b8c06091fa84fb0944298802d05b200c41bd84fb0e3e14640c180b709fe1374132834b1066314c80e86b10e4e09f45c142d984a200c40c18a9f02560802128c0e505b200c41c38531005a0e9c62a82390fde1f94187921518d211d41e9825108a10b6607283870062137416c8c5511ce31f216cc4dd006214c401681f108ea12142928837106a20f43ca879d0ef608e46298c4101120b640578873020e054a1d3c46f0a610e1e0188abd153e0e1c298802d04721fbc3f2921508ea07c21c3c183007d0e0e2ae8a9a86d318843084031806214c494d802c81e71c648394097812e03ca018c531255e14c428d8719058600c4095853108be0eac018836901ca081626e88e7068a1fac3f7879d0fca0c3c1028c6486d314c422f83ab0a3600c438c8ab9068a1fac3f7879d0fca028c161d0730401028e26e92150146081627483ba825713ec1c340f38eaa49fc1b440ef88c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e741cd814d020e407c25884ad016e1bac2798e3d09be09e41cc81f302660f641ed8093035606060fc8ebc82f300c40b341719f460f2207bc2e9065e06841bd8df881eb119478a40ef822a03d2074c02d02fd039e947845881b300b410040b39ee605e474e40ab9b76051c6d640a981520b241ce823281530e4c1c78202805b00b41c54047870a4cc2016c515092e0444085815b031200b420e81d9015900b6088810b0312056c24b836502e202b4109802a804f183c15840078c9a109c018835d004e0f24003845904663e8c0c04007804e1934016826308fa17d494d802d084e00c41ae83c90402048c1d586c904860ae41648545034a08740d6824905de036402393610dfe12c40ad811101de4a2c0c680070309011e0238f76804f1b24326802d084e009c22c871901523afc37180aa815319340168427004e116406986c9093602a48b080ab81ba0bda054c64d084e090c0138459251e0c2c31e864303ae034c24d86c90e320ae4054887f02660d44056802b01d102a61d1835f015609d417f8ebf02c24a2c87d837101ee36f40cb4027884e00c41ae82430c9a011418a8233004e02a405982b90592188411682ef067e3de2059c243005a48a4070823d0436010c05982a5057a0cfc0e686f70b9d02ce14481d1063a41a417740a9804e0e2438b83a306de02a491480e1064608ea054c38907461c5c1b782bf004e0c541198715084e00c41ae83790486193415c82c9045e18841ce8d330c1a0a82013c31504661c541c487170746109c018835d06f2090c30c80a9018a038405582c906de08bc1ce8027057e13bc3ee40a9884e1934121803107121c5c1d186c901520af415c828b067e190432380b30b5e0b94359870a81530c541198ebf0402141430c8427048600c402282a101ce08f414c821b0086088417780a9112d039e30c838905920e74013929501cd0a8618a82331d7e080428283a305fe090c2138031008a0e2438b86c906ba0de41c3832306de02cc15082bf05921f8c1ce802702ae056469c8cf301ce032436386cd0bde0662163c5d907a6110a007c00f058e47bc93042f7848619343a785fb08c60d443274155871e08bc0aa81bc825f3b6c0978de0859b0dfc16686af05ed0dee19784091c150cbe17481a1083e101c6fd41a1884610840d042e98c6a150c212840f1fc50ace7b48f6b09763b1a149c2931f5507de0fb832f0cea118213cc74d0df21d2a0fbc32f03ee105c1ff8dfa83ef37c42058fc8833f0e4c846416782ce291c0be844c82cf059c0cf8383007d067e54d844d0a16059c1c8819f152212743f38497247a0be455d419f82ce067c55c811d05820dec389844d0bca47dc55d87e70a0609e453a419fa26211320b3c34f24be2a440cf81671575067e2268127157217cc54d4167953611340938ab902ce405c159416795362c6c01f8397089a42ac08e84e502ce03140cf8ab90a7a13420cfc50f0ea644a40cf82e90e8a131c6e14197832e37446eb4197832e106c2078f80807300e40fb8127172205f456c878911d507de0188338807300e438f873102fa116419c403986ee017426d8ad30a0a03fc5658a391ba61b1436881f7159a0cf41d0853500720af455f885d26d1136e1008a1d0fce405c475405d80ba2b5c0be830480bb2e045c78391242e405c3f3830522622e6c39b855d0022497c02e41438916050a0e1c11d068a13b40e144d9a44a0cd225fc541166912ae76f8ea7028a3792250cdb31dba052c74142d3823e048c57640e78c423a64073803105a60de41ae449980862172249c47906c63e8c102431b8e160c6c2e985cc869f0174573817d069d120e26f8b64800f001c30b4459800e1162129c00704a5078600381e08033001c00c4481800e4bc223ec007209911e60038a8e88ef001c5394473800e2b7a237c0070901117e0038a0e889b001c5594449800e31da213c00715310fd600384e287db001c5d943e3800e2f921e8c00718410f260038c16878b001c61843bd800e30ca1ddc00718ad0ee60038c42876f001c63543b5800e31b21d7c00716010ea60038ae4874f001c57b4399800e2c3a1cac00714890e1e00389be86eb001c6264371800e30ea1b5c00718950d8e0038a8086bb001c5f8434f800e30221a5c00718150d260038c0c8673001c5304329800e2dda184c00716fd0c160038b9485df001c59d42e3800e2d42170c00714a50b660038b4485af001c55a42cb800e2f5a164c007177d09c60038c2e84cb001c5884251800e3182119c007189d08460038c78840f001c63d4205800e2ada101c00717b507ce0038c5e83c7001c63141c7800e2a8a0ddc00717f506c60038bc881bf001c5c3405d800e017460880df17ce30240d881bb0a1614bc541848b17fa02240e381070715037e0038c0903761b9c26c81b117e60174608892701be44b460741bb980a2fcc02e8c11073e485c80b87e70362171406f8b6f23fe303a0d8c00700ba30441cf8c090362301490b875d181e037c5f941b1800e01746088509181214b45f9875d181e0ddc06f8639018a0d243b340df80ba304480b855080bb001c6048bf303621d4c1c4805d06d62ea45f38a83023a0e4406580de83632fcc60783770362235460241b1800e302428787570a5e1c6436f851320ea09120a1c509078904ae1d08385046e097c156932d03a2) (ReplayFast.packedGroup 6 0xdc40be8af3090e143454a800100a21d5c3af8c41187a4cdc5dd81830936061c08f88eb02524b9c3d480930c322284118847106da48d4443918d02220304362864b02c1016e06f920301be031c06a850b00b5031e06f80e10a1a031c07185591605038606f825901c2037c06385a518c9031e07180df021e03cc58280ed018e024a079c10f0002037c2868487055203cc29f87e70b8a2e22087c0df0ade038c06f855b15a20e4c91587e72026037c000850d047e2b6c992818681e7096406f40c78306031a076ca1d01cf1f9c8098e8b01c9038e0be80de81c344c406fc17f01c6078c06f8093049a00b41dd40df82fe094c07181e3072612743f3901301c23d24128854d0402141439d861901ce06c428c824701be05542f5913b091209f2073c17f25ca03860bf8253038e00c407181e3072612743f39013001e11640c182010a0a4c9439c873b03621b1430c83ad01c2073406f8045057a0b6404d830681c705fc071929b0361038e0718755001e1d3c128825302ea028406f40e381ce024c0e3825300323d4c1d780e3241e134c10040e781da094c1b9875501cd03b61a287ed0eee1b840769171021d03b607682510dc2003c12980c301e5043e370800f0a2e07242fd83dd23061864305845681e7037c0ba8cfd036103b60e3874f0031039e3769333077623541d740d583c631748988c6901aa300492f817d01262c1c1cb8b1b1882405c3f3907c81ab078c06a8c5d0aba310206ac17d160d03260a48e88818f00040638aff068a1f9c3f49013203a032456885f5050e139406a8adb05f22c1c1c9873b0c32121c028830f06d9035680e85f5050e13ac3e38377071e08bc79f865d015e4a6457040c9868a1fa43f5879d0f9e1f9c80980d515b64c9406440d5948203541568ac5010e0654083939702a6113c06440d5846e0e8400080d506ee06541c280c3020e0dbc13582bf0e0d03567178ae081930be458340c78ad20802049cc1507a2024c6129203184e0f4450e87e7055205f45754093818e0b6c0498c26818f05f41e840938126121c1e8409395d614241e8839301262f8c0938c2506ee23541d88e77183e1f9c80b80d50c71024e575850907a20dcc04988d5033e1aac60f409395d6142415b408583060c7404287fd25120c74049817d027d024e04291a7063a1ff4443809300fa41e40a081010dfe12b2049c20b063a06fc1aa8019007e045c10281b508f10216105831d037e045c0428093088a0324063817d0c5103261058093088a021418e807d022e039c0f3832d1e9a0324868929f212e1d3c1d7837109fa12a412840e78416024c2228085063a06fc08b8341027e039c1e881bb0c5a0dc2073c4f50a89032603e81e7065a1d1c7a640c787760f440da81e281270c741048f4e810b082c18e83fd01ee082414a40678126026c03a843c80970e342134043a5ca0ad2010c505004100ce0198f49001d00ce7a983c506ea0994019834b0086003c7d182070eaa134c9074043805a0ed2010c02d007d003e0b3800f0596031c1b58373008609c41c6849d0fce1f4c01083990bca189c84e82108043010c13880c7004200643a780e68043010c13880c706d600841828019071a12743f5879d08921d84025851b0d3a03cc1db812300ce498424181f280cf00643b0851b008609c4063836b0042003c16580f3076e00a41c6849d0fd61e743f487cf06e60b0416a8107035e0444085802b05be137c03392a300fe078416381f28043003c16580c7008609c40c183b71f46417c108400f818e0dac021827100420e6400780e68043031c02181c304e1003e050836b008609c4063830503860e6406483ab0a3608bc13b8373071a0b0422f81bd0fce1f2c3e98183076e048c0e0830d0d8a1b4c0e2920f253e1d3c30c844922021c4c0aa804b018a39fc2f8869d004205ec0ab81590a8e003c0b382b9010a1a92073c2111f46060c1db40c98422010c13880c71f460392063c179069d010e0bf80c7256a0dac06482cb02f20d3c11c87e70f961fa41c780c70746010c224830b0e261b8430c8281048e0c1415c8d21271d03260b38019018e1d3c07340c784221c541d18179069e010c1b58373072612743f387e9202603b416581830402141473b8f2f0d8a031c19882bf0192091c15c40c99a4209ea063c21106d60e4c0bc834f02ce12743f3901301da0b2c0c182010a0a3cbc36383731cee189431187cb08b2010c22f81bf048e0c1415c8045045e0904785827f018e03240cc40ed81b2010c0bc821106d6059c22c834f06e60e4c24e87e720261fb43e183890e2e00642828e771e5e186436280ed037e07740e882e30932021c0fa8dcf03c20a348cc82d1068d03b61d18335066205bc11d404382fe00b4076816708b2006437f801307120dac108833f05c60cf41a7808706e61be438b817f0402141473b86192472043c0218237058a0f0409b8dae80870af40f08a8b1b7e3ac402181ce821f059c1b580ed067e0cf422c80190dfe004c2f5817f0596091c087805c81db0dac0bf816700620d3c1b981850032146c8b080c50dc20cfc38185fb05c6033c043834504ce192c3f487ed057e0b3c3e7879501da02bc0b0810702220b7c09b939903220602087c1e1021d06160b38031063a0c64190811700320e943a7833f0e061bfc1718087068a1f9c3f5904b202e)) (q (ReplayFast.packedGroup 6 0x3c2c00180351e1e003478a8f13096a1bec78e4003806a3c3c0068f1504163bf42d080051b7e018478980031e1a002402d40359e2600146df80031e1a016c0068f15085e01640a58e8d02b6389c07580051b7e3c4c0018f0d00b6003478a842f00b200d40c881ab1025000e0028dbf1e26000c0a9813700b23c3c22d82570075000e00180051b7e003478a843500b23c4c0758e2702b600ea001c00d1e2a10ac787843500a63c2c0428efd0b42000c0028dbf00c205ea001c0051b7e3c4c785805f1e3a0c840a58e8d01f201844028807101644444138783030a023c2598003027e46340b180cd1cb1017e789800500be36fa029c00d1e2a00146df8f1300a610ac7878f0b0df63c7402fc32b096a05e2029c1eb000a36fc7898153026e022c02c8f0f1cd6123c010400d800a36fc789800d1e1a014c02f85832165017e0028dbf1e2603cc2dc81eb1d7a07a478540538b7200140588dbf1e2603cc221858f034100360028dbf1e260034253803b82963a32006cf1b0aca3c2c0068f0f00fe00146df8f1301e610a42dc80851dfa3af402f85952672212c42887f1104e46ac0a583011d1a41e42598184801b00146df8f1301e616e4030859302963a347858053001a06c499c400d81f207ac75e807d063a475c7a881e7003a08f4153400982f20602002c0a5000a10b478784391e2a164c006806d1e250016786800d014a3c4c01d8e2700123c3c002806d80da05e64038827030901b6006817901490016052806d1e1a00ec7138009087a3c3c2d08efd041a3c940d291670009002603680a500120fac002400981ea02942198f15035e002207ac07522dd002678981eb001100ee786800d014a3c4c01d8185104a0632006c1b500da3c2c0068eb1010a3bf42598005032603d4787859b035906d60068eb1014a3c2c03684b3000a10b478781b522c903d603684b3000a01640528f0d01ea389c0c98f0f086611a40dd8f1483273c2c03680a507c217840df40f59e1601b4259800500de3c4c0ad916f1d1a07ac10f919f1e2900360528f13096e3c3c2198f15085a3c342b38f0b1516453477e859500da12cc02c800508d203d4037800d0326389c425916f0fe207ac091879a80db3c2c052843b1e2a10dc78684311e1e07040f582091dfa01b479541c1814a10c478781bf08763c542c984371e1a3c4c100851102f2200c82387f31d1a0d8475941bf9e2612cc25b81bf036b3c4c25a84b7036a3c720dfcf4f1d61029678980a51e1e04cc78a8f1f0e063c2a0dec50b20e5029603a866f014a01d478985a71e2a05c48c58f0c837703d400641b7a0461fe20dac3211d6106c6877884a835f163c0d6c4691e3106ae823818c834b16642d08f19019e3bf20d0c45d1e31067e60c811d15f1065e11281971f5212ec7db4197896e0a4a044c1970111019e03380b0833316b46de4197832e21648064197896e12d477c408f87fa023a0c9c3fd0b7906461fe846e831b0ff41e5418587fa0fd20c0c3fd07d105ee1fe83e682f30ff4860405b8836016a0b8c41900b5022e045805a82bf11ec02d4159882e016a0abc41500b5054e210805a828f137c02d41418822016a09bc40f00b504ce206805a825b102c02d41278812016a092c40700b50466202805a8227100c02d410f8802016a07bc3ff00b503ce212805a81db108c02d40e7883e016a071c2430249025e04b8f7481c3104c02d401980320082056c119096e12d476a40899fee3fb477484d50972080201ececd023212e47c4403781f204ec37390f6805f022402d4023807a00dc0058697085200842868471006e0084286858900aa002c34b80e10ffa00f401785b50102008c2f3886f211e126c00e80ad03ca002c0af832480471a4401140e1806e008400585890d2e00f4214850d03dd00f60058467001600bc0fe85b5007a03640059087231a037e24b84ca806f002c01781fd0b6a00f401b80df02b61a1a06fc00b0d2e10a401781fd0b6a00f401b830308ce1a1a06cc4a10cf2051c0a48da881ab2d4c06a8147029636da06aceab1d0a05246d540b18162111c02d4097812e3dc2063c49b08fe40a2060c2850372034205dcaf9023e311204bc6531ef1024e22280f700b5015e1ae83b902e208ca025c44103ee016a014c0310043008492f80e9007e008402b802905ae012c362842706ee235494c8395015e483c94f8755012649cc19c863f0c9211da025c0210d7a044c94c84790246012c02b802905ae0e04213817f06ee0ec41d587e70fa60c4415f93af05fa0d0412e887c8127003c16b80210bea49cc19c4057840a11e4073802905ae109c39b8478805311e4014820501263a2c451877b00ad024e06c817e80af0d142134029891a00860bf8021005200b401f8247092500a60508021884e0d8c1b98093040a0e4c1d887ed0f8603a401f8505033e1b1473b861911aa0e542498021012e04b409983a306720d8c01481b706b20d440e5802b05c205841ef819306be05bc02b82ab010606fc0fa4097884e0d8c1b980e9007e23541ca92290041024e0bf929b00430ce4213836308ee024c007817505ae109c0de87e72026003c01082db040900867948f5b00420e52049c42706c611dc0de87e7202e3d2416b81550bd60a6c04b848923f600040c380bb018238f424983950746072c13e82fe80b7016c1b8921b00b6) (ReplayFast.packedGroup 6 0x39a41ad403b832a001c0098343055a002c1c282370062056c1358217012602c41f2850d04ae0fbc83b4031890e001a005c007002605f402181a7001600c49aa807101f202542bc83cc8063002c02181a7092e112a005c237009a010c0d3800b062600c41b3803b02da0a9201dc0070a1a069c189823700620d9c1f28469018e13e2005c043070a002c10a8027818612ba005c0070086069c009804d00ae424c24583cd031601bc100817d027e065c28683850bb2088c21e800b21f6009c0b0923f0075015e16e80068087001c286838500850136003850d070a0ab4021c09b1c8a122c037807508d900ee76080b8806f44c4003401380260652019ca4f146e15745264031a3ca0a8a009c111002500b62bb81fa8027001c0168031025608dc1d0838504be042c01b803b02b6004c1398033079a472a01dc02d006204ac01b870d0e1e1b940eb815b046e0e143028272806f092c179870e8067001c1d086e5066a1c2438684a50b46169c030808a806304ac003803b0ebe00b411b83a1070a097c0be8031006e128c7358061006500de00386fd046e0e841c2825f02fa3a3c019d0f700ee0aac2d180328063001c1b08385046e05f401b870b094e00c201bc3a104be0c9c01b8d9f06de026403f8575000100ee016823707420e1412f83350dca00ce00380c30a6e14b422a40318a5a019a016c007067e08dc1d0838504be0c041218235018600b413985370b1a1b9401883d3094e128c04d800106de13e40de83190a56080438281471cd60674159806305060222018c0c3005100b619f80c301b500a68358006804308dc75c9036803300ec003401585f6001a009c2af00f2182418b4007800e0082007c07500e216ca003c007008605fa003c17f0062001c007801925ca001c957801309023d2401680b70c9a00cc83e87eb0f3a005414d817a802b001c326801300660f8c19483ed002a055200cc6cf000d003e0038f4902fe00b405b92af0466004c1e4835d0ac21f643cf812301220292003cf5300320e9c007800700ae065200cc057003203a4100800f005201343b0817f034649841a287eb0f3a00bc0af80a5063e162a026c06b06e60d143f5879d00ae0064074820102fe0c54026812300da0292026c013068a1fac3ce87e7202603a410080dd077a045c0b78173077e029430c905680530064074820100ae0d143f5879d00520294026831500db4664930404d803203a41008031068a1fac3ce8029014a015c3b0817f002615140ca8043057217640269260805301ac007805701d208040918029014201b40bf81750026065419440a181d208040918029022e05fc1c7800f068a1f9c3e5901300ae03a4100801301ba4584062819510e60ca4057863f220219443cb406d819a0992035c03100ae0ea40ca803100d603a410083450fd61e74009806d024602943f3901301ae146c1d587190572028423a80d3053e12f408087b5276204d2050c01301421ed409a83f101a502862428ece80d700c40748201068a1f9c80980132536035a02bc17f0142015c8b0810b0222062202bc0a10062004c021810701d2080422c80570e3e0d143f387e90fd6404c3e7879d01ae037409184c500d605340a786cb0da6220c05281eb0bb203ac1e98ee481d7159486f933881bb004c0b1800f077a4c9491480288143010c018801301d2080408b91ef01f24ec40508057068a1fac3ce82c70149035e0368e8b06910286050801301d2146c38c80f9276247bc08b80430402003c00383450fd61e7405285d921f6110a066c0130789024624291e901220332054d22701d6390c0a48e22814703cc0738dd4813f37647c781531f29025e0a9812501c237aa022c391013e05aa014c47300260fb2013c6f121c5004e00980430a3602d437085fb067e17e431e86b9063500562f585190912063a009c01300860cfc2a6829b0002146408d8549261613e444380dd02de1362009c0430042116400c9199002602d401484cd004e1b9400a4029801e010c010845900324664014854d04020e8c0548247000e028c15c804507661fac3ce809705fe045c05285d921fa079204bc16f00860cfc12380dd01ae0ae401580b2800f001c18440438322010c04b829b0309025e0be8021031a06140c8819302b607c422c809724ee223c2bf9260832706141e9818d08a506462678185831a061406181950a32095c2294185830a010e02182bc830b05f4010802f013600b40c28200831b12240be8021090a00bc04d8019005a08040c6929b212206120c6c17d005a0804010802f0136116498a82bd030b051c6eb40ad8df200f6056803c8303009485d411982323f3c6f681371f8904660c0805b02323f820c0cdf7021e38020bdc123014905e607081591c19054607681459d5a051477841419c1a04b47f5410d8a16460411487f881e33ec46f3812d1f5502960a3802f02a100ee049852d0076029409b81412011033626182ec817f12441e984c3087a0d4c05840a59bfe3fcc0798fee812f003c9b08645012d023e1218379220d022e8c682aa80db00a41f140618a1639c202fc24f021a12e425a8ee680b31b641f59319017e1904235405382b6036201dce111c2a04cc6ff4035806a04cc0878fdc806b401c0898fd8801b1d5c0784009828e0802002c7032435000e0028dbf00063ac40a48f128007))) (q (q (ReplayFast.packedGroup 6 0xd32002c069000a002401880930136001c10080b70092025403882190159001e00280090062024c05b8049012a01c40078006801300c404c8005011a02c403380090b021b2403c80a10b3a13dc3648249018201ec1fd853f097d00263648067011a001402686f90162000410081470012221c00184f904ae126c00b8199231a11c200bc0d5010a054432a8563006a372c00b8db8811b171c03ac075017d021605580c91c15019e0338031010a0132032cc1d023a2bf2027c04f00c9021637c82ea81032bb40398b1680fb0e7c04e4045823e0112021c04300623bba021c4750149008e02480be802b030c00a401d857a00f200ac53708a9000e0f586c9006200540018023008600741f78041000601a400a801d07f200b403d806b03d600c401081f880973e3412a8f90803b07ac36480150006010c1e9801c808701f4735401d80d200040f58015000600c4021805103060f7c24d9089003a01ac1b680a7011a0aea021c03103d6005400180230083028c04f402380ea44d2001c015006207ac22980f5000600c4058400383d6034c01884530086005403480030b4e19ac00291cb086601042d54015806207ac02b8089002a010c229802305ea170c21f401580ae07ac2b68031011201a40f580930cca15ec2d180150bb5008e02b803108a6170c025400383d6033c2da8003004600b608a83d50001008e0f580cf00460204001913507ae014401880d9019e3894040819b01fa0212011c1eb0d2e033a001c1eb019e00c40408003000a114c8b780b0800707ac0678003004601e4735402383d6000c06780310086114c0168051019e460471283a1010200c4364804d0dee0d4408081030665000e0f5802301b2033c0408031000644d48b784528047033c01180d281b3033c712808100621b2407d8f4b051e1d9a001c0d90005033e02b80cf0111036639e8dce812f10fc04b408582ba021434340a38146375c0768f8c81af3e340238f9881a7010c134802880ff01fc0494035806a383a064c1450296032200bc5910b7e433400b40cd8d92178c04440bfa2da00a205ec2d3185604745844083809202f2037c6c908d5016e30d813f059e3a7a015cb39023e2b0a004c02b00b6002409681371ff500ae015805b00123f940a9814080b700ac02d80471fea04dc805402b80de00ac02dc0471c2d00ae015804700dd00ae015805b201501be01583c702f202fc02d8e04808700c4228402b8086002403786c90062114401585a704ae21e46de8005095501be6c48d630af607ea015c02b20010026656887900123832021c0431c1a039c0188e04808703b40798ffb008e402a01ac147008601bc04180d31fe2033401a40d3826605c47e580cd8092025403880c68107020c6fe81331c25020e09b80f31fe101be02180cd010603cc0378047201d033600480cd01720022066c04300de32d483a808a80df01bc80180f31c0d01be07381531c25010e0a3806f0062001410083f7008615dc2bd845080df03340a3806f196a061a037c147005e01bc01f404381a6010c09b8faa808703340788043028e32d416140d3910a00c403381fb019a458c264812f01b203840a982571be50336066916d012a012401440cd828e01c403a80c789aa0802055c0e702a602aa05fcfd702f23fea05cc0670b2d02de05c80b6817b424c02b40978232025c08c80bd1bde03dc6fc40bd823204b40ac8fc6817302f407380b8817b02f409280e11f9102f67e8810f1fc502e605b813302e23f1205bc0b71f9e3f1c0938fd4816f02dc7f081131ff102de07b81571fd1001e0db8006815f02fc0034005800a001a052d185000d014602880068143149c003409d8286001a04cd201000d022e2ab8006811308c4003407d8ab2001a03cc5a5000d01ce17c800680df0914003406d8552001a035d22d000d01a690d800680cf142c003406382fa001a030c75d000d01663ab8006809b14bc00340478a5a001a021c529000d00ae0a990048043001c28683dd03dd004e04e8a9e801b001c243850d08da0a5c118400b800e05f411b83850016004c021800d1c8a00840b080b9008e0e8412f81dd059e03bc1b784f7235e0414196802b04da3d2c1478dc90a5a3cd2023c343027e014a015c5770afe1c2a010c00d07ca00aa006c0470026002c0ed834303be01cc03e8081008608041c2800d00a6065c01086ef1cd21c6c1464047801601cc03e801303b60d0c1c2805302c1010e009800b070a010c0b0804710ba01340ed807d0686014a026c0070172161424f810c8087002c021808100fa125c6e340438216002c05c8021051e044405e402180260e1408880208077001c1f58260804f122c00340138076004c005804300160e140ff80268087001c0ea82ad03520454028403b80160e140fe80268027002c0e881d3034e0e1411b84f7247e0dbc14e849b0179002e0ca80072436001c0ad852d000e004c285800b20d6095c02c83eb0fed004e003803b001600dc009838502fa0654006813f040201340218db302460d5c5778af1089e378a026c11f1b66013409488eb073e405c3f380611512127453d4061805e021c0348b2f0aba2c92026c043009a00bc0438069165a1574737404d950e157454f404380860134525824d147d0136017808700d22b0c1268ac8808728f4017808700d22b02006c007001a) (ReplayFast.packedGroup 5 0xe7c0b592e70f5218644508045246a1b14468859f2319004e03c800f15f201846298509073e065408380250026007c0cf8049010e0482012c0c32516008a006c025001e00b401880031586060c100809102be00bc032814701ae380408b8357001a0cdc468402d8006008c0488ac2804b0094016806100060254011402d801e4cdc0018b1f0122008e36480310002001429f802302b6083a012c025001e11d404c815f006601f4001816909ae2d0404286470aaa1764016803a8067003c23a809902be00cc00180948067003c100815f010a047c9738619006601aa015c33f25d1009601c8731011e08040128003023e01940488e6e804b00e4047803f0d9201e40348031006e02d401286c50de23a5c0628471013a06e40ad83dd096100960018031074200ac19f88d125d2024402d8025059e062c02b402b8d92080401a802b1a56012c97384f9004a18641b6408f80fa161a01cc03f0072023c2c38093026201cc0d98bf70dce2e0c01380a706a2026c04ac0911681024e373807311a2000c5a0408f80f2080408f8065004e024c0478ece812701cc2618003069a024c5a0408f81220af2032c00f005e051c03480471c02060477540398072019401880031682060c0488201027e051c775406180e600e2022c33f03a208ec974403fa4e6002a01cc05904c604fc1be80428067130c0c5401f8186027a009c1090015003e05180130002003c43c8147007d003e007801380c6059401f8003012249ac019400f800221e4364803f0b3a125424d801305e2018c03c86c9007e14140078393000201a403080310006059c29f865701fe00e400f804520a61f9c51b8a3d14761b1480983a103a223449c1873b231a186411d403980f2003c01c808e80271b2400780010062018c525853f0a0e004a047c00f072628e452c806d04dd008e03c82b90d0e02cc03880232175004e0228a66801f01a403c801300c22a740558063147e02b453680a5001e00140008183007e2a7c0b3800300da293c444933d06762974028808f0bea12540a3811f0e464b9c3b4869d0c321b1404a870a815b01e40c1803f014a2a7c1b481668157000c0488a4e814f04e497540a580e6004e0098a9f014701640344013802600040c3801300022a240288495028e0bc2009c01300c628fa009c73100fa004c01f409f8982002a00ec079003900860188020813b00c4327409b85aa038a04ac0310199024e01391e8811b10f405b405d80f20172042c027053d01ee03c8b5880cf01e4563404d80f22d5a024c079167900d603c82bc802f01e415d400f801e0e7c1c88a9e801f28fc1c98a4a80131b2405040078d52)) (q (ReplayFast.packedGroup 4 0x5400b800b059a0b9c74a4009886610ac014800700d21c0c02940038006001c03486f7008e0004007808b001208040f6804b003e00d400685d30025002602f80c6800f001c00080310036008c00480b707860062004c00901720602004c0230012000404b801f0112015c12d8077009e1152011c0010046037c30d40238002006e0808050800f130c0138007003604f409d86e7079d006e038807e800f0f4c2ec80270036001c21f84c30c35006e2e585d1022a009c011905100360d42011c3f300e2025a008c28f05220042007c15f001d007e364853e80371b2437140138d9207ba008c6c908e1003603c82b880071b24009800d002200c400180a1003601ec026806d0aa1006e00680110d9200c41c881830122080400092170a7e405c0bb805c80231b2403c801b0062000c050809900ce2c5458b8377143a1f9c809818301220804011859d045614146e9849b00221cec362861901a2463400290e0803701e41c9838d0101004e03c805904c601cc09f80bd008500363648079001e003457c806118a6004c00f8bc10572032c6ee80310046186423891f900de01f400d80290c3602ec2e380a91b61007e03c806118a62be400f80110252039200fc01f0006012200fc07900c2314c57c81d1067e007c08b917d0175007e01582cf0a12) (q (ReplayFast.packedGroup 1 0x7c02880070b8e010401a800d0022089c02a849b03160082003c0830031000e0038069008e1c0c37b86fd000617642e5800909aa080400e803d032a) (ReplayFast.packedGroup 0 0x318069008e000c0578001016201d40464001815e00140008069008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32020 : (runProg 6 (evenMask 217) (s32020,get4 s32020 0) p32020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h64 h72 h76 h78 h80 h96 h102 h103 h106 h108 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s32020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7803,(R u1 Z3 1)⟩,⟨Z1019,Z4679,Z1019,Z1019⟩,⟨Z1820,Z5616,Z1820,Z1820⟩,⟨(R u102 Z2768 102),(R Z6856 u108 108),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u65 Z130 65),Z3857,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1170 u24 24),(R Z4833 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2052 u38 38) u39 39),Z5890,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2889,(R Z7176 u24 24),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z447 65),Z4234,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,Z5272,Z1360,Z1360⟩,⟨(R u45 Z2385 45),Z6388,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3093 124),Z7491,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4446,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5460 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2554 113),(R Z6636 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3357,(R Z7643 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1036,Z4707,Z1036,Z1036⟩,⟨Z1836,Z5667,Z1836,Z1836⟩,⟨Z2796,Z6918,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1195,(R Z4862 u72 72),Z1195,Z1195⟩,⟨(R u106 Z2170 106),(R Z5988 u28 28),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2964,(R Z7233 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R u12 Z520 12),Z4290,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1396,Z5330,Z1396,Z1396⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6449 u24 24) u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3175,(R Z7512 u28 28),Z3175,Z3175⟩⟩,⟨⟨Z907,Z4494,Z907,Z907⟩,⟨(R u93 Z1590 93),Z5509,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),(R Z6730 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3460,(R (R Z7684 u24 24) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1091,(R Z4774 u72 72),Z1091,Z1091⟩,⟨Z1867,(R Z5716 u96 96),Z1867,Z1867⟩,⟨(R u103 Z2829 103),(R Z6974 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z4008 u72 72) u96 96),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u29 Z1255 29),Z5196,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2212,(R Z6060 u28 28),Z2212,Z2212⟩,⟨Z2990,Z7318,Z2990,Z2990⟩⟩,⟨⟨(R Z562 u76 76),Z4350,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u124 Z1454 124),(R Z5372 u96 96),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2506 113),(R Z6496 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3243,Z7529,Z3243,Z3243⟩⟩,⟨⟨Z941,(R Z4534 u96 96),Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5538 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2651,Z6798,Z2651,Z2651⟩,⟨Z3510,(R (R Z7731 u28 28) u64 64),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3820,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1134,(R Z4808 u72 72),Z1134,Z1134⟩,⟨(R u103 Z2011 103),Z5781,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2868,Z7087,Z2868,Z2868⟩⟩,⟨⟨(R u103 Z346 103),(R Z4048 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1329 u28 28),Z5237,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u12 Z2260 12),(R Z6232 u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3032 124),(R Z7351 u28 28),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4398,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 Z1488 93),(R Z5420 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2522,Z6548,Z2522,Z2522⟩,⟨(R Z3314 u96 96),(R (R Z7567 u24 24) u28 28),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z983,Z4571,Z983,Z983⟩,⟨Z1765,(R Z5587 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2694 49),(R Z6831 u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3595,(R Z7769 u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R (R Z7822 u64 64) u108 108),(R u1 Z12 1)⟩,⟨Z1023,Z4690,Z1023,Z1023⟩,⟨Z1824,Z5643,Z1824,Z1824⟩,⟨Z2773,(R Z6862 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z159 12),Z3873,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1175,(R (R Z4838 u72 72) u96 96),Z1175,Z1175⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5938,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2893,Z7182,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z491 78),Z4239,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1378,Z5299,Z1378,Z1378⟩,⟨(R u45 Z2398 45),(R Z6404 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7495,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4451,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5471,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2558 113),Z6656,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3378,(R Z7658 u24 24),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1040,Z4716,Z1040,Z1040⟩,⟨Z1845,Z5693,Z1845,Z1845⟩,⟨(R Z2810 u39 39),(R Z6948 u28 28),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3983 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1199,(R Z4867 u72 72),Z1199,Z1199⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6004 u108 108),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R (R Z2972 u42 42) u60 60),(R (R Z7247 u28 28) u64 64),(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨Z531,Z4298,Z531,Z531⟩,⟨Z1403,Z5347,Z1403,Z1403⟩,⟨(R u80 Z2470 80),(R Z6460 u24 24),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3206,(R Z7516 u28 28),Z3206,Z3206⟩⟩,⟨⟨Z922,Z4506,Z922,Z922⟩,⟨(R u93 Z1594 93),Z5517,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2605 113),(R Z6753 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,(R (R Z7698 u28 28) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R Z4782 u72 72),Z1105,Z1105⟩,⟨(R u102 Z1962 102),(R Z5742 u96 96),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u103 Z2833 103),(R (R Z6981 u24 24) u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z306,(R Z4026 u72 72),Z306,Z306⟩,⟨(R u93 Z1281 93),Z5207,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2230,Z6116,Z2230,Z2230⟩,⟨Z3012,(R Z7331 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u12 Z574 12),Z4356,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1470 29),Z5380,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2510 113),(R Z6512 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3260,Z7537,Z3260,Z3260⟩⟩,⟨⟨Z958,(R Z4539 u96 96),Z958,Z958⟩,⟨(R (R Z1733 u38 38) u42 42),Z5546,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2660,Z6810,Z2660,Z2660⟩,⟨Z3531,Z7735,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3826,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1140,(R Z4813 u72 72),Z1140,Z1140⟩,⟨(R u103 Z2022 103),Z5788,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2876,Z7091,Z2876,Z2876⟩⟩,⟨⟨Z360,Z4198,Z360,Z360⟩,⟨Z1344,(R Z5247 u96 96),Z1344,Z1344⟩,⟨(R u45 Z2300 45),Z6272,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3038,Z7367,Z3038,Z3038⟩⟩,⟨⟨(R Z746 u16 16),Z4404,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5432 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2526 49),(R Z6576 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3320,(R Z7598 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z988,Z4576,Z988,Z988⟩,⟨Z1789,Z5596,Z1789,Z1789⟩,⟨(R Z2731 u101 101),(R (R Z6838 u28 28) u64 64),(R Z2731 u101 101),(R Z2731 u101 101)⟩,⟨Z3615,(R Z7776 u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1027,Z4694,Z1027,Z1027⟩,⟨Z1828,Z5649,Z1828,Z1828⟩,⟨Z2778,(R (R Z6868 u64 64) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z177,Z3877,Z177,Z177⟩,⟨Z1181,(R Z4845 u72 72),Z1181,Z1181⟩,⟨(R u102 Z2067 102),Z5956,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u113 Z2921 113),Z7205,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4250,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R Z1383 u28 28),Z5305,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6420,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3105,(R Z7504 u24 24),Z3105,Z3105⟩⟩,⟨⟨Z883,Z4463,Z883,Z883⟩,⟨(R u29 Z1556 29),Z5497,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2577 49),(R Z6672 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3385,(R Z7665 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1051 29),Z4730,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1851,Z5700,Z1851,Z1851⟩,⟨Z2818,(R Z6952 u108 108),Z2818,Z2818⟩⟩,⟨⟨Z259,(R Z3993 u72 72),Z259,Z259⟩,⟨Z1234,(R Z4893 u72 72),Z1234,Z1234⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6020,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z2979,(R Z7308 u24 24),Z2979,Z2979⟩⟩,⟨⟨Z554,Z4316,Z554,Z554⟩,⟨Z1408,Z5353,Z1408,Z1408⟩,⟨(R u49 Z2490 49),(R Z6476 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3211,(R Z7520 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z927,Z4512,Z927,Z927⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5526,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2615 113),(R Z6767 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3493,(R Z7710 u28 28),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3797,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1118 u24 24),(R Z4793 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),(R Z5748 u96 96),(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨Z2843,Z7039,Z2843,Z2843⟩⟩,⟨⟨(R Z325 u39 39),(R Z4032 u72 72),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1293 93),Z5212,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2237 u108 108),Z6148,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,(R (R Z7336 u24 24) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4366,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1475 29),Z5408,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2514 113),(R Z6528 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3292,Z7543,Z3292,Z3292⟩⟩,⟨⟨Z967,(R Z4548 u96 96),Z967,Z967⟩,⟨(R (R Z1737 u38 38) u42 42),Z5573,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u124 Z2668 124),(R Z6819 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3566,Z7742,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1145,(R Z4820 u72 72),Z1145,Z1145⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5858,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2881,(R (R Z7107 u24 24) u28 28),Z2881,Z2881⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4206,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1350,Z5257,Z1350,Z1350⟩,⟨(R u45 Z2312 45),Z6352,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3079 124),(R Z7377 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4416,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1500,Z5441,Z1500,Z1500⟩,⟨(R u49 Z2530 49),(R Z6600 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3328,(R (R Z7635 u24 24) u28 28),Z3328,Z3328⟩⟩,⟨⟨Z999,Z4585,Z999,Z999⟩,⟨Z1799,(R Z5603 u96 96),Z1799,Z1799⟩,⟨Z2743,Z6842,Z2743,Z2743⟩,⟨Z3619,Z7785,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,Z4703,Z1032,Z1032⟩,⟨Z1832,(R Z5659 u96 96),Z1832,Z1832⟩,⟨Z2787,Z6887,Z2787,Z2787⟩⟩,⟨⟨(R Z191 u76 76),Z3881,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1187,(R (R Z4854 u72 72) u96 96),Z1187,Z1187⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5980,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2939 113),Z7209,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4270 u96 96),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1389,Z5317,Z1389,Z1389⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6436,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7508 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z900,(R Z4471 u96 96),Z900,Z900⟩,⟨(R u29 Z1566 29),Z5502,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2587 49),(R Z6700 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3399,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R Z4769 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,(R Z5711 u96 96),Z1860,Z1860⟩,⟨Z2822,(R Z6958 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u78 Z281 78),(R Z4002 u72 72),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4899 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2199,Z6036,Z2199,Z2199⟩,⟨(R u124 (R u106 Z2986 106) 124),Z7312,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨Z558,(R Z4328 u96 96),Z558,Z558⟩,⟨Z1412,(R Z5367 u96 96),Z1412,Z1412⟩,⟨(R u49 Z2497 49),(R Z6485 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3234 u64 64),(R Z7524 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z932,(R Z4530 u96 96),Z932,Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5531,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R Z6772 u108 108),Z2628,Z2628⟩,⟨Z3500,(R (R (R Z7717 u28 28) u64 64) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨Z1124,(R Z4800 u72 72),Z1124,Z1124⟩,⟨(R (R u102 Z1976 102) u110 110),Z5775,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7083 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4043 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1316,Z5220,Z1316,Z1316⟩,⟨Z2241,(R Z6188 u24 24),Z2241,Z2241⟩,⟨(R u124 Z3028 124),(R Z7344 u28 28),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4375,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1483 29),Z5414,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2518 113),Z6540,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3298,(R Z7547 u108 108),Z3298,Z3298⟩⟩,⟨⟨Z971,Z4565,Z971,Z971⟩,⟨(R u106 Z1752 106),Z5579,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u124 Z2674 124),(R Z6823 u24 24),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3578,(R Z7752 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1160,(R Z4825 u72 72),Z1160,Z1160⟩,⟨Z2048,Z5865,Z2048,Z2048⟩,⟨Z2885,(R (R Z7117 u24 24) u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z434 65),Z4215,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R Z5264 u96 96),Z1356,Z1356⟩,⟨(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110),(R Z6360 u28 28),(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110),(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110)⟩,⟨(R u124 Z3085 124),Z7395,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4425 u96 96),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1505 29),Z5450,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2550 113),Z6616,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3337,(R (R Z7639 u24 24) u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4674,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u103 Z1810 103),Z5611,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2757 u38 38),(R Z6849 u108 108),(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3635,(R Z7797 u108 108),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7806,(R u1 Z4 1)⟩,⟨Z1020,Z4686,Z1020,Z1020⟩,⟨Z1821,Z5638,Z1821,Z1821⟩,⟨Z2769,Z6857,Z2769,Z2769⟩⟩,⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R Z1171 u24 24),(R Z4834 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5898,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2890,(R Z7177 u28 28),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z452 65),Z4235,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1374,Z5273,Z1374,Z1374⟩,⟨(R u45 Z2386 45),Z6392,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3096 124),Z7492,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4447,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),(R Z5463 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),(R Z6640 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3359,(R (R Z7645 u24 24) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1037,Z4708,Z1037,Z1037⟩,⟨Z1837,Z5668,Z1837,Z1837⟩,⟨Z2802,(R Z6920 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1196,(R Z4863 u72 72),Z1196,Z1196⟩,⟨(R u106 Z2171 106),Z5992,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z2967 u42 42) u60 60),(R (R Z7237 u24 24) u64 64),(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4294,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1400,Z5335,Z1400,Z1400⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6451 u24 24) u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3180 u64 64),(R Z7513 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z908,Z4495,Z908,Z908⟩,⟨(R u93 Z1591 93),(R Z5510 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2602 113),(R Z6736 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,(R (R Z7686 u24 24) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R Z4778 u72 72),Z1095,Z1095⟩,⟨(R Z1868 u108 108),(R Z5738 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u103 Z2830 103),(R (R Z6975 u24 24) u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4011 u72 72),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u29 Z1260 29),(R Z5197 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2213,Z6080,Z2213,Z2213⟩,⟨(R u106 Z2991 106),(R Z7319 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z563 u76 76),Z4351,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5376,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u113 Z2507 113),(R Z6500 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3246,Z7531,Z3246,Z3246⟩⟩,⟨⟨Z945,(R Z4535 u96 96),Z945,Z945⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5540 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2652 u60 60),(R Z6805 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3512,(R (R Z7732 u28 28) u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3821,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1135,(R Z4809 u72 72),Z1135,Z1135⟩,⟨(R u103 Z2013 103),Z5782,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2870,(R Z7088 u108 108),Z2870,Z2870⟩⟩,⟨⟨(R Z347 u72 72),Z4190,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1330 u28 28),Z5241,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2263 u42 42) u60 60),Z6244,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u124 Z3033 124),(R (R Z7352 u28 28) u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z724,Z4399,Z724,Z724⟩,⟨(R u93 Z1489 93),Z5425,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2523 49),Z6552,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3317,(R Z7572 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z984,Z4572,Z984,Z984⟩,⟨(R Z1786 u39 39),Z5588,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2708 113),(R (R Z6832 u28 28) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3596,Z7770,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R (R Z7826 u64 64) u108 108),(R u1 Z14 1)⟩,⟨Z1024,Z4691,Z1024,Z1024⟩,⟨Z1825,Z5645,Z1825,Z1825⟩,⟨(R u102 Z2774 102),(R Z6863 u108 108),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z160,Z3874,Z160,Z160⟩,⟨Z1178,(R Z4839 u72 72),Z1178,Z1178⟩,⟨(R u103 Z2061 103),Z5942,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u49 Z2895 49),Z7202,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4246,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1380,Z5301,Z1380,Z1380⟩,⟨(R u109 Z2409 109),(R Z6408 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7501 u24 24) u28 28),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4452,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,Z5472,Z1553,Z1553⟩,⟨Z2574,Z6660,Z2574,Z2574⟩,⟨Z3380,(R (R Z7659 u24 24) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1041,Z4718,Z1041,Z1041⟩,⟨Z1847,Z5694,Z1847,Z1847⟩,⟨Z2815,Z6949,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z232 65),(R Z3986 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,(R Z4889 u72 72),Z1200,Z1200⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6008,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u124 Z2973 124),(R Z7265 u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z538,Z4306,Z538,Z538⟩,⟨Z1404,Z5350,Z1404,Z1404⟩,⟨(R u80 Z2471 80),(R Z6464 u24 24),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3207 u110 110),(R Z7517 u28 28),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z923,Z4507,Z923,Z923⟩,⟨(R u93 Z1595 93),Z5519,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2612 113),Z6756,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,(R Z7703 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z4783 u72 72),Z1114,Z1114⟩,⟨(R u102 Z1963 102),(R Z5743 u96 96),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2835,(R (R Z6991 u28 28) u64 64),Z2835,Z2835⟩⟩,⟨⟨Z308,(R Z4027 u72 72),Z308,Z308⟩,⟨(R u93 Z1286 93),Z5208,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2233,Z6120,Z2233,Z2233⟩,⟨Z3015,(R (R Z7332 u24 24) u28 28),Z3015,Z3015⟩⟩,⟨⟨(R u12 Z580 12),Z4362,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1471 29),Z5381,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2511 113),(R Z6516 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3261,(R Z7539 u108 108),Z3261,Z3261⟩⟩,⟨⟨Z959,(R Z4540 u96 96),Z959,Z959⟩,⟨(R (R Z1734 u38 38) u42 42),Z5549,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u124 Z2662 124),(R Z6811 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3536,Z7739,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3827,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1142,(R Z4814 u72 72),Z1142,Z1142⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5853,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2877,Z7092,Z2877,Z2877⟩⟩,⟨⟨Z366,Z4200,Z366,Z366⟩,⟨Z1347,Z5248,Z1347,Z1347⟩,⟨(R u45 Z2301 45),(R Z6289 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3043,(R Z7370 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R Z747 u16 16),Z4407,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1495 93),Z5433,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2527 49),Z6580,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3325,(R Z7616 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z989,Z4582,Z989,Z989⟩,⟨(R u103 Z1796 103),Z5597,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2734,Z6839,Z2734,Z2734⟩,⟨Z3616,(R Z7777 u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1028,Z4695,Z1028,Z1028⟩,⟨Z1829,Z5652,Z1829,Z1829⟩,⟨(R u102 Z2779 102),Z6872,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3878,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1182,(R Z4847 u72 72),Z1182,Z1182⟩,⟨(R u102 Z2068 102),Z5960,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u113 Z2927 113),Z7206,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4251,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R Z1384 u28 28),Z5306,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2420 109),(R Z6424 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7505 u24 24) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z894,Z4464,Z894,Z894⟩,⟨(R u29 Z1557 29),Z5498,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),Z6680,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3392,(R (R Z7666 u24 24) u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1056 29),Z4731,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1854,Z5701,Z1854,Z1854⟩,⟨(R u103 Z2819 103),Z6953,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z3994 u72 72),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1240,(R Z4894 u72 72),Z1240,Z1240⟩,⟨Z2189,Z6021,Z2189,Z2189⟩,⟨(R u124 Z2983 124),(R Z7309 u28 28),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z555,Z4322,Z555,Z555⟩,⟨Z1409,Z5357,Z1409,Z1409⟩,⟨(R u49 Z2491 49),(R Z6477 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3229,(R (R Z7521 u28 28) u64 64),Z3229,Z3229⟩⟩,⟨⟨Z929,(R Z4514 u96 96),Z929,Z929⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5527,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2616 113),(R Z6768 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,(R (R Z7711 u28 28) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1119 u24 24),(R Z4794 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),(R Z5749 u96 96),(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨Z2846,Z7054,Z2846,Z2846⟩⟩,⟨⟨(R Z326 u39 39),(R Z4034 u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1304,Z5216,Z1304,Z1304⟩,⟨(R Z2238 u108 108),Z6152,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3019,(R Z7340 u24 24),Z3019,Z3019⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4367,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1476 29),Z5410,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2515 113),(R (R Z6529 u28 28) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3293,Z7544,Z3293,Z3293⟩⟩,⟨⟨Z968,(R Z4550 u96 96),Z968,Z968⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5575,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u124 Z2669 124),(R Z6820 u24 24),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3572,(R Z7747 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3843,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1146,(R Z4821 u72 72),Z1146,Z1146⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5859,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2882,(R Z7110 u24 24),Z2882,Z2882⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4210 u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1353,(R Z5258 u96 96),Z1353,Z1353⟩,⟨(R u109 Z2318 109),(R Z6353 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3080 124),(R Z7380 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4418,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1501 29),Z5442,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2531 49),(R Z6604 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3331,(R (R (R Z7636 u24 24) u28 28) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z1005,Z4586,Z1005,Z1005⟩,⟨Z1800,(R Z5604 u96 96),Z1800,Z1800⟩,⟨Z2745,Z6846,Z2745,Z2745⟩,⟨Z3620,(R Z7786 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1033,Z4704,Z1033,Z1033⟩,⟨Z1833,(R Z5661 u96 96),Z1833,Z1833⟩,⟨Z2789,(R Z6889 u24 24),Z2789,Z2789⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3882,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1190,(R (R Z4855 u72 72) u96 96),Z1190,Z1190⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5981 u24 24),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2942,(R Z7214 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z516 12),(R Z4272 u96 96),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1391,Z5322,Z1391,Z1391⟩,⟨(R u109 Z2424 109),Z6440,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7509 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z901,(R Z4472 u96 96),Z901,Z901⟩,⟨(R u29 Z1567 29),Z5504,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2588 49),(R Z6708 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3427,(R (R Z7677 u24 24) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),(R Z4770 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,(R Z5712 u96 96),Z1863,Z1863⟩,⟨(R u103 Z2823 103),(R Z6959 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),(R Z4003 u72 72),(R u102 (R u78 Z282 78) 102),(R u102 (R u78 Z282 78) 102)⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z4900 u72 72),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨Z2209,Z6052,Z2209,Z2209⟩,⟨(R u124 Z2987 124),(R Z7313 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4346,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1441,(R Z5368 u96 96),Z1441,Z1441⟩,⟨(R u49 Z2499 49),(R Z6488 u24 24),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3235 u64 64),Z7525,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z933,(R Z4531 u96 96),Z933,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5532 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z6773,Z2647,Z2647⟩,⟨Z3501,(R (R Z7722 u28 28) u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1125,(R Z4801 u72 72),Z1125,Z1125⟩,⟨(R u103 Z2008 103),Z5777,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7084 u28 28),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z343,(R Z4044 u72 72),Z343,Z343⟩,⟨Z1317,Z5225,Z1317,Z1317⟩,⟨Z2247,(R Z6192 u28 28),Z2247,Z2247⟩,⟨(R u124 Z3029 124),(R Z7345 u28 28),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4378 u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1484 93),Z5417,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2519 113),(R Z6541 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u124 Z3301 124),(R Z7548 u108 108),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z979,Z4567,Z979,Z979⟩,⟨(R u106 Z1753 106),Z5580,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2677,(R Z6826 u24 24),Z2677,Z2677⟩,⟨Z3589,(R (R Z7753 u64 64) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3850,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1161,(R Z4826 u72 72),Z1161,Z1161⟩,⟨Z2049,Z5868,Z2049,Z2049⟩,⟨Z2886,(R (R Z7127 u28 28) u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z440 65),Z4216,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,(R Z5266 u96 96),Z1357,Z1357⟩,⟨(R u45 Z2332 45),Z6368,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3087 124),(R Z7396 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4426 u96 96),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1507 29),(R Z5454 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2551 113),Z6620,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3339,(R (R Z7640 u24 24) u28 28),Z3339,Z3339⟩⟩,⟨⟨Z1016,Z4675,Z1016,Z1016⟩,⟨Z1815,Z5612,Z1815,Z1815⟩,⟨(R Z2759 u38 38),Z6850,(R Z2759 u38 38),(R Z2759 u38 38)⟩,⟨Z3637,(R Z7798 u108 108),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R Z7818 u108 108),(R u1 Z5 1)⟩,⟨Z1021,Z4687,Z1021,Z1021⟩,⟨Z1822,Z5639,Z1822,Z1822⟩,⟨(R u102 Z2770 102),Z6858,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u12 Z152 12),Z3866,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1172 u24 24),(R Z4836 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 (R u102 Z2057 102) 103),(R Z5906 u24 24),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2891,Z7180,Z2891,Z2891⟩⟩,⟨⟨(R Z455 u77 77),Z4236,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1375,Z5275,Z1375,Z1375⟩,⟨(R u45 Z2394 45),Z6396,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7493,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4449,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5467,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2556 113),(R Z6648 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3373,(R (R Z7651 u24 24) u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,Z4714,Z1038,Z1038⟩,⟨Z1838,Z5670,Z1838,Z1838⟩,⟨Z2805,Z6946,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z206 1),Z3935,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1197,(R Z4864 u72 72),Z1197,Z1197⟩,⟨(R u106 Z2172 106),Z5996,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z2969 u42 42) u60 60),(R (R Z7241 u28 28) u108 108),(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨Z525,Z4295,Z525,Z525⟩,⟨Z1401,Z5340,Z1401,Z1401⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6452 u24 24) u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3181 u64 64),(R Z7514 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z920,Z4496,Z920,Z920⟩,⟨(R u93 Z1592 93),Z5511,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2603 113),(R Z6741 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,(R (R Z7687 u24 24) u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,(R Z4779 u72 72),Z1101,Z1101⟩,⟨(R Z1869 u108 108),(R Z5739 u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2831,(R Z6978 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z300,(R Z4012 u72 72),Z300,Z300⟩,⟨(R u29 Z1261 29),Z5198,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2215,(R Z6097 u64 64),Z2215,Z2215⟩,⟨Z2999,Z7323,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z567 12),Z4352,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),Z5377,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2508 113),(R Z6504 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3258,(R Z7532 u108 108),Z3258,Z3258⟩⟩,⟨⟨Z953,(R Z4536 u96 96),Z953,Z953⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5541 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2653 u60 60),(R Z6806 u24 24),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3527,Z7733,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1136,(R Z4811 u72 72),Z1136,Z1136⟩,⟨(R u103 Z2020 103),Z5784,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2871,Z7089,Z2871,Z2871⟩⟩,⟨⟨Z354,Z4195,Z354,Z354⟩,⟨Z1335,Z5242,Z1335,Z1335⟩,⟨(R u45 Z2297 45),(R Z6248 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3034 124),Z7356,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z742,Z4402,Z742,Z742⟩,⟨(R u93 Z1490 93),Z5426,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2524 49),(R Z6568 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R (R Z7577 u24 24) u64 64),Z3318,Z3318⟩⟩,⟨⟨Z985,Z4574,Z985,Z985⟩,⟨(R Z1787 u39 39),Z5593,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2714 113),(R Z6834 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3613,Z7771,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R Z7830 u108 108),(R u1 Z18 1)⟩,⟨Z1025,Z4692,Z1025,Z1025⟩,⟨Z1826,Z5646,Z1826,Z1826⟩,⟨(R u102 Z2776 102),(R Z6864 u108 108),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u12 Z161 12),Z3875,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1179,(R Z4843 u72 72),Z1179,Z1179⟩,⟨(R u103 Z2062 103),Z5946,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u49 Z2902 49),(R Z7203 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u106 Z495 106),Z4247,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1381 u28 28),Z5302,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6412,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7502 u24 24),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4454,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),Z5494,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,Z6664,Z2575,Z2575⟩,⟨Z3382,(R (R Z7660 u24 24) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨Z1042,Z4719,Z1042,Z1042⟩,⟨Z1848,Z5696,Z1848,Z1848⟩,⟨(R u103 Z2816 103),Z6950,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),(R Z3990 u72 72),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1228,(R Z4890 u72 72),Z1228,Z1228⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6012,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u124 (R u106 Z2975 106) 124),(R Z7272 u108 108),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨Z550,Z4310,Z550,Z550⟩,⟨Z1406,Z5351,Z1406,Z1406⟩,⟨(R u80 Z2481 80),(R (R Z6468 u24 24) u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3208 u110 110),(R Z7518 u28 28),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z924,Z4510,Z924,Z924⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5520,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2613 113),Z6758,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3488,(R (R Z7704 u28 28) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1116 u24 24),(R Z4786 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u102 Z1966 102),(R Z5745 u96 96),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2840,Z6992,Z2840,Z2840⟩⟩,⟨⟨(R Z322 u39 39),(R Z4030 u72 72),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1287 93),Z5210,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,(R Z6124 u24 24),Z2235,Z2235⟩,⟨Z3016,(R Z7334 u24 24),Z3016,Z3016⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4363,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1473 29),Z5403,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2512 113),(R Z6520 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3263,Z7540,Z3263,Z3263⟩⟩,⟨⟨Z960,(R Z4546 u96 96),Z960,Z960⟩,⟨(R Z1735 u38 38),Z5550,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 Z2663 124),(R Z6817 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3540,(R Z7740 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1143,(R (R Z4815 u72 72) u96 96),Z1143,Z1143⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5855,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2879,Z7093,Z2879,Z2879⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4202,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1348,Z5254,Z1348,Z1348⟩,⟨(R u45 Z2304 45),(R Z6291 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3044,Z7375,Z3044,Z3044⟩⟩,⟨⟨(R Z748 u16 16),Z4414,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1497 93),Z5438,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2528 49),Z6584,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3326,(R (R Z7633 u24 24) u28 28),Z3326,Z3326⟩⟩,⟨⟨Z992,Z4583,Z992,Z992⟩,⟨(R u103 Z1797 103),(R Z5598 u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2736,Z6840,Z2736,Z2736⟩,⟨Z3617,(R Z7779 u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1029,Z4696,Z1029,Z1029⟩,⟨Z1830,(R Z5653 u96 96),Z1830,Z1830⟩,⟨(R u102 Z2780 102),(R Z6873 u64 64),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3879,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1183,(R (R Z4849 u72 72) u96 96),Z1183,Z1183⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z7207,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4254,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1385 u28 28),Z5308,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2421 109),Z6428,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7506 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z896,Z4466,Z896,Z896⟩,⟨(R u29 Z1564 29),Z5499,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),(R Z6688 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3395,(R (R Z7667 u24 24) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1057 29),Z4732,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1856,Z5703,Z1856,Z1856⟩,⟨Z2820,Z6955,Z2820,Z2820⟩⟩,⟨⟨(R Z270 u38 38),(R Z3998 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1248 u72 72) u96 96),(R Z4896 u72 72),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2197,Z6024,Z2197,Z2197⟩,⟨(R u124 (R u106 Z2984 106) 124),Z7310,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨Z556,(R Z4326 u96 96),Z556,Z556⟩,⟨Z1410,Z5358,Z1410,Z1410⟩,⟨(R u49 Z2492 49),(R Z6480 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3232 u64 64),Z7522,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z930,(R Z4515 u96 96),Z930,Z930⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5528,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2617 113),Z6770,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,(R (R Z7714 u28 28) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1121 u24 24),(R Z4797 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),(R Z5752 u96 96),(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨Z2852,(R Z7061 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z340,(R Z4036 u72 72),Z340,Z340⟩,⟨Z1307,Z5217,Z1307,Z1307⟩,⟨(R Z2239 u108 108),(R Z6168 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3023 u60 60),(R Z7341 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4368,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),Z5411,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2516 113),(R (R Z6532 u28 28) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u124 Z3295 124),(R Z7545 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z969,(R Z4551 u96 96),Z969,Z969⟩,⟨(R u102 Z1750 102),Z5576,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u124 Z2671 124),(R Z6821 u24 24),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3574,(R Z7748 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3845,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1147,(R Z4822 u72 72),Z1147,Z1147⟩,⟨Z2030,Z5862,Z2030,Z2030⟩,⟨Z2883,(R (R Z7111 u24 24) u108 108),Z2883,Z2883⟩⟩,⟨⟨Z406,(R Z4211 u96 96),Z406,Z406⟩,⟨Z1354,(R Z5262 u96 96),Z1354,Z1354⟩,⟨(R u109 Z2320 109),(R Z6355 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3082 124),(R (R Z7382 u64 64) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4420,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1502 29),(R Z5443 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2532 49),Z6608,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3333,(R (R Z7637 u24 24) u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4587,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R u103 Z1808 103),(R Z5606 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2749,(R Z6847 u64 64),Z2749,Z2749⟩,⟨Z3632,(R Z7790 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,Z4705,Z1034,Z1034⟩,⟨Z1834,(R Z5662 u96 96),Z1834,Z1834⟩,⟨Z2791,Z6903,Z2791,Z2791⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3883,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1191,(R (R Z4857 u72 72) u96 96),Z1191,Z1191⟩,⟨(R u109 Z2121 109),(R Z5983 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R (R Z7227 u24 24) u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z518 12),Z4274,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1394,Z5325,Z1394,Z1394⟩,⟨Z2435,Z6444,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7510 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z905,Z4475,Z905,Z905⟩,⟨(R u29 Z1568 29),Z5505,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2589 49),(R Z6712 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3434,(R Z7679 u24 24),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R Z4772 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u108 108),(R Z5713 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u103 Z2827 103),(R Z6970 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4006 u72 72) u96 96),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z4903 u72 72),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2210,(R Z6056 u24 24),Z2210,Z2210⟩,⟨(R u124 (R u106 Z2988 106) 124),Z7314,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4347,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u124 Z1443 124),(R Z5369 u96 96),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2502 49),(R (R Z6489 u24 24) u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3237,Z7526,Z3237,Z3237⟩⟩,⟨⟨Z934,(R Z4532 u96 96),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5536 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2649 u60 60),(R Z6778 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3505,(R (R Z7726 u28 28) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3814,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1127,(R (R Z4802 u72 72) u96 96),Z1127,Z1127⟩,⟨(R u103 Z2009 103),Z5778,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7085,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4046 u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1327,Z5229,Z1327,Z1327⟩,⟨(R u12 Z2249 12),Z6212,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3030 124),(R (R Z7346 u28 28) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4379 u96 96),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1485 93),Z5418,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2520 113),(R Z6543 u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u124 Z3302 124),(R Z7550 u108 108),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z980,Z4568,Z980,Z980⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5583,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2681,(R Z6827 u24 24),Z2681,Z2681⟩,⟨Z3591,Z7757,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R (R Z4827 u72 72) u96 96),Z1167,Z1167⟩,⟨Z2050,Z5871,Z2050,Z2050⟩,⟨Z2887,Z7128,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z441 65),Z4230,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,(R Z5267 u96 96),Z1358,Z1358⟩,⟨Z2382,Z6372,Z2382,Z2382⟩,⟨(R u124 Z3089 124),(R Z7489 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4428 u96 96),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1509 29),(R Z5458 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2552 113),(R Z6628 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3351,(R (R Z7641 u24 24) u28 28),Z3351,Z3351⟩⟩,⟨⟨Z1017,Z4676,Z1017,Z1017⟩,⟨Z1818,Z5613,Z1818,Z1818⟩,⟨(R u102 Z2763 102),Z6854,(R u102 Z2763 102),(R u102 Z2763 102)⟩,⟨Z3639,(R Z7801 u108 108),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R Z7821 u108 108),(R u1 Z11 1)⟩,⟨Z1022,Z4688,Z1022,Z1022⟩,⟨Z1823,Z5641,Z1823,Z1823⟩,⟨(R u102 Z2772 102),Z6861,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u12 Z158 12),Z3868,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1173 u24 24),(R Z4837 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5914,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2892,(R Z7181 u108 108),Z2892,Z2892⟩⟩,⟨⟨Z459,Z4238,Z459,Z459⟩,⟨Z1376,Z5276,Z1376,Z1376⟩,⟨(R u45 Z2395 45),(R Z6400 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3100 124),(R Z7494 u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4450,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1535 93),Z5468,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3375,(R (R Z7653 u24 24) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1039,Z4715,Z1039,Z1039⟩,⟨Z1840,Z5671,Z1840,Z1840⟩,⟨Z2809,(R Z6947 u24 24),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z221 65),(R Z3982 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1198,(R Z4866 u72 72),Z1198,Z1198⟩,⟨(R u106 Z2182 106),Z6000,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z7243 u28 28),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z530,Z4296,Z530,Z530⟩,⟨Z1402,Z5342,Z1402,Z1402⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6456 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),(R (R Z7515 u28 28) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z921,Z4498,Z921,Z921⟩,⟨(R u93 Z1593 93),Z5516,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2604 113),(R Z6752 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3464,(R (R Z7696 u28 28) u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,(R Z4780 u72 72),Z1102,Z1102⟩,⟨(R Z1870 u108 108),(R Z5741 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u103 Z2832 103),(R Z6979 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z303,(R Z4025 u72 72),Z303,Z303⟩,⟨(R u29 Z1267 29),Z5204,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2229,(R Z6100 u64 64),Z2229,Z2229⟩,⟨Z3011,(R Z7325 u108 108),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z569 12),Z4354,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1469 29),Z5378,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2509 113),(R (R Z6508 u28 28) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3259,Z7533,Z3259,Z3259⟩⟩,⟨⟨Z954,(R Z4538 u96 96),Z954,Z954⟩,⟨Z1712,Z5545,Z1712,Z1712⟩,⟨(R Z2654 u60 60),Z6809,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3528,(R Z7734 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3825,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1137,(R Z4812 u72 72),Z1137,Z1137⟩,⟨(R u103 Z2021 103),Z5785,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2875,Z7090,Z2875,Z2875⟩⟩,⟨⟨Z357,Z4196,Z357,Z357⟩,⟨Z1341,Z5243,Z1341,Z1341⟩,⟨(R u45 Z2298 45),(R Z6252 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3035 124),Z7362,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4403,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1492 93),Z5431,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2525 49),Z6572,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3319,(R (R Z7587 u28 28) u64 64),Z3319,Z3319⟩⟩,⟨⟨Z986,Z4575,Z986,Z986⟩,⟨(R Z1788 u39 39),Z5594,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2720 113),(R Z6837 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3614,Z7774,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R Z7842 u64 64),(R u65 Z19 65)⟩,⟨Z1026,Z4693,Z1026,Z1026⟩,⟨Z1827,Z5648,Z1827,Z1827⟩,⟨(R u102 Z2777 102),(R Z6867 u108 108),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z164,Z3876,Z164,Z164⟩,⟨Z1180,(R Z4844 u72 72),Z1180,Z1180⟩,⟨(R u103 Z2064 103),(R Z5950 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u49 Z2908 49),(R Z7204 u28 28),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u78 Z502 78),Z4248,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R Z1382 u28 28),Z5303,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2411 109),Z6416,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7503 u24 24),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4462,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),Z5495,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),Z6668,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3384,(R Z7661 u24 24),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z4720,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1850,Z5698,Z1850,Z1850⟩,⟨Z2817,Z6951,Z2817,Z2817⟩⟩,⟨⟨Z247,(R Z3992 u72 72),Z247,Z247⟩,⟨Z1231,(R Z4892 u72 72),Z1231,Z1231⟩,⟨(R (R u106 Z2187 106) u110 110),Z6016,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u124 Z2976 124),Z7307,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z551,Z4315,Z551,Z551⟩,⟨Z1407,(R Z5352 u96 96),Z1407,Z1407⟩,⟨(R (R Z2482 u108 108) u110 110),(R Z6472 u24 24),(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨(R Z3209 u110 110),(R Z7519 u28 28),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z926,Z4511,Z926,Z926⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5521 u96 96),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2614 113),Z6766,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3489,(R (R Z7705 u28 28) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1117 u24 24),(R (R Z4788 u72 72) u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u102 Z1969 102),(R Z5746 u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2841,(R Z7026 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R Z323 u39 39),(R Z4031 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1292 93),(R Z5211 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2236 u108 108),(R Z6128 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3017,(R Z7335 u24 24),Z3017,Z3017⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4364,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1474 29),Z5406,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2513 113),(R Z6524 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u124 Z3291 124),Z7542,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z962,(R Z4547 u96 96),Z962,Z962⟩,⟨(R Z1736 u42 42),Z5572,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 Z2665 124),(R (R Z6818 u24 24) u28 28),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3564,(R Z7741 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1144,(R Z4816 u72 72),Z1144,Z1144⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5856,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2880,(R Z7094 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4203,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1349,Z5256,Z1349,Z1349⟩,⟨(R u45 Z2305 45),(R Z6292 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3051,(R Z7376 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u80 Z755 80),Z4415,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5439,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2529 49),Z6588,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3327,(R (R Z7634 u24 24) u28 28),Z3327,Z3327⟩⟩,⟨⟨Z993,Z4584,Z993,Z993⟩,⟨(R u103 Z1798 103),(R Z5602 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2738,(R Z6841 u108 108),Z2738,Z2738⟩,⟨Z3618,(R (R Z7781 u64 64) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,Z4702,Z1030,Z1030⟩,⟨Z1831,(R Z5658 u96 96),Z1831,Z1831⟩,⟨Z2782,(R Z6877 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R Z190 u72 72),Z3880,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1184,(R (R Z4853 u72 72) u96 96),Z1184,Z1184⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5976,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2934 113),(R Z7208 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,Z4258,Z512,Z512⟩,⟨Z1388,Z5309,Z1388,Z1388⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6432,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7507 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z897,(R Z4470 u96 96),Z897,Z897⟩,⟨(R u29 Z1565 29),Z5501,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2586 49),Z6692,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3397,(R (R Z7671 u24 24) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),(R Z4768 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,Z5704,Z1857,Z1857⟩,⟨(R u103 Z2821 103),Z6956,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z3999 u72 72),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R Z1250 u72 72),(R Z4897 u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2198,(R Z6028 u64 64),Z2198,Z2198⟩,⟨(R u124 Z2985 124),Z7311,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z557,(R Z4327 u96 96),Z557,Z557⟩,⟨Z1411,(R Z5363 u96 96),Z1411,Z1411⟩,⟨(R u49 Z2493 49),(R Z6484 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3233 u64 64),Z7523,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z931,(R Z4516 u96 96),Z931,Z931⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5530,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2626,Z6771,Z2626,Z2626⟩,⟨Z3498,(R (R Z7716 u28 28) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,⟨Z1122,(R Z4799 u72 72),Z1122,Z1122⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5774,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7082,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4042 u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1315,Z5218,Z1315,Z1315⟩,⟨(R Z2240 u108 108),Z6184,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3026 124),(R (R Z7342 u24 24) u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4374,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1480 29),Z5413,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u113 Z2517 113),Z6536,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u124 Z3296 124),(R Z7546 u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z970,(R Z4552 u96 96),Z970,Z970⟩,⟨(R u102 Z1751 102),Z5577,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u124 Z2672 124),(R (R Z6822 u24 24) u108 108),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3575,(R Z7749 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R Z4824 u72 72),Z1148,Z1148⟩,⟨Z2047,Z5864,Z2047,Z2047⟩,⟨Z2884,(R Z7114 u24 24),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z408 1),(R Z4212 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R Z5263 u96 96),Z1355,Z1355⟩,⟨(R u109 Z2323 109),(R Z6356 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3083 124),(R Z7387 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u80 Z759 80),Z4422,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1504 29),Z5449,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2549 113),Z6612,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3335,(R (R Z7638 u24 24) u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4588,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u103 Z1809 103),(R Z5607 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2752,Z6848,Z2752,Z2752⟩,⟨Z3633,Z7794,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1035,Z4706,Z1035,Z1035⟩,⟨Z1835,Z5666,Z1835,Z1835⟩,⟨Z2792,(R Z6905 u24 24),Z2792,Z2792⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨Z1193,(R (R Z4858 u72 72) u96 96),Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R Z5984 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2953,(R (R Z7231 u24 24) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z519 12),Z4275,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1395,(R Z5329 u96 96),Z1395,Z1395⟩,⟨(R Z2456 u64 64),(R Z6448 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3158,(R (R Z7511 u24 24) u64 64),Z3158,Z3158⟩⟩,⟨⟨Z906,Z4490,Z906,Z906⟩,⟨(R u29 Z1569 29),Z5508,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2590 49),(R Z6719 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3437,(R (R Z7681 u24 24) u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R (R Z4773 u72 72) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1866 u108 108),(R Z5715 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2828,(R (R Z6971 u24 24) u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4007 u72 72) u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1254,Z5193,Z1254,Z1254⟩,⟨Z2211,(R Z6057 u28 28),Z2211,Z2211⟩,⟨(R u106 Z2989 106),Z7316,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z561 u76 76),Z4348,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u124 Z1448 124),(R Z5371 u96 96),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u49 Z2505 49),(R (R Z6492 u24 24) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3242,Z7527,Z3242,Z3242⟩⟩,⟨⟨Z936,(R Z4533 u96 96),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5537 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2650 u60 60),(R Z6794 u24 24),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3506,(R (R Z7729 u28 28) u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1133,(R Z4807 u72 72),Z1133,Z1133⟩,⟨(R u103 Z2010 103),Z5779,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2867,Z7086,Z2867,Z2867⟩⟩,⟨⟨(R u103 Z345 103),(R Z4047 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1328 u28 28),Z5230,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u12 Z2251 12),Z6216,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z3031 124),(R Z7348 u28 28),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4380 u96 96),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1486 93),Z5419,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2521 113),(R Z6544 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3307 124),Z7555,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z981,Z4570,Z981,Z981⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5586,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2682 49),(R (R Z6828 u24 24) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3594,(R Z7758 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3855,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1169 u24 24),(R Z4832 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2051 u38 38) u39 39),Z5874,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2888,Z7174,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z446 65),Z4231,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,Z5271,Z1359,Z1359⟩,⟨(R u45 Z2383 45),Z6380,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3091 124),(R Z7490 u28 28),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z4431,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1531 93),(R Z5459 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),(R Z6632 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3352,(R (R (R Z7642 u24 24) u28 28) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z1018,Z4678,Z1018,Z1018⟩,⟨Z1819,Z5615,Z1819,Z1819⟩,⟨Z2764,(R Z6855 u64 64),Z2764,Z2764⟩,⟨Z3641,(R (R Z7802 u64 64) u108 108),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32020 ok32020)
