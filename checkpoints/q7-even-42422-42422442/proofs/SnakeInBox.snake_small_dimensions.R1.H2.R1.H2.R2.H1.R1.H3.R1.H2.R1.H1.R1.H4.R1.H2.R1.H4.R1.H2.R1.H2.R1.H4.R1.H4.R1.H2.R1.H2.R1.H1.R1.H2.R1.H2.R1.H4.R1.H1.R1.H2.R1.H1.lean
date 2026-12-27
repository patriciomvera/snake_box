import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s37850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986667575) (lf 57349) (lf 57349)) (node (lf 237595) (lf 10940022812) (lf 237595) (lf 237595)) (node (lf 1515577) (lf 11678318638) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 1044926383417786406) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 1188989885655097350) (lf 3449251) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 8486322021408760414342) (lf 1008905279020490804) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9298023808193998979228) (lf 138552156323916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369933) (lf 5534653800828964536328) (lf 8389369933) (lf 8389369933))) (node (node (lf 1216014783430647814) (lf 3359031) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8707709976289488486540) (lf 819749699845537836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399367) (lf 7896026214343152943150) (lf 14027399367) (lf 14027399367)) (node (lf 1941733) (lf 1153011674492731412) (lf 1941733) (lf 1941733))) (node (node (lf 117110136283269) (lf 3228009) (lf 117110136283269) (lf 117110136283269)) (node (lf 16308936883) (lf 7379472332187444281368) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 747682759690207244) (lf 123709085556937) (lf 123709085556937)) (node (lf 1648378493358686254) (lf 9003056044246666379320) (lf 1648378493358686254) (lf 1648378493358686254)))) (node (node (node (lf 1204363) (lf 7852466233) (lf 1204363) (lf 1204363)) (node (lf 8117414155484147122316) (lf 1008895937198424092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101717107875993) (lf 11543363628) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510288981) (lf 140749300523056) (lf 6510288981) (lf 6510288981))) (node (node (lf 110512261243017) (lf 3244301) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 1008922871206674499) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197728441) (lf 94569274916908) (lf 141300197728441) (lf 141300197728441)) (node (lf 6376054863) (lf 7969885227341442498568) (lf 6376054863) (lf 6376054863))) (node (node (lf 114908697043081) (lf 3547567) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015240155303) (lf 954862086713409588) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311039013001) (lf 8265096208204882935862) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 7969822184643240591382) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615582834835) (lf 3187075) (lf 100615582834835) (lf 100615582834835)) (node (lf 93091568025198314593337364) (lf 7896107267041817853976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 747682759824424974) (lf 16309215443) (lf 16309215443)) (node (lf 16040730801) (lf 9003074071839315427408) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 11074117765) (lf 1153060609204256988) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 14227767363) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564861) (lf 105565196386356) (lf 1564861) (lf 1564861)) (node (lf 1008925627905638600) (lf 140750776483867) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 42333143932939) (lf 3244321) (lf 42333143932939) (lf 42333143932939)) (node (lf 11611234443) (lf 10470162460) (lf 11611234443) (lf 11611234443)) (node (lf 125358554317000) (lf 1135012670488936512) (lf 125358554317000) (lf 125358554317000)) (node (lf 1153045214430691536) (lf 6789140486433576091660) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 14161191059) (lf 3539279) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 112159850348620) (lf 1450033) (lf 1450033)) (node (lf 12249124504285601153036) (lf 963880277192065096) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638241449) (lf 8781587017975575740452) (lf 15638241449) (lf 15638241449))) (node (node (lf 31337759301653) (lf 11275624592) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702859460757) (lf 117658213859356) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007239381) (lf 891797948303196180) (lf 134705007239381) (lf 134705007239381)) (lf 1153051262549885104))) (node (node (node (lf 9597689991) (lf 2105569) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 783720897659125804) (lf 1368103) (lf 1368103)) (node (lf 4094074925) (lf 109964048269376) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 140751984877656) (lf 1810635) (lf 1810635))) (node (node (lf 112710479126669) (lf 3457325) (lf 112710479126669) (lf 112710479126669)) (node (lf 90673421184014633310388236) (lf 13422952520) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117661167575174) (lf 8264961094718503436332) (lf 117661167575174) (lf 117661167575174)) (node (lf 1990891) (lf 9003056020057410568204) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840616371656237060) (lf 3490139) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751766697) (lf 105563317338136) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535523106831) (lf 792718755695558664) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788191944845393964) (lf 1153030368069730352) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 48932092846089) (lf 117657408553027) (lf 48932092846089) (lf 48932092846089)) (node (lf 93696104730989123407855638) (lf 8264952078723155656732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 828752501791981604) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 68727329169461)))) (node (node (node (node (lf 548869) (lf 16577781975) (lf 548869) (lf 548869)) (node (lf 1269899) (lf 819744752848519196) (lf 1269899) (lf 1269899)) (node (lf 35737953558553) (lf 13423149128) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 1107976778201088038) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 110510650499207) (lf 3178761) (lf 110510650499207) (lf 110510650499207)) (node (lf 92919941079177) (lf 109956397858883) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575607) (lf 16912449614) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 6789068426640514777096) (lf 15101305037) (lf 15101305037))) (node (node (lf 79174434898054) (lf 3277113) (lf 79174434898054) (lf 79174434898054)) (node (lf 26941189349415) (lf 94567664304172) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013063) (lf 7084369478396991160372) (lf 119311039013063) (lf 119311039013063)) (node (lf 1876133) (lf 1153018271562596372) (lf 1876133) (lf 1876133))) (node (node (lf 7822230218758660702340) (lf 3162479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8929043885775664726162) (lf 7895981166252251250712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432081) (lf 936833944040112140) (lf 14027432081) (lf 14027432081)) (node (lf 16040911023) (lf 9076897063737167347768) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1089541) (lf 1693418338862694456) (lf 1089541) (lf 1089541)) (node (lf 6510092313) (lf 11544059948) (lf 6510092313) (lf 6510092313)) (node (lf 106115288604825) (lf 138550008840236) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288921) (lf 1062950677531951160) (lf 6510288921) (lf 6510288921))) (node (node (lf 7379454317793297612932) (lf 3244303) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289417) (lf 702645114417414168) (lf 128104984289417) (lf 128104984289417)) (node (lf 1153027620231151792) (lf 900815594260594734) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843297) (lf 8560226073697495678984) (lf 1843297) (lf 1843297))) (node (node (lf 936828446616682632) (lf 3260743) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 96218744414351) (lf 1008906381753581622) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302231115) (lf 7822338327135587500096) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 1153040261929697302) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782161559) (lf 3416479) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025331) (lf 8265096191712208519192) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610133) (lf 936833944174329870) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248919761) (lf 9076843038133824847960) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 1351813) (lf 1139544861982818492) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 16912449571) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564851) (lf 116560312827956) (lf 1564851) (lf 1564851)) (node (lf 1008925627771322520) (lf 1044949473161969744) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 9887652997285959254020) (lf 3260709) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15771984011) (lf 819740903752515612) (lf 15771984011) (lf 15771984011)) (node (lf 125358554316932) (lf 112161460961356) (lf 125358554316932) (lf 125358554316932)) (node (lf 827459) (lf 1153011673955860492) (lf 827459) (lf 827459))) (node (node (lf 15944596496403) (lf 3391829) (lf 15944596496403) (lf 15944596496403)) (node (lf 167130062790702) (lf 1135023663994601556) (lf 167130062790702) (lf 167130062790702)) (node (lf 15906480331) (lf 8265105231896812109908) (lf 15906480331) (lf 15906480331)) (node (lf 16040960235) (lf 9076861023945032040484) (lf 16040960235) (lf 16040960235))) (node (node (lf 5972893719) (lf 98965710602275) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759956) (lf 783718704608559132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771093) (lf 1071941933398343700) (lf 134704738771093) (lf 134704738771093)) (lf 16577896691))) (node (node (node (lf 10134610055) (lf 17249050817) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120685952352403462) (lf 900814494413422636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389107757) (lf 117660629778496) (lf 8389107757) (lf 8389107757)) (node (lf 1826971) (lf 1108013062084804712) (lf 1826971) (lf 1826971))) (node (node (lf 112711552966797) (lf 3178801) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577771) (lf 14362476630) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 900814488709169196) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1153055654421626892) (lf 1876069) (lf 1876069))) (node (node (lf 99516339626131) (lf 3408225) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460909) (lf 116558433779736) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644900102929465414) (lf 972862740790706184) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484325) (lf 9003074054247129382960) (lf 16980484325) (lf 16980484325))) (node (node (lf 119307280507017) (lf 734172511369134104) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802102669479) (lf 7896107269240841109532) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 936838890701586468) (lf 135804250415315) (lf 135804250415315)) (lf 139104664461525)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7986913385) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4093878285) (lf 918823944650850332) (lf 4093878285) (lf 4093878285)) (node (lf 3825639449) (lf 14362673238) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 936845489918836784) (lf 5973401685) (lf 5973401685))) (node (node (lf 84122371432581) (lf 3293449) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104984289447) (lf 112155421147203) (lf 128104984289447) (lf 128104984289447)) (node (lf 1564855) (lf 123159664394326) (lf 1564855) (lf 1564855)) (node (lf 16980353237) (lf 7674584199774221926408) (lf 16980353237) (lf 16980353237))) (node (node (lf 95667109314694) (lf 3506491) (lf 95667109314694) (lf 95667109314694)) (node (lf 61027123601455) (lf 95667175931950) (lf 61027123601455) (lf 61027123601455)) (node (lf 119310502125705) (lf 8265006135112823734324) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 9002983966861419020308) (lf 7047274567) (lf 7047274567))) (node (node (lf 47832447000599) (lf 3482023) (lf 47832447000599) (lf 47832447000599)) (node (lf 29140480991253) (lf 8264952076524132401176) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206673) (lf 1071941932861472780) (lf 15101206673) (lf 15101206673)) (node (lf 16040960233) (lf 1153035867104346182) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 1409392645) (lf 1007731) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 12080144436) (lf 303139) (lf 303139)) (node (lf 833265998702641304) (lf 109962840309806) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441764505) (lf 140749837393976) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1006739467) (lf 3162391) (lf 1006739467) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 810731505474502680) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 614467) (lf 864790095776448564) (lf 614467) (lf 614467)) (node (lf 123710025179345) (lf 9076861008551869251592) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 936845489248239752) (lf 3375437) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 131403384938639) (lf 954868683783176256) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772246155) (lf 954868679756595264) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 7674638258362913259556) (lf 16577781927) (lf 16577781927))) (node (node (lf 963853893275631750) (lf 3539325) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447589) (lf 95667980976156) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486623764) (lf 1071941932995690510) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248886961) (lf 1153055659521900632) (lf 17248886961) (lf 17248886961)))) (node (node (node (lf 2617319431) (lf 140753999085790) (lf 2617319431) (lf 2617319431)) (node (lf 125905424130181) (lf 95668787241006) (lf 125905424130181) (lf 125905424130181)) (node (lf 1466523) (lf 105565330604086) (lf 1466523) (lf 1466523)) (node (lf 761883) (lf 1107999867945271376) (lf 761883) (lf 761883))) (node (node (lf 86321394720907) (lf 3211559) (lf 86321394720907) (lf 86321394720907)) (node (lf 24741897609229) (lf 954848892573876252) (lf 24741897609229) (lf 24741897609229)) (node (lf 43435608825863) (lf 1008922876038611028) (lf 43435608825863) (lf 43435608825863)) (node (lf 106994141370981130044981282) (lf 7305703363693911605260) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 46731190542357) (lf 3539285) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524526737) (lf 7379400274593406222360) (lf 97318524526737) (lf 97318524526737)) (node (lf 15906513101) (lf 129752774959212) (lf 15906513101) (lf 15906513101)) (node (lf 16040943787) (lf 9002839861568947552294) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677893641) (lf 105562780491840) (lf 1677893641) (lf 1677893641)) (node (lf 1499191) (lf 963862689703706652) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 792718756635082774) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577880243))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 100616656707719) (lf 1008900880973791267) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559197) (lf 13422411848) (lf 12953559197) (lf 12953559197)) (node (lf 1810525) (lf 1108015258624950299) (lf 1810525) (lf 1810525))) (node (node (lf 7527046286980976582794) (lf 3326257) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577765) (lf 95668787085358) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745223) (lf 7822338316140471222316) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852630117) (lf 1153012773601722382) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879653521) (lf 810740302104395800) (lf 11879653521) (lf 11879653521)) (node (lf 44535523156041) (lf 1098953083653939208) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484269) (lf 1153056756349190192) (lf 16980484269) (lf 16980484269))) (node (node (lf 119309428007061) (lf 774708756306296856) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505322663) (lf 7896125283639350624284) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 1071946881670430756) (lf 135804250415303) (lf 135804250415303)) (lf 1135041812513980628)))) (node (node (node (node (lf 1335429) (lf 7986815033) (lf 1335429) (lf 1335429)) (node (lf 846763051944411276) (lf 954852741669879836) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101717107974313) (lf 98967589650476) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348761) (lf 1071953478740197424) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 110511187370117) (lf 3490059) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716705222821) (lf 1008918473160097859) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362575921) (lf 810742502201393196) (lf 4362575921) (lf 4362575921)) (node (lf 16980353181) (lf 7969822176946659196936) (lf 16980353181) (lf 16980353181))) (node (node (lf 97316511015049) (lf 3408193) (lf 97316511015049) (lf 97316511015049)) (node (lf 61026049777679) (lf 864790094165835828) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399305) (lf 9298167918430513791028) (lf 14027399305) (lf 14027399305)) (node (lf 7449927719) (lf 7674584207470803320854) (lf 7449927719) (lf 7449927719))) (node (node (lf 10256777027746147745798) (lf 3408249) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 64325255864341) (lf 7379562404179991855128) (lf 64325255864341) (lf 64325255864341)) (node (lf 7718215763) (lf 140747891376140) (lf 7718215763) (lf 7718215763)) (node (lf 16040927441) (lf 9076861042636729712710) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 10000343173) (lf 14020088513050138345532) (lf 10000343173) (lf 10000343173)) (node (lf 1400995) (lf 13423108168) (lf 1400995) (lf 1400995)) (node (lf 516147) (lf 117659421818926) (lf 516147) (lf 516147)) (node (lf 123709622493385) (lf 1062958374113345606) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 13624254603) (lf 3440925) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 954846693550620696) (lf 1400875) (lf 1400875)) (node (lf 14295834757) (lf 900825489865244736) (lf 14295834757) (lf 14295834757)) (node (lf 1013431976714764496) (lf 5534689831825006821388) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5570207763) (lf 3490125) (lf 5570207763) (lf 5570207763)) (node (lf 8781442908838841073806) (lf 109960827093064) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249124504285802504266) (lf 8265096213702441074752) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1621353597059760200) (lf 7674737337554715590692) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 963870385950048390) (lf 89620667826204) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 134702591025317) (lf 109961632350236) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 698140415546802196) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153052362330144944) (lf 9076897092324469669996) (lf 1153052362330144944) (lf 1153052362330144944)))) (node (node (node (lf 4764852231) (lf 135255903944894) (lf 4764852231) (lf 4764852231)) (node (lf 6641602578041397330052) (lf 123156577935456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575925) (lf 116560447045686) (lf 4362575925) (lf 4362575925)) (node (lf 614427) (lf 1044953871208480856) (lf 614427) (lf 614427))) (node (node (lf 86321394720901) (lf 3326247) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538124849165) (lf 11678122030) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821732469624815622) (lf 7527082324569524437036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 1153030365653811212) (lf 1876131) (lf 1876131))) (node (node (lf 46732801122309) (lf 3490135) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702697) (lf 94568200896536) (lf 11879702697) (lf 11879702697)) (node (lf 14832738445) (lf 698139315229851656) (lf 14832738445) (lf 14832738445)) (node (lf 59930564993069) (lf 8707691961886615994416) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 48929945329673) (lf 9664315459) (lf 48929945329673) (lf 48929945329673)) (node (lf 30239992635415) (lf 774704903049543708) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 1062934734277804054) (lf 65426915254295) (lf 65426915254295)) (lf 8389566549))) (node (node (node (lf 1188963496369373188) (lf 3260675) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 127005875364007) (lf 918829986596020270) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980091061) (lf 138551887888456) (lf 16980091061) (lf 16980091061)) (node (lf 6510321693) (lf 1099009161364930670) (lf 6510321693) (lf 6510321693))) (node (node (lf 43433863536651) (lf 3424565) (lf 43433863536651) (lf 43433863536651)) (node (lf 130304812884109) (lf 117659019640918) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933703852041) (lf 9298122878036193493036) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443580645) (lf 1153052356020912142) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136316053) (lf 3309923) (lf 117110136316053) (lf 117110136316053)) (node (lf 7717969971) (lf 92369177919512) (lf 7717969971) (lf 7717969971)) (node (lf 12396644407632502292552) (lf 698136016963354636) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 61030076637231) (lf 8781623057767711047736) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 972878684850667668) (lf 918817891968114712) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925142) (lf 1134992876326469660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 792724804284579878) (lf 135804653068487) (lf 135804653068487)) (lf 1135041811574325428))))) (node (node (node (node (node (lf 90117) (lf 16577880279) (lf 90117) (lf 90117)) (node (lf 221195) (lf 10469531676) (lf 221195) (lf 221195)) (node (lf 35737953558581) (lf 12080971828) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 1062940781927301158) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1188989885655097348) (lf 3482023) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8486322024707295297670) (lf 954868679756505152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592311) (lf 14227767374) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 9002641686692668473352) (lf 6241755165) (lf 6241755165))) (node (node (lf 96216999387275) (lf 3408183) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 864785696119324716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564270279) (lf 8264961095818015064110) (lf 14564270279) (lf 14564270279)) (node (lf 15906676901) (lf 7305703368091958116372) (lf 15906676901) (lf 15906676901))) (node (node (lf 6641530511650192507012) (lf 3309929) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 7527046284777389129752) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 792718755963994124) (lf 114912724066449) (lf 114912724066449)) (node (lf 1958123) (lf 9076843020541638803512) (lf 1958123) (lf 1958123)))) (node (node (node (lf 1335435) (lf 7047159865) (lf 1335435) (lf 1335435)) (node (lf 4362313753) (lf 1134992876326379548) (lf 4362313753) (lf 4362313753)) (node (lf 106115288703145) (lf 116559775957036) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973385289) (lf 891813891691561016) (lf 5973385289) (lf 5973385289))) (node (node (lf 6198790635083801870468) (lf 3293453) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 1135023662652096579) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197695665) (lf 963864889532268588) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321431) (lf 8560181037701221892104) (lf 15101321431) (lf 15101321431))) (node (node (lf 114910844559501) (lf 3162439) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524477583) (lf 1008905282241953844) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035209) (lf 7822320312737077985344) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 8781478923887937257494) (lf 16577798375) (lf 16577798375))) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025198314593222676) (lf 8265042148516679974936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 792718756098211854) (lf 14430134419) (lf 14430134419)) (node (lf 17248919785) (lf 9076861048134287851600) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 1155205) (lf 1153060609204256956) (lf 1155205) (lf 1155205)) (node (lf 10773348927599370608674) (lf 14362001475) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1548467) (lf 109963242962996) (lf 1548467) (lf 1548467)) (node (lf 1008925627905638552) (lf 140750777180230) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 42334217674763) (lf 3178789) (lf 42334217674763) (lf 42334217674763)) (node (lf 15772000427) (lf 92369446895644) (lf 15772000427) (lf 15772000427)) (node (lf 116561924391044) (lf 109962437705800) (lf 116561924391044) (lf 116561924391044)) (node (lf 843877) (lf 7674584201973245181964) (lf 843877) (lf 843877))) (node (node (lf 12013723795) (lf 3178833) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 954875280852942924) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124504285802504204) (lf 8265096218100487585864) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 15638012073) (lf 9002947946860493013028) (lf 15638012073) (lf 15638012073))) (node (node (lf 48929945346069) (lf 94568939913260) (lf 48929945346069) (lf 48929945346069)) (node (lf 134702322458773) (lf 123155772080156) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510599237781) (lf 936833944576983060) (lf 121510599237781) (lf 121510599237781)) (lf 1990771))) (node (node (node (lf 10134560903) (lf 2105537) (lf 10134560903) (lf 10134560903)) (node (lf 10846928735012479320070) (lf 810742501865848876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4094074909) (lf 112163071557696) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 1062977065811017832) (lf 1810587) (lf 1810587))) (node (node (lf 112711552868493) (lf 3506477) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307651596) (lf 13691387980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 126457260597382) (lf 7822284272944942678060) (lf 126457260597382) (lf 126457260597382)) (node (lf 1925283) (lf 1153049057351761932) (lf 1925283) (lf 1925283))) (node (node (lf 86321931657363) (lf 3539291) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318390276241) (lf 109961363914776) (lf 97318390276241) (lf 97318390276241)) (node (lf 61028331806735) (lf 828747552714588168) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484331) (lf 9002947953457562779696) (lf 16980484331) (lf 16980484331))) (node (node (lf 84122774184073) (lf 123154966773827) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957927) (lf 864776895597117468) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 891802896575283236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664576213)))) (node (node (node (node (lf 90119) (lf 16577781943) (lf 90119) (lf 90119)) (node (lf 1286173) (lf 864780749122306076) (lf 1286173) (lf 1286173)) (node (lf 4362543159) (lf 13691584588) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 140748629696550) (lf 1777753) (lf 1777753))) (node (node (lf 92919001325703) (lf 3211529) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402149) (lf 963880277192015939) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575599) (lf 117661971955796) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 7969660047360073564168) (lf 16980386013) (lf 16980386013))) (node (node (lf 783705509597364358) (lf 3359035) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 61026184060971) (lf 1008900884195442732) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035271) (lf 8264961099116549947444) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 7969822183543728963604) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957683957892) (lf 3285391) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 6715425574329711493144) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 972862741059141644) (lf 15101206729) (lf 15101206729)) (node (lf 1958063) (lf 7969930297422576746566) (lf 1958063) (lf 1958063)))) (node (node (node (lf 872488965) (lf 1693418338057388088) (lf 872488965) (lf 872488965)) (node (lf 158333969596440) (lf 11543273516) (lf 158333969596440) (lf 158333969596440)) (node (lf 7084382990303170461848) (lf 98967723868206) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 5973286937) (lf 1098979471933243419) (lf 5973286937) (lf 5973286937))) (node (node (lf 7379454317793767399558) (lf 3195157) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160329) (lf 10201727000) (lf 128105521160329) (lf 128105521160329)) (node (lf 1153027620231119024) (lf 95668786544686) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510321745) (lf 1153035862943596552) (lf 6510321745) (lf 6510321745))) (node (node (lf 7674638247921714299016) (lf 3293511) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131403384971431) (lf 900825488254632000) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302214667) (lf 7896125303430559924288) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 9076861016248450646038) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782145171) (lf 3441021) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 8265105198911463276568) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262711230546) (lf 972862741193359374) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 17248919729) (lf 9003074076237361938520) (lf 17248919729) (lf 17248919729)))) (node (node (node (lf 1105927) (lf 17249001711) (lf 1105927) (lf 1105927)) (node (lf 95119098552453) (lf 16912769148) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564843) (lf 117659824472116) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 1062963871671484496) (lf 778333) (lf 778333))) (node (node (lf 9887797112474035109892) (lf 3309861) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8633859947400709554314) (lf 900805697045331996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 1008918477992099916) (lf 1630279) (lf 1630279)) (node (lf 827427) (lf 7305658327697637818380) (lf 827427) (lf 827427))) (node (node (lf 29139004465171) (lf 3424597) (lf 29139004465171) (lf 29139004465171)) (node (lf 167130062790700) (lf 1135030261064368224) (lf 167130062790700) (lf 167130062790700)) (node (lf 13758980237) (lf 9298167936022699835476) (lf 13758980237) (lf 13758980237)) (node (lf 15906726091) (lf 1153055656032239652) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759301641) (lf 98966986424372) (lf 31337759301641) (lf 31337759301641)) (node (lf 9002839869819446395028) (lf 819747501627588636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443482325) (lf 1098963531162615828) (lf 16443482325) (lf 16443482325)) (lf 16443662547))) (node (node (node (lf 11208351879) (lf 141304224555201) (lf 11208351879) (lf 11208351879)) (node (lf 100617059377319) (lf 918828892922937388) (lf 100617059377319) (lf 100617059377319)) (node (lf 8389107741) (lf 123158187999296) (lf 8389107741) (lf 8389107741)) (node (lf 1728667) (lf 140753058881640) (lf 1728667) (lf 1728667))) (node (node (lf 6346382602072256233604) (lf 3211569) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 15033565280) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852103) (lf 7822320301741961707564) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 6789077437138304417806) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108525670547) (lf 3440993) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686289) (lf 117657945423896) (lf 11879686289) (lf 11879686289)) (node (lf 100948774286038799349235726) (lf 1044920334828765192) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676941) (lf 9076861030542101807152) (lf 15906676941) (lf 15906676941))) (node (node (lf 119309428007063) (lf 10939990040) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802102669463) (lf 8265042150715703230492) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 972867689868099620) (lf 119311441748119) (lf 119311441748119)) (lf 139104664461493)))) (node (node (node (node (lf 1106053) (lf 7986913369) (lf 1106053) (lf 1106053)) (node (lf 6241361933) (lf 918820090991370268) (lf 6241361933) (lf 6241361933)) (node (lf 4362543129) (lf 15033761888) (lf 4362543129) (lf 4362543129)) (node (lf 48934106603545) (lf 972874286937866288) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 92918464454789) (lf 3326217) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168335497) (lf 954875276826345539) (lf 101716168335497) (lf 101716168335497)) (node (lf 1564847) (lf 138552827412566) (lf 1564847) (lf 1564847)) (node (lf 14832803997) (lf 1153011673687425032) (lf 14832803997) (lf 14832803997))) (node (node (lf 79724190736521) (lf 3522875) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026184060943) (lf 963865987433283630) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147913) (lf 9298023803242437673012) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 9003074038853966594068) (lf 7047274535) (lf 7047274535))) (node (node (lf 47832446984211) (lf 3506547) (lf 47832446984211) (lf 47832446984211)) (node (lf 64324987412517) (lf 7084369463003828371480) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229187940496) (lf 1098955282677194764) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248936173) (lf 8560262136579375169606) (lf 17248936173) (lf 17248936173)))) (node (node (node (lf 2483134469) (lf 2072701) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 12214362166) (lf 319523) (lf 319523)) (node (lf 864792845495894168) (lf 112161863598126) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 123709622509769) (lf 936857584546742342) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 80396297311661228071944203) (lf 3277079) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8560118005452542083208) (lf 819738704729260056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 680003) (lf 1008905283852566580) (lf 680003) (lf 680003)) (node (lf 123709890961617) (lf 7305550241306580729868) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1204243) (lf 3391821) (lf 1204243) (lf 1204243)) (node (lf 131404458745999) (lf 1008911879311720512) (lf 131404458745999) (lf 131404458745999)) (node (lf 128656552321162) (lf 963875879145553984) (lf 128656552321162) (lf 128656552321162)) (node (lf 15503777959) (lf 9002803831672416895012) (lf 15503777959) (lf 15503777959))) (node (node (lf 963870386017198226) (lf 3383707) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 103916265447573) (lf 98966515908636) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262711230484) (lf 1098963530759962638) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 15638077617) (lf 9076861061328427384936) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 4764803079) (lf 140753999085758) (lf 4764803079) (lf 4764803079)) (node (lf 99517413499013) (lf 98967322124340) (lf 99517413499013) (lf 99517413499013)) (node (lf 1400987) (lf 109963377180726) (lf 1400987) (lf 1400987)) (node (lf 778323) (lf 140751447654427) (lf 778323) (lf 778323))) (node (node (lf 95117487743115) (lf 3227943) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055082509) (lf 1134992877669023772) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687948871) (lf 1008923975550238806) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 9002803818478277361676) (lf 1892581) (lf 1892581))) (node (node (lf 46732801155093) (lf 3359063) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702701) (lf 7526974227183351070744) (lf 11879702701) (lf 11879702701)) (node (lf 14027432077) (lf 130852286586990) (lf 14027432077) (lf 14027432077)) (node (lf 1071986469458493610) (lf 9076861025044543668262) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3825410069) (lf 109962102702152) (lf 3825410069) (lf 3825410069)) (node (lf 31339772698647) (lf 6641602571436743295004) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 891797948437413910) (lf 1761367) (lf 1761367)) (lf 1108019665060905138))) (node (node (node (lf 13356032135) (lf 3195139) (lf 13356032135) (lf 13356032135)) (node (lf 127005875314855) (lf 1135001675037114412) (lf 127005875314855) (lf 127005875314855)) (node (lf 16980123837) (lf 116561655005256) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 1108015261108060268) (lf 6510321749) (lf 6510321749))) (node (node (lf 7527046286980775231620) (lf 3195187) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 105564391735360) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166964745) (lf 8265060173910305767468) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 1153018271159943182) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108525703317) (lf 3539297) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460881) (lf 819747501359153176) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412365) (lf 1098963530357309448) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906480301) (lf 9002902921859335503928) (lf 15906480301) (lf 15906480301))) (node (node (lf 119309428007049) (lf 783715955561054232) (lf 119309428007049) (lf 119309428007049)) (node (lf 135801968320663) (lf 9298077833243826683932) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1098968479434702884) (lf 119311441649815) (lf 119311441649815)) (lf 1135041812513980596)))) (node (node (node (node (lf 1138823) (lf 7986683961) (lf 1138823) (lf 1138823)) (node (lf 990878240020267148) (lf 954848888547205148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101717107974297) (lf 105564659515436) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973401673) (lf 1098975076504469552) (lf 5973401673) (lf 5973401673))) (node (node (lf 92919001391241) (lf 3522827) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121808009) (lf 1135019264605519939) (lf 97318121808009) (lf 97318121808009)) (node (lf 4362543153) (lf 864785697729937452) (lf 4362543153) (lf 4362543153)) (node (lf 1826911) (lf 8781478916191355863048) (lf 1826911) (lf 1826911))) (node (node (lf 114908697059465) (lf 3440961) (lf 114908697059465) (lf 114908697059465)) (node (lf 91277957943850287122169870) (lf 900818891184865332) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638143177) (lf 7527136373262611120182) (lf 15638143177) (lf 15638143177)) (node (lf 7986798663) (lf 7305703369191469744150) (lf 7986798663) (lf 7986798663))) (node (node (lf 84023517546404981246148614) (lf 3424633) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538661720085) (lf 864774696573861912) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150867) (lf 698139315632504846) (lf 14430150867) (lf 14430150867)) (node (lf 16040927409) (lf 8560262142076933308496) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 11074084997) (lf 114852565098911132447113276) (lf 11074084997) (lf 11074084997)) (node (lf 1466531) (lf 13422362691) (lf 1466531) (lf 1466531)) (node (lf 516139) (lf 123156980039726) (lf 516139) (lf 516139)) (node (lf 123709622493337) (lf 1071965573368102982) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 11476787339) (lf 3473693) (lf 11476787339) (lf 11476787339)) (node (lf 3154485291) (lf 963853892805378072) (lf 3154485291) (lf 3154485291)) (node (lf 15369576581) (lf 918839888374759488) (lf 15369576581) (lf 15369576581)) (node (lf 1153045214564942040) (lf 6051198665889813790732) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 3422740499) (lf 3359055) (lf 3422740499) (lf 3422740499)) (node (lf 8781505959783715651726) (lf 954873081829687368) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249052440094493458444) (lf 9298113881832055013440) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15638257865) (lf 7969930278730879074340) (lf 15638257865) (lf 15638257865))) (node (node (lf 1253401) (lf 85771571191836) (lf 1253401) (lf 1253401)) (node (lf 134702591025301) (lf 112160655638556) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416787) (lf 738675560972320788) (lf 16443416787) (lf 16443416787)) (node (lf 1071986469257216176) (lf 1153056760375722092) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 2617434119) (lf 2105597) (lf 2617434119) (lf 2617434119)) (node (lf 8412490009117514285188) (lf 138549740724348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575917) (lf 117659958689846) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608356753915930) (lf 1062968269717995608) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95117487743109) (lf 3375405) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 12080775220) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821735768159698950) (lf 810742496161595436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925351) (lf 1153035863212032012) (lf 1925351) (lf 1925351))) (node (node (lf 83417800140907063963435012) (lf 3359067) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783057) (lf 95667712540696) (lf 106114751783057) (lf 106114751783057)) (node (lf 15906480269) (lf 698140414741495816) (lf 15906480269) (lf 15906480269)) (node (lf 59930162339885) (lf 9002839867066505691184) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 3825410057) (lf 116557896908835) (lf 3825410057) (lf 3825410057)) (node (lf 65424633159703) (lf 8264916049926136627228) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 1071941933532561430) (lf 47834326425623) (lf 47834326425623)) (lf 8389566517))) (node (node (node (lf 9740205143286557491204) (lf 3293443) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6715398561535624495238) (lf 95668451000366) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12684992669) (lf 116561923440716) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 1108016360619688046) (lf 6241820749) (lf 6241820749))) (node (node (lf 1215997189164187654) (lf 3473717) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 6936768500368374268044) (lf 123156577779808) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 7527082325669036064814) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908965) (lf 6789077440436839301140) (lf 1908965) (lf 1908965))) (node (node (lf 99516339626117) (lf 3342691) (lf 99516339626117) (lf 99516339626117)) (node (lf 92487031301390908245950482) (lf 963862689435271192) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513254010252525640) (lf 698139315498287116) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1648378493627318318) (lf 9002983986652628320312) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 972878684850667656) (lf 954846689523949592) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076626847213796245654) (lf 8265096193911231774748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 891803996086911014) (lf 122609976533143) (lf 122609976533143)) (lf 2023543))))) (node (node (node (node (node (lf 155653) (lf 16577880247) (lf 155653) (lf 155653)) (node (lf 1286299) (lf 92369916755996) (lf 1286299) (lf 1286299)) (node (lf 31339772813337) (lf 12215189558) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076770979996205891734) (lf 1071947981182058534) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 84122371432583) (lf 3514795) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318121824421) (lf 918844280247222339) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362592303) (lf 14362001486) (lf 4362592303) (lf 4362592303)) (node (lf 8389369885) (lf 1152998479547695112) (lf 8389369885) (lf 8389369885))) (node (node (lf 96216999387271) (lf 3506487) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709976289488437388) (lf 900814493138354220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638012103) (lf 900815588220796974) (lf 15638012103) (lf 15638012103)) (node (lf 2007269) (lf 7674638249566820237332) (lf 2007269) (lf 2007269))) (node (node (lf 7822122132367603810436) (lf 3342697) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16308953267) (lf 774702704026288152) (lf 16308953267) (lf 16308953267)) (node (lf 15101206733) (lf 828747552983023628) (lf 15101206733) (lf 15101206733)) (node (lf 16040943791) (lf 9076861034940148318264) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1335443) (lf 1693418338862825560) (lf 1335443) (lf 1335443)) (node (lf 6509797401) (lf 1376419) (lf 6509797401) (lf 6509797401)) (node (lf 106115288703129) (lf 117659287601196) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973385241) (lf 936849887965347896) (lf 5973385241) (lf 5973385241))) (node (node (lf 7379382255801213173892) (lf 3326221) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222793) (lf 1135024762163740739) (lf 101716705222793) (lf 101716705222793)) (node (lf 869299194305118384) (lf 1008900885806055468) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843423) (lf 1153030365385375752) (lf 1843423) (lf 1843423))) (node (node (lf 114910844559497) (lf 3211591) (lf 114910844559497) (lf 114910844559497)) (node (lf 131403519221927) (lf 1135006071808557108) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906121) (lf 7896107289032050409536) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 9002839852772854530070) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615582834823) (lf 3375485) (lf 100615582834823) (lf 100615582834823)) (node (lf 101716973740197) (lf 7822338305145354944536) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089988771796639890) (lf 828747553117241358) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 15906709713) (lf 1153055658985029712) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 11074183301) (lf 1153060609204125884) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 15033720928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1548459) (lf 112162266251316) (lf 1548459) (lf 1548459)) (node (lf 977398781112287384) (lf 140750776918086) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 42334217674757) (lf 3195173) (lf 42334217674757) (lf 42334217674757)) (node (lf 11745452171) (lf 774704907478728732) (lf 11745452171) (lf 11745452171)) (node (lf 125358017413252) (lf 963880282695057480) (lf 125358017413252) (lf 125358017413252)) (node (lf 876645) (lf 8707601870102859120652) (lf 876645) (lf 876645))) (node (node (lf 7748434236364146507923) (lf 3244369) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369129474381430828) (lf 117657408553038) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14027432139) (lf 8265105225299742343240) (lf 14027432139) (lf 14027432139)) (node (lf 1049465172316979368) (lf 9076734923155465437220) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1677910025) (lf 94567664214060) (lf 1677910025) (lf 1677910025)) (node (lf 6936804533563976614036) (lf 138548935098396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443449557) (lf 1044920335634071572) (lf 16443449557) (lf 16443449557)) (lf 7986913395))) (node (node (node (lf 11208302727) (lf 17248821441) (lf 11208302727) (lf 11208302727)) (node (lf 10847144907794593103878) (lf 810742495423397932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8389107765) (lf 12885540928) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 1071984265065775208) (lf 1827027) (lf 1827027))) (node (node (lf 95118293049477) (lf 3359023) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238057828838834188) (lf 1179726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1035945575462789254) (lf 8265006130714777223212) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1990819) (lf 9076861010750892507148) (lf 1990819) (lf 1990819))) (node (node (lf 99516071190675) (lf 3318163) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686313) (lf 112160387203096) (lf 11879686313) (lf 11879686313)) (node (lf 52232104501263) (lf 891797947497889800) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906726093) (lf 9076734929752535203888) (lf 15906726093) (lf 15906726093))) (node (node (lf 101715094462613) (lf 138549405024380) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 7896071240443822080028) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215052822) (lf 936838887815544859) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139104664576181)))) (node (node (node (node (lf 155659) (lf 16577650871) (lf 155659) (lf 155659)) (node (lf 1946329101) (lf 900809546141335580) (lf 1946329101) (lf 1946329101)) (node (lf 3825655833) (lf 1376334) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348821) (lf 828759098861748272) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 110511187370119) (lf 3227913) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716705222823) (lf 1135017065582231619) (lf 101716705222823) (lf 101716705222823)) (node (lf 1581247) (lf 123159530176596) (lf 1581247) (lf 1581247)) (node (lf 15101304989) (lf 6789077433839769534472) (lf 15101304989) (lf 15101304989))) (node (node (lf 95667176464522) (lf 3391803) (lf 95667176464522) (lf 95667176464522)) (node (lf 26941189316623) (lf 810743600102408238) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614601) (lf 7527136372163099492404) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 9002839851673342902292) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822230220957885309060) (lf 3309935) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638579237) (lf 7084360455804573614104) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085524113) (lf 1044920335097200652) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040943791) (lf 8560226107782356140102) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1409359877) (lf 1693417238545760312) (lf 1409359877) (lf 1409359877)) (node (lf 158336117080088) (lf 11677491246) (lf 158336117080088) (lf 158336117080088)) (node (lf 864792845495992488) (lf 100067235512366) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123709622509781) (lf 1098979474550980664) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 7379454317793767399556) (lf 3277077) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 6789194545579406164104) (lf 92369178460184) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620096901296) (lf 963865989043896366) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510288977) (lf 8560262102494514708488) (lf 6510288977) (lf 6510288977))) (node (node (lf 936845489248256140) (lf 3342663) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015105872015) (lf 918839886764146752) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 8265060184905422045248) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 9076897045045469675542) (lf 16040911015) (lf 16040911015))) (node (node (lf 118209782145159) (lf 3473789) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702322573477) (lf 11275567132) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544200349672429731860) (lf 1044920335231418382) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 15906513073) (lf 9076861052532334362712) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 1006706695) (lf 17249001695) (lf 1006706695) (lf 1006706695)) (node (lf 125905692598437) (lf 16912449603) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564827) (lf 123157382692916) (lf 1564827) (lf 1564827)) (node (lf 761939) (lf 1071971070926241872) (lf 761939) (lf 761939))) (node (node (lf 9887797121270128132100) (lf 3326245) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1417261) (lf 918820095554846748) (lf 1417261) (lf 1417261)) (node (lf 47834058006599) (lf 117659019165774) (lf 47834058006599) (lf 47834058006599)) (node (lf 876647) (lf 8707610877302113878028) (lf 876647) (lf 876647))) (node (node (lf 46732801122323) (lf 3473749) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318524526761) (lf 85772107743256) (lf 97318524526761) (lf 97318524526761)) (node (lf 130305886871693) (lf 9298167937122211463254) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 7674638259462424887334) (lf 15906726059) (lf 15906726059))) (node (node (lf 48929945346057) (lf 98965710725172) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857884217955877012) (lf 900812294920405020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832803989) (lf 738675561106538518) (lf 14832803989) (lf 14832803989)) (lf 16443662515))) (node (node (node (lf 13355835527) (lf 17248821441) (lf 13355835527) (lf 13355835527)) (node (lf 96218610196615) (lf 94568939372588) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559221) (lf 138551351017536) (lf 12953559221) (lf 12953559221)) (node (lf 1663131) (lf 1071986464089030764) (lf 1663131) (lf 1663131))) (node (node (lf 7526974222789667537028) (lf 3244337) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 16912613500) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874311) (lf 7896107278036934131756) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 7674584203072756809742) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136283283) (lf 3473761) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751733905) (lf 123155503644696) (lf 106114751733905) (lf 106114751733905)) (node (lf 100949364644900102929465358) (lf 1062934733338279944) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 1153052358302613552) (lf 15906676909) (lf 15906676909))) (node (node (lf 101715094446217) (lf 10201096216) (lf 101715094446217) (lf 101715094446217)) (node (lf 100617327796375) (lf 9298059818845317169180) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 1044925283906158628) (lf 122610110881991) (lf 122610110881991)) (lf 139104664330421)))) (node (node (node (node (lf 1138821) (lf 7986913337) (lf 1138821) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 89620667285532) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11511056563710617616408) (lf 16912810108) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 53332287348809) (lf 1044931880975925296) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 110510650499205) (lf 3358987) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160359) (lf 963882476215304259) (lf 128105521160359) (lf 128105521160359)) (node (lf 1581121) (lf 138553498501216) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 7674638242969750470664) (lf 16980353229) (lf 16980353229))) (node (node (lf 97316511015053) (lf 3350935) (lf 97316511015053) (lf 97316511015053)) (node (lf 25841409253391) (lf 1008901983707070510) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564335817) (lf 8265060178308352278580) (lf 14564335817) (lf 14564335817)) (node (lf 7986864231) (lf 9076861015148939018260) (lf 7986864231) (lf 7986864231))) (node (node (lf 47832446984199) (lf 3252619) (lf 47832446984199) (lf 47832446984199)) (node (lf 31339638464533) (lf 7379517368183718068248) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 1098963530625744908) (lf 1728595) (lf 1728595)) (node (lf 16040960209) (lf 1153040265150922822) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 2483200005) (lf 14020088513050675347516) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 12886237248) (lf 1351843) (lf 1351843)) (node (lf 864792845361676440) (lf 11677581358) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709622509721) (lf 972886381565771846) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9597722763) (lf 3375389) (lf 9597722763) (lf 9597722763)) (node (lf 8560118009301034123400) (lf 900803498022076440) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14295867593) (lf 900819992307105846) (lf 14295867593) (lf 14295867593)) (node (lf 141302345474265) (lf 8707502790911056789516) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1543675923) (lf 3440973) (lf 1543675923) (lf 1543675923)) (node (lf 7010555477762724118670) (lf 1135012668878323776) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 1008911876090347584) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 7674674287159932289060) (lf 1908841) (lf 1908841))) (node (node (lf 7896026202252887867526) (lf 89620399390744) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702859493557) (lf 100066027552796) (lf 134702859493557) (lf 134702859493557)) (node (lf 14564368595) (lf 1107970730014720014) (lf 14564368595) (lf 14564368595)) (node (lf 17248690353) (lf 9076897090125446414440) (lf 17248690353) (lf 17248690353)))) (node (node (node (lf 1543626759) (lf 140753998954686) (lf 1543626759) (lf 1543626759)) (node (lf 125906229502117) (lf 109962438402120) (lf 125906229502117) (lf 125906229502117)) (node (lf 855787295240175770) (lf 112162400469046) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778315) (lf 140751448268880) (lf 778315) (lf 778315))) (node (node (lf 112709673787531) (lf 3260711) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416805) (lf 1376400) (lf 59926672416805) (lf 59926672416805)) (node (lf 98530627489893313900199942) (lf 1135030262674980960) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925349) (lf 1153018271025725452) (lf 1925349) (lf 1925349))) (node (node (lf 29139004465157) (lf 3408215) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751783081) (lf 8264843990133075312664) (lf 106114751783081) (lf 106114751783081)) (node (lf 130306155323533) (lf 698134917183275016) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 1153052357631524902) (lf 1941613) (lf 1941613))) (node (node (lf 5972893717) (lf 112159850332227) (lf 5972893717) (lf 5972893717)) (node (lf 65424767508519) (lf 7379472334386467536924) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 936833944711200790) (lf 65426915254343) (lf 65426915254343)) (lf 2007157))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127004935774343) (lf 900815593925050414) (lf 127004935774343) (lf 127004935774343)) (node (lf 12685058221) (lf 117661166649416) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 1108015258960576620) (lf 6510321741) (lf 6510321741))) (node (node (lf 7527046286980976582788) (lf 3375413) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130304812884133) (lf 109962438246472) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259986953) (lf 1008900880974069804) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 9002839848374808018958) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516071190661) (lf 3162467) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 864783497632940056) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1107970729612066824) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298226494919463764140) (lf 9002947957855609290808) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 828746454143238280) (lf 810737553325326360) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 954848888547295260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1107975678689460260) (lf 135804250415255) (lf 135804250415255)) (lf 1135041812513849524)))) (node (node (node (node (lf 1204359) (lf 7852597337) (lf 1204359) (lf 1204359)) (node (lf 990895282651873428) (lf 963859940924637212) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288719529) (lf 109962706092076) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973401625) (lf 1107982275759226928) (lf 5973401625) (lf 5973401625))) (node (node (lf 110511187435657) (lf 3178765) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289445) (lf 117653516173379) (lf 128104984289445) (lf 128104984289445)) (node (lf 11806208975238779568176) (lf 900814494748966956) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338135) (lf 1153022668803866632) (lf 6510338135) (lf 6510338135))) (node (node (lf 114910844559503) (lf 3506497) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318524510375) (lf 918833289694380084) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564270217) (lf 8265006136212335362102) (lf 14564270217) (lf 14564270217)) (node (lf 7986798631) (lf 7674638250666331865110) (lf 7986798631) (lf 7986798631))) (node (node (lf 10256777044238889312262) (lf 3449251) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 64324987297813) (lf 8265006119719660945432) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 698140415144149006) (lf 16309199059) (lf 16309199059)) (node (lf 17248936145) (lf 9002983999846767853648) (lf 17248936145) (lf 17248936145)))) (node (node (node (lf 1122437) (lf 141304224719085) (lf 1122437) (lf 1122437)) (node (lf 1351717) (lf 13690830915) (lf 1351717) (lf 1351717)) (node (lf 417835) (lf 138550143057966) (lf 417835) (lf 417835)) (node (lf 119311307448473) (lf 1098987171132375110) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 7453250302387237781643) (lf 3490077) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154468875) (lf 1008889889079164952) (lf 3154468875) (lf 3154468875)) (node (lf 15369674957) (lf 954868685393788992) (lf 15369674957) (lf 15369674957)) (node (lf 1153045214564942032) (lf 7305577262904345001996) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10134659219) (lf 3408207) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 963880281084444744) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124497688531386380) (lf 8265105220901695832128) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15638257833) (lf 8560226089090658467876) (lf 15638257833) (lf 15638257833))) (node (node (lf 1677910037) (lf 1335440) (lf 1677910037) (lf 1677910037)) (node (lf 103915996881045) (lf 10469621788) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916693) (lf 747682760227078164) (lf 14295916693) (lf 14295916693)) (lf 1153052362329948336))) (node (node (node (lf 4764917767) (lf 17249050849) (lf 4764917767) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 783720896249823267) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575901) (lf 123157516910646) (lf 4362575901) (lf 4362575901)) (node (lf 1827037) (lf 1071975468972752984) (lf 1827037) (lf 1827037))) (node (node (lf 112709673787525) (lf 3391789) (lf 112709673787525) (lf 112709673787525)) (node (lf 90671650296583557193433100) (lf 12214992950) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 118210990497927) (lf 8264952087519248678956) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 9002983962463372509196) (lf 1990887) (lf 1990887))) (node (node (lf 83418980732527781374738436) (lf 3391835) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460911) (lf 98966247473176) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898132620) (lf 738675560167014408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 9002902917461288992816) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5972893705) (lf 116557896908867) (lf 5972893705) (lf 5972893705)) (node (lf 93694038668630720082395158) (lf 6715398554930970476572) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 747687708499165220) (lf 65426780905495) (lf 65426780905495)) (lf 7852564533))) (node (node (node (lf 1188989884648439812) (lf 3318163) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8486322024707362447522) (lf 98966985883700) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16980091053) (lf 117661435084876) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 140753461534830) (lf 8389369941) (lf 8389369941))) (node (node (lf 1216014781350232070) (lf 3506485) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 8707709976289488486564) (lf 783720902826508332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745161) (lf 8264952088618760306734) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241445) (lf 7674584206371291693076) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108525670533) (lf 3178857) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 1008898685709058072) (lf 12282405043) (lf 12282405043)) (node (lf 1513262256791076936) (lf 698140415009931276) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13503516619794991923246) (lf 9076770962947600744504) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 972878684850651272) (lf 1134996726496591896) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651826838) (lf 9298113862040845713436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 936839992360697894) (lf 135804116066455) (lf 135804116066455)) (lf 7986896951))))) (node (node (node (node (node (lf 286725) (lf 135805995245751) (lf 286725) (lf 286725)) (node (lf 1269907) (lf 774708756574732316) (lf 1269907) (lf 1269907)) (node (lf 3825655861) (lf 12886278208) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 1098969578946330662) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 92918464454791) (lf 3547567) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335525) (lf 109962102161480) (lf 101716168335525) (lf 101716168335525)) (node (lf 4228309039) (lf 15033172046) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 5534689829625983565832) (lf 15101305045) (lf 15101305045))) (node (node (lf 783705509597364358) (lf 3178809) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1433647) (lf 918828891647868972) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 8265060175009817395246) (lf 13490512009) (lf 13490512009)) (node (lf 16443547813) (lf 9002803822876323872788) (lf 16443547813) (lf 16443547813))) (node (node (lf 7822230220957885309074) (lf 3195245) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16308920467) (lf 7822194189957278826520) (lf 16308920467) (lf 16308920467)) (node (lf 123709085556881) (lf 891797947766325260) (lf 123709085556881) (lf 123709085556881)) (node (lf 1958119) (lf 9003083065844430651448) (lf 1958119) (lf 1958119)))) (node (node (node (lf 729663413244969092) (lf 1693418338862825528) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 6510092317) (lf 1376323) (lf 6510092317) (lf 6510092317)) (node (lf 101716973658265) (lf 123156845821996) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510288969) (lf 1044936279022436408) (lf 6510288969) (lf 6510288969))) (node (node (lf 7379454313395251101828) (lf 3162383) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521225897) (lf 1135030259721961539) (lf 128105521225897) (lf 128105521225897)) (node (lf 1153027620231151800) (lf 819750800967778350) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827031) (lf 7969930263337716285448) (lf 1827031) (lf 1827031))) (node (node (lf 792713258540826760) (lf 3227975) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131403519221903) (lf 900819990696493110) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443769480) (lf 918839882334961728) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 1153022669743390742) (lf 15638257831) (lf 15638257831))) (node (node (lf 118207768879239) (lf 3391869) (lf 118207768879239) (lf 118207768879239)) (node (lf 101716973740181) (lf 7896161310237346398232) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 891797947900542990) (lf 1744981) (lf 1744981)) (node (lf 15906709681) (lf 9003056061838852423768) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 1220741) (lf 1153060608667254972) (lf 1220741) (lf 1220741)) (node (lf 10773348927598900822020) (lf 15033172035) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1548443) (lf 12080234548) (lf 1548443) (lf 1548443)) (node (lf 1008925627905540248) (lf 972891879123910736) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 42334217805837) (lf 3227941) (lf 42334217805837) (lf 42334217805837)) (node (lf 15772016811) (lf 810733704497758236) (lf 15772016811) (lf 15772016811)) (node (lf 125358554284164) (lf 1008916278968844360) (lf 125358554284164) (lf 125358554284164)) (node (lf 942181) (lf 9002749775282748817420) (lf 942181) (lf 942181))) (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (node (lf 167129056133164) (lf 1008922874427998292) (lf 167129056133164) (lf 167129056133164)) (node (lf 114912724082829) (lf 9298113888429124780108) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 1153035864822644772) (lf 7449976939) (lf 7449976939))) (node (node (lf 3825410071) (lf 95668451541038) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 774711505353801756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368533) (lf 1062934734143586324) (lf 14564368533) (lf 14564368533)) (lf 111830139851395719213236274))) (node (node (node (lf 13355786375) (lf 17249050849) (lf 13355786375) (lf 13355786375)) (node (lf 10847144912192639614982) (lf 819749701120606252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4094009373) (lf 116561118134336) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 1099005862830047336) (lf 1827019) (lf 1827019))) (node (node (lf 112710479093893) (lf 3457327) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307602444) (lf 14228258900) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 126458200121478) (lf 7527172396562072010796) (lf 126458200121478) (lf 126458200121478)) (node (lf 1089999768121016482) (lf 1153051256375050252) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 117108257235091) (lf 3375457) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766673) (lf 10201186328) (lf 106114751766673) (lf 106114751766673)) (node (lf 61028197523471) (lf 936833943771676680) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726061) (lf 9003056039848619868208) (lf 15906726061) (lf 15906726061))) (node (node (lf 101715094462601) (lf 138548129792067) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 8265006121918684200988) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 936838892849070116) (lf 119311441748167) (lf 119311441748167)) (lf 134706483601589)))) (node (node (node (node (lf 286739) (lf 1112522164304265398) (lf 286739) (lf 286739)) (node (lf 6241361941) (lf 900805692213452828) (lf 6241361941) (lf 6241361941)) (node (lf 4362543157) (lf 14228455508) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603593) (lf 891809493645049904) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 110512261111943) (lf 3260681) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121824393) (lf 112161125417036) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819292335) (lf 138552693194836) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 8781325793804024987656) (lf 14832804045) (lf 14832804045))) (node (node (lf 95667176464518) (lf 3473723) (lf 95667176464518) (lf 95667176464518)) (node (lf 61026184060967) (lf 900815592649981998) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906183) (lf 7822284277342989189172) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986815079) (lf 1153022669609173012) (lf 7986815079) (lf 7986815079))) (node (node (lf 1237015) (lf 3342703) (lf 1237015) (lf 1237015)) (node (lf 31339638579221) (lf 7379508360984463310872) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027399313) (lf 1062934733606715404) (lf 14027399313) (lf 14027399313)) (node (lf 16040911023) (lf 9002947965552190685254) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483101701) (lf 1024123) (lf 2483101701) (lf 2483101701)) (node (lf 158336117375000) (lf 12080930868) (lf 158336117375000) (lf 158336117375000)) (node (lf 864792845495992472) (lf 105564793733166) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441764553) (lf 140749837656120) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1138699) (lf 3293461) (lf 1138699) (lf 1138699)) (node (lf 8560118009301034123428) (lf 774702708455473176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 581699) (lf 1008901985317683246) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 1153049057083326472) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 936845489248256136) (lf 3457353) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 131404458746023) (lf 105562780581952) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 9298077853035035983936) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 7674593222366639472676) (lf 16577781959) (lf 16577781959))) (node (node (lf 819738705199775878) (lf 3506557) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 134702322573461) (lf 94568469331996) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 1062934733740933134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248886993) (lf 9076897081329353392216) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 1543577607) (lf 17248936159) (lf 1543577607) (lf 1543577607)) (node (lf 99517145063557) (lf 94569275613228) (lf 99517145063557) (lf 99517145063557)) (node (lf 1466539) (lf 138550545711156) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 1098992668690514000) (lf 761931) (lf 761931))) (node (node (lf 9887797121271134789636) (lf 3162407) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 26941055131685) (lf 85771571281948) (lf 26941055131685) (lf 26941055131685)) (node (lf 56630151028807) (lf 123156577386574) (lf 56630151028807) (lf 56630151028807)) (node (lf 843843) (lf 1153012773467504652) (lf 843843) (lf 843843))) (node (node (lf 29139004497941) (lf 3490133) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 6346382606463792283672) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832771277) (lf 96767426125872) (lf 14832771277) (lf 14832771277)) (node (lf 16040943819) (lf 1153018272770555942) (lf 16040943819) (lf 16040943819))) (node (node (lf 48932092846103) (lf 105564056191040) (lf 48932092846103) (lf 48932092846103)) (node (lf 9002857885867424645268) (lf 92369446354972) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416725) (lf 747682760361295894) (lf 16443416725) (lf 16443416725)) (lf 16577880275))) (node (node (node (lf 11208417415) (lf 3162371) (lf 11208417415) (lf 11208417415)) (node (lf 127005338443943) (lf 94563235029036) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559213) (lf 112163608428616) (lf 12953559213) (lf 12953559213)) (node (lf 999920077649821850) (lf 1099008061853302892) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7527046280383705464964) (lf 3309873) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 94569275457580) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 8265042159511796252716) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 8781388847497343172622) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321931657349) (lf 3490145) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460905) (lf 138548666662936) (lf 12953460905) (lf 12953460905)) (node (lf 1712209) (lf 1071941932593037320) (lf 1712209) (lf 1712209)) (node (lf 16980484301) (lf 1153055656837546032) (lf 16980484301) (lf 16980484301))) (node (node (lf 119307280490633) (lf 92369916723224) (lf 119307280490633) (lf 119307280490633)) (node (lf 135801968418983) (lf 7822338307344378200092) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881943) (lf 1062939682415673380) (lf 122610110881943) (lf 122610110881943)) (lf 134705544077493)))) (node (node (node (node (lf 1204357) (lf 7986815065) (lf 1204357) (lf 1204357)) (node (lf 121506572181645) (lf 85767142006812) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719541) (lf 95669054717996) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 1062946279485440048) (lf 6510288983) (lf 6510288983))) (node (node (lf 92919001325701) (lf 3391755) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402121) (lf 1008918477656555596) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362592305) (lf 783720904437121068) (lf 4362592305) (lf 4362592305)) (node (lf 14832738461) (lf 1153018270757289992) (lf 14832738461) (lf 14832738461))) (node (node (lf 114908697059469) (lf 3375425) (lf 114908697059469) (lf 114908697059469)) (node (lf 34637770711055) (lf 1135002773273673774) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638077641) (lf 8265096207105371308084) (lf 15638077641) (lf 15638077641)) (node (lf 7449927751) (lf 1153055654958497812) (lf 7449927751) (lf 7449927751))) (node (node (lf 10256632912558071889926) (lf 3375481) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 64325255864357) (lf 8264961083723387158552) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 1107970729880502284) (lf 5839167571) (lf 5839167571)) (node (lf 17248936169) (lf 1153049061244076102) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 9463472261) (lf 14020088513050675216444) (lf 9463472261) (lf 9463472261)) (node (lf 1368227) (lf 12885450816) (lf 1368227) (lf 1368227)) (node (lf 499755) (lf 116559910174766) (lf 499755) (lf 499755)) (node (lf 119311441666201) (lf 1044943975603830854) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 11476770955) (lf 3391773) (lf 11476770955) (lf 11476770955)) (node (lf 8560118009301034107016) (lf 918817896531591192) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13758963845) (lf 1008906383364194358) (lf 13758963845) (lf 13758963845)) (node (lf 9445746397716005191888) (lf 1152999579327774732) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 3422724115) (lf 3457357) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715651750) (lf 918844284810657864) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 7896161332227578953792) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047258185) (lf 8707691955289546227748) (lf 7047258185) (lf 7047258185))) (node (node (lf 963870386017198214) (lf 83572547936280) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101716973625493) (lf 105563585773596) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771155) (lf 140747891392526) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153052362330144976) (lf 9076870070726705397868) (lf 1153052362330144976) (lf 1153052362330144976)))) (node (node (node (lf 2617368583) (lf 140753462083774) (lf 2617368583) (lf 2617368583)) (node (lf 125906229436549) (lf 11275624526) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548349) (lf 12214452278) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 140751448006736) (lf 680011) (lf 680011))) (node (node (lf 112710479093899) (lf 3309863) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926672416781) (lf 11543904300) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217785703672605851654) (lf 6641611587432091074604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990885) (lf 8707691942095406694412) (lf 1990885) (lf 1990885))) (node (node (lf 46732801187861) (lf 3473751) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524493969) (lf 11275534360) (lf 97318524493969) (lf 97318524493969)) (node (lf 15906611405) (lf 698136016694919176) (lf 15906611405) (lf 15906611405)) (node (lf 68726792478797) (lf 7969822198936891752496) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 31337759285257) (lf 10939924558) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424767508503) (lf 7527046286976412385308) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 1044920335768289302) (lf 48934106488855) (lf 48934106488855)) (lf 7852679253))) (node (node (node (lf 1122313) (lf 3227907) (lf 1122313) (lf 1122313)) (node (lf 100617059360903) (lf 918829986595848227) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058205) (lf 123158724870216) (lf 12685058205) (lf 12685058205)) (node (lf 8389402717) (lf 140753327317100) (lf 8389402717) (lf 8389402717))) (node (node (lf 1171471) (lf 3391797) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 11275468878) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333810761) (lf 8265096202707324796972) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906709733) (lf 9076861011850404134926) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235077) (lf 3195235) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691421747) (lf 900812294651969560) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 140747891343368) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 8560262128882793775160) (lf 1957999) (lf 1957999))) (node (node (lf 972861642219094152) (lf 819744752580083736) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651925158) (lf 963856087936253980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 140748495478820) (lf 135804116164807) (lf 135804116164807)) (lf 1103514964915290292)))) (node (node (node (node (lf 1335431) (lf 7852597305) (lf 1335431) (lf 1335431)) (node (lf 990895282651873420) (lf 963856087936163868) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288719513) (lf 112161729380396) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332425) (lf 140749300785200) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 110512261177481) (lf 3195149) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168319113) (lf 138546787237955) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744825) (lf 918828893258481708) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338127) (lf 7674737322161552801800) (lf 6510338127) (lf 6510338127))) (node (node (lf 97316510998665) (lf 3522881) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524510351) (lf 98965710815284) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638012041) (lf 8265060179407863906358) (lf 15638012041) (lf 15638012041)) (node (lf 6912794663) (lf 7305739397988488773654) (lf 6912794663) (lf 6912794663))) (node (node (lf 10256777044238822162438) (lf 3539321) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93091568025198314593337380) (lf 7822320290746845429784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 738675560569667598) (lf 14295916691) (lf 14295916691)) (node (lf 17248936113) (lf 1153049061915164752) (lf 17248936113) (lf 17248936113)))) (node (node (node (lf 10000375941) (lf 141304224719037) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 639043) (lf 55528894341157) (lf 55528894341157)) (node (lf 94905178124558540946620442) (lf 100067638165556) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622395033) (lf 1107994370387132486) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1155085) (lf 3522845) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 1134990678645768216) (lf 11745468587) (lf 11745468587)) (node (lf 14295867525) (lf 1008911880922333248) (lf 14295867525) (lf 14295867525)) (node (lf 1153045214564909264) (lf 9002677717688710758412) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 12013707411) (lf 3457359) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 1135017066924834888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 9298167925027583557696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241481) (lf 8707800041680603316260) (lf 15638241481) (lf 15638241481))) (node (node (lf 13745439023113) (lf 1179715) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702859460773) (lf 116558702215196) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832836821) (lf 792718756500865044) (lf 14832836821) (lf 14832836821)) (lf 1153052362061512880))) (node (node (node (lf 4765048839) (lf 17249050817) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 783720904101576748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389140541) (lf 138550679928886) (lf 8389140541) (lf 8389140541)) (node (lf 1810643) (lf 140751984590875) (lf 1810643) (lf 1810643))) (node (node (lf 95118293082253) (lf 3440941) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307651620) (lf 12886081600) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 126458200129735) (lf 9297969755648862617644) (lf 126458200129735) (lf 126458200129735)) (node (lf 1892515) (lf 1153040261258608652) (lf 1892515) (lf 1892515))) (node (node (lf 83418980840614172431630340) (lf 3440987) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879702673) (lf 100065759117336) (lf 11879702673) (lf 11879702673)) (node (lf 61028331806791) (lf 747682759421771784) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429720636300764741676) (lf 9076689893756261417008) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5973155865) (lf 117657408552995) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 7084360458003596869660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 792723704772952100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7852433461))) (node (node (node (lf 9740205143286557491204) (lf 3350935) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8486285992611741450374) (lf 98961281540148) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16980091037) (lf 123158993305676) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 5460866824533992112136) (lf 6241820701) (lf 6241820701))) (node (node (lf 9961593105863866925062) (lf 3522869) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8707655931444491223180) (lf 810742500590780460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12101460473106039095304) (lf 7379517380278345973806) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16443613413) (lf 9002749779680795328532) (lf 16443613413) (lf 16443613413))) (node (node (lf 117110136348821) (lf 3211625) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 7084324427007554584600) (lf 12148170899) (lf 12148170899)) (node (lf 1513262256791060552) (lf 738675560435449868) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1648378493627121710) (lf 1153040264211398712) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1269787) (lf 1134990677303123992) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 11544100908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 972868789379727398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986798647))))))
set_option maxRecDepth 524288 in
private def p37850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57a303c8211e85181630286650c0d45160399026a28718c48a0c59b0c0544fe3e487050dcd44f60268eeca2771c142e29092a273013c89bc19b000a01fa89ac3db222144ce411881d1e6a0eec7a15131805e00ac761512f895e13640cc912da21624a25d0c1cd0bae2e82895c71b0bba1362894c9651121449e0f4806301510ff6397806709c90fee1fd844907f9449602a8198a2471be43a2512180aa02c400850838462420a888c2332221447e119830d04ca03ec88ec8d32237265445451198be6139288bc017002606ba88ac0130361444e1198265215e01fa888c71300b6099a887c233026a07041e98267221b066c46a910b931622ca884c2ab0a4a02aa883c06d09c50f3e127818107970f3c22183caa20b1a1c35186b892a701cc4a9510382e61a4c2e851018be2137a66fc45f08b2116c66f50ff8cba06de2488854836706dc00e81b2a1fb08d40208258a1f704f40c147f98d0e18e435c47f58ff21b5c3fa4fdb8042035c7ed50f990ce1af287bc9ad11c3264447050f58fb61f7c69d50f385760c6a878c70904bd43be2de866ea1db1f2438287f2a1d71c2412f816902fe009c06b84c8a1d32d845ae840316bd439e24783f4a1cb04f40d850e390c21afa122c23100660b6c12250e1827a062286fc7490ee9437605a8106a1b702d407750d98f921fda86bc863095143560b590cca1a71cc414150d190ca1afa867c6870d121322360c44b10a91afe360865d0d7d244e21f8921122543363498fc0a1971c24823816b09914326102821ea18f02d407650c584120814076459d8b3a1f4a861c0b50211430611c82c1004d42fe7d7909b0101427e029909ea17b3f34214818287ab0f5413350bb8916129285cc71f1f5f12bc26b4f89898a00542994f7d9f12207c40e8f7c9f133e244118fae9eef0df422a4813902a204c7bb50b7888e114c17d50b5846e1cb437350b3846607141ed80792163099c857c10f111142b6149872d00ca09fa855c30d16212d265a48b250fb22c825a4c7db0fbe2d22854c07d118b23144d1888a91db265447650a78e720994852c10f12f9428e4d088e8a133423c84c807ca14342244a1509f895e135c84ec07d2137248c84cc9a11111425e2d590959356252e4ce894aa127147401e84c6a1231b9c3e7866ea11f12bc11988cf1246099c40084d8a11b121424e499b935620a4440c881133520d622f8834a117230c844c9a11245421e1188244906b20bc41a508580c6029277dc1d1038a076c77d47cb8f9619ba841c3950dde00d41234907919e268448350818fda211283fc13d030903d629486750a7503c6078801501e941f6353880d10a941ee3f487e30dcd41e6234875d107141d624686a510ca215439484730d16193e42387490959150e35290748a7b14f43278542a0ef19cc30f86aea0eb2194839c48d10ad41c634a8846895b211442387c90dfe1b9a0c6c35d0f71061e0c38017031912ae11a803b0e0e0ee414f825c815b12b422084aa815702b400980aaa0df011c2614875802221d4439506d8e9e14ca835c49310b141a637d84c0a0cf08dc1f38295050141963778244a0c708dc14683e7050141862488852915f1724321487d9196056c43e88aea0bf17c4272505d846e1c9c148827ea0b702ec1948106a0b31cbc82bc7c907d6203a82ac38508a9414e347855ca0a30df41fb504f808e0622826c0210361412e09e81b49213262c48450498a02138a823c2350092009a822c59b0cdd410e28290348aaf1c042ab84c8a083268c4554989934226226d8cdb10cdd40fe3848049098940f64d188c4a0771f2440750398be6142427050378a1640d639284e2a06717cc28484e4919b01141e1818890ff21fc46640bd841202f2818c321063a1152817c72b205b1ccc19b502b888a0cea814c0210371409e39984e2a04b08dc1414143828606ba811c13d035d22f634688bca04311ec10e501f82fa05ac013501d82ce05dc013501b857e0cea10ec6930439406639984e6a02308148085017846e1ccc14148a1932a228280ac4730951403e102900e927726cc49d48ad931622b247fc68b0d1a2fca443c88711fd254e3998280927f26cc4a94883910624fa46ec9a911b9404e4d3896892b325644b88904a017081480550118d2e403e238821e9f871a5c7e1500d91f2267445c500b8d32401a804c2090211401e23f821e9fff1f6c232883686ab0d547ff500591f226744d55003857e0cda800c885135d3fd62318ff49fff10a42524ffd884a3f2a7fdc239047611527fcc2bf06013f564178fd49fef0184053801502113fd641786850fb620da7ecc4831fb122de4d488b69fe73f8424e4ff1849211d417d48f7935223da7f7c9d3004d3fb63e487f49fd718442cb85ae9fd301c42714fe786fa3f9615f847508a93f8e417840f0fb6127441a8fe1934e24627efcbb916c6310c7eec47702e23f027edc21f043611dc0c44fd986ee0f827ebc42103f53f5634288369fa71c1426349759186043e4d088ce821b043400d810e923f221c48f487190e225d436848e79322239a472c9b311c93f4609e80269f9f166c2e849a79352269a7e6c4231f9711b42524fc988ea0bf27e3c6d112fa26844ba4fc588760b8a7e1c20501d222f623d821e910b221445e421d840a05cc10e4fc1840a08727dfc0a103f93ef63a984530cdd) (ReplayFast.packedGroup 6 0x23c679a88f123963c6455a851f23e14806349821aa3e347c457a809116ed47fe40a8f42956b0aa428f8ab4a047468479f4ab59e623b0c79a8de720462ad40f18efd041a126c5658b2b08e20862811cf311e6a024c04d849b173247fc224844109122e548118407078a2e3a8ffcf351e62126c5cc84a51f9a11c45a890fb041a3bf28e5cf351e7212bc0c7805d23f647ac797871f07a647bc2928f3b0bae472c26c51efa3623cd4798849b196a47bc65c51fd931622cc0ce51fb80ba063c79a84af052e0aa47978f3104661c7c1e9826711b2245449684d90bae3cec29291fb164e47bc24d8b2aa3f73cc479a809b172a47bc24d8b9891e33ce479a88f11e5e08cc02f871f1e8e1ec43cb8f311e82126c18791f984ca0d24851d0a3119d47c689391f11e763d14410872322463d0a8fbc26523eb0c3c8be51f390c602b28f7c48907ea110c25248f1806e08dc14b8727050223c478c83f31e8a47c429291eea3e3449c8f7c81b1e7523c63938297046e09fc183805d1812149479d85d71e8e1ec4798849b095e0d244788915125a13648f6c717230547ae3938297236f147c8db51e9934222c28f3c3d304cd471e02191c6a3cb159c3be51e3876610d28f0c5f507d606ca8efc3bb0b921fda8eec3b3074e11528edd16b23b3453c041c2330105475e09a819aa3ab1c942879118a3a70c8c82e51d18dbe009a8e7c3070215473625783db2256472e8c9914fa29e24aa8e4c6f7008614148e3c55b098947162ac91c38a9619ba2fbc5f70cdd470603f802d1df9452e2fa81b4a0bf1c7c25783d107d6464c78c88d90bae245449684d88de31c8c287905e863f1a9c42b42e99e7a1bc48a540bb863e0ba405d82caa37f467c79f518ba13602028bcc05322d545d618383d1050542663e684548de3467c82186c31e72014c37887270e463cbc7a2917523124262378c0531e7e1bc47a186e90d921b0c8df8f3b2316224c48a892d22d63d143e49178a317077404051798d921b0c4498891122a259449688d709b245e42e985d723163cba8dfc05300ee379c8c4851b0b8a45fc03e84c720d23bf44498043122a3b0c49684d90ba61904344855d0cce086c35e820d0f6204c456551bd839a1c6c89b51bb846e0a028dcc7250a0a46de37d8744a36b173c1dd87f6a3673cc48d8c7b11e8d44de02984af0bae136449189291342262c44488b3226d45468a88432a35f1e6c7a051ad877646ae0e88efc87ab02d408a810a81071c741ea40818102000404151a987d20a028d3c1e52095452e79e919f229546863e4883d0fe1467e3d18f46a317203c1f98f18a2973cf4821914aa2d31414891514b9e7e3cf479c84af00a6452c8c4807d1126224448a8965125a235c8c583d123263cbc8b48f3507d20f9c7a2912b1e3145a679e8053231201f44498915125a12bc8d08f1922563d148b4871722dd45a60298f3d231201f4448896511ae462c1e891931e5e23bc84f8f3d0e4e08dc8cf827f060e45a48d28f30a2d345a41918f410ace3bb28d2c49b0691468e42d87f0a33f3cf4148826b1e623d1c24d919ea2ff011c8bf51a180a6462403e889112ca235c8c583d123263cbc4778893122a263c8cb8f450e36427c8d08f46a32b465436851a18f623cc424d919b233f1e5c7a0856706963bb416b8111016a3b0a8cac7470f2e3d028c9c2330e3e099a8c5c053231201f4448896511ae224c48a898f125a222c4d18873095e464c78c912b1e8a465479782330e3e462c13384d904ca3cc40c98307061a00447769199815e04428c9c89112ca23bc4498915131e222c4d18977111226848cc8f3503d6464c797919d8e4e419a8ccd1991e8a1c6c8478f2f046e1c9c14082911e62126c393823705020a44798828323370c1c1a45199895e1c8c8cb85f51e5e203c119871f0f861b443a3916ea32b1c9c11b9194a32f1c9c11b83f3232b0a0c1838f4710963d043a387170ef54626014802d2311464e38f84af11262454496919189b2463e2e981b2a31b020403e81bf0052462677e85c70df645fe28d84c6a16308cc0e583d3216202028a5cf3900a63cfc79d917f1e6a452c79782370e4e0a5483382811e320fa40e68f450102426c8b5514b9e763ce48ba805323123cc48a5918b8e461c7c11984af1116224c44889a3122a25943cd8977125a235c7a091790e8e1f0c36851898e3e08cc02981dd0102461e448896511ae09948c2c30f23073d043cb8f46a3030c34132517f80a612bc0f0881b104202047a38f451e86224c44887230f9224544b2892d11ae45e4797917b07e63c642eb84d90e2e45f64258f40a2f712bc407884b0ba63d0438b84d8a2f312bc119871f04ce13641e885d3101d45de1838110a2eb3ce479d80531e8a45ac49189a11112452a8b9c92b229e09928b8c56722df3d048b6c84b1e8d45ae257871b0baa13628b4c32520b9459e0f982a5015545964d0897d0e71458e11988cf04ca0c1c08651618026457e382915d8b8a131a8adc5c70309456603f9157912624548aac9850e71454e2e483bb031145462518f46a29f259446b514d837607cc0f68f3b1dfa175c09a912e8bdf44d44258f448bd717bc2f5866e801342244be400780de3cbc0388f390e3e01a47768001000e0024186826511b2245449684d90ba617540d983eb1e89452e0ee8080a2930c3c13251478732)) (q (ReplayFast.packedGroup 6 0xdec485c9b3121610fa141c2831e6923c679e8727046e001c27485f507e60a0414b8e91231223c403c81bb03ae19142e38efc91e3224c48a898f232e46fa1ebc3d70bba3cf48c481cb0df60a0c8bf8efd026a1c6e0cd8079076722cc4c5888e850717148ff419d9e623cf48f58f191e7a1c9c11b8f35000e13a4748918903961bec03c888b112222244d18965134222ac47788b1001e131c8bf80431d8606741e88283060e467c38d8346833b3c6477e81351e6a3a440e5800709d2066c2e981f50c89003e2d385c70b8a3bf47a18135228d001e79e800f000e01b477680671d2201c478c80731e5e012c8d9819d1e760734040889112ca235c8c08719230506768d9850f0e4a4634448896511ae460438e91011e89001e007804b1e7a3ce425788f1000e018c03282ab1e323cbc38f914d0766419c79d85d709b224a44c588b3039206741e89150a0cf465488443b380ca3cbc0308eed1e620c3438f80631e32012c1d98f3b0392419a1d9cf311dda3c64186871f229a08cc155852516c606f477e920504d20f44218843307660ba624690d68333171c84940079e7a003c4788e9103323cbc79c871f05d2452c0038f31054e01a4025915107a23bb438f8233235e09a446c8915125a47ba8d7ceed063246ba003c0691dda012c8c088cf1342222403e9189000e3cea8f7d137235d46061199180a2973a4478c81c5229547b638f84af1126224448a8965125a235c26c8191232546f60408e90a297452c1748b56a2970ba43a18b6285d306ec79c8e9111e2012c174806903d607947768f3b1dfa00b403d8893122a24b48b5921c85d33ce40cc8f2f1d2223c40258f1905d23a4479c871f095e3cec2eb84d91246268444481bb01010ba60dd918905d201fa4c6c8d9122a263c3bd42e99e321c7c2578893112224544b2892d11ae44ac26c8f450ba61c8c174919307a2203c36b83a78a361d12174cf19095e224c48a892d22563d1438f889112ca235c11982a704ca0ba479841999d2223c4025801f00de01ac4c6806f1e3247b479d806b1dda23c414a87271e72012c00f85d7039a379c8a5819900063bf48de8431086609f41d383b309160c1c22a832b1e82159c8e59136a37b0f441f491bd1e8947b60378f19038a23c48c4806b1dda01bc78c82950e4e3ce4025801f229712bc6f3807b11262454496912b226e3d147a083e9086210cc13e846d09160cac22a83a707023bf440785d30331263679c8f191d223bb48a58f3b03760a54393898d025e47bc1e8827d060e47b483351ef9e3246f47a283e915b906660168135033201ea8a5c1bb052a1c9c8c481f11dfa04d403d8893033224542ee892d1e8a44dc1f48f410f1609f2478cf3911e20194797871f1e6a018c78c84af0096452c03280631e323cd429281c71e5e3cd478c83d323f647ba8a5cf3b0bae481a478cf351e72012c74888f1242a3cec0f092191e5e484478c8f390e3e3a44257804b0102224c448891512ca24b446b84d92296464a908c5d72421486679c8e91242a3cec0378f190bae3cd40f0804b243200148f6912ea4333ce474892151e7601ac7768f3503c2012c03d8893122a24b489b9182a42b3cd4025921900de01a47978eed2312076c38f9214a433462479a804b1e32486490f8f2ea433072c90c521f9e6a3c640e59189095e012c0358eed00f6224c48a892d2256487689b9171a2de3d1289bc7170ace3eba0ccc889134222c40cc48f19e72012c89b806f00d23cbc79a8e911dda487479d88f11e8a06ec0408893122a24b48b890b8a43b1c7c0dd9189242b444c1868319235e3cc2908c4af242944de908851b03f526362eb8727095e1e9c3cd8f3f1e821c5c2b38747226e13641e8892b04fa2594183898d0ef9486e0978ad4a4233ce49088c08a43301fc8579212a42f1c7c8585211a42207ea90ac71f240f481c909521180963cd478c81bb1d22462403f889112ca235c90992111e5d484e1e99192a42301ac148812f15c148360f7803901490ba6187916e801f0ba47488f3d001e482e392851309c5476e11b895291e3017c8ed400f9e720ba47488f3d11e2003c28f920b1e3206ec8ce8f2f055602a400b871f00be12bc90684d91256259446b920f07a2445a907c05f2325465638f9194a41b174c0d8520ba41614940e48f3aa41706ec15580a9007248260de8efc801f3cf41748e9111e23ce428f800ea32b47c48d7518f8e4640ea8a5c3d1231d419e02c84af0bae13648978927001a265445480fa801f0aac00787c5807a029a007c2ab001e3c640f389768e370b5c79f400f8556003c797871f00be1c6c76187c512ef00f405449259dfa3b0c6f3820d16a2086c349868d0c911f1625781f303da024479d8efd0bae04d4018820d09b224944d188ab02ba169c2d48f430df2131a38dc037229a02a2007c4af046e1c9c83382810e8a448c78c83d107d21ba437b8f4300ba3d1479f87c50e36177489589251252268c4c589771166066c00791951e8d23c679c8f3511e2452c90481bb015200e40e98efca2973cd414b8f2f2296482629281df1e75481e8a784d8a2973cd402f81bb038e3c640e981df1dfa3cec09e92072326020c1e8914b1e89481e38f805f240b12bc46c8915125a13642e992038b8e19128f8c05f023e04647618eed0162159c18c8faf239703fc55ad11b124d) (q (ReplayFast.packedGroup 6 0x1a247ed4f3d83d61d860da813d23551b2e029800509ea1c4425783e703d617dc8c8400f9d22071400785030d951c6e38787388d97003c2748e91009e0d040028735056e0ac479c84af0e2217dc89584d91e8a174c39883e9101e40ec36b87cf1e861bb43658311800a1c4425785f709b2174c6f381f10b8e011c32184c90d4a433c337854b22624562007ce910682001439a82b70562003c1e88311009e0014257871109ea17dc89584d91e8a174c398903b1e861bb42fc86cb9dfa00b48ac45f983e2480a2fbc00509ea462a2a4c9a111120202007c04f001e3bf401681350a923ce4039873309ca174c38d4549801e3bf409a802d009e001427a807f111226844588196801f07c40078311a28a3ce2007c04f000a12bc27a8b9507d23d148c5912a800f04d40e1819a800b3cf40078725000e13a400287a71d210a0e0f68760800b3cf40078725000e13a40028fe8833b42bc03c4005800a067402882831e7a003c392800709d2379c1ed8f450d963cec0e686fb23720a9c7988311002601b426384c51dda1a3c186854909be17e42fb45498a96152476191311e7e01e416b914b91220d1c4b288ee800b3cf400780052371451e27484e28c0f01c48ea40059e7a0a0c15380051e6116e62dc866e800b3cf40078725000e13a43038f45228e3cec0028fe99fd23c62002c19d0466014438e826711aa262c45988cf134222242ec81cd0009451e0ce823300a2181c7a2871d04ce233c4d088891e7a003c8c4914700e23c6403c81bf06163bf28a3c19d046601443038f450e3a099c79e800f23aa3c640e28f3d2312233c4d08889033a014403c4607800e13a479e800f0e4a0674028823322423c643658f3b062201b4776830d04c6233c46a89a1131622244598606a24301c42fe84e48c0f001c0ce80511e7a003c39284e9039a181a365cf3d001e1c943658006833b3cf40078725000e13a40ce8f2e92ef1a3c2e848f38e4a1e9a141c00f1e7a1c9400384e905061e9e03384e285073cf437d82828d9713a488042839e6a3a44007831100e23c640e582831e5e0f4c02882331e7a1c9400384e90e8a0ab43cd8f410e32099c46788d51342262c44488b30c0f137c2e980058336001403c4311801e001c27490351e790a0e79e800f0e4a001c274819d80e6138a007c19d00963ce42578f3d001e3a44031806500c23c647978eed04661c7c18887210e463d047a283190ace17741ed828286233cf40078e9106220f5e15591b686233ce40ce800f1d220194797871f00c23bb40318f19009612bc79e8f352426236448a892d07ae3cec18887210e463d047a285670bba136a1ebc19d00ca3cbc0318f1900263ce400384e91e7a1bec30384c6862306740258f39001e3a440318f1900ca3cbc79a83d307ae3cc490988d9122a263c0308eed061a1c7c79e8311010e022c89d830b1e863bf41e5839903822ac21ebcf39033a003c74880651e5e1c7c11980611dda012c79e879b0f4e3d0479f83190e8e09a436591e48623001c2748f3d0e8a1bdc79f91830ace1d1c3be400f833a012c79c80071e7a13cc79d918906163bf4007870b0e4e1c847978f41046625dc8908f30801f067402580071e723cf427486fb0e8a003c4bb8f31052a3cbc38f8f4704661e5c3d18f411e7e0c3c3a3898d04c9003e79e91b11e6a001c79c84f31e760674025831100de01ac78c83d7001e3d12141c269229e136a0cecf39095e001c2748f3d033a23cc79d84f305063a4479782ab007a46dc119805f0e3e02a405387210e4606ec0f381ed1e823d1478c8efd0baa04d41ed819b1166262c49488d509b609a42b3830f1dda046479848f392ee23ca453c9a1114d25de8d88f3c91e7001c2748f3d11e60aac0f9897691e73cc479e8e9100a646241858efd11e61c2c39387211e5e3d041199121861e099446789a11112443e0e880789393014c0df8135139123ce7988e911e7a001c27486fb0e8a0a54797871f04660c2c77e918900a60744479510da1460d1a833c1111bd30c1c1a34cdb83d647824edc021022127261ed85dd221a464a479d18700f1067679c8f3d23623cf40ce8f2f0e3e017c79a8f3109364614478c23323f1181e38f805f0bae443c77e85cf0c0d20560f78761807202a2365c8d9122a263a185c6fb06151b1e430837b8d4a1af2006c00d032d0c467978f351e62017c00384e91e7a01dc15686fb0e8a1c843918f411e8a0c3c04188cf134223a48d2419d9e6a001c2748f3d046e1c9c1418f3b033a014c02e805909a23a4478c8eed052e449c8e9874504fe448c01c80371e621bdc1948f431dfa0f2c7618f3f05fe0e6416b8cda8507001c79e84f30505067679e91b103390a0e8f58e90801f3bb47988f3d0e4e08dc79a84af000e13a403b9189039601e437d888b134621cc44f88ab001e131c834917f008614d477e8ec3025604d40589121019a032c4ed82d702ae3cfc4e48765227e0f2a0cecf311e7a3cd40ce88f11e8a0a0c37c91fe85073cf43938f35000e13a43a282971d220a0c0eb8efd0617171c8bf42839e7a001c27487270e8a0a5c7489189046e3cd414184c720d2010c29a8ec300f2222c44889a312ca261c44f88f311de126c1a49175102a37a46f28f470f461e5c79f8f410e8e0b5c3af8761068e033c066834b0d8e1b2c235831106163f54006840f134a) (ReplayFast.packedGroup 6 0x3cd478c81cb1dfa04d40cb400f9d22003c26b88970bee1dec78c80050ba6152479c85fd219d1dee00285d30a923ce48ac8f2f22a213f40e68081000a1c4c119889112ca235c1329135061e45c22fbc8971d22003c26b85d30a923ce400283410e6a0ac42fb8f190bfa17e686780048bef001427e81cd0102001486785d30a923ce4039800509fa224c48a85f7202e0c1c4c78985000a3d1c4258f410e1a1dec36287388bef452400245d58bf200121d9c04f17420ecc0034549800a13f4257871100a613640ee85f689af0014748800f09fa175444b904b22a2152478c807114aa3cbc26b88cf134222245d08efd234e0fac8674a55846e458a2a4d151000a13f40e691591e5e135c2a488ce89af00143898a5509ae139a8acc005046e254c8a4c3e9219f205c7a2504b8baa00141a08735056233160399018974300b40ec807e8bab0014748800f09fa182c1a087351e72149c3888053112e2e8479782b1046633142eb85d51e323d141f5904b1dfa00b40ec807f1126224448a8965130a235c132830f1e821ca47f4504b800a13f466285d51e8a175c78c83eb229206ca5d0c053000a1c4427e8ba11dfa00b40ec807f0bee224c8b589151e8a26148674ba1800a13f48a48ba11e3201bc1f3904aa293014c0028711095e13f40dd81e50bee3c646f2c5d709b1225e002800f0bf3208c79a44d78e661cac7978f41062308cc8a4400f86223cec0078e9109ae13a444b85f90ba617c42f98f451e3207148a88de51dfa00b409a80050e1e42cc03c8f2f111208dc4a989a107a222c40cd4de5800a171c02384c70e0a45fa2fcc8971d22135c2748f3b0bf23bf40e88e911e76135c27488970bf23bf4016800f062245446f28f19227b01c42704de580f222444b288d714aa1394385872f0e663d148598f2e94ab0014039806d1e5e3cf47764897800a0c4479d8f35112e135c27483111e763cd40028a5509ca1cbc8114a55800a458440f8f4289af0c4479d800f1d2200146f28efd005a44f479a915109ae174c2f885f31e8a3c640df813500fe2244444850312ca268452a88d7116244d40cd8f2f07a2254a26bce911e76003c1888de51dfa44f479a81d109ad45460289175046e3cba26bc3111e76003c8a883111e76003c7488005068207ac78c804f010222444b288d709ae3d14281913515ea3cbc097873310e5135e39784d71e5e08dc1f48952a27b3cec002889703ae456478c8081230a3d14397918310e644f28c2c8190009460e39784d71e5e08dc1f98952a2b3001481181d7005a013c03f872f09ae3cbc03984e69bcb0c4479d800f1d22379479a91590be63c640e281f122a1456679d8de51e6a07c41888e91000a45640e28f1900e204f40da83eb1e8a140c32285c922ff20447a144d7800a1c4c448896511ae21cc26b517580a2013c7978f1922c70f9c4a9515986223cec6f28f3503e2003c8a8c50316ed3cf638991809bcb0c4479d8005112e0c4479d800f000a0d0440c8f450e5e21cc90d48978be2408a439c06d09cd16de386873886230c4479d44d7a3023bb2188c5b71e6a0c447978f391d2221cc78c8897235621cc78c85b71e6a3ce426b8005027a171c023818907763d0c66d893d90223d1244bc00509ea0204029800509ea1c4444489a1211e336c7a248739e72135c748800f038a2d5a3e8c7c90f9f1c148da45b786223cbc7488f3900a6001427a8711095e16dc78c87cf0bea174c7a291d909b11f3e79c84d7000a207c40c8f431e8a3d1c3e487050b8a1fc443386428b6f014c00284f5242d0c4679c84d71d22014c00284f50e2212bc00782370b6e3cd418885d309b224ac4b288ef0f9e3c6403783e7086609ec24a919a8f9f001479c8711095e3a4427a80530622174c26c81c50bed1d8639891a8862316dc79a8f391d220c443b08f1886233a440e285b71e6a3ce426b8e9100a6001427a84af001e17dc8958f450e620fa421884332076203c2368f430dae1f443e783cd0dda0c422dbcf391d2216dc78c81db00a6001427a85f7103e20647a18f451e8e1f2439883f322f516de029800509ea12bc0e585f72256207c7a28f431e8e1f2438285c52345135e7488053000a13d438884af068237940dd85f709b2135c3508f3d1116224c4488889134624544b289a110e6261446b85b71e5e08cc1329181061e0c2477691511e6a07c40f58efd1e32458c01681350262004405f852b0ada02cc49e89a9112d45461198265061e3d04041916d1e8916de0028711095e13642e985b71e6a07ac78c85dd1e8a433e39883e91fd340ec7f445b7800a1c4425784d90ba616dc31e85c1204720647a24f3d8376001427a80808b83001439c881f0dd21bac7a190231e8d16de11b8341000a1cd46f3881f10323d0c7a28f470f921cc4426884b0f76218437f86410dce16dc2e0874b0cdd085e77e802d03a201fa007c341000a1cd4158800f1e3201bc10b86cb8e6617ae2f984e6842f0d040028735056e003c78c81eb056201bc11b8e911bce3ce4257871109ea014c79e86cb0ec2174c31784d91246268444481d11dfa04f4023907f004e01f48988217017217aa3b0c6cb07ce07ac03787609fd33d0c7edc6ed0e713cf6029800509ea1c4425783e703d601bc11b8de70d963cf42e984d91246268444481d11dfa04f403e80290b8e130c013864920fe)))) (q (q (ReplayFast.packedGroup 6 0x423e119908ea097003c79d901904660014388800f054a3cc48258f430dda20447a2916d1e82423e18790a6a09f429439c504b801e44ec79d5019807a147489345c199b6001400780650526085c7a285c1001e336c1498065042e3d14803c0051022261266dccdb09ad3fa64118f3a9d2300540854de580121ce266dcf35000a003c40f8985a2763d0a49ec3e703651d8611b83e90e6209f22e0c8171e750a0611b828104fe0f8c8184217846e1d82007ce91000a02ec27484f509fa3ce479d800f009601440278f2f1e321ccc88c400f9d22001405d84fd1e7613d479c84e9001e171c02384c70da61c147a184df0be224f2007ce91000a02ec27e8f3b09ea3ce4274800f0be644f2007ce911dfa00b42e08005017613f479d84f51e7213a40078f311e3204d40df89850ba617c47a28217033622cc4c588d5222245147974985800a3a4405d84fd1e7613d479c84e911223d144c280731e5e067489a4985800a3a4405d84f51e72252627484e091231cbc88045c19e6a3a4405d84e9000a13d479c84fd0b823cea41fc9690ef726a44a445c1800a207c40c8f431e8a45842f8872f09c902ee7488cdb1e5e014444885c10ef602ec79d8e91000a205c40e8f451e863d1c2fe8f19130a20fa66dc8910b8202ec79d800f1e620a348ac4985839a00140168ba1026a222c44989a3122a212c45589851e821c344a98f3f0dd61ce24a9c705234220f42d390ed0716057a448c5c10ef6174c05d8f3b1d22001479c84af0e22014c26c89231342222440e8f4317423bf400288170fa23d123bdc5c101763cec0078f311d22001440b881d1e8a3d0c7a385d51e5e1c4c028877b1e320fac81d884b0e5e3d0479c83a91dda01a48d38efd1742224c48a89850e721bac3d58f3e8ef7001440b8f45103a3d0c2ea8f2f00a21dec5d0883f8fa23bf23bdc0050baa3cbc3898893112224544b2892d11ae44441e8903b0e5e3ce42fbc4af1bc9175639883e92075170605d84d78baa3cea1dac07120310ace2e690ee842f0f441ed8f2f051a476a05dc0051d22085c2e980bb0be23d142f98f1910323cd40078f311bce20447a38f4305663cbc89a83db119e23544d0898b111222cc0e291388567128c11b80730e660a344a9827f07c640c41da883f086a18c43fa42178176003c7988e910b82085c0289151051a3cba10bc2b30bee3c642e08e91000a379c26b8f4510223d1c7a1821703d604f42e483bb0c8606240c387f50d6a00fc80344d7856602ec2fb8f1900e2170474883eb09ae46f2159c0bb0bee3c6403885c103d6001444882b312ca3cbc46b82330e26099c1e881b5002e1dec7a2800510223d0c281915e8ef71cbc28191208bef3a442fb81c5237917de05d80051126224448a8965130a235c1598f2f0e2644d48888f4507a21cbc7f442b3817601cc39982b28b833cd42e0800f1e623a4400285f700a2013c0268f2f1e323bb4191904a8bef02ec002889112ca235c2fb90230e5e00143bd916d07a20fcc7a08f2f0e1a2dee11982668bef02ec2fb8f18912f08cc38991e68bef22444b288d7000a20647a2872f0ef60f448888f2f00e60ace28184e481773a4479c80530566001438884af0176174c26c8923134222242fb892b12ca235c0078f3116f617d48de8f4510223d0c7a384a3112e3cbc119826707a246b42174b7b9e323a4479c80bb0ba607140028711095e3a44029918b09b117de0dd81f1238102ee79c82b30bee3c640f580bb1e8a3a4402980050e22003c79888111e8e3d0c25188971e5e423c4d08889237a074477e83bb027a17248274897851a0f9c21945f781763d1479c82b31d22014c257800f1e62473489585dd1e5e248c14689a11112071403f8b7b005a07c477e40bb9e7202ec66d82b289af469c8d543a9846644dc18c91728177003c7988f390566135c7978f191d22071478c91bd04663a4402980050e2212bc4458893112247b44d1891512ca22ac496898511ae1364888826507a2064c8b682b3060e0014388800f1e623a446f38f4106323bb439c86e90dda1bac7a18f3f0f9240ec8ef85c50dbe1b6c77e87f7017600b41c583b5075204340ad845506e22d5c604848d0c7e301c1138c1289af3ce411b828d07d21cc4140827d00d60c947768f410ace3032159c2b31e5e3cd474880530bee224426b89651e8a235c04145f79e6a170674881db2379135e0028711112624544c28005103e3d0c2e285c085673cd40029023000a1c442578e9100a60acc2e984d9124626844448f350bea135c78c42b39e6a00141598f1922c6408a159cf351d2200140e5902305663cd47488053001e3cc444b8915112601fc0168efd0b8e17da44bc731046e24b444b827f00d63bb489b916e85673cd47488053000a1c4425782b30ba6136449189a1111245c226bc1cb01010ace002873505663cd47488053001e3cc426b90d3122a224c8b8c1db0101458e398914987e61dea869c005125a225c825d023116301bc11b83f321a5135e0028f351d22014c78c81cb09ae01fc0168efd0b8e17dc811489786460c9477691371e811dee002881f101e1f247a145f7800a207c7a18f470f921c148d144d7800a1cd41598e9100a612bc78c8893122a24b48958f450e62261479a8711103e3d0c3e4880f07a2135c2e385c08a931bfc8d044d79d22014c44489a11162) (ReplayFast.packedGroup 6 0x10ca0adc0051e72001c02f8f2f001e067c149815a89af166c2ff4305800a3ce4003805f1e5e067c00781e702b7056c79a4005801e067c03180051e7614442f984e084cf0a4c52a4005833e00144118817103a3cd47a28f430bfa41620cfc00f033e019478c826700ba3ce439984e3000a135c79a800f1e32099c02e8f390a223fa2133c4d7001e067c032800704ce1ccc8a342ff85fe111418245f9828e07e226bc75f001e135c79d819f00ca3c6402e85f91e711d7e00784d71e76067c03280070bf31ccc2f7c51109c5135e007819f07de17e2134c50709c5067e78c8f2f04d2016c003800f0a0e067a1e0c65b087e233c4b0419f80b6001c0cf8f3b001e019c27180050e5e433a0cfc00f000a016c00380091e8a0f6c26b9111078220447a188d5131622cc0f981bd1dfa00e48a98133033d135e007805b000e00247a283db03e6001488888d5131622cc1e0819b026604d477e803922a645fa1e0c00f0a22019c2e984e084d3001479a8fe91e323cbc79a800500b6001c00780092045099e26b8f19001e001c033800504d214440048f450e1e099c0f985e91e820f04797908f1e620a948b38815023e3bf40de89248bd314441fec06707e31cac27143c18a22019c8134267800a003c00380091e8a206479a40098a2217c41fe4007801e001479c80070376002413384e909e23cec89d8f4310223d148778f4684cf002400381bb1e72003c002821f1e6a099c79d88171e8a3d1c1f783eb131a3cba133c21f1e6a00241338f31001e0a9480c426784ce3d14803800e84cf09a410f8f35000a3ce4388800f07de4294797421f800a003c411881f130a3cea0adc0051046248c79d4009800e3c6490480070376003c0028de70072002479882671e76056c274913b0b8e3d0c2618649103e1a2479a8f47054a459c14188ab023e007410f818484cf003c002882322663cd444b8f4682b70024798800f00723c6400381bb000a3ce4388815b1e5e099c79a82a5239a3d147a383c123e245f21e0cf39001e028c030879f1dda3d042b38ae482b70024798800f00723c6400381bb1e7208dc03283c1051e249c0518995023e04644548ec31dda071c0588f3501f603f41838567215a3d02004c00f0072001c0dd8f39000a379c00484e909e21cdc79d913b0b8e3d0c84984c30c92191440f88110e0214d435186890ba63cd47a28f471e7e0fbc2f48f2f0cde152c1f88ec280133c6479c800500123cbc8e68f450bde1ba4376815b1e863cec2e787c922661fda2f7cf390bde3d1a004c00f00723c6400381bb1e7200140048f3505260fbc3af8f451252204440b85dd13163d0c79d88b322a60eec099843107a2067a004c0051e721c444118f3b07820024134873900090f0679c83c10ebe3cd2474c701238d23662478fe6919f25c448848ab8942478a3bcc2cd01911d7e00783ef1e8a001c0dd80051e721c4425784d92256174c49e8f1884d3003c00286ed1309001e79c800f000a001c1348f3b09e2208c40b8f351e8a3d1c0f683ef1e5e417c4c64269800e3ce400780051bce07bc0ad826909d244ec2e3909320de3d0c32286490e0214d4344881f1022174c3518f3f1e6a3d147a385e90cde152c76183ef1e5e22ac1f8c0050e2212bc16b911911a2236446789a3122a26844c3892d11d21d7c26d83470ef245f21f7c0650526085a134c00702b6003c0f78039000a3ce438883ef1e5e08cc1338f3507e23c648e68f451e8e17bc79882a5094610cc1e88fed01460184776904b1256259446b82690632336a825d13722f93fb60028711001e47c466dc79f1e8117be0028711211e3d042f790d3131f245446c4897854a128c21a43f1801e07bc01c800500c604f48a98f4310223d141f585f5234d099e0ad80050e22099c78c904f112d099e0ad800f03de00143888063027a459413343ef801e001c03283ef1e6a0a4c28e881487df001c0ad80051e721c446f283c1800a20647a28731103e3d0c3e485c91e8e003c032823703de1c442578de709b245ec2e983f107de190c322884b10ba3d047f6913707823bb422a905b0652027c13f492390323d1439885f52291099e11984af119e248c13384d907a2174c0da45c18072018c052813d20fe009c0708697033314bc2ae415b801e1ba40cc4007800a3ce4388800f1dfa336c2e08f2f02b613c440b8f451e8e001c4c681e7229a3c62003c00509e21c4425783d107d63c642eb8007225a13624c6c00f000a212c7a0898d1e620a942518432931b08cc388830f211e0994362898c82b717047978cdb1e72003c79d81f3209613a40ad88ab9e620a945ab415b800a003c89d8f431e8e20447a281f31dfa440478c813502b60f44853415b800a1c4488c88d111b2233c46989a3122a26844ca88ab131e23a445491f51dfa04d400781f322720d2424a842f0716212c7a0913d1dda044c7618031041a056a89ec567020144e6007803d03e6001438880a500c23bb44258f410ace1e0288cc23323ed429e88888d5131622cc0cd85d3214d440600781f321df17d4853c8610c8d412e66d8f3b0b823cbc0028f390e22412c78c90ef214e3d0c37688111e8a3d1c8808f31211e45f2880c00f03e61474055811f1249042608c8108a1df0014388800f054a47347988f45214e3d0c37690a4a1a700143889154a14f44ec00750a5a2de)) (q (ReplayFast.packedGroup 6 0x130c1cb8553048e00cc7724b9587a6071c5ca518780ca0a3c0515185a2f23bdc27480590752408e7db8fff8f3e3eea26ac03909aa3cac03181e31ffe460c0514fffa2f23bdc01c84d51e56078c8c28f99024a3e8c35684eb0ac23ffc7a98cb520463eda7ffc56109d63ffa8c2c0630a0e460c05444d589aa3e8c3da8fbaa3070aa41528b27a2c63eca26ac03922f23bdc5938fb3055213545a28f9900ce144c05344d5a2f23bdc08f8ee5016213548b6cf9920b7019c90544d580aa13ac2b085d7156a1352593d1791dee072402a84f722da047c77280b1164e3e642b0871120b52c9e8c18067164e3d4c399835f04fd2c9e033850704c2063c01c828301522c9c7c25183831e0a3c152809b013e3d4c1fd8f8507a62e528b6c1c922da2aaa5a2c18f0c16132c2b085d70c0a2d128bcd179054a3e14154917f9f6645cc8b25179823201848bc803d0a3a029a43ec0ab22ce06ec0f48f851e560e54106813510fa091a8bec8ad119145e608c806122f23ecc8bdc03d0a3e029a8bccfad023201848b28f8522f23cac01e80a70a0e3e6457cc60515f145e608c806103ce00f4051517590463eca593c3fb164d45ce89d9171903e3ee28b7c17108ee1a5c7e0516d904607b47c2516590463eb21eac32707a9458e4118f84a2bf12ac8acc81d1f71240e4458889207a043c123908704ca2dec23083910576121c44a890307c145560288ba0a1a7043c8a7920f0042434a8a9c71f00be08cc257810f2112453c90784d9015e064c43751518e3e017c187855f1e89453e38f805f229b043c8a4d1cf04c9405e38884ed202d44f61988ec38e5a40922e1c3311d8516e62e185b8832f04d40e081968bef01742fb4af98bae2be23a6c41f09490bb6176874d222544e6470889aa26f24344b4513380b224f418991caa20b175c882512f86fa0f12896c73104fd44ae1c2859ca2430b1c37350cfa19e3eba3bec3130ef9447e2e784c8a2331d44889c0b70595040602a8100a21304d489250a18d5a233a7f3c6ad0af9233e2b08fe68af3233c8508578a20b073c55d51018bae2d12878c49108a90f061088213078143be3458840928f1c0426448a58af2032c45289469e73015c79c4de59bca3eba875c749227d434e1e881b4a19f42842bd416d82da0512865c5c7098d42e61148c76a16711041ff50ad807a429e37d84c496f3071c5bc50a58cce1af2847c30d1e3141fe3918744a0fb11c47e05079813630227f3cfe713153f561e98fd4a0eb0a5c03280a6a0cb08dc013506390d212a282fc6970435416e7d78ab5956a03f265ac28f00ca3bb2593c3d3196a026c5935059826a00c405888749fa7173c7e9432180ce138218ec237007a424c26186d304fe46ec190831d07f20e0c013904b8a5e02f281ccde30cdd40ce43d88d6a0473f9c49e4fe98e2215847f450179f5e249c844894512fa15ec39c85350dd2131279ec0571e79401e38982649fff3f9c46744e58e5613927f6c7111fd33ebc7f3d0a10af93f6602b830d04ca44740804fd5919e453c9074f478ac20c34058871f1e313d1677e88ce9e871c042624f418fa61b9a79fc48f07ed2f366638f2f17993cee06880269e73262c38f8f35861a3bf2798c86501593cbe346821a9ddf15842af8eee9e3303fc88e82649dfb24b44c7826491e3126c18688f09ddb0c94761c72d04fd004645680109bcf1ccc2724cdb8e4a13922e0c1e30b8126ce02790b285030a3414049a980ba44ba4d1c057223d26860289112933b08d487549958e26423a1d4c7170751264e02f921093230124865498d809a3cf24bdc051230125e602f91cc92e312bc895496f80be484a409c81110252596118906492c720bc83c4961a0ea150a07ac57301e920ee417883a848708c4121424184620902123c231048d0856100821492bf100c7ec42638466098a26cc4af09b109961198264924320bc7ff4837905e20da26ac4af09a9136e25784da907320bc41c48999242226245fc921117d243e4b8890e90f325c443c494f92e225ba49cc971129d24564b88938914b24544524893922a224a43dc96510f524ae4b2892a914725944514937932224da497c991125d23e64ce88f8921b26a4486489593522252499c9a9126524464d98910816726cc0594901936624024a2c995128923064ca88c0913f268c44f486f934221ba3e3c9930f8d1b464bd86d092bb25e4368465b92c6196a4adc95f0cb524464ad865a921f258432d490d92ba196a21fc911087d226e487843e912b243421f40b3912a02ca44cc89b016521e644c80b2802321e4008487790ee0042437c86f002121ee43d801093171c7c02f85611f5d261e1029200930b1cac26f493d80b244da494c62d220924960f99108924713cc8bc48ff846a43c2122c6f30489233e02f90b8917b01c481c48b380de418a455c071206522a610288bc912f1a2447f4145840e0512165c239059509fe11b827e84fb08dc13e4219840a086210dc20504350886102822084bf08d412f425d846a097212dc23504b509ee11b827a871308ec1c44259846a0962196c46b1fa90c163979120843f01bc8ce419f80d6474a0adc49120f9050e0399016801f154c2624007889e112c1fb4005860a001479c800700be3cbc11b80591dda003c0cf80631bce056c10f8f3507ce09ec1968329028611543afc43108da) (q (ReplayFast.packedGroup 6 0xf4c13191fd11a9263e7d6898f0e26277c7a94abb85e609624c7c7c51f32263c2e985070641263e3e28f9900ce3cac2d48ef700aa00447728037051e3dac4c78f53061a099446a910b0a0e02940dd8af903da3f4c7be498f93be3eb243ec5531f451f1679585a91dee004477280371f5a1f144c78f5300ca41d4053887d1f65263e2eb8055006e0a3c7b5830d0e3e263c7d98f3515752be68848f1495772294559cfa30df6003a4c7c71f09e23bf426c47c59e56175c77b8055051e3dac27487c51f661c4426c892d131e2acc8c08f5295671f147d989df95aa21f614991628f8b3cac77b8523168a3e8a2d4c0111dca00dc7958fad00c216a405384e90f8a3d4c02d85071f32175c38f84d9125a263c86e830704c91f1603085a90b8600447728037014e1f1428f8fb28f8b0184147873513521eea2d4c0111dca3cac7d687c50b523d4c1498297164d16a627485a900b602d403085d70e3e1364496898f22911f167d68f2b00223b9443b8f4900c200dc1478f6b0f8a3e1414982ab1ea63ecc02d86ef10fa3e6430284f1119f175c59e487d90fa26548c6487d89ee3e8c00786d3220d1f160308037014a06ec05a8f2b10463ecc7dd82971ea6016c1e987c511aa235c885892b0f2e3edc38c887d0f5e3e8c45284e31f3122962eb84eb09b121f636f8725004e3e6409985d703351f168e78262839f0a5c7a940119e563eb40088ef7039e3fdc3e28877853e0a8c59347c59fee018405f828f1ed63d2417f803305a62c1401e80a503761f147c282ab03da3ecc78a8965041a188c09a88c9115a05723e2c1bb007a1f147e988211f711f162008f491e2a04d41ca8aff04820f2c4648705115a131c2d3815e839f073c2d4c5071f31073e7d68f2b039e132c57c41cf9f5a02842748f2b051e3dac2d48f53039e3e1414f82ab1e923ecc01982d30dde1c4c5648964839f10040e783d307f62aca2d4c0bf051e3dac14982891f0a3d2417f81cf05a62aba008c0110b52028456a45f98e4e1bf48dd827f04ba236412d45a980223cac7d685071f3218142eb81c915750c76384825c80230a3c7b580bf1e563eb4008831d0c0a019c052803b00723d2417f8f1505a6070c557431d95c218ac30d8aba80230a3c7b580bf00223c5401c81ed1f0a126c56f831d08de129426ac44b06010c761478f6b09362b7c18e8f49091a3ff447f431d817e08f416982ff15ad00460dd828f1ed602c47958055017e04d401885f9041a00447a482ff04620b4c4e280c9114221da008cf2b026a3eb414f803b0956029c7dc80670b523e64302815d095e175c4ef8010851f21f47a98065051e2d4426a84e910fa3d4c14780651f461f1408f88a51f5a1354274887d1ea60a3c0329179007a47ac80c80a91f6607cc276831d1f3218c46f348a589aa21f47a9828f00ca13dc7d9905d06be45ea26ac87d1ea632d47db828f00ca45e477b84d51f32016449e8567124e446c4a288cf1dca02c45bb8fa301fe0c1c13f86d30af614d401e88a509892dde43e8f5300ca0a3c5a8c125135300f428c80a6919f21f47a9828f00ca00dc08f80a70a32047c43e8f53051e019401b80a722f23bdc65a8fb709aa3e6449e8927128a159c7d188a58a3a3f9c7d645ef8e12096a26ac87d1ea60a3c03284d51dca00dc08f8507014d14360808f2a89ab21f47a9828f00ca1354092850d0f8913567d1887d1ea61ccc03284d50d5a17bc7d644d589aa3c5410691791dee3e8c43e8f53196a3edc2b18031016202fc03288a50a6a00f428384c31bce261c4948bea90fb45e477b887d16ee26a40928fa3023e3b945a88fad09aa3c5410686ad119e3e642838bcc93532ddc5ca8fb31352018c8bd49a9972a3ecc795916d09aa3c545a88fad038604d443e871f0bae26a2051c06303ce028a5cacb511f5a458c8bc8ef710fa2d445ca8f4922be3eb25cac71300ae1bbc39c897d021e099418c9022971f128c7dd4b7796a2460c7d64b518a3a21f426a8f1516a23e1415281f316ee06f48c24b5189aa3c545ca811f1dca083443e81d322ce0a6c04d8f4916a20e5410c8477171d459e43e8c08972b21f413091671f0a2e5405581e91e560fec1e98c52972b459c7c2887d09aa3c54154829b1f663d2438990830dde2b2681e897f0e7121f62748b951f4604948c591671f0a098426a8f1510fa3d2481f829b0e12154c80c90931dca3cac1fd898707a60834564487d89aa3c542748b951f4604948c591671f0a44ec7dc803d006a1bd48b98fb305521bec43e800f1dc9462e5ca8fa3024a13a48bc8ef700ae135478a8fad23163ecc27887131f32019c01e80a7054a0a6c7c28f492106230c0878265063246361f88fb6a3172e543d98fa2972b13a45ca8fad230f13dc2758fb311e723cc7cc4b95972a461c7d991898f623eea8c3c4e909da3e64033803d227602a47dc81f3103e3e125cac2a9054a3ecc8b98f8489ab2e547cc8067007213547d681ef0a2202a41b8920c972b13547d691791dee01645ca8125023e3e8c77285612312462c7a98cb5230e24f47db518b89aa3eb45ca81251f4646248bc8ef70ac2047c7728059230e262a8c4c4ed06163eca8c3c0b11569461680c8f2a972b13547d681ef0072461c7a99185241a02ac8b3806305520a6c7c283fb1e563ecc7a4896f0dde234481e8b9509da3e8c7e985c71f72) (ReplayFast.packedGroup 6 0x136e2f4828f1ed6015c47841ef92863e8c008917f0a4a17a41478f6b0b523bdc4ef81ef052e12ae7ec8f5283df136c8bf89431f46004429285a91dee277c2f48401051e3dac739812d006e449c7958b7903de3f6478a8f5309561c9c7a49123072a0f2c60144dba2fe250c7d180110a4a16a477b89df15ee45fc4a18fa3002214942d48ef713be0a3c7b585e9052e3d4c02b830d2302423c46988d70162446c4958ee50a1a00dc32380a50ba6019c26d8f988b5300448bf85250bd20a3c7b58061102a00dc08980a720ea029490682a31ea606ec0f48f1509363d24795839507a616a44838414902b3b94030801122fe14941478f6b131e2054151809b1e920bfc32482d30616228e7728f15130e074c1068b4e902b3b944a18fa3002245fc292828f1ed620544518f4905fe0b4c64e8ca10aea3292451cee51e2a08348bf8401002239cc01d84ab0dfa228c12e825b1ea63cac1fd847507a608645e5498f851e250c7d1801122fe14944c78af900760a8c0534af99ed63b947a482ff05a62c142ba8b0a931f00448bf8525241a3c54200913b22f63ee4151839907962c7a4a1c94322fd143600881e90a1924a624d834a8bd300444948fb30e1a1c447db85e91f31250e3d78fba9253004429291eb1ea61c7c38c8f9907fa3eda479c03305a6421a46ac7971f75228e292803b0546449a2e0c05f00c600440f4828f1ed6029400a8029007600dc7a48ee505a6421c8a688c28b53016c1e98b7a839f3cac2f9832082c30044376913b1f710156383825c8023058428381cf02c2019c02a8f490076004412e86d309c500461478f6b02c2019c2e081cf00aa3d2401d85a90022138c399872b1ea63edc3dd830f024232a443b86d304b521de23a8ff88b83416c0b045a982c2019c27485c10b511f160bc8fce8b83058403381cf00aa3d2401d84e9015200447d6828f09ee3e8c38484c70242097412d817908ea0c84180859b089e4304131c1a30289073e02a8f4905463ecc7d6829f22c505860b081cf1f3201547a480111f5a098c2758fa30a27162481f426380aa3d2413182a300761bf412e8475039e00441478f6b0a263bdc030811301520c042258ffd0b823e1424d8cb88b833b941318475039e3e6402a8f491f5a0edc0f38f1504323cac302820d0bae2fa2289ce7300aa3d242558f5304c60a8c01d86fd04ba11d40e78011051e3dac18685131f4604847fc8ca88a2739cc02a8f4909563d4c7cc90a11f5912ae151803b00ca17e2133c6fd04b5098e02a8f491f5a21dc02a8f4900763eb412d86fd0e0e45647d941e3a2b23eb20e7c51f02c33ecc02a8f491f5a20747dc882309563e1202ac0111f5a0a3c7b580550236044c7d18ee500660b4c0b08f9909d6073c28f8fb30dde25943888ac8839f3eb4008805502363e8c089828f047a0bfc7b58ee505a605847cc84eb0d5a018401e826314d233bc7958c9d0136078c0ea8f1521ca24a42e084c282c30184147850707e240d43dd405580220a3c7b58ef700aa3cac03182671f460484772803305a6073c7cc85131f66259446188c7021e23b479e834b1ea6126c0b045138a3240d20e7cef70022099c7d181211dca02c41478f6b05a600cc11e82ff0a3201547958063007a3eb402c85131f6642b429a80cd113a228c08788cb210e090436188d52302073c054451392ca1c4427888c3193a422404d84d90c3a2e02133c0551e563bdc7d686ad00c6099c02b80591ea63e64399826884cf018c3e282670ac2158c8c68f9884cf1f140318fad051e3dac1338fb3206a3e642758f39039e330a133cfad051e3dac27b8fed0afa3e644a1810f1e7a144a0b0c2671f09015677b8fad00aa05847d186ad0f8a263c7d989df18e213ac47949df8ac223ca4c7cef700aa05847d18fad0d5a1f1427b8fe91f32019c63888c98ac646323e2c4e90a0e147c7cc8fe91f65098e0c78fad1f3218142eb84eb19d9078e7d191871701058611e80111f5a0a3c7b581211dca0bfc16981c916b2026c5ff40a381620b4c0198055046204d410680c9113a228c43788cb0d92421a006c055114e47a400680fa802300f47d6801104c63e643e280a31f663d24031828f1ed6058427484eb014a3e8c0f186fb098e3c540078ee505fe261c16988ad841a2b120b0cfad0022098c7cc87c501463ecc7a48063051e3dac4ef86c30dd21bd47dc851f131e3f4c0529075098e3c540dd8f530b4e00d402f8af90482230c464810f115a46040b08ef7041a453c05a8ee495f30b4c772800f1f463ce48618ef693bf028c7d98f4913be028c7d98f49051e3dac1c58af903c63c5401a82471186043c7dd91eb0f2e3d4c7db805f0e3e0c4257cc0630a3e029246ac1e303ce23524efc51f1636263e031851f22f6029415581e311ab3e141ca8f1481473d2401e916303ce1bbc278871100c60a3c7b580a3014a0a4c7a9805f0a323e8c79c88d50e711f160088fad00761f147d988231f0a0a7c05148d59dee25f484490d30ba613623e2c03b0022018c7d6828f1ed60a8c05380a30a463e147d1849b0d5a2bec8688af284c700f413145a9a06a3eca131c0111f5a141c13145139ea6099c8b1426380c602940f38f8522ea018c81a4011851e3dac79580111dca00dc2d48ef700aa1f147cc8067131e3ecc289907519b602940538f530ba606ec155830d1f0a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0478a81d100fe222c81e8553218e436c166847b12ca3f047a486930e121322580caf912863e8c05a8b01164e3eb428a8fd2964f004475880531f6e04047d9870d03ba17dc03f8f2b111201a409e914f20ca3d4a580c1011f66250c7dc8b01163f20747d64b019f46154c28a85c720dd2be64a18fa300223ac4029892d112601f4559c1011f660044758802f005a3d2478a87090aa61e04264851503c7173c0f1494380223ac40298fb702023ecc386855f0bf2250c7d786e90dda00b44938fb91e2a25142e7857b0a6a13224a1c0111d623edc0808fb30e1a250a366c2990bd23e122fcc70d0abe3792188c6fb0a2e1e02080c10123123dac7db80111d6239cc2fc8f9900a62acc27481c109e63b947d6802b06163c5457c888b111240f408782811ea61c9c03583111e920b4c47982410dea0e547dc86cd1f092be61858f1500223ac4772802b221d2ace7db85f91f321c5c0088eb100a646247b586fb15663d4c187915104ca3e8c46b851722521e0455dc07d00563b92559cfb70bf23e6438b80111d62014c08091891ce601ac1888f49156600bc4a18fa2862301241884ab38df6145c3c08ee51ed600447588f49005e01f4445903d05fe0b4c4798241193a1bd414a8fb91f0a0e5478a889d808e3f4a3c0c043001d1b3614a91228bf3040403690428a1704f47954311851617e20cdc19b0ba6139a140c719062104068c48f6b1f6e00447588ef70626142c7c28281021e229c3c08f53043e3cac08085630ace3e8c7cc8073206d0a062858f851192004475891891ed601347db8889113a01f403c8ab31dca02c43668f15050206fc7cc8f2b0e2e159c10f908f1ea51b365598ee509d2232437d80470d9a13147a4853505a60332559c4e900223ac40e08f9905023c5401f830b1f5a13e455948c980223ac4014802f005a3d2478a86cd85421bf41db825c8a17004475891891ed63edc4648ee50a1600a4017802d1e923c5437e830b1f5a07843668889010213a427c800f1f451b360088eb1021e42243c08abb1ea63e6403990428a17232477280111d6246247b58fb70626013458088892112262455d8f990a161b3255dc1c112791e0638c897a8eff0e5c55d46cd8efe1b343c0450b9f6e158c57c850b1f4523260088eb123123dac7db8313009a00ac0588b011112229c07f85630ace2be44648fa296030044758807903c2075c7d6830b1e292be60088eb123123dac0268fb70ace2be47cc8f2b206a072c03980791ea6222438c810f12f52be62b38f9900e240d214bc725052d12ae38c802b09552aee37a824693bf1c5c4c7c02b1287157c84f49078a5a1d4a478c37d07f123262858f98914745f40af481583ba3eb20e0c043038117a600881db1d6117061838f448b531c948b4450d80223ac4014802f04b63d2226dc71900a212ae18c839980fa42bc13242978a16441a147c7250a1e1d12140c0111d6206fc0ec8f2b0c0e3eb20f7c5050989073e399827e8383004475884e909de2aca0b0c011038a3ac2051c05b05de096c87e86d30daa0e941409031003609f416583e508a9016e1d88aba8023016c01b801103823e140f980a31f32019c28880a50242044c7d18ef71192004402d80a31f32019c01b81c11f0a07cc28880a501520aac7d9828f1ed60a4c7a981131dee3cf4469911b061a04040e740a380b600dc00881c11f0a07cc05187110e3e3ecc7a985250556019405440a380b600dc00881c11f0a07cc1478f6b01463ecc29289250556048408980a91f463bdc03285610955028e02d8037002207047c281f3051e3dac0b080a3003601940308f531dee3cf4468810f207a25f41418fa30a420484055829f1e92154c26180ef0b8e0b3478a803512c9028e02d8037002207047c281f3051e3dac05180a9014a0a4c09081131ea63e8c77b84ed1e71028e28e801080b707047c28011051e3dac77281ef1e56028c14f82ab05263d247d98f5305a600cc389805b12ca230c08791811dee018414b84e90a22027c8a98f98852f028c0e08f8505263d4c1478f6b03de3cac02d82ab1f661c4c14f8f491dca00cc16989651186043c8c08ef700c209941878fb7060e40f44bf8161002207cc1f88f9905063e8c08d8e9101490a0e276873881473b9400881c11f0a07cc1478f6b052e3e8c29080ab02363bdc05880a300ce01947cc8f530e3e268a051c2971f4600440e08f8503e61484055811b1dee07bc7958ee5051e3dac14180a91e2a00ec0518f48852f3b9400881c11f0a07cc14b803d0a3a02a214bc28f1ed6012c033806500c23e647a98f471ded07be7728011203207047c28011051e3dac14f82ab05263d247d98f530dde0b4c38988f31186231c81e810f11da25fc79e8ef703de3e8c39c834709d213b41878f991f6e17cc4c241ef8022148408d85c1117a3e620e0c01122fe149426d850d03823cac01e85a88383063c1478f6b03823b9426d917f08020a8c14b8f4905fe3d4c1fd82d307a62c020e0c4db03de00448bf8525080200dc83a8f530a1a0a8c2d48f2b07f60f4c89d86fb0616424c7dc8f15079618ec1cc81c1171516a60f4908489b7136c286c1ef22fe100400886fb061647ac84990191e2a3d4c1fd863b1e5607041e98b7289b745fc1478f6b05460a5c04d8f491ea6136c77b81131dca0bfc169917f00221bec18588a32125) (ReplayFast.packedGroup 6 0xdf427482591322020202dc4f50e220204446912911da260c1a38739059a1ba412d400d80223ac4000872d009a39cc7c2800d04fa476c8dd832f06563e6400e801300de20547958f490ea211541d283890dae0972006cf8500223ac4000872d009a39cc1e883e707ca0f8c79585e7060e0cac13b8455001a016c0248f4880b700a40088eb10dde20547cc84e709c6174c274807d11162224446903d23d223b4479824706923b941c58495007e10d478a81bb23ad00367c280111d6201343a88f9909c613a402d8f49005e1bbc03e888b1112223481e88ed048e0d241c58495086a06ec006405b80223ac402d83b11dca09644518991859a452a4c7c8ed068d1d460088eb1009a20547a4805b07623b9412c82cd0ea1205638884f51029179e1f38f2b07c60f94000872d00223ac4026827f0036004c0398f9909ea1c442f38f49102b00bc3bec6ef0a15179e73985e7059a1d44772805b13211d4638880111d6213d401580b11146427c44588892252158444f908913063e8c06685f70e7214d47d686e90a2a13122f3c25904b60ec436a82cb08a916fe3a882ca8b6f1e847d143b59ffe0002080c6e10daa1fda000cfb702023ecc1da877d1e9216dc2df8f2b076a000477280111d62260c89488a31dee01a440a80111d62000477283b5130644a42f349438dde1c3456488f28b6f1bbc2db48a38056013403e477d92863eb4451912913060ed40008ee51f6e04047d9870d00223ac439c877d0dd21bb47d180491f72263c2e28f990a06131a4a1c8a32252260c444810f076a3edc0808fb30e1a0044758899d1ea601441408f6b0e12012439c86ed1046250a4cec8a32252260c1da8fb702023ecc38687390dd21bb441180491f723e141dc828704b925261438a54914716fc79583b500223ac4451804b102b01440298f5301023e64365881491470ed40088eb100022aea2f3c02b00f916fe1da80111d620004772802b009e179c2df8f4900223ac402783b500023b947db81011f661c344518fa3131e153c7cc86e90dda3ee402489491f0a208c4c4cfad0a0645724a4c5bf1e9204047d980011dca01240088eb11f6e0ed4027854f0dda3ee43748889021e2522451d1291306222408785bf1e920044758804f076a3edc0808fb30e1a228c7d687390dd21bb44118fb91f0a01244a4c3b904ba0a641438f6b05023d4a4a1cf851f7222f614c83b904b9228e89489830b7e3d243bec3b51f6e04047d9870d0e721ba43768fb90a2a17142f6c049098d179e0e2807e8a9f00ac2a745bf82023ecc37780111d62013c1da80011dca00ac7db854f8e1a142e8ab807c876b04047d985e71e560ed47a486ef0b7d0ed60088eb10bce3cac02780011dca13a40808fb309f63e8c27a8f9909fa3eb40158e730e1240fc02485450a9e131c1da85c71e2a06fc03c84e11112043c28545e782023ecc0088eb109f63e8c27a8f9909fa22f47d645bf80023b940088eb10056013c2df81c500f116fe0088eb102023ecc27e8fad09ea3e6427d8fa309d20004772802b1ce6222c444903d021e091c28585e70b7e0ed42a284e30da61b6c7c445bf8a9e16fc260906f0e0a3c541ce8fb88a1704047d98fb700e601b428545e780223ac40808fb309ea25247cc450b9ea6142c77b43b58bda179c337400182023ecc0088eb1000213a427d84f509fa3e8c7cc8fad0086154c3c0903f09861ba436987051e92169c2e388ab1f7200bc78a8f2b073a06fc09a80a39146091a000c0111d6200040808fb301463d243778fb70e1a1ce44c19129010100060808fb301463d243778fb70e1a0ed48ab8000876b250c7cc80111d62013c0288f2b1ea607747d685f30769000600086c5802201f475840a380020044758899d1dee013403e899d1dee250c7cc8fb702023ecc38688892252028c4c489831ed61ce436286e90efa1e042b18fa2933b250c7cc806d133a430a559c01103a23ac24cec101022e04543dd450d850e3e12051c0111d62013402081011f663edc444810f01463d4c285c319200d00064a18f9902023ecc7db80111d6200040148003005e00b47a48f150e121e042858ab3133a3bdc57b82ef0a1a0a147a9831901fe44748034af782021eea4cec7090f0202d4036899d05de1eea4cec99d01d52ace0088eb1005e3d244a18f990e121e047d18fb70ac63bdc036850b2185264617584548afb3eb428184e28a173edc0808fb312863e640088eb1005e3d2438487811f4600b478a80290e1a26447dc86ed0afa1ce42b189831dee44a405a806d0102411c0e2850a8f0314043c0457d82023ecc01480111d6200bc7a4802d1e2a26447dc86ed12863e647db870d0e7226044a2857b0afa14d481f85030d5a3eb24c8c7090b9e0f0c26480e304bd250e7db81011f661c340088eb10996014c4a189911f5e427c4938029005e00b44a28f491e2a2acc3848fa30bf215ec80b86ed0a6a149c7dc85c9099126462b3855f1dee045c7d149438086004475880531f6e04047d9870d12863bdc1d485671ea6264484f40a382023ecc73982ef050a096c051870722e23e124c8cfb71dee159c08080111d6200bc5598f4915ee0a143dd49439f6e04047d9870d00223ac405a89431f462be4580802f005a3d2478a87090aa61e04863851513223eb403485f71e552c060088eb100a604047d989431f46)) (q (ReplayFast.packedGroup 6 0xb403f89a111120c1c0879089241e13641e885d32052044407c43e587ca45c20b0c0111d62058412cc1db1f0905860088eb102c20edc0e88f1482c306ec0b08f2b04b20ef65598f1484b3152c11a80f9008a04f41de8259004e430405a8301171e10d22a5c0111d6203e40348f2b038a03e4034806d1f320044758854b1f6613d40ae8001026e3d4c2b28fa30b76004c18e45bb80223ac427a871f00a20edc1dc8f151f7200b4376807f0b6f44a44c182828acb004475880f900da3e642a58fb309ea000409b8f530e3e01a47958081111242242fb8fad0a2a30220aec00101f204dc7a9871f1e560044758805121623e1209bc06b0b8503e607c800d1ea600447588ef7009a39c473a81371dca05747d6830b0b8e3ecc2b28f49005e15e403e84e909f621f483745798dde00bc389804d1116222481e810f12ca091c4c6900716f60ddc2308315062e242c46d82e28acb00347a980f9008e05747d6830b1f661c4c2e381371dca00447588ef7009a1c241d28133098e154c7cc84e91f46262c2b08927213e446c00180fc82bb152c7d981371dca03e402380011ce6208c40e8f851f7205747dd413781f2011c2b28fb3026e3f4c7dc8b1f0aca3ecc07c8047026e3f4c7dc86ed001a3d4c38980111d623bdc058802b009a00042e384c709861c2429a8f490af2222c468807d12f613ec2db8f6a8af30044758802b113e40f4065877f048e082c7c2838b03e2061a09bc00d1ea600447588ef709d2228c4449089026e3eb428a85031f46262c7cc41378aca3ecc27488231f0a00347a980111d623bdc2b28fb30e26228c444810f12f604dc7b545659dee0044758802b01f200347a9830b1f5a15947cc871f09e615e428b8fa30ac2427a2bcc0f90df6000405f8047098e13142e685790f3215722bcc6fb01f2011c2628535098e16f41858fad00223ac42b28f9909e63bdc015800d1ea6013433385450bfe3e8c4c58561125a15e46a088930c3201ea2b2c6fb01f20c2c0008721008e141426385bd0aca199c81a84df00e2180a2b2c0f90df6011c28284c700021c8473982b30d4e137a251c04104b5065e44491e907a6065a09cc81f104626247dc40f99e2a004475880f91f0a075c0068f53005a3bdc02681390d8601e4444810f23020ed61da8f6a87c30e54120413982723e8c78a80010f421e647b585bb1f6504e678a80111d6203e47c281d7001a3d4c0168ef7009a000403c88892252043c4c181391ed61e6c7d9871309f61ce209cc00d1ea63bdc0008f3d00b503e60088eb11e2a00347a9854b1f661c4c2dd8f6b01f23eb427e9155026f44a44c183e10e7103e6305854b1f6616ec7b5800d1ea61c4c0088eb1080200b41198ef7009a172c03e888b1112410481e810f200e2dec18a831707a203e47cc8137026a06fc1ec850302720f8637486ef0dda3d247dc8049117904e62008fbb094604e41f0838b073a10b414c8f4887c30044758802d048e057c7a485a707371c242f641398c160044758802d1ce239d47dc88290e0a17144cb84c7121601247a4839b048d04de77b854b1f660044758802d009a00347a985cb00fa2224087900704661004389860b16f60c5c07c8f9900021cac79580710bd503e6016804d00fa2224844888b095e427c26c856501f221d409a8139026e0f844ac85e28b970044758802d009a000427484fb09ea3e8c7cc872b1156137c79585d3026a06fc03c888923d244922ddc00d1ea60044758802d1dee01340008f3d11ae44a403c807d037e076427d84f51e563eb47d18f990e5622aa2bec4ef0ab31e647d1454b91aa0002286c6f5073a01e4462824687db1f341c440d7807e173c01384c901ae062a1dec045077a096423d90fa87cb011438383c304b90cbe4aa85de8657010c261415d8e0a1f3c2e784c90a96156442787ca8267140c865400d80223ac477b83b5009a003419581331f3220547a482871f0a45940088eb1009a20547a480490e121c4427a815d0a6a0cbc26385151f461584867432f8b8a45c20aec0111d6240fc1d285150b8e3e8c78a8561005a427a099c0010e5a01cc2be832f07ca3b9402180010e5a01cc8a3823700223ac473983ed111644a481e8983104620747c28fb9050e1c147a484c9046200bc37789650b4e172c2dd85cf0e720b3478a86cf03b205740998135004e3cac05c866f0bf6139a0aed04110ea0574057820b01e50cbe1f28ee500021cb403991470e6a004475885530f820cbc25a85031f5a0fb4445903d104620747c28fb9050e3d2401786ef048e0e2c42d87f487db0044758807d010200bc0f0850d1e910f96000872d00e6451c7b580111d6200ac03e888b207a0f8c7a482871f0a208c2be43e38dde23ca1d2c709009213221a4c0b920d90cbe03980010e5a138a195c05b0001003677b83b51ed60004006805b91aa3eca006c0111d620004396804d001a0e9413f830700b63d2401786ef102a3e6427184e900fa222c446903d11da091c207834880b70124000872d04fe0cbc18391bb08020044758832b08860fe40ed80111d62016c7cc83b189ce17cc8b243a580223ac4026800100e601bc7cc8f2b09ea1c440e58081111242247d785611f461e747dd432b80021cb40088eb11ce60c1c197832b08aa0e940e58f2b00de0fb48dd43a580223ac4000872d00b63e6403991db09c6) (q (ReplayFast.packedGroup 6 0x25642f246cf86ee11943ed8921029e1b3680283a08d93269c49046c5889e0bf2355c0bf042917ee2468865095117b633e87d9106d17ae3ec832c8bd305fc7e045e7929616aa1adc35b091612a22edc4cd0bc91736346907c8b970ddc485457d8d4615f22e1c4610cf6031c2dfc157042916f634386ba8b7710a41b680ac8aff2194246868d08e2432409184a88933126410a457d8c5a1aea2b2c44504c20cda295c8811355126649b88ba887f1cbc3d34417922a26ba20ac9ab110220b21ecc5330cdd0f063ae8963018e0ec64d689370a7d0d1606f90c88667011c7a141e38912105c7e541c184d60cd20aec68d201d03e6244841f094d03a602884f30e3e02be03f909b09b1016e0268078802323140404001800203e40f181611f3202bc02d819f054e00447a98f851112043c4b7401182ba0044057805b054e03a47c24011800203e40f181611f3202bc02d80111d6200a4017802d005623247a48f151dca3e1411a828b061602d40e08f531f5a264c795831b80d23f4212cc71f04c9078e057874300b503a607480111d6217a403f410ba15223ca074c001015e03e40088eb100a63e6406bc50502c102be00080111d623ecc18d8f49015e012c027805100a63cac7a98f9912921cb41d88f84815f0c6c7a48fb300b603e400080af1f32058406b8f6b053203a206bc0af1f32000407c81610a063ecc0578f9901ae3c54085834106363d24000872b01f201b48a380111d6200b43629129130622344768889021e222c273805b1f5a207441180491f723e1414383b91ea623fc1198713200e2dec1668739060e0f441a586c9092a10bc0f18f2b026a466443a41e38346411c08680b50261042e00080f90a02058206bc0f9015e3e6400081611f66035c074cf851046140c7d640d781ae0c6c7a480451f66016c1438299076e3d4c7b58713021625f44c0810f11da03a2085cfb300b60c6c7a482871ea61c4c06b80af1f32042c8948fb300021cac07c806d228e058418d8f4900223ac439c86ed0a063ee47d685cf119a04f404081cd1e55042e7d9805b06363d241438f530e260a647b583b701ae011446b88ef01d32dec1e8842f092a23fc166834a81af02bc7cc831b1e923ecc07483a50a6a035a074c00101f20584036872b09ce18dc0f140d780223ac400080f900da1cac8a381bb010222344a281610a023e8c27386371f5a1ab42bf40af86363d247d980111d62132c0578029005a00ac78a8ee50e12035c08580e9098e0e940f885530a4d03a618d8f490e123ecc06b810b076e03a41d2410b8b8e078a06bc31b1e921c247d9805b01f200040088e731f0a207c7dc83c30b9e097c1d282ef01d20ad403580d681d3097c074818681af02d43848235004e04fc0b2816704be0e9417982eb01c61154199810a815f00447588fb309ea1c4418d8f4900b603e400086c511122234087908911da136412c80af031e035c8038f5306620a141438f6b1f0a207c7dc870716b607d402283c30936097c1668344857b16fc22a422f80d644f206bc30706363d24008805b01f2000406b8f5300d60a147dd8111021a02d43ce813081af3ecc38880111d6213d418d8f490d8a222484484d9015e176c08782591f5e1a848948983111a2304445889f095e016c07c80f700021ddc7388e750466483c4b7848707b2064c7c2886f053214ac15e8f6b045e0f0406b422f8a56226443c89410cb610fc2b686ab093208ba057c0f91f661c440088eb109ea1b14444908909b2174c795810f015e3d4c90783d1200e08b6183822b80d2276c0dc40d780223ac47d984f50e220c6c7a4822b045a0d0c39c80cf0dda185c29a8fb91f5a17141d240af81f201a418d8f4900223ac47d984f50d8a222408787112112136412c888f1212222c44f805b000244f41988285050e3dac7c280d71e2a0c6c7a48fb3103e3ee438383d101f201a424d8415071602bc77283bd816a0442057c20d02220054057877904bd035e18d8f491f66016c1438f85103e3ee4383828501f201a411a8045078604f412f80d70b9e4304180847b031509662e9831b1e92016c0088eb10afa16ec79583bd050e09621dec31b1e9200442b2805b1ea60ad490783d1234e0ef22ddc05b00223ac40e581911f0a483c1438f528afb03e403580691ea63cac0c8920e8acb1b3402d45598dde00bc4458889207a043c4b28247200e118415d813887ab00bc85483e286370044758831b1f32014c40a8fb2863708f402d80f900020044036831b1dca02d41ea82b1076b0cc4088431b9f66000439580f900da451c0088eb1005e08f402d83b506820f8c15b82b1119644f489483e700fa013c79541398e2601448038b7b06ee121c18d88e71135016e0ae80111d62000407c81371ea6014409c8f49005e01f4894898300b6152e38986ef0e710c76352885482bb03e400080111d6213a40b08f9909ea05747d9416180da0fc20aec001002215f4758413980020044758854b027213a41f88f9909ea13bc2ac8fb28273152c0ae8f9900020fc402487090a0a140c12e8fb31f5a20747dc83b902723e120aec00100b605740b08f15008a0edc18e416182ba058400080f9026e3d4c38f80111d620144016807f2252260c1f283b91fb63ee21f2c709009209720aec161000203e409b8f530e3e152c0088eb100a23e140ae83e51e2a) (ReplayFast.packedGroup 6 0x242c47c8cec9dcb1a2c7724f71817e08627b5c67712413d4e239848d20c53d2643185ba9e8f0dbc8f9435589160d527a2c46d084a129a79fc7db105132a665489aa9e6b06a41fc4f2d8d4a1aea795c48d10be129a78ac6a720e53bf60b882189def1c0c12d48bf88ce170c3f088bf1362237a772c86b108d15fe346857f06f53a4623684a698eb1a34238854305d21e84363437b90ca0dea355c8011e5908fe355823f18c231d420091f28d5708fc63088630d5530c61c882148d5708fc63086ab16c630c463a80ac98e740141cf46ab847e31843558c7318ee3cc463ac36f181131ce11f8c61044a2ee45708c6f88e2314e1b982e89887237c60ed0010429221e2c286890d8d1aae11f8c610d563a4462946ab847e318463986ab183a31bc63c846918ea221c62184231811221e77287db06ee221a63ac7fb100231d4353848d10c62152639c6290c3a189463b8c7518e621b42bec6870af93b960a3814f02a62ee4639847121993ac629f86550d5d3a4620e8c089ceb09ac19b4e7186ee101c1cf4de58ce618843574d718e0e1c0c4244d418ede41c266dc0e1202131c6245835d095131be11f8c6108e62b84246885f09520db46044c318852302211fc23f15c1237e3ae86811075219e23f88468ea31a044b146b591f226ac2f6443988fe08721d1c45b087108fe3558c1d08b628e43a881bb0d6a31dc1138bb919b619cc310823f18f21a6423f900b1fbe3f0405f80e101a2036420787df028e058c6378027010a0e8c618843990ce246424e843b08720b8c1d088f911bd219e46e88f710cd30c63aa849b90b6211a1d1c45b06820d0c6188105025e15bc638869f0a521abc4b488f712660e8c16a853e847f1ad463b8cdb0c42169c1138bb90ea206ec3558c1d08b628e42f687d9135626b44d8888111c2247c11f8c431fbe05c423b8697043231bc05f80d101b21d746a083410686126c618882d18121cd404d842703ea0ad40fe826d0c82068c0134d4188b60b9c171823d08761274200840b078a0df4629423f8d56307422d8cdb0bda26c448f87d91066169c3a8838b081e1fd411f849d211a120c6188c0918a60d5c2108f5a847f336c3ec86b518ee18843558c1d08b617b44d58881081e20a43fd882d0e1e169c419838b0fea23e44d2882f0ea20d041a1849719da30c4604809b047e0e7c1ba837718a609ac2108f3e847f302439a81bb047a08fc15b87390842260c629912906ee02046b8890a99b71ad463b822717721d440dd86ab183a116c639869302e608747ef821b08fe103c05f80e118f231bc33b89210fb61d744d289ab135a23e4470893719b60d041a184971862302404d8ced05ca08f46a0837718a609ac21082ac9a8320bc48586590a8133b621e82cf073d336e22d8fc51fc532e624e843907412f360a385ac933f14a429f46b58d56307422d8b950d1a2ee43448c6f018e19c43458c7912c626bc4428215028e26ac44089a5127e1a1c63987511972182c31a86b518ea2f344cf86a118e132e63558c1d08b62e543468bb90d1231bc06386710d1631e44b189af110a08540a3868718e6170c6218751181232d604d842703f9267e2cb899f0bc610040c7907903e9267e30887d91051219e171843d07411d4624a875116c608a463b88258d1a2e52355cb79092a1aac3a88ae116c6242485c46ab95c22de43558c77044e2ee423d8fc32042037c83782188d5720945bc89091772219c63c899f065a26ac44086aa933f1f64639868717291aae1b58909177210043558c430836314c493860b0c6a20a44008c748d5731e419689af110a1a142c8845d124e18ec0f98c730262055c3554887874220a4443899e9953252c2d74b5184ee439a412c867104a31e2433cb7908fa219c63b822717722304570482595c22de451c836b16a22ee41138c770b222e543438c730fb217ac4d58881124e2184305863518ea2f3441488250936102c39a8f7118a61f045f5c80510161d9e3b687670dcd2f363fd880121fe314a5e5c09102612e562c886c696a3117c4198a3908f64084484834501be31cc63b867104321f64310814702e220dc6218b450fea103c0988f7b0ade2d423a6c4890e992e3e3ed898096f31f3c6304b7784920dfc1e24b73891a12925a8c60b135626bc4a5894f0b5e194c3574b4588f6037c10c816302de0d1433080850136009c86088e7023202f259ec9ab129616ca58fc0db163d2c9e12483c4963f034c0134b0186c609241564af98cce157257bc701098d2aee48789ae95673fcc41b4a55910e25424edc3770fc2236a295c67d105214ac41b49a1893a3f8441c49918d1626424cec4170a71265e0718130932714a429c49918d4a217435d498988fa219a4c0c37711b7119446d48678d16219a4b7c705098909f6396827c92b31e2c249833700d60cea484c47b121125562cf8144929322fc4a8486790ce1f324a0c63b124f164487149098d1a0d12473c0df04320c0417d816f0e06097246dc3a111f226ac41b48d590c60da623783690951233612483c69193166c30048c181be402a44dc0df043122662c886be911f0214088456d8a5215b243ec179079121e60358026909f018408847cf88de0da417447cd8ee2211a3d3c9af129e1aba3bcc67d12411d465dc8c6104462d8a1adc47306b51c8639784de8bf711bc1b385fa8bcb)))) (q (q (ReplayFast.packedGroup 6 0xb5c71b8c97111623444758347060e011c6e090db1b4e3cf402d8dfb037e075c39690251ba60f9c7114c978cda081c33486630cd6082481e8245208e40e25c1c72b209122b606b82d700ee0944014844708a60c0433686630aba22b429b8e490092001411883e31186231c46588ed22520d1c18390db025636a40268c9700b522b633686630aba0b5c03b844708a60c043e1487189d213ec0b08e368f8704c458340d785ae07841288029088e114c180866d040a198c22887c3047a08c437988f31186232c89488ad1706157406b84af00a6042c03c84ef1c9e011c1e68dc3073a2f4c66c80c1029221ba06bc66d0cc6157437988f3119644a446388a1118608c416b80770052111c229830101ae13a44388079192e04ac0b087971c85325e0148205160e2b144e285370182011c43781491b8521c6005804d019a14dc43840d78de623cc4659129118e228416b810b1146002c06685371b52035c7194b838f320782456c6f311e6231c45082d7005222b4066800b02161e6427482d700ee111c22983010cda198c2ae8b07025605843cb8e5509de390a532ca651c6613e471a4a6589de13cc72348ad8de600a429b8047115a13a428b85050216014c71948ad8a6e14d437988f3119644a483485c50f32370c72381d90102016c27988719b52058471947c383c243443cb8df6876b08241da470b8f8621c20f0c1e1060e094438588ad131f00f46aa4929a07a23aa456c2d7068e23ac81e82450e2b012401e8d5c8e17114c22681e1066e0cec18382510052434485c870b0de6421c4c788c68e1700a433686690cc619ac85c870b068e23bc89480471b761c54040807909d2014c64b4715840e06ec0eb81bf1bc237341f381ae83c3094486890b9221644744568d5d03c2432c6ee41e1a1a2447445687151aba111c229830104a2442c85c802914ca1c2c81290c1052a37840f0888d11da24a20f0c0290cda19a4331866b170601f40408053009e078481c8dcd0c0e37aa5c1d0b9005219b433486630cd613a4892805b00f2367c029804f2072373414b8de7035215740028537170544960eb9124a18300a46ae870b056e37b41f38dcd009e430403c81bf224b011c6dd50c18e1a1bac33686690cc619ac446912911da260c88d87391b3e13a427a8c97a20e40e2385c70b0e661c9c6f18ded00a61bac27a850a94cb082464b83130222367a456c71504a2434488590b9048a231c476911b223a42e41288047041204442238453060208146cd812711591c5688e844708a60c0412890d1221642e433186690cda19ac7de80291afe355437990871186043c86087151b02014414047158e8e35fc3798029210e40f44bf88c323d244946c68727052a40946c28d7f046200642238451008e1bec6bd83c50dce0e543e18a6510e21c544028d96a24b1c3439c84e909ea13f46c38d8b008e1b2c6f381431af635f42e983d1009e06fc8eb50c1888e114c18082092182325a88ec03d04a1446e1898346a21737c46c88029048a232c894803d008e35bc6e491098cda19a4331866b0412074402d90fd822236c287dc1511705434e1878c96a1970c3c38c805121470d1c851826484a3081c104904704a1430618981111af142e687d90b91b1d09468698251088e114c1808207089a08240138237066e436c86e90c121f6432c6c750fb85a60b5c6f750dda1ba0c4c1868e04a1bb19b433486630cd636841878db0a1b7082408850d384a2111c2298301040e11341048e171b0638646ef82db004e08dc19b8df921820c640888da284a3111c2298301040e08241288e171b0643446ef82db20c943461038209208d432e6c08d791afe0c3416a90c084a30944103820921960b5416b90cda08e35fa1ccc20902220c1c1cc4a6b840e08245358026a197111c22983010412081c832ca29004d094622384530602419433682070cc608246c78e03004e08d436c86df1bde0b4c52790d11c720944262855d219a234481e83e321950946223845306021b8c36f86e5040e08244e1809f04a1434627190cf8a0e141415850cd84121c7c02f918104ca45dc6d75065840e082483250cb8f32398a863c7991b114306103820914be009a85cc2d51afd42063488479210142a61358421056909463a182b1046a009c12886e6a1431d943b586e68e9f1d3c337509ba01600fc7d650858c0a18242cd864884e709cc15850798786400283ac2c50675267e33a899ea0c71da43b186e69f8f1f943f586e692af1ff43eb882891071d6c3ac8fc68dbb1b7436987f6886f220c4ab42e78e0a227426380e704410b86173843705c141761ac826b06713f1e7e38738a0b71d2c2995037810e0d5c097503188fe2112811c3490cdd0ec634083b111bd219e34c8866a03304140974fad8d323eb27f9c45b06863fca80bc5291339401604d83710261126e34c847f09354006383825e9f731a647dc4fff84da0ab219ec42104e20ab219cc33d08960ce27fbc173130d3bf623b8efc92c719d43d389629fe70aec1714fed84d60fea7f1c8611fbf1e2c7e54fdb90c21aea79ac80d1e693f661358fd3800e0cda7e8c1a703f53f2e24988569f8b1e2c3fd906a9f771a347ee4fb982e23eb27dbc0e120153ece34586a521f13eb623f8fc09f471a2c5ca4f9981c2086a7c4c357022e0cea7c2c7db0eba237c7f189a51356) (ReplayFast.packedGroup 6 0x82402e81c30de608fc05781ed014236fc1068027040a2812057c05b01ae385400481c30de6360c02e81e51c3a02bc6e8820704123584027802701ae385411b8df90e2608d46ef8d83006635841588399024e2702057c1bb040e079c1f58d61037200ac2e985fd1c1e1c4402980ae83cb205c70a41c380ba002406b8e1500b6070c6fc834b0e8e06ec1f78d6109fa0204445903d0e021f0c25c823e83871d1c01481bb0802353c0ff87130a6e37440f381e51ac236fc27e80510102012440b89031bbd017600480d71c2a081c02e81af07d60d2a02ec207041201740e18027046e37e20e1cdd101ae3854130805b0012017437982070412411c01388171c3a28e445581c31b7e1f4440e8e1a915727bc158809f13691bce27484f71c221ba6380813880bb374400480d71c2a016c02e8df90a6f14dc27e803d1ac114de38987470e72260c894803d1ac20734040405d9c2a01741f7834b902e387202ec05d1c1e1ccc70a8dd11ac2073402784fd0e8e00a400c8669089a01240238ddf1b7e04d45d0888b208240f4123839d1c36205c70e8953227e1d2442b405d8052374470a871109e217dc02e892d112600f46b081cd00f5002606b8e1500121d1c37480291c26016c22984470cc61bcc274803d1ac213ec27a8e111c1e0124023855105f6377c6df84c10b8a14dc12388cb22520d2c36d87750f52211238dc2070be606c2379c009007a035c70a80090e8e1ba40148e131ac21bcc38d807c8e8f1bbc0248dde8e37222c81e871b1c3a1d1c3e1c0290092011c6ef8dbf048e0e2c1ce90d91c351d1e81e80290092377c29b82468e3744a44c1871a8e17094c17d46f3840e014c028804f1c1e37e46e885f303720fcc1f38e1d10323832374c70100b50b660e280808013384c02d800905a31c0428a81398aa21312004c0d71c2a353c6c1805b040e07fc1048e11004e08d411b86d91bbe37e401986ef0e26002439c897f12fa260c81e810f2252421c12382d905a214dc57b90930a06358470789df114604e229bc5c70b8a36fc1ce8e1a80131b6427484fb09da131c6b08e0f0b8a002470d88111c3912ee334844d0f461e4442b4273840e08248e842518db61dd2122c7a500b5035e02d87a31c3d016e22384530602094402d8e171b06035c0248ddf05b6011c6df803d1ac200a412288c71196228489486f31c2a09cc708853709f60334005807c84e738546ef8245119644a46b0851504e60d2c707805309ea01f21a5c8ab0dd109ce70a8d610cd2113413984f51c1e0d2c397885884e7377c16d8d61040e12ec64e81bb037e09cc0d78dd08de701246ef8e171b06091446591291186043c0238dbf007a358401480190e161f0c3798e0f0e4e1c8c0298df91c3a483c4e4808307a2374470681eb222d1c2e28d8d831c2e377c16d8dbf088e114c180866d0cc611442ae8e1120d214dc2e28e1b079a0e7466c46f38df6377c70b8245119644a446186f3046236fc3e18e0f0f3212bc70b866d0cd2198c3358fbd1c321b9c3a387170e151f0e30386e98b52374206bc03d1ac2384c37484e909e613f406b4715918a01e2374c03d1ac2011c6df8e1303b201246ef84bb8022091206bce15206a383a02dc251088e114c18080d700b50d2e28483f080b7363c0148049007a011c85c8def1ada371c1a584bb00b6396c2d48dd90dd2398c4b288c3021e1c54040807909ea014471c86cb1c051c5610381bb03ae445c0d88e2907a217cc1f38e39241e380a374c0290b5237643038e3900a6443a2d4c04f037e01e202dc1d90102016c27984f909fa36bc71c8e4b052e398a25dcd8f11162224446903d021e4224476908704820f8c1f086c30dd21bd41c58e631c5239bc38a8e5b097638e42d482951c060d1c0289181060e436c6d747158cda111c33185c509821fd42ae87af20e112ee02984f303b2248c64e84d9170239cc21085d3231d0d2e01e8d6d009237bc0238dc7005212ec25c834b1116222481e9089210e09041f186f50716398c73785050a3638e472d89230fee1f24739434b89d2020403e81d900a6396c2818e3883c3111c102845117ae33c464f815703c2336421383c481af094401e80d683c343ec5eb40d7869609440f080d7131e35a43e188ad07e2359438a86f3048a40f44bf87991ad61c44278873892eb02c406648ad84a2035c4c787c309d21c5437985170a0235ac6b28711159209123e1c2d7088e114c180866d0cc61f0a1a5c44708a60c0412880d7131e0b5c3368663007a0d2c3e1c55d1ace14dc3e1434b888e114c180825103c2035c01e898f05ae081438a80470a2a3564106834b1589133e3cc8d6a86970fc46b282d7040a08fc106812721b62f64183833109a2133c6af826512ea091206bc1e101ae2e0c6c3872b21a2412406b807704a200a422384530602081485c8d7f0de622b446388cb11da44a41a58347060e436c6bc812b00b6088c5624b8381ae078412880290a1636345c184ef218d2e0e014805300fa222c81e90d11afe1bcc456d0b9210e35fa06bc1e104a200a406b88ad1706014c64b850b1b5a436c18383311c021c7c13288d1207a09140248dec8a17014c37584f50e22142a64bc053095e0b5c01480b1192e01240238ded1b8a08c412288c3118e232c43788a1225203240a48078992f1bac27a871122ae228a5c1c0291706)) (q (ReplayFast.packedGroup 6 0x15848338dac83370524008800900b6114c103844704120ed411b80270052410c6c68d6b1c921c04823804705f637b46e282d3033614d439986cb1cb20764040888b111a40f447683e1068e389c183814307a20f9c1f48dd71cd217641d946cb8412081c11b8027008e371436585031bae379c26081bf0c622e02399c5350412081c11b8027008e37148238ded088e114427484f90aee379c2608e590b8a18b473383cd073a33720cdcd8d0412081c8238ded05a608dc01380471b8a3924014819b09f239643658dd70e6616a20cdcd8d0412081c8238ded05a608dc01380471b8a00a40cd8dd70d9639640ec80810e67222c44f820d019d066e399819b0b520f44446902511da37a20cdc04f026a06fc03d888923d2066a4a1c05b12531e8c6bb49238f223642438c07d215e0a023e1c79100b513960238dc283af370c0eb8e24833b01440ce8280876b410c2658149002200242298207088e08246c68d6b1c9238040158051076a399482382fb1bda0ac41698aef025621c408586c307310ed6028820704120c3c14088d311da0d1c16990471bd909160238026829305240088245001236342728e6508a6081c223844d041214041da833b1b5a0c4c82382fb1bda0b4c0938afc8a93049c5784149802209146b580091b1a00ac272805b08a6081c223844d041238dc3e18337046e1c048238551004e0bec023814900ba39642798331047e39a425c85491cd520f61038205008a0edc0f881828f8700441228d6b09ca39943e182370012363402d8453040e111c1048701208e154401382fb008e052402e8e5909e617f40888dac80bb145402e41499b8a37b4169823100a612bc0158447040a114473383cd0dea0e7428688f319b22f4c0a488c3018221ba3e1c4e50022091473280091b1a114c10384470412380482382fb1bda0ac416990d28e3736047028dfb0bfa36822f8c33721b513963ca805a87d700bc0158d7e8667011483c433180a642744914137909639aa057c0af1ae9004602d81370f2a016c09b8749002213a40048453040e111c228866b04121c0482382fb066235546ae8d6705a600cc1f184ed09ee231c6b28d6911421cac0b084e51aae04ac2f88975138614d437384c10eea1f8c3e94331888e114c10482070022411c17d813709d2002427d84f51b12001471982d302c204ac56b4137840e082482381370022002410483311aaa35bc6ae82d307c6231c476911b068e355c1838131020d0cc6103820909fa13ec27a8e471b1244c472680051c660b4c1f188c7119623b48948347061e37f411b86cb004e375402385a91b8504de00884e90012016c229844721a20bec1f584fd09ea04dc6c58d7f1b0e00bc3808551066613041da8d7b0b8a35e46ca804d0a1a06ec0df871a826f114c226802b0a120ed419d81371be20f8c2a88333119637248949108826f0ed409b8deb066236aa09bc3b5088e114438082d10aa2011c26085c5079a04dc6dd8d9b06630b4c1f18929223504de229844d076a0cec0158735040a1f0c1698d9f016201341898137018e33ec41e814f066104de09b8bc8907b031c0a58a7714f221d23e1c02b0f86227c81e83e31b3e02c40268313019229745308cd7029621d23e1c02b111623ac2d4911b068e367436590dc8a1300ac33686690cc619ac81c8e3b1c6a0b4c1f1870105a2154402384c1118e232c6e085c511da44a471e83470b522044183830f1ba638fc4588dfa87d71f0c02d43b588a611341048111205a441a198c88b00f104de81382b080bb1714260401180120fac00882090a12017401583b521a204dc3888053102a427c002855f0ac237c46cf839902220cc46ee41378e6a19b433486630cd640e41ea894300a201340278e3b1bf6369c6e98137227a0f9c15b43b587d60024008805d040e08244a9883d07aa250c028804d1cba37fc1da8daa92a7140c11f470f8dc21dd202ecd8b12a643446bf86ef005e263c89489830e721c3438785031b2201742f884e4931f020403e81bb009e1c6e38d8d7c92a7081c1049047115914261f5850900b61ea43ca80090cda19a4331866b21a222b44a99039128638ea4a9c8151bed22b66bf8d87102b014c40a48ab8b1e08fa284c05b0f2a00240088207041214246c58e5d128620f68238dea8a13142411f47c38f5235da3a3c13120111bce02f89948bfb02c429bc56722650fae6aa800900b6081c10483ea87df12dc01340118012016c1038209002235541f5d0471aba250c1e1cd6f0f2635da008c00900b6081c1048823103a205c823805d002236547168df307aa250c028804d1cf2381c6d983e9227901766cb8df507aa250c028804d1cf638241da8db4802308241039047002215246cc8df707aa250c028805c8023082410390470b9e0f0c7178d991bee0fac00883e28787173c3e48209040e411c380844708a220f43f983c50f261ea41e183ef01020fae10381bb039a07646dc83eb035d0fbe386866d0cd2198c335888b225241044c187390dde35fc0028dbb0056277c0ec8953207204d43978dcd0bfa415a1e1cd911be237241f181d900210d2e1a5872d0e5238221a5ce7b0e6238120f2cdb7109636d20e1c05309b1035e1e1818a815f212c6bb405d8dfe1f242a48e7d1c161d2485a400981ae3854004805d1046383202ec00901ae38546c1805b040e) (q (ReplayFast.packedGroup 6 0x3a66ab80cd00d6357c025806d1aca1c7c13288d311da033c6b688d1207a0f8c6ae870300d2356c009820501d20b3412f8427076e356410681bd155103a66ab806b1abe012c0368d650e3e428a066cc01020a2b52064c009019235946b080731abe0c3422680f708a60cd406640cf85ae0d1a064c0f70192359c095856115c9032607480cf1ac204e41898d6f019235a42578d55016200240098453088e11440f882870e120b4428a84c722c20c042e383c904bd07c6004806f1ab635546b0804b002635741188d5903e21e6415b41f1840e08140f8915a846300cc1698231026a21bc46183e307c235ac14a8d6281d303dc07441398012033c07b80cd04da03a60938ad4819b03dc06640cf81ee3584229844d1abe0cd418680cd824e2b62064c0f70012049c066806f0192357a066c60b099619a43358d5b0c02175c57440c98012358438f8d550162012c8c0908f11ae15842b3892b1ace35bc064916b015d032627884ce801707342eb80e88013016c005800900231c0401e8519027100260058009046e0522004c0c9019e0324008844708a6434417d800b001209040cd80cc8483141c0b0419b8cda19a4331866b1b0e0b4c81c40cd94520522064c011088e114c86882fb0016002402d80cd033643743c8824100660b4c12283e3118e2284380803d0292270c064809f098a14d44ba8da7007a09cc13442459b5a0c3470042419bba0c346cf419b801203342268453066a004422390d105f6002c0cd86df14be0b4c1348de28337002c0a4c207041200f401340cd889a114c19a8011001600246c38d811af20c341038209007a09cc01384e314a2027c4e340118022002c0048453040e113410480cd066a05246c08d790ac20c346558a7b1622024c013414988a6033422390d105f60044005800900b6113422983350292081c104803d004e066c122839714d209045434397888e027c4e1834305d2273a122ca4f14ae090616981e18ac2367a0cdc9c714ea027c5284149840e082401e802702921e4486e8a5f14f60b4c77740cd888e114c86882fb0022002c004805b019a033c3e1819a83af2cdc56580c71609066e1038209007a009c0a4823f2012027c5124149888e114427484ed09d62bdc6f68e590b8a171c1698e671b8a0f341ce8a62819f114c22685f0819b132c103844708a208246c08d7f007a009c0668d8d0a3e08fc2758d8b061644ec3c88d7b1b2a0f341f7839d14f9033638f805f041213b42a5897d021e45dc1324039846a00ec01340118022081c10490471b12002c0048453040e111c10482fb000a0b4c01c90648193081c1048a4f004d00e610280390126370c1068bc6802340246fe8d89001600242298207088e113410483351b520c344e3802700760bec00282d315f9002e0048453089a08240a4819b001638cc0f08e4d00220cdc6fe8111061e04ac6d48567162100460a4800b1ace066c71980530bb200246c480110766114c1038447041208dc06482fb000a0b4c0668295048a38946e181d70e2a0f82066c00505a638cc3938237040e19a43358209004e033410f82170c12375472885dd1945033600282d31c66014c22384511c4a033427491231c9e0f1c1cb8c98819b0b4c03e888b207a0f8427240c980120524008819b07661c9c0f08453089a0a2c13f87470675002e06683b50bb215ec2b88009029200440cd83b300b619b422982070cd21134331866b0412411c3c883ef0e6640e471d82d3019e158c47588ef1b4e227c81e91290222090403e8081066e002c11b80c9004e053c0238dc08e6719b433486630cd60824029855f0ac237c46d882d3022201f4183914a87df0fbc6c345d9840e082482383ea8af70ed40cd857b1b0e13bc004814900b600441d9909f0e2e248a2bdc3b500120524066801103360ecc02d8453040e111c104904705f614d43c88209040e411c37b866d0cd2198c33585d9207238ec16980cf194215ec475874314ca40f426088f30b8a254a2ecc7a30412081c82384ef0af60b4c6fb457b99d21d0c65040cd819a0ed225bc42705590ed6004819b002205244a183b283c3002402d80110292066c3c883b2819b016c00480110292066c1d9866d040e19a4331866b041207842778a651b0e0c2c8238dc120720b4c06680cf0f2238ea067c20922360d1c8bb8da6819b00ac47588ef113e40f489480cd019e0904005814f00f1078600481490022066c1d981e1076a361a1f7c55f1b210ed61038209219a014c02d802f00fa22344a2857b124507860a485d900120ed42238453047a0bec1f7819b040a12dc5eb8b0714d6339c0958047097233c40f087331b8112de2238453047a0bec0a48207041212dc01381311385254e37a8e3c896f111c229823d05f6002401581490336081402384b7097e2c145ea8ceb02561ccc6e0815102ae020446282408e6700ac104805313be042c03e86c3111640f412081110732055c6de8dc904d644f21f7c2070412293c64f83ef19390ed600481490022066c1d9805b0cda19a4331866b21a240e44ef83b48d9719b42298669089a198c3358209066e43f22bdc55f0af5176600482d30292016c008819b076617644ef90d10769176616982070412411c6f143b58f2237c21d9cd8d1ad6392471b805309de00ac1038209208e37b4169807d0216223436188ed213e) (ReplayFast.packedGroup 6 0x44a4087908913062dec26c80fd07a2174c731903b0e721bb4737415f818238e401c800d1c0601a479c8dae819b114c22680f70ac20c3403a833501123412060c07100da36bc0338d6d0096003470180011b1e114c22680c1019a0bbc084ce17066a0c3460040c19b5e376401c800d1c0600046c780410182398c38990b11c520a6470b830d131a234c46b88ed22520d1c03e82cd005a23fc1db8dc6818337646d78e0308a611342288505053a0a8470b83351c520fd418683d319fd00e60068e0321a2012c01c8d6d09de13ec27c86071c72398c72d8dd90616371c01680c1054216a40cb8e2881831bf41474039a1a213a40008d8f0082111c22880671c7213b42758e631cb60a8c37e8267215a0c2c8b0825d01c624941e4400d807235b4032800c807300e4103820909de38e4039904680734344025806b00ca01cc0378daf1ada38e46ec856100720302066c0410bdd030671c8561181900e6143828b1c52398c0e58711217d000605f80011b5e030401c819f1c050306084856f0cda198c05f855d09d240fa01cc109007235b40008daf0ade081c104815f1cc6411c015805100fa2224844810f11160984119866d0cc602fc2ae820500da01a471c8dd9019a12bc38f920f09b20a840c98c0b175a030443a415f807235b4015805100fa2224844810f111641041308109000236bc2b7866d0cc602fc2ae8207088e082439a871316f6411c81f83a500da01a42d38e390a4e376406684d9107a171431e81910326371c737884916de1f6c0af4109807235b401580011aa207fc6f781091cc613ec37781ef1c0601442a7807d07aa15620f7c0011b5e02fc0cfc06b00b60c8c4564109800236bc05f81091c06067c03580088213042437d80391ada15bc3368663017e157433484510cd613a427784f903de13148348e391cb63ef400980190e4a1bc42e28f40821300e46b68051005600046d7807d1112043c844823f01fb141428d8e391cb61c7c90788a509b209941e88dd90ba608b201cc0011b5e02fc10480610212016a006c207041200e2000c56f0cda198c05f855d000235b400685611c72019c01e81490a0e1b64262400d800235b42b7866d0cc602fc2ae8453088e0814334866b001a019c0318e391bb203f41f08303207e147430091011cb503f60338e39011208fc856807b89da398a006c0011ada15bc3368663017e157405f8453040e111c10282090292411c50a8a8f0606031c536400181ee15bc3368663017e15742298447040a01dc000800d00120c04095807311e638e2006c001009a15bc3368663017e15740068e6d0ac601ec07e856f0cda198c05f855d040e082481f904709d201cc4ef8e3881fb02fc2298447040a0c0c6648bcf018e328203dc285052237bc1f18e62801b00347148001005602c405f8207040a07bc03d82850522228c6f78e6311161bbc81e82470efe420c1c58e6f1b8e011c2e7818a80f70c940268eed039e01bc71c8dd90ac2072c03d8889114e03f2006c001051a17746f7800d000201340588e6d07c6398c182821f0e4e19a43358073042e138c273850f0c05177605f80b1000215bc33686630aba00347368923060b158c0268e3909de2ad449e400d851a03dc334866b0e5a0c9445981cf0ec237643048e39001a15842ee8c848003380c02680b1017e1c6473681ef114642bc00041ef8ade19b4331855d09de13ec71c8e630df607bc009879b00b50006058804d1c061c6473683051bb2228c44480fb061a385c000911107b71e6c731400187b600044258e769247198c3358299207e012438483a50a0622f412e83b70ba10c16701804d0c0e228c4449089131638e4182810f16f60f4449143058e261c747318e730a0a0c12303c4ef09f613e471c8e630c0e396a491c88d128a22248448923040e262c71c8071037217cc7f38e5a924702c402687191cda01dc07b80bf0ade19a433185611c7201c439584e70be6396c09486b90d5a2baa38cc3190e32158c78c40fb914e03ea139c27309c523ce2b083e091df01b486d48eb80260442463c5ef1bdd230e27d823e915b0824437c06b02211f0e71d8ddb1c0a002c72e47478d0a11ac41c47339c22157c7074715826204320cec1c5033917c670a84f51c1d15ee6d684ed1b4d147e1d984e58ac6158471d44cf840e082411f8095013a009c10284cf141627a41148a20899f28d41f7c22313d5073e03981ce87c713ec377854e87c32b3c58480c716810ed6226866910ad0ece33686690cc619ac6d48db10abe369a1cbc561195509062768fe8846308140f8cadf1582089c5754139840e08148ad40e9915a3632066ce031bb238e47148e4b0e3e13bc85840c98012012c6b08d550192355c03580cd01d235b416b81390f2e35da09ccd5f1ac2033c6b740e992520332067c30f221a0a02066c0090192355c0368d6500d6357c0348d5b1aaa35846b580cd061e35bc0678d6709da25e405740cf801203246ab806b1abe35846aa80cd061e35bc3ce8d76819b355c0358d5f1ac235ac0368d650e3e01a46ad804b003e004c13288d311ae043c476892b12fa033c6b680cd056a03a4082813903e217dc6b4823105a2359a118c71f050645443768d6f1ae61d24394913e83e3359427684f11ace0b446b441399ab6357c6b28669089a11443358d7507fe18242ee83db1a01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c6ec806300e235b471c84f509e6398c72d8311061645846e38e6f006237bc18183cd073a1ecc70b8335061a42e466b403186160c4422984470062016c2f7403188a6111c228829d05420c041e488fe801f003400980011c9601e40188d6d005e00ac6f78d8f0e12003a018c079001a004c0008e4b08a6111c0188087024204946c783010066231a018c00d00ce38e403c818f0026000472586690cd600e407e8d8f011600cc0188def1b8e0a7c09c8e291cb618048824079819603047018233001a012c0008e4b1aa207fc22382050cc6042401c8d8f016226fc5608211041a084c6e3889d10922bb408e808b1ada01e4445888910ea03ec09d8317062a244c4d88838823b000472580391b1e0814560820d1b8e003400981391556072472d4079801a012c00980788213032c060800d002600047258087023a042203cc0790b5206ec0e68dc70272396a08ec311001e048c38482b082130034065808701ee0dc409340cb81ee0304701800d002600047258453088e11340658d6d01fa04840928e17066a0c0418685ef2172305a07ec18f0182380c0008e4b040a113422880390156363c560820d1b8e07b471483f507a62b72065cad5019603047018233001a012c0008e4b1aa207fc22382050cc6048c6c781c5016201e45138bad11162224108820d042621d407d8dc702760c5c18a889d121621244d288391829032e07b80c11c06114c2268108818308fc006804b0002392c039806500de38e46b68dd909ea13cc7318e5b06221bec393830b22c2363c6e38e6f005606fc1d3828b0a1a37ba03dc8a3016203ec444405d8e3a26ca02dc7b306010036060800d1cc6081c104805d004e047402d8e5b00f60fc471c84f11fdd01ee6d782371c06114c22680ca80b703f46b6807b00b6030402e80a7054a38a40068e632276207c737411d8182402207ec0c101fa40246d740fd8412081c02e8027046e380c060800d1cc6114c22680f71fde13d471c83f1019739b419f8319138d017603d8d8f0412081c8238def0066030401e80471ada371c02e8535201236bc058804d03a2083403c80cb1142223202ec0471b8e00f46b6845300f6111c1048207208e0c0c6f780c11b1e0034731820508a2075c27e8e5b00ba1c1473783cd073a2b1c57f80c7163901761048207208e37bc0238dc700f6363c06080011c96111c102845100ba39bc1e6839d041a2b1a060c07b00b6363c0068e630002392c1038209024a04746b68daf0bb208fc058804d09ea13f471c8e5b208e37bc3778273008e371c0e8820d00f2222c44f903d0196091c29a839d1cde1c1402e407b8002392c2298207088e0814104807b0246411c021855301f901ee0008e4b0073010c2a990c4801b000472587b30002392c18880088003081c10480011b1e03046d780430266057c71c8561001a047c01c8149004e029c54382a900f505260008d8f0266003408f80c11b5e057c71c856108a611340328e030292398c3cd8e6d067e0c6458841498266018c6ec80651c0600e400680c11b5e057c71c856109da330c7ea82a51c5100e60608daf02be38e42b08669026619ac28e8e5b00720524031808f1bb218042eb8ccc807303046d7815f1c72158409980011b1e003408f89d6801b03046d7815f1c72158409980011b1e010c0068453040e111c10482fd0072064c11f8089013e065e52b8026832703046d7815f1c721584099800d1bde111c22884ed09d6398c72d913b061639bc1e68dc7073a311a0afc0011b1e010c099850700ce09ca099c0011b1e010c0608daf001a37bc6a881ff1ada00bc026815f0326041c701819d033e38a40008d8f0086064c0838e031ada03046d7804d001a37bc01784fb09f2181c7318e5b1bb21bec09981cb1b8e065c03c419f8326057c6b6819f09f613e47318e5b0e4a1bec15383a6833f00046c780430326041c7018d6d02be03046d7804d001a37bc0178d5103fe067603e84db0af20f6c73641939ada38e427780c11b5e15840af800d1bde00bc84f87110e3e398c70182911819057e060800d0002363c2b78453088e0bf40978038820f081c104823700e6009a07ec2fd01e5030607e80011b1e030470b8115201201ac70180c11c2e00046c78115020e0c9c08641079c721c7c02f80c11c2e00046c78115201201846b684ef1cda157c2e0810c81fb00046c780c11c2e045401c820900da0d4c08340c1801a37bc0008d8f08a6081c223820906820bf401c81131ada00bc060806d01fa009c11b8e0302be13a430381611bb20674736415f80a200346f7802f047e01f428291291cc6260c2a540fd8002010c6c740c18002363c10382091c720304701823700d603360218026818300046c78453001a111c1a082fd0072044c6b684ef047e37bc017805f00fa2224894810f2112260c07e854b1cc500e61028209008603aa006c2070412411c01c800d1c0600046c78041018238e438480cd1bb201a4031815f1b5e35b470b898b05de24b412d8893053202040ed8e28819b030471c8039001a380c0008d8f08a611340c781931b5e01d42b0819f1c2e0cd406690aa833f0104102820905de047c07541938002363c02082050412064c70b811505de03aa0c9c0611ada003470180c11c7200e44bc8e7305b208fc0068e03018238e401c91511cda1ca438f804b1112) (ReplayFast.packedGroup 6 0x8246fd8e0500a620546ee870300fe0bdc02082b504be03cc1dc85551c0e37f437685f8801700040048013009601cc03d806b00d2020c07480ff001636046fd8dcf1c0a00ac38889df00fa37f444490890bee0b446ff400b801201ec0358083000201cc07480ff00d2012c389800b005600b46c18d871afa03046c88d7b0de642c43768d850fa23652005c713001201a40258013000201f4444810f200e04241878e0f1ba2427c005873305a2384a084c00908a61134035833700d2004c03b80010f860434168813081ff00240258e151b1a3804732802b10e103a6004801301d203fc0918e3681ff13d408440838f16020a060cd8d1afa36046cb84f512f1020e03d80010f2a01dc38a407b80e60024025800100f6020c71b8e0f1b4e361c05881091146222445380c101fe0c4c0858e3a8183383c004804b00260304085c0010f26390a084c4fb027638ca060cd871b4e000471d84e51c6604ec255871b0626000438188a3111a23b41a382cd04b60b441438e351046388a041c00100f601cc004804b0026042c27a8711010601bc060802b00fa427c44491292112260c0928d9d0bee36ac08482d107650426025806f1b3a25c46da871100021c0c3bb8749021242d40af8282824b002403780010ac2159c0848dd50f2a376a084c711009600044b885f7024a04243ca8e5c824b3934728884b1ca9042600982d10001030638884f5000235e46be80c1111242247d785f70ac2362c1688d88810713d4004804b0002020c0158d831af236041d48f391b221e546c4408380ee002403a871109ea012c33686690cc619ac03e8889021e422426c85d30212368c6d08281241e36c41e881b303ca01f4444810f0662020c6d581eb1b49042627a87110012012c03e88892112043c84f8001127a1584084871109ea427c2b080011e7a1c6c3ca8dfc821700240258013000238546c68dad0056048c03e8889021e042c6eb806f1c021c7c4bd410b800238546d68d8d0012004c09185fd1cca012c015807d111242244b881371cd101ee0398009009600041f580e900fa222c81e807b1c6e383c0cd89651bc501ee004807b00960fac000807301d201f4444908902161c4484f8135102a049209ac07700021e5440a81e10175042e0048077056209d4037804b07d6000403980e900fa2224844801f1c2a37b46c68dad1bae042c2fe89710dea39947348133a1d6399a074c009002617c407484f5024704cc2778e4881d313a471b8d8709f613f471987950a1101ee1f590b700e6002400980770002048c03d80fb01d204cc0cd8bfe826713d427982d11cb103a603983eb00f619b433480090096198c335807d111242240748125207103a61f580fb216e03a41698bfe824b367c49e8df081f717c47078da31c2a38643868567213d01ee03b812480e7002403b807300da01ec15881230012004c00085010dd101ee000807b0a0204d203dc077001201cc09982b5089a01b4229833500e2012c009812b027201ec07d8dad09f636a207dc4e90002052427d84fd1baa36246fe8af71c8e00ac058830d0b8e03ec6e188890b5105266c68dd7048a392401580b109f203ec72c8889107a16a46e2407b80da01cc02581491b1a36b4122807a829301cc036814921ba2b620a4c01f00021d24381872b0dce01b40388073009605246d08d9d1af21c4c015807d111244a40878983226a1ce46da815f8dda1f246d9414980e201cc3348663018222240878f3d1b9e08fc0e2850315561ae421482308183020445180c082730024036807300e237e46d18e151b063744708802b09f6136c4518e191112043c89a8e1d1096387a099c00900da01dc09c81231b0600240368da300e637e40258077000204ec25581331c3104ee274813482730024226806d08a601cc19a8077026643742a441358aa240fa099c00900da04960008795024704ac56a411d9bfa0c346d441099c321e54708407f808201fa07ec5cf01af20746f940cb822204a2060c1c51af9028e0d481f880ff1c0c17b825a80f31554862405b822604640044031840a08240188008806713b411f4031a18a003e3b980ea801b0bc477b4001801a13a40008e4b08a6081c22382050412145c28085150a32398c71c8e5b1ada1c440078d8f0aa600e402180f3022e048c6d78e1705fa077482380811112043c8448f3d0bee380c0378dd8801f0004725800d0a3235b428a8e5b0062371c0ec800f1bde1c240248209040e411c01585011c72014c28b8e630e2213a403f8889021e42240e185f7103a174c6ec8e6f00d201bc6d78e031e7a483c70b83d1117a07f40d94031801e37bc02480011c96003428a8e5b0a2e398c1038205103a39bc2e780d6801f0004725800d0a3235b4015800f1b8e011c0008e4b001a14646b6802b0a2e398c28a8e5b006220747374031801e371c0008e4b001a145c73185151cb6081c10285cf03160eec4118e28801f0004725800d0a3235b428b8e630dde140471c80530e22145472d84e91aa207fc5d08889103a208c40b90891cde38a473981c30bee174c48185d51c0500360008e4b001a004c11f800f1b5e01b403080691c7235b46ec84f509e6398c72d83110df60c2c8b08d8f098e371c73780310056169c09a81bf1bde1bd41ce80a2801f0304701823f001a004c0008e4b08a6111c226845101ee)) (q (ReplayFast.packedGroup 6 0xdc6b584f107521e546b740378f4a0002002c005019100a6001800f01920004014800f000603240008013115601e2008c003001e03240008011002600dc08b8078806f000c007801100da35940158d6900d2356c0358d5f1ac2359c275915112f202bc6b740118006003c06490c30056000c0078d69019219a433181171ace1ae43568010806310a41564011840e08240218a45004d003e007801100c2016a008c44d08a60004015800f006200dc0328335010e019c01c8e351c2636ac6ff8011061a0e5c72340398002003c018803700ca021c0318067002219a4335802b0c021134229833509d2000447480391c66020c6ea85d7195900e6025800109d613dc6d38d871bf638dc05887910e3238ea01bc4e900a500c60078031047e00dc1038209013e0132018c089010e3022007c001006e00c4040802b0002114c334844d0cd6003c004806700ca018403183350c0200e456c807b1c2a383c6e88e1300e6233a03dc02b001e0024226806508a6018419a8ad90072019c000824515c201ce008808309da13dc71a4039801e002403386690cd600ac0318601089a01942298061066a00043c8807321ba00e41518af080e71134032845300c20cd4033807b1bf100e6004806700c211340328453066a437403f8b0f16262c44266819a801f000401b800e805700e401580670a2200dc13940398056140c00180c911d20002015c003000200ac01c88e9019100e6015800100a601cc01b803900560004223845100ca018403e808f1bf6369c79e830d11a623b41a387012276424c47482cd0336171c12d825f053e0f22047c02b007201cc030808f006636a2047c02b007201cc03e806500c6012c04784af000213b46fe8dd50e02424c47482331e7a171c6c488d120b2370a047cc09010e2b8203ec0611c1e38446d184ed0ac230240438b3880e70044000403980e6000c0008e151ad638dc01b803900fa00246c6806500c238046d6871f0162268a01cc0731c6e000c6b58e1500560004229844d1c92014c0328061007215ec19a82450ac232ac0438b1080a723a4004403980ca01847008f391b5900de0098037001100ae0018053019200e4015800300a6357c6b28d6109d200046b391510785014e015852100a600240448081811e2b52029c4e90002114c103844d041200dc007809f0226022419a8053010602040cb4083823a3842040c4470cd21134331851f0f2612a435e84ce8057081c1048237005601940048037004d00ae0398003019200ac01cc58f007100ae6b58d650e2208dc2748001040e08141048d670e02010c2ad8027099203cc025806b0b8e0b3417b8d571ab235742b08035005501fe229844715fa2bc415182fa80fb048403c407b9c1e38640308da30ace0c6461a407389760002029c20704122944013405181e60b341a34003800212ec001404f844e2d32005c00b15620544563400b82ae054c55440038002002c001802989d223a2001c00b000600a470a402f846a010401340298002081c10282090e02010c2ad88e9099203cc86282cd05ee37b401780291c0208dc08380271c6e012c035806f00fa36b46eb888b111240f48449087127a25c437a8e651cd20d2c0994029805e01dc028807d1116222481e810f210e1b0c37a897b04ca399c6d683070b8a045c4778526800b1c043c040038016010c00580010ab6000c0838029001601dc0008207040a082407982cd05ee0ac40028965119644a403e804b009b289401340058002082410280f305ee041c6ef8ddd00a201f4444810f131a001480340298006002c0008205041200a4017802d0e02156c47484c901e6140c17b8deb01fa36ea002c083060e23ba001c00b00ee00040018005005200bc016804d0ade156c102820901e60bdc6dd870111d213242e38526809b01dc00082050412156c07982f7017636ec38084c905a2173c06b8dea800b013c0218001009a156c029807d111640f40008205041203cc16682f712ca1e54002404d800208141048e330aaa01e408b80f31b4e0b3417b804d1bc601f44628964809f010c039888b00fa02040298051009a013c6d38dfb1ba608bc1f381db1c4501ce81e856f00ee000433682050cd2198c33582090e02156c47484c901e6149c2e282cd05ee259481c8df300a61c4437685b700f9003e1028209001e03b2015c96521163eba001c00b005608dc03d800300fe38ec3868001040e0824021802700e6012c3be407f8002081410480530e22427c03e888b207a0304021807f0ab6259416680f2818300042b3855f102a010c2ad82050412020c07680f3022e0bdc0024003846e000410382090052000c017807f00e614dc43c808280e719b410286690cc619ac1048073207101fe102820900fd020e102820900e6367a03dc02b0016000410282091c1e3864388807b01f600a4067407b9c1e08dc035807b213e1ccc08b900880f7081c1048029004d00ae005800108a608142268209066e00ac028871300f6383c70c83a91b46020c060909f019f00bc0398dde81831ccc08b810c810701440098029073101ee0158051001602fc0ff807b1aa6020c0098029008201f46f885790d95020e03d8e3b00020814104881500ff37c4039c2f700e501ee0288001040a082414080cf11ae0b34894807d005201ce2ad80f28057002c03b8001040a) (q (ReplayFast.packedGroup 6 0x91a2fcc7350f7517de34e85de87631d7423483b08be31a4c084407b891a11bc03d441f883e02b22f7c69120f621122dbc17304410f761ee8c5c871b12341c6452b8b6e14ac68c45b78fb616da1eec3dd16d90af60108383057917a665b8cb3080632fa2eec0e502df05bc10c45d9a1b221522ebc427049e025c15645bf88c619fc2df45d584022f0a073c69702de039a064c1a10191173e7f0908c8b97165c55d42e1a1ee0b821c6c4231d210b76100838d05ba08522e0c7d51081143e0a7850e8b6f1f6468b45a9817e402a18cc3191e9d15ee22c83a081cf039c10d457988be20e22b1c6cd0ab115862cb85aa8abf0aec23088948ab3119441d4555802a00840c4454f9f5a426c0c443938912107425342df91ba22541c982de8a9718f47df4549849a0bfa185c741061514f64008611105114de34791c28a571f7c6a545218eaa0bfa28fc4870b95145e40691428a2b1dc402a8842871f14541c78d108a2b103c2038d1c87ef0e141fb439f86ee0e7a1c3c38708a914463f0867d02a6236a287c15317f514361258097056d142611a8237055d13660ab84d88a0f0e0c1fc405f895e017a282c78b066d140e22284088a031d0c3e042a989220aa2273c1570fbe0e821c7c40b1a150b761ca838f22720b721c6c4610719043e1c882dc80bf017c819810e81930e0c064438d916a22ec48588e1071910f619b844509490e3621e838d05b9139613b833489b71bf417f44d9a01a0e8202ac30105fa010402a44cf808200fc1e244cb89160d7403c44bb88f212ae42d8d4089471094086445d8e860ada171c45b05c511463128f20889b0f2402283c688130cec19b806b21850fb600d801301dd0a16127828487c311e43f68691109108c611883e0875711dc1d543eb84b600ec1e243ab82e20eac77e43e787ce18ac3128d4287cf2ea43118ba286070d74174423184620c0a1f1c53d082e1d421f0c2311a390f760c88c9087b71b8436d880e84af095c1e543d59f96214c3538731101d01be037833887a71cc415a43c3847208dc19b43bb84ee2d44034833887731a9c42c425b878a0e9c12d43b7a1ee0b92137c26f06710ece3479044867b0cf407643af8c4a35221d6c59b0ba218bc474429188ee05ec14843ab874e128c1e243a9934a17b21d3c3c50e0e0f221cec6570b550e6623482e321ee20ea1cbc2af056e0194812434b80d206ba1a3c48d068b218c7a2433f86de2dca152c78305490cf61dd8fac85cf0b9c65f4331834a2d42193c44f075a0bf2192c90107b90c8e3d180ac862f0df41fa4315936220ea188c47502f6039410c430b8e7a1b9a182c7f107990c0e2068b9c85e301948dd42ef80ca3b0a0bfc69302fd0b9e5be8409196d0b6622f88368553203442c42a788ba116c5ed42a58eca241a14fc1790795028e20d80a2853b1e3c835429b8eaa0b8a14cc77305fd0a4612783c4851f112c181428d831e07d2142c17507890a0e32081fc850309e4801427f8cba2be213ac2c308a909ce318859b2205099e103837f1fc909961298175079509663ec86250a550956037827e848f1fc41e4424582d205ec013415f8e86057a118c41308162e5a117c40b196d06fe3a18359037d08b62428c3a843f11d422783ab05f5084e2058c5c8423113c222845303dd080e1c087d283ff0dfc01341c1901607020f2c33703ca0cea0f0cfc103c243220f7cffb224211520f5c48318b9075e24281d683cb01ac8dd41e1807e03ba0ecc2490561075e2418d02839b124c80d41cb8dae1b4c40741c984aa0bfa0e1c043099105fe0bf82208383201437341bf84d6028415a41b78f161d0c1ac87ba833f1e34483419d91c23fca0cdc3650492016c1e2410788ee041a0afc36502bd065e11e82b6832711dc7e0415f8142052612482b6827f1e143c486e6827702bc5a2413988c233b2058c705016104de2488f34826b022c19e4133820a40da092c573133d048e23a88cc823b20c43e340b3840602ca047c34d011d043e02f8258821b11cc795410b88d2237a084c47b0689041e34985e881ff3df44088819102e3dea07ec471043900de3818036805f0ebc017402b8e0a00aa024c0490bdd03ee2398ee481db1a6481840e9809223fa047c493011d035e81f88e905f5033e13880610561033623c81790fda0f22064c26b21cd030635281b681771a242c286b68163130434b82e6815f037c77e408f84de1e24801408390c641ca040c0e11fed01fe225844106c60bf203ec477043901ee1b384a880f321a480a407390da1af2031c48f0381016e227844304920bf2029c337067602d443c405188ea1b141e3404d88be17b2025c697219100e6249878b10a5003601d829b001900de02082f704bd00be09f83ec8057011c88f40298c5618a430e8d448023081c104802e801f004c2714005a09e0992001c069022100060008003001e0324014800523923592002c029001e000c0028d670022355c0158d691ac2032400082070cd219ac10484cb0ac213ac79c8d5f046e010c474802700de356c30085d70e863332014c00f0006001401580c9000200a429388e88053000c0078d6b1ac200446ab80c9000208141048029020e357c1868f3d11a6156c47680508053010c0644005800a08dc0148003001e0324103820901990016001800f0022355c0158d690002357c02b80051aca) (ReplayFast.packedGroup 6 0x130a13dd12d07f209ea185c78d061513964bc8c26899f123c15f837d11b2099c10488b3099e009c18b84e4931f11ac0638c42878b113c22283c492f725ec613437f81aa0dfa4c6c0d91e75262e77d8e89037a3a324c1c98316ea103c5b849838822104c6584011802200224bfc017222925f63bf8c7e92f72ebc1138c1a92f32ebc1128b5892eb2f347d64971929624d24b6c6a510a1254e8408642928b124442b43199de60c647b6494389160d3c801435588de0d5249ec0df05f524b642f90729257248430b87a69253123442949258cfa165c0a988bc924703b42e48fac894b11c4252425b86fa096a483c93712d9240e266856891af124c46b46c98d5e1b244b448ff891a1152479c0df025923be33f88ed8fbe3faa3e6c47d0f99236e39a882c91af1e2c19d489d8222207a444c42508da21f62468373094921de4349080902b11fc110478588da314a39cc6971f311c4e3ec871188be2aca091c09d03f9016e02d81228dd715cc4b146b988fa1dc442146658b16438a285c425111113d61b980ac89331a9c337441f86e6107a1fec37d08ea2c9a1f8c35310ed0ace1b1824905fd0abe45c894b0b590a2623684a8850f1fb443e424384462d5a119c5770efd058634386b8814f1ecc60940358d1600d2032c83115d5017e3018aea80b308cc02f4057809e2db401dcc6b04462f0a01ac47311b5006e2c285910f3a1e640788ee302c216442c280f10f3a3a142c885850f321e843ce858b0076006c030903f007a131426189a907e202943828687055e07b433285d0803700ec2c583fd0b22161407882870f2a1e7401a83fd1db213c401e84c509861b543438d991dbe1ac41f885b50cde006c29940358b221614078858b0ade016437780650e26015c39c8eb512fe0b5481e803480cb1bbc7668ecb05aa1c44564803480b316142c58059207e3b1202cc6eb00b23b2c759805780ae019202cceb70dd601647678065861a001201dc58b07fa16442c280f1050e1e543ce803b00ca3b64764871101e215bc377873912fe40f401a82d51dcd00d66738bd519d2090c84385290d06118c01a84990a75019603284f11db101961598ede8077019401d8289014d0ace01e806505650fc601e82b3814a18ec26142878f421e7476a41618b22161407887a10f3a3b5414385910b0a03c43cc87a10f3a162c0b082b300ee2bd4199d03f05610ace27a8ee282c316442c280f10f321e742c581611db21cac1f884df0036004c351906d06663634159433389fa0ccc31684c286671a8c6c582b389861314159870511ad058614380770b22161407887990f2a1e843ce858b13a62c1459b8acb1dce1d7459f868b108e03ec4208441088a11e45958b1b06862bd458782b10f0a1e2419a833320f6058475e815716750a1e2c8858501e21e742c591451db2162c2c285910f3a1e843ca879901e23b8c27a881515ea2c1459b88ed050e3b14285875d005a2cfc75d868b113a2102476c077207e0ada473c4f5047d00163898004903f026c40f46658cca1aea46fc4731085236e435884491af1a1c3168fce91a71a143579013065921f61be841b10f923464cd82d88b3b1dec2d543278dea167419388cf88e621a46a048cd88061272465c49310a5231e39284de918b1dbc42d8840917b1de43f08ca8837f10840df424180b20902064c4210191067e163819e9167114c0008755088e0c021e1c4691f09014e1e18052915b11ec4734387840e0e1a455cb57044a2eb2453cb5f044a2ed21e3c3c7113a0f12452c469106d228e11489ea8f371e6c51a48a18036004c079489f8c422efa131c16504c5225612383f88ab7010c26241c38ab6070a164c2c90ea5224e010801701dd168e11a85a2911b1a64424488b8c7a149a444c46d2175167633b867915a505fe23b817e82db167c0b643278cf219d4566426587021672129c47504a6099419383c48b4708e417e42638b46098a43cc6750ce62d0a336c66d15ad21d681f84c120de1c141e548718e7a40920bdc17b098520f633b86731a7520ee33c86750ce62fba418caab044a2b02411c6170c42322a193c475064d05ee23b817b00860862387c6d70e1d207e1b8812e8a97109c0bc854a8f1b08d43c6481da07e0f2a40cc4c500321b9a40bc4cf01e520463138d248fe33094649875d18f90dfe06e802682db0dfc0b647d18db21b8c3ba426386fe098a128c6d304a1182630482270c2e2f023e3c6770cf219d45f9459d8fce16723e1c4490b391ece603822717591e6e1138a008f1f19dc33c867317f91e3611b82ac8f033e2c7cd84f51d4d1dfe63182271775013e0278b61044a2eda027c229009d1df638084c083871c040e143cd889211041e64765980e102c60247618bfa301a1fbc491100a0fda3a4c0090cdd1cce314871f8c2e18845d3471d95c6031c560471b86fa43c238cc6c515bd1c56227844507991c3630b86211a6d1bf637e907e862f01a403583168deb2b7c1138ac08de319dc33a8c808ddb15dc4b146e98cee19d469741ff9ff607fc22a46e180ce04ba366c6290c422da2365c621191d12de12484b680970384025439985761f643ae83988d8b2b5c1a18ad88d87120c1ef466d8ea22bb2334c6270c42348a315c6770cea19cc6a346098c2e31a2303c62118f5180e555822915bd17f6600834317fd091e1e487c9074e)))) (q (q (ReplayFast.packedGroup 6 0x26c04082b10e86131211cc9bd144a1b643d38237003208d404d82b10e86131a0efc1df146900262c1813080031b643d3800905321b9419184230fe608e411a8315059a000424f843b1edd127e3d38009093e1d2a191c7a7001211bc19185a2803f007c51a87a70fa1007e24a801e902b1a1c32247d18f9e00223e2c68b0b2243e23d3c9bd06e228920efc8a31489007e00f81de8f3711dc025474b840a11ec7fd46b78d0e162c31c86b68e8b19dc3d387788dc702fc4c346df88ea1c6a355c86101311a564d589b111f2247c65c466b881e1c42327c0bf024d0f8e3ae83e28a8f02e42a3906c8b933eb405285c91321160610286a70b3647122b1c3531ff1153633b87db13362482292c47f1119148e37c86f7108114661b18996840f081c58f88b284872eb41218c0689371dc424d43ef8d4e0fba28bc0af1159144631887c48a131a0c4c744a182ae23ba1f7c1a90a2d08ee1b5823a81531a1c05443d990b628821ebc49313bd0a1e23c82868423112c10843d58a9a1d2a16fc46105bd0b7623382dc878720bc1e142bd840e0af21d6c49307a9094e0ba825282f7041c0bd4285884e0a121c8c6a7132a215203cc48900f10c163538473091a217c327892c841f0e0c0d090e680030d045148235137a000411c8315041e077a14cc47d060908ee0718298841f0d0411a8239145226f418a823b00021b6400c85910d7e083c31d863f098d08ee4de8001047208d41a0831510c2077a012c341004a3be41868f54800311bc1a085a30eaa000411c823b11fd0c5623d893c841f083c51a430f88060ddc2bd43058ee2168a16dc47f09550b3e2d283d885571e543d68338804718d4493401f841e007c01181b5137a04442c8881f1449083e1f78a00836b1a947f141af8cfa1f6430888d08177218405d41858c661afa0c1c3770a21054e33b82d881d71a5446240a98d4618b435b40a590ba03b2018c699102900963bb831906260c3c7784009891a006411c801f0476008c012847314a2115400488cf01e5009636c86e502a600c48f98a29004a11b423884a103061fcc36f86d9003208d401180a5036a03ac079812101520aac3a285250b02083a052c7550032007c4fa8a4b0eba06143e08519014a16242c88a97044a28420c2c6df07ad060e01891f3004a12840a987550dc61b7c36c86e5085246dc0c188190a321f020c1c02523e61284214803102a6007c0c185891351060e21486df236e02a63aa87c0804b28a48f9803102a61b6400c8239003e1b9411d802308aa19ac10280090f3603cc05481830fe600940f9809d12ee131a012c2350db21b943f982050306007c01282cf05b606bc0c289f485b710742844185830a0b546dd81bd1b9906166df81bd1ba102a636c8019003e0094372823b046a108c21280a9096a06141824183803200940f68182836b06d416d82d71e6506d676382d51da500c60a9886321ae02b4238846d0062142436c86e5046a1fcc5278f6f05aa3d2a018c6d9003200943728235006242f43f981b5147227d418a8f0105aa3c2218ac31505aa0744749431583a23a5a0dac2351ede3d2c0da8f16859f00941028019030608d470d8dcb1be606d616a89f082a700047fd8153036a00c451241b588e22804236802508e200640c18237046a28941588a2f13d608dc11c801f004606d43d28791066e044409789bc836b053c36c86e50fe606d4789415380023fec238846d0dbe1b648f984a1136a054c15587450a4a148c04e86bf041f083c52c415382a62892107c9ef044a28120a9c0011ff611b423891f3094226d42008019004a026c04f841d217a28bc36c86e50fe600047fd8457041e054c0da82351e95083e5038a7313e2299c34283770fb6158a0a9c153036b1f6c52541538db21b943f980011ff6115c36f81531e0e3da47b387d10b123d8c13488e91eba3b4c276820d1419054e36c86e50fe608dc00c823900460b3c1698ee90242044c07983351e2e0e440a989e913fa27dc4f98201041e20bc24389130629054e36f801f004a1b940a78153037a282450c868f0f820eb40da8a1d101e1aaa4dac6d9003200943728235004603ac4dc89cb1386270421490bd136a1fcc21d814f1d7e3bfc1698f0693cb3cdc7ac82d31dad00c611b823500611e6e00c801f004608140758008887727943ed89ca83bf1e6c52241d383a63a1a0eac43b03aa07740ef8e88887710ec74c81d31d1510ee0ed81d11e150b8e4d689b111c2247c171843b093916062c086be94a3081423f8ffa9473298c3ed8a7293eb27d43ed89fc93e3298c4f8814f140d142652987db14b50c8e191850894431d8c51088570cba199c42384450ea52886220844b108e19843a94a1583824182505c8090e51092e04b824b0559277e3c588588f8b1fb43e249d795ca15cc57149d386fa106c1e449cf8a76195c2d649c98c4619ec2d949c7868642324d9c67b0a81268e3bc90131bc9193e3278854933f051c3ef85ae932b202440186e692f31a94432848d10a91ca6353885086371f6c20788d081331a34796408d81320234013403f816a00fc18d464f8e52193a270c06d09c1161e34485870d790efe0d081a506fd0bce02082f3077e4002424c0430386132438288488e971d2c37ec0b90a650a8615086fc91b30d7c19c426980ce09a245ec5970f1b19f445e43f9807a) (ReplayFast.packedGroup 6 0x5742b48a9b0cea2a9a2b4c0350cee1a0454c44ff83420694373415d8afe293207ac0770a6a057427f80fb14823eb48058147017e12cc2d6894d126e28f407a8a3e89ff00d42b48aa10cf62a620aec03509fe19c432586510c563f740ae8aa689ff2904526857f1dfa13fa2bfc0bf01be12c4515893d147915a633986751525057601a8aa102ba2a0229ac0770d2e26fc04080e11fba402c39c8147149a12cc520878d146110de21b89cc89ff10dc51844af806a278a21bc67d0f29057641784b3096219f43f085b280ef27b450180fb00ee05741148a3682bb1a7425889bf19b6290451e86930cea403c05f84370d5e241c29d40478876261a015c47f0d322124018804700561324380852480ef00d42588a4714061a741148673137e28dc66d8a3d02ba10dc29d8539017e402c526875d00ed10de01a8a47065f15cc51f415d896612bc4988935127e252c0ae4185828e1ce20aec5e1037a16b207dc035148d02c625984b1131900d60588035148502c60c28a3b016203ec3fc860f02b903ee3fc856f01f619c41bd40fb8ff2219401a8185065e2a2c2b786bf0c161fe411c897906f62a343fd868d105e283c100895b01f50cbe2b787f906f61a34344832f0d1615bc35f860b0ff210dc27f86a10ae22a6c4bc882f0ff603ea27fc68915221a3434587f90162285c54f89d9091a1f3c1b984a914de11b445f8a7e886f00d454a857115390cbe1008a130ae2179a058c0b1065e2a0c3438b9513a10cbe52086870d4a219435e86bb0c1600d4197859113c10cbe2b7815d92f21fec2a18777147e12cc25784b10d4215a421b85de81f712cc257832e80e71f6428440358a6a18b452080730a6a182c01a892d149901de3e78a2a806b01dc07d86a30d1600d42b786bc81f726fc35180770b0e28f203bc8650ff101ce3fc86a30c6601dc2b787f90d4603ec346807281f701dc0c28a0f0ae2285a03bc7f90a6a18b43058185095e12c4326815d1436283c4dd80350cf603ec4a6892f126e13fc29d859100ee02fc1b9813082bb1fe429a862d0c1612cc258868d02ba41f405f81470afe27744c6c67b12e314ec4b885ac8aff15fc3fc464d8ff21a8c319c6330d1a19344ea859100e519363fc868d131918ce3fc86a3142626ec436858681f7193451140358cf61fe429a860b096612c407d80350eaa1f54319498d8d4621b42c286bc8c9b12cc32647f9816228da296c52d04691bf62588681133a1d4229ac6a30a6a1a347ed45358d4614d437e886511321afc4ea89bb0f9e41cc4e280c700351bf6058892713a1179e1008a168a6b1a8c05d40b18a6a221c2f386fd1536172405846fd8bce221c4c685350ff22a4c43080990afa1bf23fcc6231165179e443853513aa221c3528535124e1f145ca87f915361a1c2f38a948ff314d431a87f8931b061429a88871509256e3508a888ff31fe44fc48a3897e009a3fcc223142514d629a8927137d1b9643084df0e421b923cac4b30b1b1de43f090968a6b14d435287c5137d14d629a863b0c1629344598a408a6b16340c286450d0e14d45ca89b68a6b06142c686450d0e14d41118b9513750cbe451832e8dcb1e1c4b645358b1a14d437286fd90c21a3410286a50dfa171c2da9023130d1bf634682050d4a25b442b844109223f0486483db0dfa16e2372c58d0c1606143228fbb104a256c052c8610d1a1b1c10286a5014a219c80586dd0dfe1d8c3ca83d50dca25b22c6c58d0c6a1fe4305862d0b1a14d431a855512b7277445989e68aab1a3410288610d46029443386ff0ec61d2c4b68787098e127c3e583d50a661554018458d8c5a18d4351860b0b1a27ec111895a8b1b20942c6495b904a286a2c6c7f90f8a22cc2c647f9931a26ea058c47f030a02c405246338a7225c42d5458d931e288a0c2c9bf124e18cc4df858d0d4a1fe47d98185104a249c305863f1322256c5114991931e22cc11189fa931f088c4ff498d844626da4b0c37d083604da2f3c5e71525256e50f8a1b0bcf1844459418592b6080451b89bf0b1a258452686a510ca1fe435f81851482182c52185e70d4228fa4b0c239146d256e51b895b047229324adca37096226fc501868d1212403c66d8a2b017e28f4340893d8ea21d744d689370a8124b634284b30bd624363ec909691df1d5429243a992220ea2462c09d03ed22ce25987d90cfa22b684b804c8bcf19f42f3464d8fb219f42d545e7896612c441787d90b67179c4ad45b18b6219342d942698e5e09a2126c365049a1d0415b48a3896212cc486488d891e3f622b1c47b01be158a206c40b081a101c5c6481982c61b9a3f9c233047d1f461a680628aa315443be47a783ba3a6a103c49306a2400a000c001040d0c160008304872300041c8403f800200fa3b3c00114290236000808c877f00041df474b80022652267c001099d1b9e000898c86ff00041bf46e5800242422f7c0010bdd09160008244838300040e046d980022faa364c0010ecd04fe000813e8b47000480e44c78002418a256c0012141127e0008fc68877000480f432380022c7a09dc00102750c56000913e8533000483d42398002258211bc001095908d600086e6804f000401341dfa132211200fc58b0d7d006633b86270d3e15d43644001803e289400c800103be20944de4019944a007c3d386d9046e006411a8239137a)) (q (ReplayFast.packedGroup 6 0x2b524dac573191126a65768ad713ae258a20bc75d018e105a4cecb4d16de2d7445f8b68932f15cc5b349958c4e1aba4c8c47318a50c1634c83048fdf44648ee472d98de2ef203dc86300f518063148b6683931db40e442578c4e18a45b142558e5a09520c0c7ef0302095a1b6c36d1f9917fe30085fe931f18a43138621173d217e42f807a82df005c0b7431990c60c622b6c5730ad9244e42d8912924b11d45bb46138c2624923e8c2bf0fa1263621187f48787103c1e142e388b60b8a267c475099d25d62428c32855325d4154822916c9080e42d80b104050aa64ba82a90ae6197e1148b66840711e44ae849f0cbe210c3b484c70e96080a4bac2a912df318c2b98c6492bb11e424f884492b71a7c63246e98cea19cc5d246cd88f21fac42143d588b6271a154c3d50452013c3018b6516ce2d6c1548b6f0a9e2da42f8810716b22d7420780f4855323045ad8b590686116c5b3869f16ca19d41548b5f0816423448e894f0d5e0cbc366466b881603d622f80f48a9f013480986d086930c8c7f842a9a01611fc34c820509221a9c15482bd06924464337871b0b36153a1eac60316c219ac42d8b610c060f54335cc630dd2013c6368c650c521a7c357896312d2306c3bd847b01be17c410c8c67028e1f642d843d58d4e013c10286992016219c07686ff07aa1f2c489453181be11ec10c81470b610b263358b2c808314c4164403184be01140208030929b03fc7d34935807a132206bd03f01ae0bf21c3c3870d910c663c18934804b009418c456d8d3e15b249ec741046924d624683909263211c42186910db91bde3ef8c8e89b71bdc26d492f8d4e0aa2458c3c51fe1180645886008ba343b42e8470388de0ba217dc3010e060bea496c6311191244e058874b046a1e1c394455998e61562288c6910a21243e3538fde854b0b0c152419b88ea066a483c59b0bfe01c48a048ff8d3e14a42b9856a87f720341fd48f395c215d457248b38d4e0f5a21bc6a7086d226e1cd82fe8017002c5688ab9029e2c820afc42702bd104634f8ae4881b11ec7e041ad835a1034208487f8f3a056a0d6c40d10fd06ae0d681ab004d220e12483651f9121fe209840f171510465c984111a1121ee87a8d130fb2343a43cc62915551d4e3a9823484e725bc139484995ce2b7c0268aec9083188457343ff86fa0ffa3e9c7d90b5d16862d087d2869b00540c480308117109c1a6824901163ffa37ec1a70df9019e0d3860100ce07da3fcc62118cd1fa6339867518f51e563f08c7a8d771aec35487cf03e11d3e3688c648e6715dc83b46fd8346009a046c63701191aee3e786ba811b009c0468fd08d7711ec301821d1f8621e435d8fb90dd72b7c5738ae315da1f6416c89af129e2b94368c69f0ae6379235dc49b08f6180c10e8ae715b618847e18ae315da2b94344c69f0ae61d12335c573165d1016329878c830710140c145cf90fe173a017c02f11fd196e0e08038875f1ccc1d78baa8ca33eec258455f828e0c3a087c8dd08b2121415d810f0abd19362148f308c97123c73a46338d921ee2204c6551bc90d4e1a9840882c318ec0b045dd88ea274a04bc74106b2025c85444a588f617721b0c42906c21292285c8631fbd0d3e1a7850a8bcf05140134035806a220a2f0c03512b9173e01a86d08b6700d443d45ad890a30e2151c2a30f8115e6195906f1e5d0b7e4d3882f0af220d432882de8b531a7c64244b38fb619aa258c4390149105e20b8124890f10d41fd435b90b61f320b7c6e702dd0d16353859b0d22210442387e90882111c1c8874f10ad03ee38284c0806b03ec2d985a9006a03ec1138a37091a08944f68679040212cc258865b121e26bc1ad8a4d1fea0d14518435b8b5200d407d8227146e12344df822513da080442f84731e8a0d6c25480f9146228b41b38a3308c60ddc51584870576244a2d4c03501f6089c51b89bf044a27b44178a4d10be16ec513457f8d220a6442045198b1214621ecc85b210102c63c183d8806b00d407d4097812e03240458026806b280c01a857f016216a423f84ab005516a63108aa284d302fc7fb40b18afe00d42d480b10872185c55240b18b52182c05884b904d2069c0d180270b361a4c10286a70cde02e47fb40b18b52189c139870502e62a3401880b10ab509a60b986a72286232413481f68aff00d42bf85a98c5227b22bfc0350b5a00d42bf8a3d010226fa2bfc6ad0afe16a42d645b38d3e28fa2d6c621148116a68108a2a8b0305c41318efd0dce069c04281f68aff1d7437e456988f6226a29ac371026900d601a80fa826f108409b432f90b6219c0768763053205fe3c38a0a816316040b98030806b280c0bf8a4d006a280c34c8305140628dc11489bf08fe3edc4f68a3d043a290419780b0806b00d452144af8d3e1baa0bfc0fb137e12bc51b88b3148214d451e8a3f0cee1a7c2b986af12c625a451589a701be24840bf8a308a6b020411489ec895f31bc4df4437901a0f5a0aec36b11e503d63a883430b9d02c633a84b1016216a429d40b1896624d44a5897480ef1a7c2b54035940600d407a89e300ee14d407a815d13aa10dc7d6814702e627742d480b082bb279c2b4815d095e1a744ea843709621abc4b18969138a24cc23d8f710a7510de2b989d882bb279c0b88173086e277207ac53500ee00d407a84391fee) (q (ReplayFast.packedGroup 6 0x11e41ea8919123623744408bc3018e3fcc3aa88430faa3174646853d1921043e626885b0c32080c15381d7184e0d0c15d8bc30d06031c087891907aa17a416e83711c41043e1008343116e08540878e2107470dc460942038d323ee423f88671f8203b48058c2718ba31343aa81470faa02fc201820282ff216c0bf420386860e8a0bfc17f0405186661d834d0922216c4a48c27189a2f0c2ea82a70686103c34180c7211a246445b8215021e38c42108c12869b02c442d861921fe202c1a64949840a402c21c8fb908fe219c07682ed20aa145e3b487f6894b0d4415f84a50a2d21ae20d886a8fa718c40fb408b884e022a252c47b094a037c10c87d302c6272a492c4ff03e9022e045816512491cae39582b089cf118c27344d988c616fc3ef84d891e334f4458c5bf129212823e8c403073d092e1a8826b01921f44210824a90f308640a3898090db0214013486b86fa0eaa125c1050206092c0134859869240342df408b86a20afc045434982ae0d2212ac49120a223c412a88588fa7026c1ab812682eb05940ba80268f1333dc67083498fbe0c3a045c08b06911a2e1b18249084e22c226bc63109ad01461b1842700a10e360b2802686f733940638be685ef0704895423996da035c3458ab704721a1c63a85430f9e0bdc1bd4239956e08e463a886d15721f3c5548aaf117e2ac41c68aac847308e455f43bd877a04c2345c0d70f9e2d945b680d704720dcc3458b9505d21a1c23689968d172db463a80d68b971a2c43586bc8ac715c411f43bd91420ef2280c5970fa50ea62cb83a8873b0e744d9431d86d6064a06bcb6101ae2aaa17bc5630035035e5b28b6d0b9624244c48b6f0d020dac43081b5172a249c343860b10f22da43ec88d10ff6090c18e84410896035c1b585910a021d0c04f8789025e034c17b899d90de0ac243cc90908162d7c43c82428b97172c5b6419d8eba06743a8466b86e21e222e5c82516b23e8c5b785cb10c206d40ad8b5b0cd62d7a2e5cfa316de1a040da8b95124e2d6c34385cb0c8a1d743a889ad11c2090c7f98371017e1e224cbc99d16b125be3ae8751018e06760ce89ac92bb121425949038c22158233dc67b0a5215c429d46018912218c3c58601007123be35085290ae2240a457c4cd1e35224e05f854090af0d7c082813304da1e7419c480590b60af402b46d98d022e3a26dc6a510c20dac2c884910182215c36c880510161e0c3e084db046921e6352886106d6164424880c110ae1b64402880b0f0624f43e045018b161402385c70b09bd064e3be90690f8105a623b819302d21d9e37390c88aab0cbc2aa45cb905e2dfc5a78b8517122e1c10085290d42172c026452390b6148a396c1c110b1018e1ab80628e5708f41cf46e189c6441c370470b89c21cac8a283388ac72aa40638aae857b219c3b4849b0d3202c423f8205092218642b182bc81df20042a640b7816e03ba2f7c1b10bde08a4631461990b602c44ae82cb8da60b2a2f7c5ef036231bc57145ef836221e21a6c8050382131c36642cb8f0e1d9a15ec7670f0e0af42f784c720aa44641a682ca8a4702c43c58fdf06be196c32e87690a461ee2300cc71015a11141f483368ac702c442d865b0ed2211a1f6cc85095e324a0d8c229036107fe3ea88ef024906c60ff81b107da013c80580bf04ae31a430c869d10b6219c3aa896f0cea275435743ed84ae07fc0d88c690c321a744b789c08363095c1f686190ac6180463781b08c03095c1f6869d0c32158c63789a88ac708945608991044a1cb45e243ed95d231bc1a241ff8f9e07fc56f804f0622037c083826786d6072426441ff8f9e013c56f82570be223046208c6918ce184c636400186a2124c13382bf08ea235c4ac810300020c8c38581fe878b0b144ec427181be0d8c20c82491fe20f141608245010e09c45804393889e11141e441b1a016224c1f68fad04ae2ba4354886901da22bc434861903620e4c794819183222b721a2c22517810bee155879d10cd095e12b82fb16c9088616284450d2608844e3810508750c162cd849885f708a4182825718c50aa6380834484af0c1430182a90d4e0bec1828b6106be265c48783d710b6200c4048b6f009e158c5ac875d0ea2180405f8b570f12095c46fc4af0cbd1e262c7809f026118064d68937135e049430089ba8e0b05f44e689c68a171c0438288de84df0d643c4826e85f70bec15486a70a16180a4eac969126627524ecc48f1eed274e56089c5818e2b5a17dc22905f518a62578c5685f70aa418289c513a618a433a896f05f5274e4b489a70d4e0f5c48788031012216c2b189d318d90bee4ad86ae85030d7c247820508f60afc06f8ff905f64154364813f050127560928c6493a71d4460d49d182fa27360b589cb8206041401345638d92158a4e3c48f06be236483a827708752716182804e9387216c48749c198da258c60d49bd895e311a182c2a90d4e142a154c30515c60aa463789bc882b105449049bd860a21e65b2822517750c1615489bd10620c1435d8ad710f22bb42578ae4937b0aa44c889bd055231bc35483730f9e0ba4272846d16de2d345b38b5d018e14a42b989bf8fb60ec24dec2a913220aa46378225178a18a4396c7cf0e5a12bc5d749bb8cea253c48a8eb09373049461a49b7895e30d2239c61f0e890e4e43484730726) (ReplayFast.packedGroup 6 0x27400446cd81362c0234dc37d08ee05c477e807989fe01e2251c69b0946222456c46c390c613d2251c4a30d3630bc1138bb100fa45bc61b8c330a9e30d2251c69b0d86109423684a310fa2c5a361c69b185e30f41138fb917611a6e615869b16b62b642f78cdb044a2ec219fc423067d1a6e301861d0bde2d6a30ec6a90beb1e6c02b45e7929e15022ecc6171021150634f85751329118620584608a5b1624071900508a9141e1cd823a89e3024c09844e78ae61aba240c589103d11e62c490050091118640081ae88ab0f9411d4451825e049c2c480f2865f1a144178461018e0cbc3a889a5135e242c4428c3088971624070812c87eb3fdc0b98924876f16240709004872f123c3c583f704220cda1b3c3bf01660dfa197c75d018e0edc3a8421790c61e2c465849309ea0ba42228959042e0cda18acff7043a036427f84450166014a0f6c09103da179a185c1a10a0d0bee82984bd0a590b7e16f891885e7222c4a342c3888642ca15cc017002606e2155c48108a90aa6034904d000509ee754878109e23a7a065c0150026032a101c3710859025600a88ea81130254044802680b309ec1fa403b83761502018c03110be0164101803a846307e40fa809d0c81016e1b587711106026c21382c300b506960d281a10645016602c80310f9e31aa0aac2ff06021c1c22585d882030d9c3a64059806211f4255815500b200c442d86b901621dc40808c4d093e1e1c1544155806211f4255849518fe05541854203918200c202cc2b9006300c423c84ab1322016463541dd8f861cc419c40d78b1e04ba03cc1f501360faa02cc03100b206ec7dc81dc80b3015c02c80d7046200c442d908101da1fac3f2891312a60f740d9833d08a2323202cc34d0063264403c8031037601647db897a80b3339402c8cf280f32644635803100f2080c14cc589046f1dbc42d80b1095615fc220878710a61c8c3db4203887206ec0eec05912f9052e081907481670e0c0b3895480f326446268079016631ac058885b178631746468859017e031c4be876f0b1203ac25586dd0882043a059cc4d0166148c61d40b380f200c40dd885b016212440ad82cb01661dbc2c480eb0956043c06a82f3060e029c29a889c821f09fc10140b392fa055469c8be706f623c203ccc6f00623edc10580791a223454059810e80f3052c01881bb1f6e01e40ee837708c20e3c80580bf1f5a051c105885b01da219c3ea8755074223ec47084e700b23fcc683414b80623edc0dd82ab0295077668e80591a3d01e603c8030829732fc02c8cca80f30bec42d8491129100c64c8805700f207740188c1308fe402c217885b0f86052c089826e80630774609900b01a2426c7d68079085e08c4018847f0d32216c05880ed10ce08dc14c843b0e7a021c18a42378162216c36e90e1072e08dc3a187910e520f9c32483dd1e410776805811f08fe012c06b8079085e08c442d802b065e248c1ee81b31e4207747464079900a0dcc03c41d790b602c416581d68bd30d0c65745e586fe0f4a15ec85b0579023606e80d50119176e04e863d03f9076e2ed81db038e3a3a2edce9b038a3c8a2b2c09b1fad157630d85da8a8318741d744e798d631bc5e144bf8942295427343d38aba0d2625f852f004d0c5621782b7006311fc34c8d7100610c2e1a68c4c826b04d416081748587052416187e50615055602c815510b60ae4080c7cd0d220e2c35c810108fa1dc41b58c5d191a0d2442c88fd017e24e417f830109421c1c225839119210ae64608bc284070c5442a415580b20e2c23e877110b61f3435c89310d2204043e686b9062a43fa02cc2390a8217a402c8154832f07d42fa81fc82ab3134609847906be026c213814b90b600e43e1872307a502ce0598fb9178502ce5f0885b087211fc07686dd0f85016602c897b06be1a6421c847f1f82402c67b8147017e20643c48085020a23ec09789370b1e33d433d8cee80b3304c366838b071e026c0cb80c70d0608041c5838f08b20d7c183885b0f1600e42498c5d03d6321c3fd83770a52159410a81550296080c19b88d90bca0ae422280f711ea1f0c480890b01661cbc36180591c89080e643852910b600e43fd8c5d0f160e3c130829507be080c48245e590b63f7c32e849300721e2c19b84450f86211439187d50e55159642d8fdf0cba00e43fd84930f1622d445d8901126e1b0c1308337088a1f0c42387230eaa1efc2b7853e832f026c063868306be159422c89c310b600e47ef8c5d191a324464387fb0d3617940a38215116a22e448088f9032d17960fe81f50c1618f40c7823f12be13342f245658b8640343b1419788b2216c3c580390926317464687fb06ee065c2b286c28ec70d2462e41978d22211c42287630faa1f8c1cf830b032d1f0e05880391fbe197411b46cd9786186621c802a85571a6423f8fc1201620640828857026609b415588668bd3148c2a042fb86be1a6423f8fc120162064042810504ee04bc17d88d88a83043c11c44c7861e0b7647b82dc85ef05d40fa42dd92320f52153c0b110b60a9a154c85b210211e405886cd108e210c32e849f10a21c8c3db858f09810a9e154891307221d2c3f187c284071a0c48a82030f6e15bc29d42038eaa15020ebc0b110b615fc14c876905ee131a087cc3b0c32216c101810f184e084c0bf885b2102))))) (q (q (q (ReplayFast.packedGroup 6 0x596305858110450226375837f07161aa44bd808900ca1a740bf8165069a1d8c3db8469095e1dfc131823f0aea1abc4b489a7114a1f541b385ed0fc50d9e20d8179053e11e41df840906cd05961bf86eb07160224032817f0fde098c11f816510021edc2ba84cd0a82259c49d893f0bee195c03b80f7051b12043d9416584c60dfc1c5808900ca05fc34e86a912f61dfc3f9853b0d5e1d8c4b383d910b605943f18e5f1cc2165c48885290f6d098e1bf86eb07160224032817f0d5225ec2c7826309761d8c14684b50fc50a36234851084c70dfc3bf838b011201940bf86a912f60a341bf838b011201943bf869d07b2216c3f185970f6e15cc29486d11cae394c89b417f8ba61822044c0890d520dfc4bd86eb02fe08fc313823f0f6e15d434f835f04c60de438584cd1f163e542c4885b0ed5098e3db869f06be098c4e187e4851b1d8c25787b682ff02241bf86eb0fd61d3a044c6a906fe25ec375860b011225841bc869d02fe0a343b1853b06be1624320836d034205b2146c961050e19020bfc08908360df4198860b09261aa41bf897b0dd602743c5835f0a46163c0a581310f6e1d8c0ba84af03ea0efc3bf40898c161aa41bf897b0dd61edc34f87ef011208fc2ba86af12ce25a449f89a7047e1edc34f835f0c161aa40b2876308d217b429d87e30b120db4318816d06f2063c400855c82cb0f640bf864081130dfc3f784930f6e1a7c375835f0f16052c30586a912f6027431e86370fc60de43d68597100212ec044876302ca11a42f687d9134a175c49f8401051a178a3f7cc51044e2ed23d6c6eb06fe1eb43f5c4270f651f963b1853b0b120db23a7c35f013a163c80c874e8fc72efc1138c668f6f2ef41138c648e9f0d7c04e858f03fa1d3c09747b5913e089c3fc47ad86be02742c7812f0262041408182f701e70ae4450902901e51dae29d876398da089c5e2437986f231a23a7c10302e91bae3a78fb9020e45bc1bf86ea8ec315dc571474f86fe1bd23a6c6af12d2269c4244727867a02222f5c4af1a61175e4cd88a48a771dfc3f989628a231f642f6846d8b2e425a1bfc38b08da0d1c18180a286db0cf429d810506fe2f2c013419782ea065a006c36d001a1442064cc290bd6308a031c357084e0df413580c90662175c0138103058a018a1e2c28b066d0a46213847706fa03241e283310522009a34dc41b0d3507763c5885b03ba232a345c7ad0f6a219a32fcc670bd62eda302d1db23761c9c293426d8c42303a128d1db04da46ea037c2510f7101a6034806e8a2314440bc83e10fda07d41e582b91ded0f1610483c48bff095c30b8762897b1e2c353906b10062024256819f097a1d2a2d4cb6516de1d445ac433d858a040c29780d5017902262c18089025e04c4082837e85e31a742d4426d8e6218120d8c2f1067101d6043826d00e906be2778f92814701940d881af01462d5a0d7c6170ba61aa4301804f16c217d40838b650c862da40d78b5f069a2dbc2a7865e835f041c5b48801081606bc5b7885b067a3dfa0d8c1b10a9711b405182e906e62b520d8c2290d52180c2fa81b118c50196046806508da314c5744345868a2daa29dc12f025a02141bf44a784c605c477e80d101b21b9c37e8409810a07d21ccc76b0f810196046834700c90cfe048886c807f00fc0fd4065811a1e14032430196de08945e2406584ae11b435486bb00ca404410286971f8211b424688630d4e41cc3f784a6814711b419f408d814602342518399081214ec5748227178202bc7dc8efd184a0c04649453b83622daa204c0a318d10e66051808d18f90c0605f819c8287050c2ff40a38602023412b84a30d52102411383990b3618c40bc810701461dfc5da840b01ea25ec35481f104c61a9c03383230d16029a1ccc227081205fc37883990a0e1dfa1ccc25708ee05c410c853b0732037c35d439988ee05c410c80bf090a098c1cc86e7010a069c0fa8401084e03d43b0871318450e6638c8ae707322b5a29dc47702e208641318c7b15c6013405786e71362307c04281a7123e07d420083d48a0f2efc2a78bbc881305fc378848504ae098c6408227178a2bb423b81710432041c2c080af017e1b9c6478637185202140d38c7908b60d0c0fa85770802127448c891d1266253c204853a86030234631825702fe31b456f85070e9a0c043138c610a96301a180cc650ae6256c0bc86310b362b7c2838bb708d619d413184af0d5e306c4b486a708ea0dac4d3806710720c8c3aa82ff06020b04823474d976e318c63385eb135e253c3a745078b0202bc77e8637183602fc630857707c50de61138bc08013038c1b580090a0d02360468c69044e1d345e0408d8d5205fc3db8379044e1d342fa8bc50fae1f8c2cd81790c6225dc3ea808d05b11f8e3a68227177e0134046cbbd135e253c3a686a906f217d42a0808d047d1f5e33b867917891f363108c228f6f05fc3548c6d06f21d342fa8bb70f6e166c0bc8631096a25dc11f87d50c4e256c632857511a51ede3a68bb702fe31b463385eb135e253c33b87b7047e150463247b78d520de42fa874d011b1ecc1318589200a109c0464791825a213c09847898cf219cc5df47638bde2daa3a6c79b06f11cbe33b8673191d1cae83b823e86f3180c8b786f4823b1f5c2cc87fd06f20472251c4a318551c1e431841e8013) (ReplayFast.packedGroup 6 0xa9e33a8c8918be0f842418377064a259a14ccc4f0c2e26f20dfc11518fa054c08a800d037e08de4ba86f1188a32040448c32837f003407581150056054c0b986f1188a320430b80ef06362b8c62a87fb043a261c05984ff0dce09dc161415381d610e4015c00d01d6045414c88230fd200ac62583ed1f5a402c0a380bf0162216c1788c8510ce07fc3aa876918b6196c2b98236805700ac08a800d054e0c3c2b98c830aee08fc2b9800d0fd2165c0df8327121a054a193cc3d081e1f7c1ea859d123106fe0ee80ef18ae06fc606430f801a0454153869d0fd2258c3578c8f12d2165c3ef859c854f1fa46278c4902a61f64236402b822a00ac0754299988a31ec3ef8c7d0b2e208c3f48ae30532320484b81528533103c34e8fad2016051c0b186e711da25443bd891f12d20f543578c33181615bc099428d8906233211bc6af137625a447189331fe626e20eec9b51901054e3a881530f2a31120bdc5ed189d05360a3818a822b053408a8ade829b04540068adb01d60b6c5768677029a05ec362895d15b105ee1ac817b046e2b9c10e878b03b908de0bd835908221a5c2d387e10ef226ac47c878b03ba3f040a3830f046e21043a241dd8882140a0bdc4111fee417c57381470fc21de44d589af11f2253c1878add046e06fc395414d95aa04560758fb70102045441e8739028e00341db814d196205ec3568cbd03171f8459e877882f70454075895b0102268c65e414d81d60edc08a8fb719810456075804b088a115c39c8163028e039c7db80e1010216241db811513961cbc60a814d0bfa0034624895d186d05362fe817b0fc205343bc417b801a300a0a6c40f0d290456825886d025103ae07582a70cf205ec00686a912f60d243bf80c70f6e11e4087c367116e25a43fc83e081d705ec4ad82a7001a0d243db80eb021e1d8c14687db11a615d4193410f81d60a6437a40eb8dea1624006834902f61f8c07587630ef226bc4428367017e40143d940eb854e1f8c37a8589001a0d240ee876f0162216c25580eb08821b7408780bf022a22c43e083790df20e42062c1fb03ea18f40c540c38a521f7c33d89c909a214e42d580c5018605342d987590eb616642f042a7976e05ee113817a846f2b7456a81bf11e502ce0d080b282f71bd411b8bbb07b200345d98baf03ba05ec5d884850686103c25983d50ec624744a787b70da20f845df82a70c1105ee07b81030f6e05ec24187ef0a4610dc3b18609095d05ee207835f08b60f2c3d9809b02f61fbc1358097084242a439e839682f714a42b98377084a1d8c3ae87db02f510961bb885b138600e41bc86090ff60f844b3896b1276240444088ff0ada0f7c4158829099a1f7437943cb881e1274259891d0ec6253c4e1860907c108de37a85890d5225ec22d800d0692077407b828d081e10945d884850686423448b891911ca269c8798f6b0eee1d8c3b7885b016212ac07582370796110436e8115021d1096207858906be1e2c3db83cb0fae1d8c490831b0fb6269c3fd896913320f5c2a0882d0d4e08fc39a8379013a20043f790a90f650f2e3b7885b0f790a3621287b483bb1bd4354897b001a0d240ee83cb051a1dfc23ccbb7018e19e44ad87b70ae614a422482a7137e31b2224c57306f2182449583e10ec625a44b5869103ae216c49988810fde049420388010eaa170441444098bce26ba0eec1dd051a0f2c00686a912f60d24113877f08b60f645d884850686103c259849d0ec62474153894f0c1210220eec35f051a1aa44bd822701ae2ee43db869f03ba1d8c313853a884b189c193c4b5047d0826104832687b319e433a8bba87970a3400683490d5225ec1e587b507b10f2e3da828d0efe1f8c3c486a912f6116c113800d07950f663bf883b176e1f8c2e188b712d210220eec8d7088a07721e5c3cb17620d0c1ec84098f6e0f8634f84e687b30d244b9891f081e42321e5c77f001a0d24249835f0f160cec22281dd0f6e1a243b140d7813a035a1b3cbb70b7e1f8a1a4cc41044e2eca193c68f069219ba14dc529137d0a1e2f58ce284c71abc41f88ec83ff15cc357896911ee24cc0ff830e82f70ec4169855882d30aec1a1845908060b741ea830f12321f5446e829b0a49059640684211fd904764b482c90d5d03be30b840701dd033620389da811b183445e4089868612ca01ac377080e12fa006c0350cf219cc33a800d01120234083879b15cd023601a800d0f121f5c354887700ad02262f78b53020e2e92006c0350ce23f7419380350ce23f7433a808910761f1c3bf842502f20f843f68287019a0f2c224800d1ff9022601a86711fba19e433b84bb178900d61bf80350c060e2c01a80a306fe1aa404485ef04ae0d7c5b08b5916ca015c23b81070e3e237c5b7869902d204140ee4089806a0dfc30e40358dd6022408381651fba197434d916f1f720dfc1c5803518c6320462a8c7b08161f6446887fb10020f5c046403586fe02247dc810722de1bac34d8efd02ca098c05f8035095e1d443ae89af137615dc11f836718ae320c6328461190900d61bf80891f72041c8b786eb04c631b40bd869b1f72317c2058107191e292477e8165017e13a41b38c930d3a165c4008c890da2259c4b4896b129e24fc4998881023a177c092882b09a600d21b3c6370b01098e60d8c291846307c0bfc54f1841)) (q (ReplayFast.packedGroup 6 0x3ec20b4c10d01862ba42cb860d0ce6003456d858d15d90436061802b021a10a456a40f9801a2b6a017c86701da03e4176802e82cb10143a241538ce61a741314145828a030c0068ae115b60536576801915c9051601588cf10d2142c2604137834606a41c44123857207d2061c02b06e6030c3058123013a163c06b8131023a10a413641238186189c11f403f8136401440f803f03f9047604e803f0245045604e858f077a035a061c02b01861a9c246811510c613d442a84010ff6153406186a70056123443188550ff613d420081150cee00342eb87d91891045605c802b10c616ec60a40eb813a18dc2c780d7026202d406c86fd03ee206426e84c90e7e149a061c02b18de00ac00680b901d604540618c8b191e03bc3838c5881871e3c38380c2822b00ac08a8f4917a10456006802b017203ac0158bc501de1c1c5da40eb9766119c6258c49189e05ec4d5888101d61c1c61f40eb8fb214f4066c4010d85030e0ab80c31926033462d40c382ae00d40468c5e81732644015407782ae0232015c02b183600ac08a80eb00ee2cb405c8b3501861ab408e8173130e02fc1f1411d8c422cc2061c02b00ee02e459a8115165a12bc59740b980ee00ac07584391662188408a802b00ee03ac805869908fe078405c84391f5a051c596800d01860b24102895b1662051c33a86af12d21dec58c87df0b5e165424c40c396622cb433a8ae901861c3458c88ed0ef6047203bc02b022a03ac0068077106605143ae814d026e027407b87f510f6054c356858f1f423e943d581c30261054e07b887b0fea18dc04e8fab1f62163c0b287ab0f46058c06b81310a4e01b43734137847e054c09b866882a71d444d68937135e253c3ae81690aee26ec05f8ff718cd05360a28077005603ac006814d02fe1c340a9417f8b1e02740b989870c7a176c0fb84ff085a0dc43a1888b01d233148674153801a00ac03b88330cee0514257887b050e1d444d5894b120634ca0a6c0c3047e1764376414580ee19dc015811501d600346868145047e054c69580f71a5218840a681658c6e02740fe81f7034606a40d3842d0dce19aa0a9c09d001a03ac08a802b1a1a03bc68d81531a5205cc4c3863d09fe07da0a9c6770c2e3dac4d5894b0fb615820a2cd0d0032349a03bc02b00ee31b209bc173130e0364139412585e61eea029c57700a5030e34e8c6880a718544b1402b80562b5c0158053184a045460f80eb00ee30a4061823f01ee05fc61140f782e603dc4c384b901a21bf2061c02b001a30646148019184101de07581150c31014e0158115183e19d40068c1901d61a740298c29125615cc61040538cea003460c84391f5a308c0a388ed0ef625a43688c20805701dc029802b001a2b6c20780c315da19b407a89a5135626c456c890111f2247c56a8125026e059456e4137881e03d456c87db0cea116c2418377051a1f441e182d30cb21a9c1eb83b10ff61ab418d4125831e06a456e814512bd030e03b800d15b6014c33a802b01d610e47d6900b15ce21040a380bf02a608fc31b8ad501422b9420881ff15ba06a47eb4077826e03ac029802b001a098403b8751135623e4061809b03ba03dc09287db03da08fc31b856503ee157c62c41ed8032320a092c137001a03ac01581dd00a6098403b80c301361d444d7894f135a24dc3ae867502d208dc11f80bf0c6e04942b281fb03ee10040a389db18ad077600680eb0056014c09b826100ee030c3a889b1123e26bc4a789ad126e26ac47c875d08b6068c0d481a70dce3fdc3fa823718b21f6c2418377051a1f441e182d31b25030e06180f7181e153c60640c3834606a40d38765085a1b9c7fb87f5181e1d444d7894f135a24dc3ae87d902d209b411f86371ef501de130813701d6014c0158115001a030c07b8c8f0fea1b2c3ef8c1500ee18dc2c781dd1f3901de647823f065615dc1b8809b149219d403b812681ef05cc318859b043a261c0fc81f70886034404281ec818704dc524826101d6014c33a802b0346069c3738ff7191e1b2c60a809b0cd60dc4802823f024e15bc03bc0f7191214a4368896712d224ec499877b00ee15b438b80c284c304dc07580530056003462787510eba26b44d7893704c2300c04d8269047e18dc0fb81731892153c6234269929e15dc0b48627189209a44dd426180a604dc0068c4f0ea226bc4a789ad126e1d74075802b0346069c3738ff71892300c11bc169037f19ac11f41698aee19d439986550a71054e33a85770c3e054c4b486af0caa194c4b8415392661dec4e7405380560454075800d00a62b8c0a981730c62261c02180d104e61bf446241539902311437882370c0e0c6c0a2c7fb116504de00680eb0d3200ac08a82050872402c06886a70162216c299886701da1f2c28b4053822a003462280eb005610e47d6900b18f6051c05f840f0fbe014c61982dd02d215ec62a8c0b06ea04da029c9c300570454075802b02e606fc0a98053130e02fc64987f10ea226b449b81251909014e34e8153037e19d408a800d00a62bb456d89d71255014e075802b02e6261c05f8153037e003414c80530c2e103c0a2819d136d051633a8c3d07aa24744a783e11911014e00681bf02a603ac015821d088211140b9898705320364221878b06be0c5402983370b3e0514130818f0c2e103c15380ef0c51) (q (ReplayFast.packedGroup 6 0xdac1af800d00a2014c5b28b690e3e02245ad405b8092095c061805b01fa01dc5b4871f01ae0124061805104ae2dac5b485970e3e2d9407e80c480ef01240618b4d04ae016c5b48b6b16ca023c03b87cf099600345ac8b6f117e2d7203bcb4d16d2014403b8f5316dd023e02480c300b603f412b86a900ae2da438f808f01af012406180d716ba000400640d78092030c12b8b6b0b2e2d94062cb670d1205345b789691f5a1dec4cf408f8092030c5b2825716d21c7c5ad8051014602265b3804916c21a240a68b6f12e6230415e891f16b243a41ea4067890a022202dc0c30092019c02d84cb16ca2dbc3e78c6f16b216a40478b4c80b7012406186a900ae2d942f8810700b616a44d7894f0bfe05345b34067818601240338c6f1ea61f3c5a68b6516b216a45b7808f882e2d9a033c05500a7012406180a304ae17c402d8b6116ca2d645b58b5b16de067402980bf047e19ac5ab405b818601240eb885b0bfe10bc87489231efd0156024804e80a3028c5ae4049805601240288055069e03e202ac02b00a2015402d800118810156015808f0716016c02a8c6d1fea26bc4a78c6500ce319c368852d18c5019e024863d0056014402d8c65011e01546368ff5135e253c44289ad126e26ac47c87db08c60d4404e8679018a314420380ef1ce22604634823d028e0834353859b096a07dc0338c6303460c8c2b985290a4214fa062c0b3009218f4015805106a20274047867904161c9c6318c65029a18240d481f7028e05dc10a89cb0c9d016e113808e80ab00ac028835100aa0122028c02b0f9e0124028808f04160d2404782270056057c60340558b1e0152028c02b0f9e0144015836b0092163c1c5809d011e082c29680d7026202fc06d80d300060444437801d00da0314092842d011e19e4105822706f21dfc3db83ef021d0146015836b0092163c1c5809d011e14b409880bf11621a742e9867904161f8c3bf84490f6d012611f802b0092023c10587cf00020d2401587cf011e082c0ff808f0056012400080510f9e082c3b1405188fa1dc442d89310239012601587cf0056012404782270c4e19e4105802b0466054c032869d0d5e25a44d3805b18da1d1c19687550faa0144603405b80b6301a0a9c08f0416089c0a98c5100560dac1a4840706ee07b4105847d0ee202c442d835b0d7224c42bf865d0fc6055405f84d882a7023c105802b02ca14b41a4823302a505961e8867904160d343db840902c9054e11386270416054c0f6c1ff18d9054e113820b10b6075c0ad87e318d2055c0a94165841600ac113876318a23fd432f832d069205e43ea85dc8173049c17f809b01220972047c0b900560dac047813b01be04c42c78b79017200ac1b5808f0276037c098856f08f608640a3804b2042230405782070f9e256c620847303d902e6015836b011e04ec06f81310ade0424338847b0096408410c858f028e2304057823f040e189c05c869f02ca311a103cc4f190232243658c8f029a1f7c4b4877b139102e631386af12d2269c0268f6b1891015623e87710162216c1ad88430f7a1f0432e86f90f0e1d0c24f823500aa1f24360408f80560dac11b858f013a04c407186a9011e1f3c4be408f80560dac11b858f013a04c406d80d30f9e19d405f80d704d20afc000878b020a272c103808f01722f14130895b17c62f7c2b9892b17ca18dc21b86fd04a109861318260811f124c15f808f036e0be41c342618cea00ac05c8bc504c2141c30580b30c0909a6015836b046e163c04e813101a6038c06b886f022201b40928bac84c715cc5de41258e860ac444583a481f30dac2c7809d0262036c15f80e308de03e46388355024a1e4c1f282fc824b122c15f894303ca476c39d812484c32f145d9840f12421f6c4d589af110226ec41687550bf101263b980e30a5a0acc0244237847e00ac3e786a9046e098404d851912f9098611b802b0f9e1aa4024897c846f00ac3e78bb7175a19d4015836b177a15044b48933134e08dc5d9805b084e09245e2850705b21f5414f4237871600645e2847d0ee2216c42388430cba1a445df8155017e19ea05cc85b0171085e20d84ce80930dac3b9800901c616240249053025a04c4297888e80931dcc11d804901c60fc20b2c1651905082610488a283ff00643db418b8cfa062a029c69d00a507e634783d283c31a3c2f241dd891e3f4a0c7c8ab182505fe33e850082f719f44ed4051849201420b4c2db0aa9053633a83e080eb041403a4145884e1b3208ec85b0f85012622a8048822b0d74300410d931e0f9a080c0af0d3503f6374823881f311bc08040e98db60b2a064c4a319f9028e1c580a280cb0e2c03240c3837617ba05cc47d0a2902962e480a48143116434a402b805602e456b402b8056003406180c908520dbc3a180a101d20ada064c0b915a9030e05c802b01f22b8406188cf0299030e01580c301fa02e457088630d5203c438e87610b263b6a05cc02b018603f41b980b9013a18f42c780d7026204742148217096a045205cc02b0172003443185bb182a300c11f80191819030e0618c23018600ac0648c6f15ad0326061800d18321f34339802b175e118c0ab8ad706e6043461480c902ca26bc2b78885042a02fc8028bfe821b3d4c01540c381862b9c006802b018604340a281690c6e1fd43108b4910c6) (ReplayFast.packedGroup 6 0x20bc3ed86851fea12cc4d289ab135e0d041a188f9110a30e460881390b224014197890b017e31f41bb85bf06da316c0598c8a800b007c01a800d00621754033807702a632543428ff5134a26ac47c8881000901de0338077001a01246094077801a00c40a98c95001a08b434284b3068630ea033c00d189900d600f803500ee1a942c881b510c2249c5ca88870f8a0584305867101223204647859700cd02462078921063626c43fd8801123e03041ea8c2c80ef01dc35287c5178901de01a840f036a21844938b950c1619c4490831b13621fec400891f01820f545ee40358d4a00d43e28c4e806b2ecc0da8887185625bc622401f824a03f401a800d0122353467c85910d4a21841b58161003e01dc0c94091801a32443ed80910b221a9449381610c160472048c92710c2221c2c8863b0c7e2fc43fa8be917ee15c47d24035801a03f40488c950122049407e80ff0b221a940b08c29191e22c401a80bf09b6317a07fc5910d4a249c5ca81610c7e225c5fc87f517fa2fb437287df099a15c47c74091824a03f40a08155001a3fd44d5894b0942220447c89a512761a141008c27191a001400683a30fb614b463f80910ade163c6438c770d4214a426688ef0ad6304c024822d18760c4c2594005801a24043ed882f081e11640f58c5d096620041bb8e710636209c4af890b07be1bbc30d819506120012048c4910166043c3c582bf12b2052c013809101fd043e006840f1826026c802810f103e1084069860b10de236c15a415582823fd44d5894b09421f6c2c889410fea308c0048c7b124e2184641863f0ac63e920a0c14102a700345e1414d8c360c6a0a0c9410fea16443ed81410cfa165c30888ac82832fd44308887003e3e942b18bee824b00340928c4c81ff0dac07f412590c2164400f86bf0c76221c18e8c18823b324c64581570315043e80281a50ac903fe191813081fb00347d180308083212c020874a81db03b462487d9189d03b63ed86f68187030c4a680ff1f02206c7da40c38faa204c07f8fa910423e0a05bc1a907f502c6353849307ae0cdc163874a814b154c19540a1801a304a04bc00d197d00be02a802f15d218d4355408f852221aa044c4cd0c1e3e5200fc63f003d00be01781b500a901263c5849306b209ac210888d07ee0cdc40582c5012e0842017c02f009202247dd8b0c8113012463a80491f7612c40178b190112221c58e408980923eec0178b2508be022457f8681033a1d4405f89ab1e5e3fdc4a5814716923fac590408980923eec0178b250d1a11ec7e190211f822c745a48b21028e1a0441b80658c2242540bf4049805e0124032800d020e2d1a024c02f0112019404780a1068e0122044c089005e0814032847702e20df438d841b225e45bc1d58efd049e02da044c00d005e023c04480a1009212341b08afa8147003465940a1801a1184594408f801a00bc0328fb91695022623d820500ca05c477e86df08360bac8974065801a2c8a030c3650c6500be02a868d005e119441785d310c2221c36386ab15c6162c31d8ae50d0214a43728ae115ce1a842668e41075101560068aea80a7003465b40518b2e18443c6402f801a00bc1c58b15014a2c5a017c02f0d1a221c43086c70132162c31d8578805f00345a5802f093602c442d800d01da219c37f87d5161611fc34c838b040a10e480580550fee444c594849103bd00be1c58051005e31d400c402f88e208148058fad10d200ba028cb35014a01260068b328057003469a4019992a0036354808f00320034015800101fa07c477e860280570064051808f0d52019402981f11f7200347e18475005618ac34e861713ae1d3200cc05100920064030822916b9018600c808f1881014600c8ada8057087430140198032023c354802b0092015a015c019011e1bd200cc01900c2023c301849b0055013e0a08188803301440278229018606ec04786a90c06015c0708c65180e00640df4051809e023c044404f811e0284087804f1f860144301404f811e013a087c0a100921aea07ec2bf09261e2c1a940a1811e1aa40158b6f01fa01440878b6700ae006407087390fb63dac207823f028e160c05083410262027c5ab410f811e00ac5b780fd00a21aa402b80e116ea2e6c00c866b173103f6015808f0c0503e67fa851f1349023e04780ef88e231bc431848d0952035e1b78ad4811f218c24680d700920dcc0298345015a12a40ad808f0ebd035e41887cf0055031634985b6811f16ec1b98f1504ae0c642c4874107310236025805680cf055c15785c280ab100c7d68147098d014e02a805300a208a4112806719b61e6c620406780921aa402b837f1765014e028806718de015411480e100a619dc34e892b18ca301c2ba81be80cf1aa4024805500a6015c1b98863015a089407788a7083a2eb2029c05500a6019c6378089845231b2033c05300920c02029c0510092233c02940619f6e014202ac04900aa01841bf8b5c80c3014402486a90bea2d7202dc0e10b12112c030813080ab01240288055119e218c66d8b6f06e602b4077805b083a229a02dc04911550156028804900b6015439c8fc3028e2d645b78677011a2da403389d106be112a033cb5b00ce2d8203bc58906d6038c3b9823b08aa0a8c098405b80a20124029cfb7009d014602d837300aa016c02482570186)))) (q (q (ReplayFast.packedGroup 6 0x8bc04b424b921a0132123c635000907ce56a81f3124e028211fc6e7130d089e311823e8437186c11f421789de08fa107c4fd047d082639b823e83bb18c40ee41bfa05e06fa103c371069d043e1ac810e83ff0c5411440fd884203f2058c78b01610236046805e83ab146c0ea416986560c6a092c09f05f9036e06d8124828319440b4411d86ca050207bc6a7023903ae07b80ea83db19f434281ec83fb0bac11241dd8b36241c8a081a30411075611c863b20d101260248ade83a7272c19c402183fa075411c401d8042007408841c7a07e0e6c2a283b2838b12544bd41bf998a21cc19a41af915e08fa0d4c4cd047d0696247843c830308940eb8509040d043608686490fea061c16c808f1e21057e2719084812300bc02f407980f2024411b4079803e01540188019001a0b241a1815f020e0acc33e87130802084c03c817e82bf007c02a803100320b2402b815302be25bc14c415f8142109c04d803100321a1422f858906e2120401f8131016a000c31880bf03ea0acc0a38c1d0099024602a816f00ae0284124823b02be0244213809b049a13120b7c475003e00c400c81070f36037c159829904321f6402681471356252c05089c9037d05860d9864700523ca20a8c887047105364e98ae2827f39fc0e28eb8820b262c0e381d2811f023c128826302ae0aba047c2ed02a207fa044c39b078d01261118ac0808b06bc293823e802320bc2948abb0215001e2c78115091e0d7c2c4856f000e09dc02280890f3a023c00880490676111410e816f098501262b78589022a01140478011091e0d7c044879d0296001c13b858f022e01247fb906b0cba41bc10d408f891e0d7c044879d02961ea4022800704ee09ac13c858f02ea0df420d808f027e0414194804903fa0c2c83586411396199c0c082650ea504161af879d027e052c2c4833b088a205c0934089808a0d7c003827704d6123c3c5814b020a05d41be841b011204fe08d902b07d502263c58105011e123c1af814b000e09dc022858f0112123c1af814b06be049c0218450820b15bc2c48115008a00441af800704ee163c247814b01120cec222821d02de190401381630342058410c408990a601261f483f306c501161af800704d604540224007822a001c1258045894a085c0028096800f0454247858f0b1215bc02280070f3a01248358339066e077432e8117088a106c8648010808b045404d8063084242a400882ad0e820fd412f80450505001e2478505022a163c38585890ade1114003841b0022087432081a5032a089c04481de802300c4002828700560a14114825d03520a6a003c2c5089e04540188331041e001c01387fb029a113c19882c7058a11142478175089a0e9c00882470fce04fc1b04049822a123c3fd858f0b1200c43ce80491016052c19c8337020a11141b38175083600421b3c031029b025c10381a503ae089c051868102990d8e08d81f503f6168c32043618e621c8c801826f8eea1ee2087c26f021d0b760028635113106a616e828482ab06a44038385228605521aec45f08d208a21adc427096e05240358870869f03dc33580e101d50d3600c827b806201520d7c27b069a06bc1a78ea084d3061c2dc85bc83df09b43a8826880230df4247912f07920e9c12380110fce07ba1abc73d12790d5615b80a286a719240868f7a82a3054413042df890a0aec16f83d4841b3b441068f0286a31214600434f869a13b4756434d84f606bc27b84eb1d4506be27d84f9035d09ee13d878109fa13cc7c6434998ce088c5df4347892207041ff8486868b260c78781d11d390cbe248872c851f1104147432d912226144b6432788c20a42192c66121490c767dd879b04710c6e3be889a80e7054403943158b222c0a187c7d90cfa2342184c63f0cc9074e4c58efb03a505c630882ae81fb0dc407e824901220ff40698535071901e61be8efd02e202bc23b8078811f0a04047417f86020a34207826302fe17d411c417f860205fc01781f08603104c00f42fd8e860dc415a42f98df61c043e042f388be2682178c72909bd08b63528586801b003411642ed801a143a175c00d0bd10b9e00683a2806300340184213801a084a11cc00d04710b76006837a85b700341ee42d9801a14aa16bc00d071d0b5600682e683d700340f5422f801a08ba120c00d04810b4e0068b6c8597003453842c9801a30ea15fc00d1a390ace0068c8c855f00345d442a7801a3482151c00d1a710a760068c908533003463f4291801a3172146c00d17390a1e0068d3e850b0034696426d801a3372134c00d1a29098e0068b9084c3003468b425d801a344212bc00d1755094e0068b9684a300345aa424f801a338211bc00d184d08ce0068cf4845300346724227801a334a112c00d1949081e0068cd483ff00345f041ed801a2fea0efc00d19a1075e0068cca834b00346634195801a333a0bfc00d157905960068c8682c304840fb400b9692002c78b41558fea16820a0c76d0a9104d635286bf102a1af2092c36309e10476404829c821f04fc108833a81ff04c40948357000503f612484751fe204d489740c188821352048c36508ea109c2868253050a1cf41c086c880ef0d044f282d505ae3b0201ac00d000a31aa00fc00d18d5001600680051922001400f86a50f8a2f0462581b50b5a324c100840f08b6) (ReplayFast.packedGroup 6 0x215c0cb4053841607c40008078809b152c011402b8fb203b2011c833004603bc02a81530d4e218c041831901ae00ac086826f05f100ae3538083063200ac43182d90f9e16ec0ef80a302ae0602015c86301ae01542c482f88047021c01580b5086e02dc0ad892f0f3e1e4c02680910d2e008a026c239005e03ac071402b810e20cc16c86a705ae017c029842d00ee00bc103802b04ba09840f5804d044e19f438989ab061e252c3fd83d70a620322015c0ed005620cc043805f00a610b403b802f040e0b5c16c8093200a15bc2c4804d135626b447c8881126e023c0a3821908f6030c14c867d0eba061a061c08f02b219f4419811f0596093c60f8233044e0c3c0638e711326255c3ff820912ca1d5c2e74093810e017c029842d00ee00bc07082070655023e113818a805720cc08f808700be014c2168077005e081c16b82d905460afc33e8377011e0e840a3873906561ce41429005043215bc23d802b04521d7480b810a811f20cc08f86b480ef0b5c03b4053810e017c16b86a700a601de0a981ed00ce03b40ab8b8f0521014e41982d905ae1fd4716802f00423d6c03b845f00a6098402689ab1102023c0758227105a1cd41fc80e3038e0d52047c02101ce1ce42258fc302c6272c064407780ee1624070823080ef00847ad8e2d01d6038c2a8832b01fa071c03b81fe80a720cc16c87f500423d6c71681eb011e0a9c33e809301d6089c063873507f2038c0e382b700a5024e01080e70e72112c7e1858901c2058c127900513960d0c653408f81da0ddc41987f505b200847ad81091c5620bc3bc817b134a26ac0a3890b11f2220439c8139073e03ac11e8227105a1cd411283f9056d017e16b883304720abc1318253085e19f45c7808f030a017a043c83303760c0404380b5085e023a043c087086e03b40c18066810f20cc16c87f500aa008418081bb010e10bc1a98f5b04de024c77a82c9061a0c4c7a88f8705de09f4095807101c20e92049c1bb012a00740c4834b1e1a06f479240879066015418081bb016e056c49787970f0e021c04a801d03121ce402c80a1004219ac37383a5019d021e406805500421a9c097812d0186027c043809301a206ac0af40c3901a1fd416c84351f023dd477a82411ee6073c1fd85f301850326064834304d9048e31c85c70b8a207208fc45908ca0a1a08cc69321aa1d9a063c7db082902f62138004813b217487740718042027c22e40598042038a011c0e1033100861b880210376008c1b9824280472094173402185ce2184173822d00460b9c2c882e7047218ec31f837100420164261832b02520d7c04a405983e602140f4835f00e2124402c407185ce047c08c844f07060cfc05e8661172900860108fa305cd008603882390042008c17386350c76182c1b5809d02460014213813d182a1d7465180c70d02165c125413d84720b9c0118635004201c404e8123000a109c605412386e60dac636837119361d7465d409d85ce18d431d840101da02742138123027a2f045e28461176904f660a867f06820bcc1af835082470dcc603409d85ce18ec076837306d6091c6368bb718c6306c45f8c4080e30b9c0108373063a080a011c92705cd008611c802105ce249c04e82e70c760fe2010c23905ce008c010863f0c76130c83781228043008c173823903f6008409e81b900e2164444c87b10089008e11c802305cd055621781ad0f4e3de209fc13f03a206f474040fd86d605a2071c32b07f204c205bc87f125d025e0fe8096816b018c02b8055006202d400f8153003225f413b897b014e03f404d8421000a093405b892f0d4e05543c190b480c7015c02a801f086e001403180a6816b07c400f8057016a0cf421b800506fa106c19881750b12068205ac0570062007c05a80e30b120a943b9823b04fe1c2419781c10f0e08d412a81550009095620d80fd04a902d60a9801f0062015c0068491003225ec34282c9068612cc033841b016a029a118d005012d0686173836d0166068411840dba00a207c06d80d300061bf4045c08b000902d604d85890902401418b80b5077e0bda149c03100321d444d689370eba1a042b78187932605920c1c1830521023e3fa808f030e0b6478642898fea023c0c38f10850708e444382d284f30cf439c805b087506660cc879084df163c2c5805484d7072c1ed826e834b107413581a484bf218c494425b85f2156a079c4270136401440f813300c603cc05a82f6842b0c84270812e821311ec017810901be19c443c414f85260a5402240d786e6035a039c0ed15da2b8c560807315ad05160d9897f21ca096a076cae7018f0acc2c886a5104a21845df814518460854633858706e6172c2468c7b0512323c64180c70a52312407685090762053c2b1830916d1051615985fb18ce20946078495028a0d245b4414586e20acc2c89005103e02d43268c6704be09e4141803f048e0854611886f02890a0e15983710c9a319c13c842710c20b7213cc2b312120854611425f836a0aca10ac2b30b223ecc15981b5186e0d0c2428825177e0b3410a888718f508565738c8f0d0a117c61187510eba097c0638223135e0bcc0ce8b69110a30dc10a83950816312462c8063181d09de063819d0591099614c823701ea0b220ebc0f503ad019603285ec84bf1d443ae80c705c109462e28044845f)) (q (ReplayFast.packedGroup 6 0x125400480570be2041c01080590926052c030823900ce08dc0b282990a5202840998119008e10ec2218445017e1b9c46b864b137e255408981550ac618bc0d94061804209e202fc0550002125400480570be21e2c02cc2c900970d0c11b402b892a015c01587db00950146000881f020604cc2d1809b094a014406d87d280a7008406f813b02610146252808a807b075c1124025804200f4012404b820e019a021c0d71ea500ee3808934806318d4318804a8053082c02a85430f9e271400d4025808604c200cc0d70951001e0248238800316441a680070b22000411b40078b22006400f80250b220b240128019000e164401480f5033a09dc05f81531fee05fa00cc591005200c4000856f18de054c3418019046e059429483c0805316442c48298800f164400340258b220084025878b004a00a40d2905d0c96018c08b8220805300943c584930b22012c00080310b1209bc0108051088a0b1c18180290f5e0d5c18f885300761f2402981b300ae01d408c405389261e2c18f84450606012c10e8023207e1c5401a402980a211142c8804b004a00842c4803100020c0c0298857023200a2029c78b09260c7c135885280a300943c5849300021644018858900420cdc0288863015a0eb414a870f031901462c8802109261e2c0a5804b12b200947c48047005100de2d1863103ee32d409b82aa805300042c88028804b0084249878b029616440258001004a235c4ac8337006e045c398804704be00a64bd85890b220142012c78b0b22012c2228303004a018c34987051f810096000859104de16242228303005203dc012804b043a25ec028c29312f901060fa8955067d0096117823905b606cc21980248053162401084930f16052c1638533088a0c0c2298591009609bc014823905aa010402981070d263f040be816b13a20464215805100d2076c8a2830505b63bac78f85670329014e222830300ad0106010811b036100a62c884450606012c10e802880470084249878b0296168c0b38177010a008a01bc02109261e2c0a585910096235c4ac81e5022e011c08a8062805316440534001800216443e7804b0be2029a000c0210e06164400080570be2012a000c0010f321624137802101360ccc000859100961e2c01b85f1006a02d435386310b36050a000c591009617c400040258c8e00a479040018b221f3c2c48021004a07340008493022e015c020831f0069010613787a9207e0bfa012c59100961f3c012802100a6015c01a86a70c62135c46488091006068c0d386c90646030408e80b9063e010400140538b221f3c0258057006f008404d842702f205243d2819a804b16441378021228a014c02c8037056a0a5c46c8025059100de02c805304de4514010803703b209243d288c700fe0c7a01bc053006e03a413780b709bd00de02f805900a609bc8a28591085e00dc26f82f1063e200c3648061054201fa01bc04b00421c9450587b9056200d417a80370189017e029826f1e2a1c84494405980a609bc190843f0e51014e13780210f5201640908321087e014a02cc26f228a00843d785130561014e06083b880a300840e9404d8c7e0542025c00700a900ee26f8985118e01ba011c0210f16124c0a589cb08a1001e02580068023040405a4007800e0024137858910e90026028804d000e004401180070042078c05a81010076190c0bf847706fa1244004834d10663d5c02980970f16052c1dd8145048a2252029c0070042078c05a81010046190c23b837d0112027c3a18125198a0112025c04b00a31e14003404b800e0134008c4190141001e011829d02ca012c02c8053000e0d3441987f505b2002435080ed046e019c33e859700a2103c0a38e2b0e72004414c404b8096014a02cc009069a014c637835d00460164076829d0c26019a02cc257055e08e40c2806480a70d3441980230142016443185bb00a501661a680b500ed014e16c864300760a22003c0a100be001c010813101c20164068812f0e86070c1d281b71339001e011858904de1904003805300bf026c0504053a0de07da003c26f0b12008401181e70656130c09382b9000e0252026c34d0046013201dc03b02e20eba004c009069a008c3e7804d81da007c193829c801300243e780b480130024025cc6f003d00260118495016a002406f847b004215a4025808d02ba049c13783f880970a041548281003a025406f847b040a12440108189043e1b7c13881c904ea0b0443783468013037c010813b001204c4137816880470d340298153004611dc02a804d01be0c440258266809b0134011805302a6015402f82a300f20a3431287d908ee012c142868104521d7408589ab135a252c49b85b10b56051c32b8893043101e615187d908ee012c14286810b023bf4057860b017e0d7411480790eba26ac4d6894b126e0e7202fc08f0046020c043805e811f003421b81ea810f0004164405f8046014c0a984770096013402f845f0d4e021c11c80ed04ca3f1412c40878046014c0a9804d00be1a9c2c08fdd094e182c338842703be1c4c1878fc503f9020e011805302a6013402f816f060e11dc025826480f317b4151405f8802129c0bf405380a6013400f4053809a082c02b802303e2008405a86850d4e07ac01582130e22014c11b83430592029c7ef878b07ae124c0a584270136) (q (ReplayFast.packedGroup 6 0xdc1fc801f0efa000c007832b15da03b40a687d90029006601b8052802b3a0c76e820f1dc1003e3be832b207e05a4147831f0f42003a009c0550036009401b8013002a0062012c031007201aa00dc1bb00f1006600c8039006e00ca00ac039002a1e841da4013807201040098055032500660208019005a022a00cc0370032009401c805501062b9200cc031004a2ba401c80751f2206a457240178c8a00dc037802d007e005c02080ab00fe011c14185c50b8e017481f8089009616d401e80d711aa0064223866f008a03c40a6813f003625fc85387b881130a0c24483cd086206cc082407f8082005c044823900fe10d4083808c811301bc2e38041002e154c82f804880ff005c2e38041007e02ac11c807f068900ce04780890066085c757408f9f3e3e444738eaa806700cc044408d95e6088c56140178002005a012c03900820084000805501c5005e01e8058802b00b4012804b0062010426084c30dae1b5400a8017059d004e016803100820294009408b8a3a0fe2022c04505a102267cb88c31d49004e26084c30dae1b5400b85a50096009400a80130a661d22043c02b00df010401f806500dd021617c84c4808b005482d400fa0d213041fc84c30da6003c02240838ac62b8a024c0491555020601b802a80070274001407f8246000a026c04d000501f6184800280f30754001407784d2000a03ac32d000501c6192800280df04d4001406d8176000a035c6e5000501a60a0800280cf1adc00140658152000a031c9790005018604c800280bf161c001401b8036000a02ec5cd0005016e7d9800280b31b1c00140579312000a02ac8870005014e2be800280a3150c001404f8d46000a025c6b10005011e3168002808318ec001403f8c72000a01ec687000500e631f8002806f2184001403590ca000a016c585000500ae35f8002804f1af400140258d66000a011c68d0005007e4938002803b1a9400140118cde16e4027400d836a000a004c8a9000500165768add0db22b6a001c00500aa000401080030012218c066801d001a3c543df82d305b606cc0b08f270e8610c2006c01d0006001402a8009019a00340a9834d0f160b243e784e50576007c129801104c5007e0a9868500ce1b3c148401d80aa1e14004400d80aa31bc00440038006003400f401188d6080441780f8801b015443185bb01410026001801e800b000c00f80550042218c637841f015a10740c7400380aa000424a801d0006014c05a801d0006001402a809b0002125400480530042036c802881f00a2034c1ad8111006a01b4353892c800b000c02a8001003a014c01640038006007424a800500aa00040048021016a02cc10e8173047e11144ac400580aa000c006801d092a004401180a7000a015400080f28047000c3c5849300aa0004004800d003a00847fb821d02e603642228959037e235c19b81130046176c31e814f0c09008e02a80211e86429c3dd401180aa0004004800d003a0084008815301d6009413940118006124c3c583b9100603dc02a800100120074318859b0042052c24a827b0416029c04d8011004602c4087821100d6168c2e88663006d008e02a800100421d0438087ba802318c40bc8cb4801b125400e8055000200240408003001a008c00880a68047007402a80010012020434780030f16124c13d80050b3618c41dc80230ba1004602a8001001212d404d8021097a1c2c00887e704a21e8c0cf83568023109c02a8001001205e425a809b0f16124c19e8021079e0a7c1c98959066e009c145816d0f7623a407f400d892a02d43c5849300aa0004004801d0042243c01c87bf000a029c05e8723101e05e43e4829f07260f12001c34d000600fc008801d092a00ac04b842700aa00040048179069a003401e402b869a000c015803f82a612544bd827712f900ae00e805500020024008800300560d3201ec0550136000401f81f5090218c4115402b82f2003402a802b196a00b624a80a68057054c02a80210c6218f410a8165053a0a440d488011ec2383c1068f5f0b6a213429b401180060154000801d069a00240068495004200d416486a70c6200440ee84b51006202425682fb01aa037437e86e11191004624a82d7053203d40e240038592012c00e8055069a0004004800d1fee05cc040807d0022026c40f82c9043a110c06c80d1017e008400181f712aa18c431e823f00d600ac14c803d0ac63d9474a8f1d1e9a3c14016805c807b0674119402b83961312008c2c9092a0b5c01e400d801a117c24a8055004202d400880b31fee08740b98081047e034427f8443010a01040fb812f08021084305886f012e0b0c3fd849d1232246c4d388811e7e07ba00ec34d00aa000424a800900ae17c40bf8237003a00ac3c580610532125c0f587510eba0b8c38286e280570d3402f8777092a05fc01580550002002402b810704f617c466f802100ce08dc0b2801d092601840a582990d021d443ae85290e2226ac4d688f911c2028409c81330232011c22280bf0c9626fc172842f0ac608f4038401d80aa000424a800900ae17c411b810700ce05fc1a680210592016413282df0896038402d8755003a07e202fc055000212540048057020e09ec2f88cdf02fe0084015805f093a1c4448c8681134e20d43aa82990896016c030801d03c1017e02f80550002) (ReplayFast.packedGroup 4 0x3a00040068035000e3d1c0048005004e00f44c680030cc6008c211807100ee002a003c007001a035c01a80ad0006003c1748063002220343af400d8002001400180148003003c02a8001004200dc006801304b6032c0424013801e0004009804f00ca017c1fc40138006004c00c40118006005a004c00500b5001e01b802b000b0034000802d15c6001c011800304722b6401b80ef0036018456f8aed0c16104c07a8ad7001210340728147000a041c07688490fb242542d84005828e000400e8023040a001400885471289006e0008ae5000e000c016823904de015c34582bd00d21c64574806b036606440d74007800200b40018ae3000e00a456040198c8a007a009c001010d003e009803704de003c00e8067003a00dc006802700aa006a00ac0150091004e13780150026006200dc0210076155c0e180950255004e0098037003a019c02180ef091a09bc015805506d201cc0264013806e0074007804300a2035c137805f00f60be486f400f8026146c007401980060122009c26f0026005601180588027015413780370f82008406b8003000d003e1378080800701f4009800300d6000c007800115d22b9410d81a9006e3e52007c0130101000e027803100da00c400f802f00fa006407d803120d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37850 : (runProg 6 (evenMask 217) (s37850,get4 s37850 0) p37850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h64 h79 h80 h98 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3009 60),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4122 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1413,(R (R (R Z5194 u15 15) u20 20) u79 79),Z1413,Z1413⟩,⟨Z2237,Z6426,Z2237,Z2237⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3333,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z986,Z4451,Z986,Z986⟩,⟨Z1552,(R (R Z5283 u15 15) u79 79),Z1552,Z1552⟩,⟨(R u45 Z2337 45),Z6715,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z3572,(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨Z1145,(R Z4801 u8 8),Z1145,Z1145⟩,⟨(R u98 Z1845 98),Z5526,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z7214 u64 64),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z505,Z3795,Z505,Z505⟩,⟨(R u93 Z1287 93),Z4956,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,Z6050,Z2067,Z2067⟩,⟨(R (R Z2812 u56 56) u63 63),Z7720,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u60 Z3068 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z722,Z4170,Z722,Z722⟩,⟨Z1447,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1447,Z1447⟩,⟨(R u60 Z2254 60),(R Z6491 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z187,Z3375,Z187,Z187⟩,⟨Z1030,Z4655,Z1030,Z1030⟩,⟨Z1645,(R (R Z5319 u20 20) u103 103),Z1645,Z1645⟩,⟨(R u45 Z2393 45),Z6849,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z392,Z3620,Z392,Z392⟩,⟨Z1179,(R Z4831 u8 8),Z1179,Z1179⟩,⟨Z1862,Z5688,Z1862,Z1862⟩,⟨(R u113 Z2602 113),Z7346,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z541,Z3866,Z541,Z541⟩,⟨Z1330,Z5015,Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z6118,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2876 120),Z7809,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3205 u125 125),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z904 u20 20),(R (R Z4227 u15 15) u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1484 93),(R (R Z5236 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2289 u124 124),(R Z6597 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z256,Z3471,Z256,Z256⟩,⟨(R u93 Z1076 93),(R (R (R Z4751 u8 8) u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5371 u20 20),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R Z2487 u80 80),Z6948,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u65 Z441 65),Z3688,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1201,(R (R Z4868 u8 8) u103 103),Z1201,Z1201⟩,⟨(R Z1949 u34 34),(R Z5762 u103 103),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u120 Z2667 120),Z7542,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z568,(R (R Z3986 u8 8) u20 20),Z568,Z568⟩,⟨Z1352,(R (R Z5067 u15 15) u79 79),Z1352,Z1352⟩,⟨Z2174,Z6198,Z2174,Z2174⟩,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 (R u120 Z3298 120) 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,Z4315,Z936,Z936⟩,⟨(R u29 Z1505 29),(R (R Z5258 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),(R Z6651 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z288,Z3531,Z288,Z288⟩,⟨Z1118,(R (R (R Z4774 u8 8) u15 15) u79 79),Z1118,Z1118⟩,⟨(R (R Z1813 u97 97) u103 103),Z5449,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2515 113),Z7024,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z485,Z3739,Z485,Z485⟩,⟨Z1238,(R (R Z4926 u15 15) u79 79),Z1238,Z1238⟩,⟨Z1984,Z5982,Z1984,Z1984⟩,⟨(R Z2758 u56 56),(R Z7659 u64 64),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z585,(R Z4027 u8 8),Z585,Z585⟩,⟨Z1383,Z5122,Z1383,Z1383⟩,⟨Z2211,Z6358,Z2211,Z2211⟩,Z2965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3042 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4142,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1419,(R (R (R Z5198 u15 15) u20 20) u79 79),Z1419,Z1419⟩,⟨Z2241,Z6442,Z2241,Z2241⟩⟩,⟨⟨Z174,Z3351,Z174,Z174⟩,⟨Z1018,(R Z4559 u103 103),Z1018,Z1018⟩,⟨(R u93 Z1580 93),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z6753,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3585,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1149,(R (R Z4805 u8 8) u103 103),Z1149,Z1149⟩,⟨Z1849,Z5587,Z1849,Z1849⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7237 u64 64),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z509,Z3818,Z509,Z509⟩,⟨Z1304,Z4960,Z1304,Z1304⟩,⟨(R u120 Z2072 120),Z6070,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2820 120),Z7730,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨Z35,(R (R u60 Z3075 60) u64 64),Z35,Z35⟩,⟨(R u16 Z796 16),(R (R Z4194 u15 15) u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1456,(R (R Z5220 u15 15) u79 79),Z1456,Z1456⟩,⟨(R u60 Z2261 60),Z6514,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z191,Z3385,Z191,Z191⟩,⟨Z1034,(R Z4733 u8 8),Z1034,Z1034⟩,⟨(R Z1656 u80 80),(R Z5330 u20 20),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2435,Z6857,Z2435,Z2435⟩⟩,⟨⟨(R Z401 u80 80),Z3647,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1186,(R Z4844 u8 8),Z1186,Z1186⟩,⟨(R u45 Z1873 45),Z5718,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2612 113),(R Z7382 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z548,Z3875,Z548,Z548⟩,⟨Z1337,Z5037,Z1337,Z1337⟩,⟨Z2152,Z6138,Z2152,Z2152⟩,⟨(R u120 Z2880 120),Z7821,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z3209 u125 125),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z920,(R (R Z4245 u15 15) u79 79),Z920,Z920⟩,⟨(R u93 Z1489 93),(R (R Z5240 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2294 u124 124),Z6606,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z268 u8 8),Z3493,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1088 93),(R Z4756 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z5382 u20 20) u103 103),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2493 49),(R Z6958 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z460,Z3708,Z460,Z460⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z4887 u8 8),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u98 Z1956 98),Z5838,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2708 113),Z7559,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z572 16),(R Z3997 u8 8),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1356,(R Z5074 u20 20),Z1356,Z1356⟩,⟨Z2178,Z6218,Z2178,Z2178⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u120 Z3305 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z962,Z4330,Z962,Z962⟩,⟨(R u29 Z1509 29),(R (R Z5262 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2321 109),Z6666,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z293,Z3545,Z293,Z293⟩,⟨Z1125,(R (R (R Z4778 u8 8) u15 15) u79 79),Z1125,Z1125⟩,⟨Z1818,(R Z5465 u103 103),Z1818,Z1818⟩,⟨Z2522,(R Z7035 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z491,Z3759,Z491,Z491⟩,⟨(R u120 Z1242 120),(R (R Z4930 u15 15) u79 79),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1998,Z6002,Z1998,Z1998⟩,⟨(R u120 Z2771 120),Z7679,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z600,Z4050,Z600,Z600⟩,⟨Z1395,Z5151,Z1395,Z1395⟩,⟨Z2218,Z6371,Z2218,Z2218⟩,Z2989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z3054 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z685 16),Z4154,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u60 Z1429 60),(R (R (R Z5202 u15 15) u20 20) u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2245 60),Z6462,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z178,Z3357,Z178,Z178⟩,⟨Z1022,(R Z4591 u103 103),Z1022,Z1022⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5298 u15 15) u79 79),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2361 109),Z6798,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3595,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1157,(R (R Z4818 u8 8) u103 103),Z1157,Z1157⟩,⟨Z1853,Z5603,Z1853,Z1853⟩,⟨(R u49 Z2578 49),Z7275,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z522,Z3830,Z522,Z522⟩,⟨Z1315,Z4986,Z1315,Z1315⟩,⟨(R u120 Z2076 120),Z6086,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2867 120),(R Z7775 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 (R u29 Z3124 29) 45),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4203 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1463 u124 124),(R (R Z5225 u15 15) u79 79),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2272,(R Z6531 u64 64),Z2272,Z2272⟩⟩,⟨⟨(R u1 Z195 1),Z3422,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1038,(R Z4738 u8 8),Z1038,Z1038⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5341 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2466,Z6876,Z2466,Z2466⟩⟩,⟨⟨(R Z405 u80 80),Z3671,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1193,(R Z4852 u8 8),Z1193,Z1193⟩,⟨(R u109 Z1917 109),(R Z5725 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2616 113),Z7504,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z560 u79 79),Z3879,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1344,(R (R Z5059 u15 15) u79 79),Z1344,Z1344⟩,⟨(R Z2160 u34 34),Z6154,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u120 Z2884 120),(R Z7831 u64 64),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 (R Z3258 u125 125) 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z925,(R Z4258 u20 20),Z925,Z925⟩,⟨(R u93 Z1494 93),(R (R Z5247 u15 15) u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2301 45),Z6622,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z275,Z3500,Z275,Z275⟩,⟨Z1101,(R Z4761 u8 8),Z1101,Z1101⟩,⟨Z1772,(R Z5398 u20 20),Z1772,Z1772⟩,⟨(R u49 Z2505 49),Z6973,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z472,Z3715,Z472,Z472⟩,⟨Z1230,Z4911,Z1230,Z1230⟩,⟨(R u98 Z1962 98),Z5935,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u113 Z2720 113),Z7585,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4007 u8 8),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1360,(R Z5082 u20 20),Z1360,Z1360⟩,⟨Z2185,Z6246,Z2185,Z2185⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3318,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z970,Z4349,Z970,Z970⟩,⟨(R u93 Z1529 93),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2329,Z6681,Z2329,Z2329⟩⟩,⟨⟨Z297,Z3551,Z297,Z297⟩,⟨Z1134,(R (R Z4785 u8 8) u20 20),Z1134,Z1134⟩,⟨Z1826,Z5474,Z1826,Z1826⟩,⟨(R u49 Z2527 49),(R Z7106 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z497,Z3763,Z497,Z497⟩,⟨(R u120 Z1246 120),(R Z4939 u20 20),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2031,Z6017,Z2031,Z2031⟩,⟨(R u120 Z2775 120),(R Z7687 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z607,Z4062,Z607,Z607⟩,⟨Z1404,Z5159,Z1404,Z1404⟩,⟨Z2223,Z6386,Z2223,Z2223⟩,(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3061 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z718 u80 80),Z4162,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1441,(R (R Z5209 u15 15) u79 79),Z1441,Z1441⟩,⟨Z2249,Z6478,Z2249,Z2249⟩⟩,⟨⟨Z182,Z3368,Z182,Z182⟩,⟨Z1026,Z4603,Z1026,Z1026⟩,⟨(R u16 Z1620 16),(R Z5314 u20 20),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u109 Z2365 109),Z6832,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z385,Z3615,Z385,Z385⟩,⟨Z1167,(R Z4827 u8 8),Z1167,Z1167⟩,⟨(R u98 Z1857 98),Z5645,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u49 Z2588 49),Z7312,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z534 u15 15),Z3859,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1323,Z5002,Z1323,Z1323⟩,⟨(R u45 Z2089 45),(R Z6098 u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2872 120),Z7789,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3182 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4214 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1473 29),(R (R Z5229 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2279,Z6582,Z2279,Z2279⟩⟩,⟨⟨(R u65 Z227 65),Z3454,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,(R Z4744 u8 8),Z1042,Z1042⟩,⟨(R u98 Z1753 98),(R Z5363 u20 20),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2483 u80 80),Z6901,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u1 Z415 1),Z3677,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1197,(R (R Z4860 u8 8) u103 103),Z1197,Z1197⟩,⟨(R Z1945 u34 34),Z5733,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7531,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z564 u79 79),(R Z3978 u8 8),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1348,(R (R Z5063 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2166,Z6170,Z2166,Z2166⟩,⟨(R u120 Z2888 120),Z7846,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 (R Z3263 u125 125) 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z930,(R Z4294 u20 20),Z930,Z930⟩,⟨(R u29 Z1501 29),(R (R Z5251 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2310 45),Z6630,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z284,Z3506,Z284,Z284⟩,⟨Z1112,(R (R (R Z4770 u8 8) u15 15) u79 79),Z1112,Z1112⟩,⟨Z1789,Z5434,Z1789,Z1789⟩,⟨(R u113 Z2510 113),(R Z7008 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z479,Z3722,Z479,Z479⟩,⟨(R u120 Z1234 120),(R (R Z4922 u15 15) u79 79),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u98 Z1968 98),Z5962,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2744,Z7638,Z2744,Z2744⟩⟩,⟨⟨Z580,(R (R Z4019 u8 8) u103 103),Z580,Z580⟩,⟨Z1374,(R Z5094 u103 103),Z1374,Z1374⟩,⟨Z2199,Z6274,Z2199,Z2199⟩,(R u60 Z2958 60)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3323,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z980,Z4387,Z980,Z980⟩,⟨(R u93 Z1533 93),(R (R Z5275 u15 15) u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2333 45),Z6690,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z316,Z3566,Z316,Z316⟩,⟨Z1141,(R (R Z4793 u8 8) u20 20),Z1141,Z1141⟩,⟨Z1836,Z5497,Z1836,Z1836⟩,⟨(R u113 Z2550 113),(R Z7169 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z501,Z3773,Z501,Z501⟩,⟨(R u29 Z1267 29),(R (R Z4944 u20 20) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2052 u8 8),Z6030,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2803,Z7714,Z2803,Z2803⟩⟩,⟨⟨(R Z614 u80 80),Z4087,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1409,(R Z5170 u103 103),Z1409,Z1409⟩,⟨Z2232,Z6402,Z2232,Z2232⟩,(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3037 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z4123 u15 15) u79 79),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1414,(R (R (R Z5195 u15 15) u20 20) u79 79),Z1414,Z1414⟩,⟨Z2238,Z6430,Z2238,Z2238⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3335,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z988,Z4527,Z988,Z988⟩,⟨(R u29 Z1554 29),(R (R (R Z5285 u15 15) u79 79) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),Z6728,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z329,Z3574,Z329,Z329⟩,⟨Z1146,(R Z4802 u8 8),Z1146,Z1146⟩,⟨(R u98 Z1846 98),Z5527,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2555 113),Z7229,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z506,Z3799,Z506,Z506⟩,⟨(R u93 Z1292 93),Z4957,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2069,Z6054,Z2069,Z2069⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7721,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u60 Z3072 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u16 Z789 16),Z4183,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1450,(R (R Z5215 u15 15) u79 79),Z1450,Z1450⟩,⟨(R u60 Z2256 60),Z6498,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z188,Z3378,Z188,Z188⟩,⟨Z1031,Z4667,Z1031,Z1031⟩,⟨Z1650,(R Z5321 u20 20),Z1650,Z1650⟩,⟨(R u109 Z2409 109),Z6850,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z395,Z3642,Z395,Z395⟩,⟨Z1180,(R Z4833 u8 8),Z1180,Z1180⟩,⟨Z1863,Z5710,Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z7349,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z542,Z3868,Z542,Z542⟩,⟨Z1333,Z5016,Z1333,Z1333⟩,⟨(R u109 Z2122 109),Z6122,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2877 120),Z7810,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z3206 u125 125),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z905 u20 20),(R (R Z4231 u15 15) u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1485 93),(R (R Z5237 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2291 u124 124),(R Z6598 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z257,Z3488,Z257,Z257⟩,⟨(R u93 Z1077 93),(R (R Z4752 u8 8) u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z5374 u20 20) u103 103),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2490 49),Z6951,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3689,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1203,(R Z4869 u8 8),Z1203,Z1203⟩,⟨(R Z1950 u34 34),Z5769,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u120 Z2673 120),Z7543,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z569,(R Z3990 u8 8),Z569,Z569⟩,⟨Z1353,(R (R Z5068 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2175,Z6202,Z2175,Z2175⟩,Z2893⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 (R u120 Z3299 120) 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z957 u20 20),Z4318,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1506 29),(R (R Z5259 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),Z6654,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z289,Z3533,Z289,Z289⟩,⟨Z1119,(R (R (R Z4775 u8 8) u15 15) u79 79),Z1119,Z1119⟩,⟨(R (R Z1814 u97 97) u103 103),Z5457,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2517 113),(R Z7026 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z486,Z3741,Z486,Z486⟩,⟨Z1239,(R (R Z4927 u15 15) u79 79),Z1239,Z1239⟩,⟨Z1987,Z5986,Z1987,Z1987⟩,⟨(R u120 Z2762 120),Z7664,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z593,(R Z4031 u8 8),Z593,Z593⟩,⟨Z1388,(R Z5140 u103 103),Z1388,Z1388⟩,⟨Z2212,Z6366,Z2212,Z2212⟩,Z2978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3043 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z671,Z4146,Z671,Z671⟩,⟨(R u60 Z1420 60),(R (R (R Z5199 u15 15) u20 20) u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2242,(R Z6446 u64 64),Z2242,Z2242⟩⟩,⟨⟨Z175,Z3352,Z175,Z175⟩,⟨Z1019,Z4567,Z1019,Z1019⟩,⟨(R u93 Z1581 93),(R (R Z5292 u15 15) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),Z6757,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z349 u103 103),Z3589,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1152,(R Z4808 u8 8),Z1152,Z1152⟩,⟨Z1850,Z5593,Z1850,Z1850⟩,⟨Z2575,Z7241,Z2575,Z2575⟩⟩,⟨⟨Z510,Z3823,Z510,Z510⟩,⟨Z1307,Z4979,Z1307,Z1307⟩,⟨(R u120 Z2073 120),Z6074,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u127 (R u120 Z2822 120) 127),Z7769,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u60 Z3077 60) u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u16 (R (R Z798 u8 8) u15 15) 16),(R (R Z4195 u15 15) u79 79),(R u16 (R (R Z798 u8 8) u15 15) 16),(R u16 (R (R Z798 u8 8) u15 15) 16)⟩,⟨Z1460,(R (R Z5222 u15 15) u79 79),Z1460,Z1460⟩,⟨(R u60 Z2262 60),Z6521,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z192,Z3413,Z192,Z192⟩,⟨Z1035,(R (R (R Z4734 u8 8) u15 15) u79 79),Z1035,Z1035⟩,⟨(R Z1657 u80 80),(R (R Z5332 u20 20) u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u16 Z2450 16),(R Z6862 u64 64),(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z402,Z3649,Z402,Z402⟩,⟨Z1187,(R Z4849 u8 8),Z1187,Z1187⟩,⟨(R u45 Z1886 45),Z5719,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2613 113),Z7390,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z554,Z3876,Z554,Z554⟩,⟨Z1341,Z5042,Z1341,Z1341⟩,⟨(R Z2157 u34 34),Z6142,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u120 Z2881 120),Z7824,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3242 127),Z88,Z88⟩,⟨Z921,(R (R Z4246 u15 15) u79 79),Z921,Z921⟩,⟨(R u93 Z1490 93),(R (R Z5241 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),Z6610,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3495,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1091,(R Z4758 u8 8),Z1091,Z1091⟩,⟨Z1765,(R Z5385 u20 20),Z1765,Z1765⟩,⟨(R u49 Z2494 49),Z6962,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z465,Z3710,Z465,Z465⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z4896 u8 8),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u98 Z1957 98),Z5845,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2713 113),(R Z7565 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z573,(R Z3998 u8 8),Z573,Z573⟩,⟨Z1357,(R Z5076 u20 20),Z1357,Z1357⟩,⟨(R u98 Z2179 98),Z6222,(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3306,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z967,Z4334,Z967,Z967⟩,⟨(R u29 Z1510 29),(R (R Z5263 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2324 109),(R Z6670 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z294,Z3546,Z294,Z294⟩,⟨Z1127,(R (R (R Z4779 u8 8) u15 15) u79 79),Z1127,Z1127⟩,⟨Z1823,Z5466,Z1823,Z1823⟩,⟨(R u49 Z2523 49),Z7057,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z492,Z3760,Z492,Z492⟩,⟨(R u120 Z1243 120),(R (R Z4931 u15 15) u79 79),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1999,Z6006,Z1999,Z1999⟩,⟨(R u120 Z2772 120),Z7680,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z601,(R (R Z4054 u15 15) u79 79),Z601,Z601⟩,⟨Z1396,Z5152,Z1396,Z1396⟩,⟨Z2219,Z6374,Z2219,Z2219⟩,Z2990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z3055 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z686 16),Z4155,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u60 Z1432 60),(R (R (R Z5203 u15 15) u20 20) u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2246,Z6466,Z2246,Z2246⟩⟩,⟨⟨Z179,Z3359,Z179,Z179⟩,⟨Z1023,Z4595,Z1023,Z1023⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5301 u15 15) u79 79),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2362 109),(R Z6805 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z380,Z3596,Z380,Z380⟩,⟨Z1158,(R Z4820 u8 8),Z1158,Z1158⟩,⟨Z1854,Z5606,Z1854,Z1854⟩,⟨(R u49 Z2579 49),Z7284,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z528,Z3840,Z528,Z528⟩,⟨Z1316,Z4991,Z1316,Z1316⟩,⟨(R Z2078 u103 103),Z6089,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2868 120),Z7776,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3158,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4207 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1464 u124 124),(R (R Z5226 u15 15) u79 79),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2273,Z6570,Z2273,Z2273⟩⟩,⟨⟨Z218,Z3427,Z218,Z218⟩,⟨Z1039,(R Z4739 u8 8),Z1039,Z1039⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5347 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2472,Z6892,Z2472,Z2472⟩⟩,⟨⟨Z406,Z3672,Z406,Z406⟩,⟨Z1194,(R Z4854 u8 8),Z1194,Z1194⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z5726 u103 103),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),Z7509,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z561 u79 79),Z3881,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1345,(R (R Z5060 u15 15) u79 79),Z1345,Z1345⟩,⟨(R Z2162 u34 34),Z6158,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u120 Z2885 120),Z7835,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 (R Z3259 u125 125) 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z926,(R Z4262 u20 20),Z926,Z926⟩,⟨(R u93 Z1496 93),(R (R Z5248 u15 15) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2302 45),(R Z6625 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z276,Z3501,Z276,Z276⟩,⟨Z1107,(R Z4766 u8 8),Z1107,Z1107⟩,⟨Z1782,(R Z5403 u20 20),Z1782,Z1782⟩,⟨(R u113 Z2506 113),Z6979,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z475,Z3716,Z475,Z475⟩,⟨(R u120 Z1231 120),Z4912,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u98 Z1963 98),Z5939,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2731 u125 125),Z7625,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4010 u8 8),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1368,Z5089,Z1368,Z1368⟩,⟨Z2189,Z6258,Z2189,Z2189⟩,(R Z2942 u125 125)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3319,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z971,Z4362,Z971,Z971⟩,⟨(R u93 Z1530 93),(R (R Z5270 u15 15) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2330 45),Z6682,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z298,Z3555,Z298,Z298⟩,⟨Z1138,(R (R Z4788 u8 8) u20 20),Z1138,Z1138⟩,⟨Z1827,Z5476,Z1827,Z1827⟩,⟨(R u49 Z2529 49),(R Z7117 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z498,Z3764,Z498,Z498⟩,⟨(R u120 Z1247 120),(R Z4940 u20 20),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2032,Z6018,Z2032,Z2032⟩,⟨(R u120 Z2776 120),Z7702,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z611,Z4066,Z611,Z611⟩,⟨Z1406,Z5163,Z1406,Z1406⟩,⟨Z2224,Z6390,Z2224,Z2224⟩,(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 Z3062 60),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z719 u80 80),Z4163,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1442,(R (R Z5211 u15 15) u79 79),Z1442,Z1442⟩,⟨(R u60 Z2250 60),Z6482,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z184,Z3370,Z184,Z184⟩,⟨Z1027,Z4615,Z1027,Z1027⟩,⟨(R u16 Z1623 16),(R Z5316 u20 20),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2382,Z6835,Z2382,Z2382⟩⟩,⟨⟨Z386,Z3616,Z386,Z386⟩,⟨Z1172,(R Z4828 u8 8),Z1172,Z1172⟩,⟨(R u98 Z1858 98),Z5654,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2589 49),Z7334,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z536,Z3860,Z536,Z536⟩,⟨Z1324,(R Z5004 u103 103),Z1324,Z1324⟩,⟨(R u109 Z2110 109),Z6102,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2873 120),Z7797,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3183,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4215 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1474 29),(R (R Z5230 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2281,Z6586,Z2281,Z2281⟩⟩,⟨⟨(R u65 Z232 65),Z3455,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),(R Z4745 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 Z1754 98),(R Z5364 u20 20),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2484 u80 80),Z6903,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u1 Z420 1),Z3680,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1198,(R Z4861 u8 8),Z1198,Z1198⟩,⟨(R Z1946 u34 34),Z5736,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u120 Z2660 120),Z7539,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z565,(R Z3979 u8 8),Z565,Z565⟩,⟨Z1349,(R (R Z5064 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u98 Z2170 98),Z6178,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u120 Z2889 120),(R Z7848 u64 64),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 (R u120 Z3292 120) 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z932,(R Z4306 u20 20),Z932,Z932⟩,⟨(R u29 Z1502 29),(R (R Z5252 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2312 45),Z6634,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z285,Z3527,Z285,Z285⟩,⟨Z1114,(R (R (R Z4771 u8 8) u15 15) u79 79),Z1114,Z1114⟩,⟨Z1791,(R Z5435 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2511 113),(R Z7015 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z480,Z3733,Z480,Z480⟩,⟨Z1235,(R (R Z4923 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u98 Z1969 98),Z5966,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2753,Z7640,Z2753,Z2753⟩⟩,⟨⟨(R u16 Z582 16),(R Z4021 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1380,Z5097,Z1380,Z1380⟩,⟨Z2204,Z6278,Z2204,Z2204⟩,(R u60 Z2959 60)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3325,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z983,(R Z4390 u103 103),Z983,Z983⟩,⟨(R u93 Z1534 93),(R (R Z5278 u15 15) u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2334 45),Z6694,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3568,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1142,(R (R Z4794 u8 8) u20 20),Z1142,Z1142⟩,⟨Z1837,Z5512,Z1837,Z1837⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7177,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z502,Z3774,Z502,Z502⟩,⟨Z1278,(R Z4946 u20 20),Z1278,Z1278⟩,⟨(R (R Z2053 u8 8) u56 56),Z6034,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R (R Z2809 u56 56) u63 63),Z7715,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z616 u80 80),Z4095,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1410,Z5173,Z1410,Z1410⟩,⟨Z2233,Z6414,Z2233,Z2233⟩,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3038 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4126 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1416,(R (R (R Z5196 u15 15) u20 20) u79 79),Z1416,Z1416⟩,⟨Z2239,Z6434,Z2239,Z2239⟩⟩,⟨⟨Z172,Z3337,Z172,Z172⟩,⟨Z1016,Z4555,Z1016,Z1016⟩,⟨(R u29 Z1555 29),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2339 45),(R Z6730 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z332,Z3578,Z332,Z332⟩,⟨Z1147,(R Z4803 u8 8),Z1147,Z1147⟩,⟨(R u98 Z1847 98),(R Z5543 u103 103),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7230,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z507,Z3800,Z507,Z507⟩,⟨(R u93 Z1293 93),(R Z4958 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 Z2070 120),Z6058,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2817 120),Z7725,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u60 Z3073 60) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u16 Z790 16),(R (R (R Z4190 u15 15) u20 20) u79 79),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1451,(R (R Z5216 u15 15) u79 79),Z1451,Z1451⟩,⟨(R u60 Z2258 60),Z6502,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z189,Z3380,Z189,Z189⟩,⟨Z1032,Z4687,Z1032,Z1032⟩,⟨(R Z1653 u80 80),(R Z5322 u20 20),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6855 u64 64),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z398,Z3644,Z398,Z398⟩,⟨Z1181,(R Z4836 u8 8),Z1181,Z1181⟩,⟨Z1864,Z5711,Z1864,Z1864⟩,⟨(R u113 Z2604 113),Z7350,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z546,Z3873,Z546,Z546⟩,⟨Z1335,Z5022,Z1335,Z1335⟩,⟨(R Z2133 u97 97),Z6126,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u120 Z2878 120),(R Z7816 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3207 u125 125),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z906 u20 20),(R (R Z4234 u15 15) u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1486 93),(R (R Z5238 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2292 u124 124),(R Z6599 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z266,Z3489,Z266,Z266⟩,⟨(R u93 Z1082 93),(R Z4753 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5376 u20 20),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2491 49),Z6954,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z455,Z3691,Z455,Z455⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4877 u8 8) u103 103),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u98 Z1951 98),Z5774,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2678 u124 124),Z7544,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z570 16),(R Z3991 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1354,(R (R Z5071 u15 15) u79 79),Z1354,Z1354⟩,⟨(R u98 Z2176 98),Z6210,(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3300 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z959 u20 20),Z4319,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1507 29),(R (R (R Z5260 u15 15) u79 79) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),Z6658,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z290,Z3536,Z290,Z290⟩,⟨Z1120,(R (R (R (R Z4776 u8 8) u15 15) u79 79) u103 103),Z1120,Z1120⟩,⟨(R Z1815 u97 97),Z5459,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2519 113),Z7029,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z488,Z3756,Z488,Z488⟩,⟨(R u120 Z1240 120),(R (R Z4928 u15 15) u79 79),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1995,Z5994,Z1995,Z1995⟩,⟨(R u120 Z2763 120),Z7665,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z594,(R Z4042 u8 8),Z594,Z594⟩,⟨Z1391,Z5142,Z1391,Z1391⟩,⟨Z2214,Z6369,Z2214,Z2214⟩,Z2979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3044 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z682 16),Z4150,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u60 Z1423 60),(R (R (R (R Z5200 u15 15) u20 20) u79 79) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2243,Z6450,Z2243,Z2243⟩⟩,⟨⟨Z176,Z3353,Z176,Z176⟩,⟨Z1020,Z4583,Z1020,Z1020⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5293 u15 15) u79 79),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2359 109),Z6768,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3591,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1154,(R Z4813 u8 8),Z1154,Z1154⟩,⟨Z1851,Z5599,Z1851,Z1851⟩,⟨(R u49 Z2576 49),Z7245,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z511,Z3824,Z511,Z511⟩,⟨Z1309,Z4980,Z1309,Z1309⟩,⟨Z2074,Z6078,Z2074,Z2074⟩,⟨(R u127 Z2828 127),Z7770,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u60 Z3078 60) u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u16 (R (R Z799 u8 8) u15 15) 16),(R (R Z4199 u15 15) u79 79),(R u16 (R (R Z799 u8 8) u15 15) 16),(R u16 (R (R Z799 u8 8) u15 15) 16)⟩,⟨(R Z1461 u124 124),(R (R Z5223 u15 15) u79 79),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2269,Z6522,Z2269,Z2269⟩⟩,⟨⟨Z193,Z3417,Z193,Z193⟩,⟨Z1036,(R (R Z4735 u8 8) u20 20),Z1036,Z1036⟩,⟨(R Z1658 u80 80),(R Z5334 u20 20),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u16 Z2453 16),Z6863,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R Z403 u80 80),Z3651,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1191,(R Z4850 u8 8),Z1191,Z1191⟩,⟨(R u109 Z1905 109),Z5720,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z7395,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z558,Z3877,Z558,Z558⟩,⟨Z1342,(R (R (R Z5057 u15 15) u20 20) u79 79),Z1342,Z1342⟩,⟨(R Z2158 u34 34),Z6146,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u120 Z2882 120),Z7825,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3243 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z922,(R (R Z4247 u15 15) u79 79),Z922,Z922⟩,⟨(R u93 Z1491 93),(R (R Z5242 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2298 45),Z6614,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3496,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1095,(R Z4759 u8 8),Z1095,Z1095⟩,⟨Z1770,(R (R Z5391 u20 20) u103 103),Z1770,Z1770⟩,⟨(R u49 Z2495 49),Z6966,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z469,Z3712,Z469,Z469⟩,⟨Z1228,(R (R Z4904 u15 15) u79 79),Z1228,Z1228⟩,⟨Z1960,Z5855,Z1960,Z1960⟩,⟨(R u113 Z2714 113),Z7570,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z574,(R Z3999 u8 8),Z574,Z574⟩,⟨Z1358,(R Z5078 u20 20),Z1358,Z1358⟩,⟨(R u98 Z2180 98),Z6238,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u120 Z3310 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z968,(R Z4338 u103 103),Z968,Z968⟩,⟨(R u93 Z1527 93),(R (R Z5266 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2326 109),Z6674,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z295,Z3547,Z295,Z295⟩,⟨Z1131,(R (R (R Z4782 u8 8) u15 15) u79 79),Z1131,Z1131⟩,⟨Z1824,Z5467,Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z7087,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z495,Z3761,Z495,Z495⟩,⟨Z1244,(R (R Z4932 u15 15) u79 79),Z1244,Z1244⟩,⟨Z2001,Z6010,Z2001,Z2001⟩,⟨(R u120 Z2773 120),(R Z7684 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z605,(R (R Z4055 u15 15) u79 79),Z605,Z605⟩,⟨Z1400,Z5155,Z1400,Z1400⟩,⟨Z2220,Z6378,Z2220,Z2220⟩,Z2991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z3056 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z696,(R Z4158 u103 103),Z696,Z696⟩,⟨(R Z1434 u20 20),(R (R (R Z5206 u15 15) u20 20) u79 79),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2247,Z6470,Z2247,Z2247⟩⟩,⟨⟨Z180,Z3361,Z180,Z180⟩,⟨Z1024,Z4599,Z1024,Z1024⟩,⟨Z1606,(R (R Z5305 u15 15) u79 79),Z1606,Z1606⟩,⟨(R u109 Z2363 109),Z6821,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z382,Z3613,Z382,Z382⟩,⟨Z1160,(R Z4821 u8 8),Z1160,Z1160⟩,⟨(R u98 Z1855 98),Z5620,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u49 Z2586 49),Z7285,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z532,Z3854,Z532,Z532⟩,⟨Z1321,Z4992,Z1321,Z1321⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨(R u120 Z2869 120),(R Z7781 u64 64),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3180 u64 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4210 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1465 u124 124),(R (R (R Z5227 u15 15) u79 79) u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2275,Z6574,Z2275,Z2275⟩⟩,⟨⟨(R u65 Z221 65),Z3451,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1040,(R Z4741 u8 8),Z1040,Z1040⟩,⟨(R u98 Z1749 98),(R Z5353 u20 20),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2473,Z6896,Z2473,Z2473⟩⟩,⟨⟨(R u1 Z408 1),Z3674,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1195,(R Z4857 u8 8),Z1195,Z1195⟩,⟨Z1924,(R Z5727 u103 103),Z1924,Z1924⟩,⟨Z2628,Z7514,Z2628,Z2628⟩⟩,⟨⟨Z562,(R Z3974 u8 8),Z562,Z562⟩,⟨Z1346,(R (R Z5061 u15 15) u79 79),Z1346,Z1346⟩,⟨(R u98 Z2164 98),Z6162,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u120 Z2886 120),Z7840,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u127 (R Z3260 u125 125) 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z927,(R Z4274 u20 20),Z927,Z927⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5249 u15 15) u79 79),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2303 45),(R Z6626 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z277,Z3503,Z277,Z277⟩,⟨Z1108,(R (R (R (R Z4768 u8 8) u15 15) u20 20) u79 79),Z1108,Z1108⟩,⟨Z1787,(R Z5410 u20 20),Z1787,Z1787⟩,⟨(R u113 Z2507 113),(R Z6981 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z476,Z3718,Z476,Z476⟩,⟨Z1232,Z4916,Z1232,Z1232⟩,⟨Z1966,Z5954,Z1966,Z1966⟩,⟨Z2734,(R Z7629 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z578 16),(R Z4015 u8 8),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1369,Z5092,Z1369,Z1369⟩,⟨Z2197,Z6262,Z2197,Z2197⟩,Z2946⟩⟩,⟨⟨⟨Z139,Z3320,Z139,Z139⟩,⟨Z972,Z4382,Z972,Z972⟩,⟨(R u93 Z1531 93),(R (R Z5271 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z6683,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z299,Z3563,Z299,Z299⟩,⟨Z1139,(R (R Z4789 u8 8) u20 20),Z1139,Z1139⟩,⟨Z1828,(R Z5483 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2531 49),Z7125,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z499,Z3765,Z499,Z499⟩,⟨Z1254,(R Z4941 u20 20),Z1254,Z1254⟩,⟨Z2035,Z6022,Z2035,Z2035⟩,⟨Z2785,Z7709,Z2785,Z2785⟩⟩,⟨⟨(R Z612 u80 80),Z4070,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1407,(R Z5165 u103 103),Z1407,Z1407⟩,⟨Z2225,Z6394,Z2225,Z2225⟩,(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 Z3066 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z720 u80 80),Z4166,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1444,(R (R Z5212 u15 15) u79 79),Z1444,Z1444⟩,⟨(R u60 Z2252 60),Z6486,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z185,Z3372,Z185,Z185⟩,⟨Z1028,(R Z4627 u103 103),Z1028,Z1028⟩,⟨(R Z1628 u64 64),(R Z5317 u20 20),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2383 45),(R Z6838 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z389,Z3618,Z389,Z389⟩,⟨Z1175,(R Z4829 u8 8),Z1175,Z1175⟩,⟨(R u98 Z1859 98),Z5658,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2590 49),Z7335,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z537 u15 15),Z3861,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1327,Z5007,Z1327,Z1327⟩,⟨(R u109 Z2115 109),Z6106,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2874 120),Z7800,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3195,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z883,(R (R Z4219 u15 15) u79 79),Z883,Z883⟩,⟨(R u29 Z1477 29),(R (R Z5233 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2283,Z6590,Z2283,Z2283⟩⟩,⟨⟨Z244,Z3456,Z244,Z244⟩,⟨(R u29 Z1056 29),(R Z4746 u8 8),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u98 Z1755 98),(R Z5366 u20 20),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R Z2485 u80 80),Z6908,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z434 65),Z3682,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1199,(R Z4862 u8 8),Z1199,Z1199⟩,⟨(R Z1947 u34 34),Z5738,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u120 Z2661 120),Z7540,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u16 Z566 16),(R (R (R Z3982 u8 8) u15 15) u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1350,(R (R (R Z5065 u15 15) u79 79) u103 103),Z1350,Z1350⟩,⟨(R u98 Z2171 98),Z6182,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3293 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z933,Z4313,Z933,Z933⟩,⟨(R u29 Z1503 29),(R (R Z5253 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2313 109),Z6638,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z286,Z3528,Z286,Z286⟩,⟨Z1116,(R (R (R Z4772 u8 8) u15 15) u79 79),Z1116,Z1116⟩,⟨Z1800,Z5438,Z1800,Z1800⟩,⟨(R u113 Z2512 113),Z7019,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z481,Z3735,Z481,Z481⟩,⟨(R u120 Z1236 120),(R (R Z4924 u15 15) u79 79),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1974,Z5974,Z1974,Z1974⟩,⟨Z2754,Z7657,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z583 16),(R Z4023 u8 8),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1381,Z5103,Z1381,Z1381⟩,⟨Z2209,Z6350,Z2209,Z2209⟩,(R u60 Z2961 60)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3326,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z984,(R Z4438 u103 103),Z984,Z984⟩,⟨(R u93 Z1535 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),(R Z6698 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z3569,(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨Z1143,(R Z4799 u8 8),Z1143,Z1143⟩,⟨Z1838,Z5516,Z1838,Z1838⟩,⟨(R u113 Z2552 113),Z7207,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z503,Z3793,Z503,Z503⟩,⟨(R u93 Z1281 93),(R Z4947 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2055 u8 8) u56 56),Z6038,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R Z2810 u56 56),Z7716,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z617 u80 80),Z4114,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1411,Z5176,Z1411,Z1411⟩,⟨Z2235,Z6418,Z2235,Z2235⟩,(R u60 Z3003 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3041,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4130,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1417 60),(R (R (R Z5197 u15 15) u20 20) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2240,Z6438,Z2240,Z2240⟩⟩,⟨⟨Z173,Z3339,Z173,Z173⟩,⟨Z1017,(R Z4558 u103 103),Z1017,Z1017⟩,⟨(R u29 Z1564 29),(R (R (R Z5287 u15 15) u79 79) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z6748,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z347 u79 79),Z3581,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1148,(R Z4804 u8 8),Z1148,Z1148⟩,⟨(R u98 Z1848 98),Z5554,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2557 113),Z7235,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z508,Z3811,Z508,Z508⟩,⟨(R u93 Z1299 93),Z4959,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2071,Z6066,Z2071,Z2071⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7727,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R u60 Z3074 60) u64 64),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u16 Z793 16),(R (R (R Z4191 u15 15) u20 20) u79 79),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1453,(R (R Z5217 u15 15) u79 79),Z1453,Z1453⟩,⟨(R u60 Z2259 60),Z6510,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z190,Z3382,Z190,Z190⟩,⟨Z1033,Z4703,Z1033,Z1033⟩,⟨(R Z1655 u80 80),(R Z5328 u20 20),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6856,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z400 u80 80),Z3645,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1184,(R Z4839 u8 8),Z1184,Z1184⟩,⟨Z1869,(R Z5717 u103 103),Z1869,Z1869⟩,⟨(R u113 Z2605 113),(R Z7352 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z547,Z3874,Z547,Z547⟩,⟨Z1336,Z5036,Z1336,Z1336⟩,⟨Z2136,Z6134,Z2136,Z2136⟩,⟨(R u120 Z2879 120),Z7820,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z3208 u125 125),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z907 u20 20),(R (R Z4235 u15 15) u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1487 93),(R (R (R Z5239 u15 15) u79 79) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2293 u124 124),Z6602,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z267,Z3491,Z267,Z267⟩,⟨(R u93 Z1083 93),(R Z4755 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5377 u20 20),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2492 49),Z6956,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z459,Z3696,Z459,Z459⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z4884 u8 8),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1954,Z5800,Z1954,Z1954⟩,⟨(R u49 Z2682 49),(R Z7545 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z571 16),(R Z3994 u8 8),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1355,(R Z5073 u20 20),Z1355,Z1355⟩,⟨(R u98 Z2177 98),Z6214,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z2916⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u120 Z3304 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z960 u20 20),Z4322,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1508 29),(R (R Z5261 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z6662,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z291,Z3540,Z291,Z291⟩,⟨Z1121,(R (R (R Z4777 u8 8) u15 15) u79 79),Z1121,Z1121⟩,⟨(R (R Z1817 u97 97) u103 103),Z5464,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7030 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z489,Z3758,Z489,Z489⟩,⟨Z1241,(R (R (R Z4929 u15 15) u79 79) u103 103),Z1241,Z1241⟩,⟨Z1996,Z5998,Z1996,Z1996⟩,⟨(R u120 Z2764 120),Z7675,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z599,(R Z4043 u8 8),Z599,Z599⟩,⟨Z1394,Z5143,Z1394,Z1394⟩,⟨Z2217,Z6370,Z2217,Z2217⟩,Z2982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3049 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u16 Z684 16),Z4151,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u60 Z1426 60),(R (R (R Z5201 u15 15) u20 20) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2244,Z6458,Z2244,Z2244⟩⟩,⟨⟨Z177,Z3355,Z177,Z177⟩,⟨Z1021,(R Z4590 u103 103),Z1021,Z1021⟩,⟨(R u93 Z1590 93),(R (R Z5296 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),Z6775,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3594,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1155,(R Z4816 u8 8),Z1155,Z1155⟩,⟨Z1852,Z5601,Z1852,Z1852⟩,⟨(R u49 Z2577 49),(R Z7247 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z512,Z3825,Z512,Z512⟩,⟨Z1310,Z4981,Z1310,Z1310⟩,⟨(R u120 Z2075 120),Z6082,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u127 Z2831 127),Z7773,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 (R u29 Z3115 29) 45),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u16 (R (R Z802 u8 8) u15 15) 16),(R (R Z4202 u15 15) u79 79),(R u16 (R (R Z802 u8 8) u15 15) 16),(R u16 (R (R Z802 u8 8) u15 15) 16)⟩,⟨(R Z1462 u124 124),(R (R Z5224 u15 15) u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2270,(R Z6530 u64 64),Z2270,Z2270⟩⟩,⟨⟨Z194,Z3418,Z194,Z194⟩,⟨Z1037,(R Z4736 u8 8),Z1037,Z1037⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5335 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2456 u64 64),(R Z6873 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z404 u80 80),Z3656,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1192,(R (R Z4851 u8 8) u103 103),Z1192,Z1192⟩,⟨(R u109 Z1906 109),Z5723,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),Z7493,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z559 u79 79),Z3878,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1343,(R (R Z5058 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2159,Z6150,Z2159,Z2159⟩,⟨(R u120 Z2883 120),Z7830,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3245 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z923,(R Z4254 u20 20),Z923,Z923⟩,⟨(R u93 Z1493 93),(R (R Z5245 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),Z6618,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3498,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1096,(R (R Z4760 u8 8) u103 103),Z1096,Z1096⟩,⟨Z1771,(R (R Z5392 u20 20) u103 103),Z1771,Z1771⟩,⟨(R u49 Z2497 49),(R Z6970 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z471,Z3713,Z471,Z471⟩,⟨Z1229,Z4906,Z1229,Z1229⟩,⟨(R u98 Z1961 98),Z5907,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u113 Z2719 113),(R Z7577 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z575,(R Z4006 u8 8),Z575,Z575⟩,⟨Z1359,(R (R Z5080 u20 20) u103 103),Z1359,Z1359⟩,⟨(R u98 Z2182 98),Z6242,(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3317,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z969,(R Z4339 u103 103),Z969,Z969⟩,⟨(R u93 Z1528 93),(R (R Z5268 u15 15) u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6678,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z296,Z3550,Z296,Z296⟩,⟨Z1133,(R (R Z4784 u8 8) u20 20),Z1133,Z1133⟩,⟨Z1825,Z5468,Z1825,Z1825⟩,⟨(R u49 Z2526 49),Z7091,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z496,Z3762,Z496,Z496⟩,⟨(R u120 Z1245 120),(R (R Z4935 u15 15) u79 79),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2030,Z6014,Z2030,Z2030⟩,⟨(R u120 Z2774 120),(R Z7686 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z606,(R Z4058 u20 20),Z606,Z606⟩,⟨Z1401,Z5158,Z1401,Z1401⟩,⟨Z2222,Z6382,Z2222,Z2222⟩,Z2992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3060 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z715,(R Z4159 u103 103),Z715,Z715⟩,⟨Z1440,(R (R Z5208 u15 15) u79 79),Z1440,Z1440⟩,⟨(R u60 Z2248 60),Z6474,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z181,Z3363,Z181,Z181⟩,⟨Z1025,Z4602,Z1025,Z1025⟩,⟨(R u16 Z1614 16),(R Z5313 u20 20),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u109 Z2364 109),(R Z6828 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z383,Z3614,Z383,Z383⟩,⟨Z1165,(R Z4824 u8 8),Z1165,Z1165⟩,⟨(R u98 Z1856 98),Z5633,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2587 49),(R Z7291 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z533 u15 15),Z3858,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1322,Z4997,Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z6094,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2871 120),(R Z7786 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3181 u64 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4211 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1470 29),(R (R Z5228 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2277,Z6578,Z2277,Z2277⟩⟩,⟨⟨(R u65 Z226 65),Z3452,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1041,(R Z4742 u8 8),Z1041,Z1041⟩,⟨(R u98 Z1751 98),(R Z5358 u20 20),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2482,(R Z6900 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u1 Z414 1),Z3675,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1196,(R Z4859 u8 8),Z1196,Z1196⟩,⟨Z1940,Z5732,Z1940,Z1940⟩,⟨(R u60 Z2642 60),Z7517,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z563 u79 79),(R Z3975 u8 8),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1347,(R (R Z5062 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2165,(R Z6166 u64 64),Z2165,Z2165⟩,⟨(R u120 Z2887 120),Z7844,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 (R Z3261 u125 125) 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z929,(R (R Z4282 u20 20) u103 103),Z929,Z929⟩,⟨Z1500,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1500,Z1500⟩,⟨(R u45 Z2306 45),(R Z6627 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z282,Z3505,Z282,Z282⟩,⟨Z1111,(R (R (R Z4769 u8 8) u15 15) u79 79),Z1111,Z1111⟩,⟨Z1788,Z5418,Z1788,Z1788⟩,⟨(R u113 Z2508 113),Z6987,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z478,Z3721,Z478,Z478⟩,⟨Z1233,(R (R (R Z4921 u15 15) u20 20) u79 79),Z1233,Z1233⟩,⟨(R u98 Z1967 98),Z5958,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2742,Z7636,Z2742,Z2742⟩⟩,⟨⟨Z579,(R (R Z4018 u8 8) u103 103),Z579,Z579⟩,⟨Z1370,Z5093,Z1370,Z1370⟩,⟨Z2198,Z6270,Z2198,Z2198⟩,(R u60 Z2949 60)⟩⟩,⟨⟨⟨Z141,Z3321,Z141,Z141⟩,⟨Z979,Z4385,Z979,Z979⟩,⟨(R u93 Z1532 93),(R (R Z5272 u15 15) u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2332 45),(R Z6686 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z300,Z3564,Z300,Z300⟩,⟨Z1140,(R (R (R Z4791 u8 8) u20 20) u103 103),Z1140,Z1140⟩,⟨Z1835,Z5489,Z1835,Z1835⟩,⟨(R u113 Z2549 113),Z7165,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z500,Z3767,Z500,Z500⟩,⟨(R u29 Z1255 29),(R Z4942 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,(R Z6026 u64 64),Z2041,Z2041⟩,⟨Z2787,Z7712,Z2787,Z2787⟩⟩,⟨⟨(R Z613 u80 80),Z4074,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1408,(R Z5166 u103 103),Z1408,Z1408⟩,⟨Z2229,(R Z6398 u64 64),Z2229,Z2229⟩,(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 Z3067 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z721 u80 80),Z4167,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1445,(R (R Z5213 u15 15) u79 79),Z1445,Z1445⟩,⟨Z2253,(R Z6490 u64 64),Z2253,Z2253⟩⟩,⟨⟨Z186,Z3373,Z186,Z186⟩,⟨Z1029,(R Z4643 u103 103),Z1029,Z1029⟩,⟨Z1639,(R Z5318 u20 20),Z1639,Z1639⟩,⟨(R u45 Z2384 45),Z6848,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z391,Z3619,Z391,Z391⟩,⟨Z1177,(R (R Z4830 u8 8) u103 103),Z1177,Z1177⟩,⟨(R u98 Z1860 98),Z5675,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2591 49),Z7344,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z538 u15 15),Z3864,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1329,Z5014,Z1329,Z1329⟩,⟨(R u109 Z2116 109),Z6114,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2875 120),(R Z7807 u64 64),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3197,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z901,(R (R (R Z4223 u15 15) u79 79) u103 103),Z901,Z901⟩,⟨(R u29 Z1483 29),(R (R Z5235 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2286,Z6594,Z2286,Z2286⟩⟩,⟨⟨Z247,Z3458,Z247,Z247⟩,⟨(R u93 Z1070 93),(R Z4749 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1756 98),(R Z5368 u20 20),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R Z2486 u80 80),Z6914,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z440 65),Z3684,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1200,(R Z4866 u8 8),Z1200,Z1200⟩,⟨Z1948,Z5745,Z1948,Z1948⟩,⟨(R u120 Z2666 120),Z7541,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z567,(R (R (R Z3983 u8 8) u15 15) u79 79),Z567,Z567⟩,⟨Z1351,(R (R Z5066 u15 15) u79 79),Z1351,Z1351⟩,⟨(R u98 Z2173 98),Z6186,(R u98 Z2173 98),(R u98 Z2173 98)⟩,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3294 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z934,Z4314,Z934,Z934⟩,⟨(R u29 Z1504 29),(R (R Z5256 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2314 109),(R Z6649 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z287,Z3530,Z287,Z287⟩,⟨Z1117,(R (R (R Z4773 u8 8) u15 15) u79 79),Z1117,Z1117⟩,⟨(R (R Z1812 u97 97) u103 103),Z5441,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2514 113),(R Z7021 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z483,Z3737,Z483,Z483⟩,⟨(R u120 Z1237 120),(R (R Z4925 u15 15) u79 79),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1983,Z5978,Z1983,Z1983⟩,⟨(R Z2757 u56 56),Z7658,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4025 u8 8),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1382,Z5116,Z1382,Z1382⟩,⟨Z2210,Z6354,Z2210,Z2210⟩,(R u60 Z2962 60)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3328,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z985,(R Z4439 u103 103),Z985,Z985⟩,⟨(R u93 Z1536 93),(R (R Z5280 u15 15) u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2336 45),Z6714,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z323 u8 8),Z3570,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1144,(R Z4800 u8 8),Z1144,Z1144⟩,⟨(R Z1840 u34 34),Z5522,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2553 113),Z7212,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z504,Z3794,Z504,Z504⟩,⟨(R u93 Z1286 93),Z4955,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6046,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z7717 u64 64),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨Z618,Z4115,Z618,Z618⟩,⟨Z1412,(R (R (R Z5193 u15 15) u20 20) u79 79),Z1412,Z1412⟩,⟨Z2236,Z6422,Z2236,Z2236⟩,(R u60 Z3008 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37850 ok37850)
