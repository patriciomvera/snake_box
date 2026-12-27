import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s36613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 9002947938064399990804) (lf 57349)) (node (lf 97318390243469) (lf 1135019267223158860) (lf 8707908152260916215888) (lf 97318390243469)) (node (lf 48933703852101) (lf 819750797209681966) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927719) (lf 1130533261190987832) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 3244399) (lf 9076689887159191650340) (lf 13624254603)) (node (lf 12282405043) (lf 900815592649981998) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 9298167918430513791028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946281) (lf 747675606019325960) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801187861) (lf 13087408240) (lf 8781532981377116962864) (lf 46732801187861)) (node (lf 4362543157) (lf 6715389547731715719196) (lf 4362543157) (lf 4362543157)) (node (lf 119311441748119) (lf 109958679658568) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852597337) (lf 1071964470836232200) (lf 7852597337) (lf 7852597337))) (node (node (lf 303139) (lf 98966985932852) (lf 1153055657374416952) (lf 303139)) (node (lf 17114341567) (lf 7895990184446622285868) (lf 17114341567) (lf 17114341567)) (node (lf 8523620447) (lf 1130512367651176462) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 1153035863212032012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3342663) (lf 7969786155846221561878) (lf 1597579)) (node (lf 61027123601455) (lf 117655261069379) (lf 9076861052532334362712) (lf 61027123601455)) (node (lf 128107668906183) (lf 918829989012013102) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274569) (lf 1130531063107223622) (lf 7047274569) (lf 7047274569))) (node (node (lf 112711552868493) (lf 3219847) (lf 1153052357497307172) (lf 112711552868493)) (node (lf 93089501971846011145191444) (lf 1135006071808557108) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 9371846809433940754486) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 1071938082556772360) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237139) (lf 878307490923020316) (lf 9002947953457562779696) (lf 1237139)) (node (lf 516147) (lf 7895990175650529263644) (lf 516147) (lf 516147)) (node (lf 5973401685) (lf 1008918474234003532) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 1098992666072973320) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 963870386754863158) (lf 1153035866970128452) (lf 125906229502117)) (node (lf 141300197695665) (lf 819749695819005996) (lf 141300197695665) (lf 141300197695665)) (node (lf 843877) (lf 1130531059885998102) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 7305649321597894688782) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 1153051257046138902) (lf 13221601413)) (node (lf 131403384971407) (lf 138551552344176) (lf 1153052362329145452) (lf 131403384971407)) (node (lf 1925323) (lf 1144009971320356910) (lf 1925323) (lf 1925323)) (node (lf 68727060930637) (lf 1130538760896692312) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 148437156880390) (lf 85771571191836) (lf 7969876236634862157862) (lf 148437156880390)) (node (lf 31339772796967) (lf 105562780860480) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912724066449) (lf 1135007169977909302) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329169461) (lf 1098968476816801800) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416376981) (lf 1144000075715338268) (lf 1153055656837546032) (lf 12416376981)) (node (lf 1126004373065187498) (lf 7896026204447548293148) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761883) (lf 9371954913417183887446) (lf 761883) (lf 761883)) (node (lf 9335178535360133824700) (lf 140753326931976) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15637733541) (lf 105558753960000) (lf 1153052359644790852) (lf 15637733541)) (node (lf 46734412161093) (lf 9371846803936382615596) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 1130537657895387172) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 8707745986390446866446) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134610055) (lf 3490145) (lf 9076590807967389319204) (lf 10134610055)) (node (lf 1369155862660497452) (lf 1144000076923781148) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 130305886871749) (lf 900818887158333492) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1130538762373087342) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559503) (lf 107215269789760) (lf 1153040263003439142) (lf 114910844559503)) (node (lf 100617327796375) (lf 123154966773844) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974708232082422267924) (lf 105560633147456) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140204310421687) (lf 1062946276330831880) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 121506572181645) (lf 1135014320024813612) (lf 8707800052675719594040) (lf 121506572181645)) (node (lf 12685058221) (lf 918820091528314908) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 138003205521416) (lf 8389402717) (lf 8389402717)) (node (lf 141304358772929) (lf 7231952416195958210572) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 11611234443) (lf 1008916280780783688) (lf 8707908146763358076998) (lf 11611234443)) (node (lf 14430052551) (lf 9371954890327439704108) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 1130511270421233712) (lf 15906709733) (lf 15906709733)) (node (lf 3375413) (lf 1153051256509267982) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 9076861015148939018260) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 117653516222531) (lf 1153049061915164752) (lf 130303739076749)) (node (lf 48933166948361) (lf 864786791604420654) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 140754334187576) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 3408241) (lf 8707800041680603316260) (lf 42334217805837)) (node (lf 16308953267) (lf 1008901983707070510) (lf 16308953267) (lf 16308953267)) (node (lf 16040730823) (lf 9372080995515052818484) (lf 16040730823) (lf 16040730823)) (node (lf 62129856913457) (lf 972855590743293960) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12147925139) (lf 139648916652158) (lf 7674737344151785357360) (lf 12147925139)) (node (lf 12416639157) (lf 774704903452196892) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 963880278936961096) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338862825560) (lf 936857579513495560) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1400995) (lf 1008905283517022260) (lf 8560181070686570725444) (lf 1400995)) (node (lf 1564847) (lf 9371729710346070769708) (lf 1564847) (lf 1564847)) (node (lf 6510338129) (lf 1130537656418992142) (lf 6510338129) (lf 6510338129)) (node (lf 3260681) (lf 9076842996352382992396) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3391821) (lf 9002839852772854530070) (lf 1089541)) (node (lf 34637770711055) (lf 1144031966183538774) (lf 1153052360986968152) (lf 34637770711055)) (node (lf 128107668971721) (lf 1008901980485746734) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241481) (lf 1130538759688732742) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552966797) (lf 3441021) (lf 7231916401692590342182) (lf 112711552966797)) (node (lf 101716973625493) (lf 918834389206007862) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192777) (lf 9298077847537477845046) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662515) (lf 936831191234035720) (lf 16443662515) (lf 16443662515))) (node (node (lf 1499287) (lf 89620667334684) (lf 8781623053369664536624) (lf 1499287)) (node (lf 417819) (lf 9371729701549977747484) (lf 417819) (lf 417819)) (node (lf 53332287332425) (lf 1144026463994773580) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050138345532) (lf 1062968266563715080) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10846928735012479320070) (lf 1008906378532118582) (lf 9002983993249698086980) (lf 10846928735012479320070)) (node (lf 1153027620231151792) (lf 9371765739143089799212) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 843843) (lf 140747555692566) (lf 843843) (lf 843843)) (node (lf 3178785) (lf 7231871352502177021966) (lf 3178785) (lf 3178785)))) (node (node (node (lf 882795696851353733) (lf 3490135) (lf 7305658340891777351716) (lf 882795696851353733)) (node (lf 7010555477762724118670) (lf 774704907478728732) (lf 1153055660998295662) (lf 7010555477762724118670)) (node (lf 59928551710789) (lf 7896026217641687826484) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 1130534363923857512) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731956871) (lf 107213927612460) (lf 1153029267886997542) (lf 9731956871)) (node (lf 65424767508503) (lf 963880281084444744) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 7896107289032050409536) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980596) (lf 891803990382395400) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12349259924) (lf 864785697394393132) (lf 7969876246530466807864) (lf 12349259924)) (node (lf 4362575901) (lf 9371765730346996776988) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 1135030259722092640) (lf 680011) (lf 680011)) (node (lf 14093884496544902398014) (lf 140753863868424) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416589989) (lf 105564055928896) (lf 8560226107782356140102) (lf 12416589989)) (node (lf 97926681115943859833552900) (lf 9298077842039919706156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 1130504672680280102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375405) (lf 7969885230639977381902) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 1153022670682914852) (lf 13355901063)) (node (lf 106114751783085) (lf 864785696119324716) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323589) (lf 918833287546896436) (lf 130306155323589) (lf 130306155323589)) (node (lf 110621361578709332567834670) (lf 140754334695542) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 936845489248256140) (lf 112159850332227) (lf 9076870032243798425638) (lf 936845489248256140)) (node (lf 135802505322663) (lf 1008923973939626070) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254343) (lf 963875880890449984) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050111280365782) (lf 140749299908616) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 120958896808076) (lf 864786790463569966) (lf 1153035866164822072) (lf 120958896808076)) (node (lf 16980091053) (lf 85769423847452) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 138005084798984) (lf 6241820701) (lf 6241820701)) (node (lf 1157564759124213952) (lf 9076626823570268815372) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1417261) (lf 1135017068199903304) (lf 9003074066341757288518) (lf 1417261)) (node (lf 8486466154191170060422) (lf 6715425586424339398702) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 1130531061630828592) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 6493992585651732906004) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1153056754470141972) (lf 1335429)) (node (lf 8707709976289488486540) (lf 7516880963) (lf 1153051260938453072) (lf 8707709976289488486540)) (node (lf 57729796874249) (lf 9298023799943902789678) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 1130531062973005892) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787531) (lf 3359091) (lf 1153035864822644772) (lf 112709673787531)) (node (lf 64325255864371) (lf 819754097892048948) (lf 64325255864371) (lf 64325255864371)) (node (lf 13624729743) (lf 7896071254737473241142) (lf 13624729743) (lf 13624729743)) (node (lf 62129722499121) (lf 1107963581577674760) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12147925125) (lf 783715955829489692) (lf 8781541988576371720240) (lf 12147925125)) (node (lf 12953526453) (lf 9297933718055750565916) (lf 12953526453) (lf 12953526453)) (node (lf 1108004270019068102) (lf 9371954905720602493000) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1693417238545760312) (lf 1071965570347876360) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10773348923200854310916) (lf 1135014320561684532) (lf 9076689904751377694788) (lf 10773348923200854310916)) (node (lf 4362592313) (lf 810742496564248620) (lf 4362592313) (lf 4362592313)) (node (lf 141302345474265) (lf 1130531059751780372) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195149) (lf 9076897039547911536652) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3539277) (lf 7674737329858134196246) (lf 4630585349)) (node (lf 91277957880799342247591950) (lf 1135030262339436640) (lf 8781713156148537688168) (lf 91277957880799342247591950)) (node (lf 1044953874296258756) (lf 8265105211006091182126) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 109412288176133265261412394) (lf 1130534362313244752) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7527046286980976582794) (lf 3359103) (lf 9002803832771928522790) (lf 7527046286980976582794)) (node (lf 134702322458773) (lf 100065222721590) (lf 134702322458773) (lf 134702322458773)) (node (lf 1513271053890756680) (lf 1144014369366638646) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2007157) (lf 792723697592205320) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 1008895937198424092) (lf 8707908134668730171440) (lf 14429905047)) (node (lf 1548459) (lf 810733700471226396) (lf 1548459) (lf 1548459)) (node (lf 123709622509769) (lf 123152819290196) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224719037) (lf 1062977062656868360) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282355879) (lf 1135007169977540662) (lf 8781695121958818873412) (lf 12282355879)) (node (lf 581699) (lf 7896071249239915102252) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 1130504672546062372) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 1153012773601722382) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 7231916400593078714404) (lf 2617319431)) (node (lf 8781505959783715618958) (lf 864776900026302492) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551661581) (lf 7379562419573154644020) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 1130534364192292972) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171595) (lf 98966986424372) (lf 8781541983078813581350) (lf 1171595)) (node (lf 93694038668630720082395158) (lf 1144024266179592264) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 46734814781461) (lf 9371846814931498893376) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908639412) (lf 1071947978161569800) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 237595) (lf 918841537910636588) (lf 1153029269094957112) (lf 237595)) (node (lf 8389107765) (lf 8265006121918684200988) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 137998775795720) (lf 2056413) (lf 2056413)) (node (lf 141304358953151) (lf 7305649320498383061004) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 101166882275492) (lf 1144019869408149568) (lf 9076734941847163109446) (lf 101166882275492)) (node (lf 1026930679425286276) (lf 1135001672419541036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 1130522264866586662) (lf 7047258181) (lf 7047258181)) (node (lf 3522861) (lf 7969930266636251168782) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1188989884648439812) (lf 3178857) (lf 8707745998485074772004) (lf 1188989884648439812)) (node (lf 106114751783057) (lf 963864887921655852) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306960629957) (lf 1008905279020630068) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718443) (lf 891789696731021320) (lf 17114718443) (lf 17114718443))) (node (node (lf 1543675923) (lf 117658684096598) (lf 9002839867066505691184) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 123154966904928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 9298167925027583557696) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050110474928310) (lf 1044936275599491080) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1556630) (lf 1008901980485607470) (lf 1153049060304551992) (lf 1556630)) (node (lf 4362592303) (lf 9371909845535072895004) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 1130504670935449612) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 8707754992490189996044) (lf 3162371) (lf 3162371))) (node (node (lf 59926672416805) (lf 1144024264971190339) (lf 1153055658313941062) (lf 59926672416805)) (node (lf 57729259987013) (lf 7896017207143898185774) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 1130538758212337712) (lf 16443547813) (lf 16443547813)) (node (lf 3309881) (lf 7674674278363839266836) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 7305658333195195957270) (lf 1335431)) (node (lf 26941189349415) (lf 139648916504660) (lf 1153056758496673872) (lf 26941189349415)) (node (lf 119310502125765) (lf 8265042160611307880494) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 1130538759554515012) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 3449251) (lf 9076843009546522525732) (lf 95117487743109)) (node (lf 64325255864357) (lf 98965710864436) (lf 64325255864357) (lf 64325255864357)) (node (lf 114362766901390) (lf 900819986669961270) (lf 114362766901390) (lf 114362766901390)) (node (lf 13577312605488510795824) (lf 882786895388639240) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1252030384766599174) (lf 819744752848519196) (lf 7969930285327948841008) (lf 1252030384766599174)) (node (lf 516157) (lf 7084333436405832597532) (lf 516157) (lf 516157)) (node (lf 1108003719927611542) (lf 1008918473160163404) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072827) (lf 972891874627551240) (lf 2072827) (lf 2072827))) (node (node (lf 12148056197) (lf 900819985864613942) (lf 8707800059272789360708) (lf 12148056197)) (node (lf 141300197744825) (lf 9297969755648862617644) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709823844560) (lf 1130500273559961622) (lf 123709823844560) (lf 123709823844560)) (node (lf 3277077) (lf 1153003977508569102) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 1153035863883120662) (lf 4630683653)) (node (lf 131403519221927) (lf 1144037459110920259) (lf 9076897090125446414440) (lf 131403519221927)) (node (lf 7181279307) (lf 1008901981559586862) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 1130531064315183192) (lf 16040943787) (lf 16040943787))) (node (node (lf 1215997189164187654) (lf 3473791) (lf 9002839861568947552294) (lf 1215997189164187654)) (node (lf 9002839869819446395028) (lf 918839886764146752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 9371909859828724056118) (lf 15101206729) (lf 15101206729)) (node (lf 8389566549) (lf 936838887815544840) (lf 8389566549) (lf 8389566549))) (node (node (lf 12282159239) (lf 85769423708188) (lf 1153051258790969392) (lf 12282159239)) (node (lf 2056383) (lf 9297969746852769595420) (lf 2056383) (lf 2056383)) (node (lf 123159866687688) (lf 139646433362004) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445872513900345131228) (lf 140753058463752) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100617059360903) (lf 900825483422752832) (lf 9003074065242245660740) (lf 100617059360903)) (node (lf 1630403) (lf 9371810775139363586092) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1130522264732368932) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 9076626824669780443150) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 8560081973902582349860) (lf 4764852231)) (node (lf 62125695688749) (lf 963856091828633628) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114947084) (lf 8265006135112823734324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 1130538762238869612) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222791) (lf 100065222352950) (lf 8560226090190170095654) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 112159850627148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 918839884616663104) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 891809487940616200) (lf 8523800631) (lf 8523800631))) (node (node (lf 6241361933) (lf 94568939651116) (lf 9076689898154307928120) (lf 6241361933)) (node (lf 12953559221) (lf 8265042150715703230492) (lf 12953559221) (lf 12953559221)) (node (lf 137453719142602) (lf 138001057775624) (lf 137453719142602) (lf 137453719142602)) (node (lf 1153061709118554302) (lf 7305703363693911605260) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 127555698294948) (lf 109956800512067) (lf 8781623065464292442182) (lf 127555698294948)) (node (lf 12027664485213765386246) (lf 9298122878036193493036) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693605) (lf 1130537658029604902) (lf 7315693605) (lf 7315693605)) (node (lf 3178801) (lf 8781623034677966864398) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1006739467) (lf 3359083) (lf 7969885242734605287460) (lf 1006739467)) (node (lf 12953460881) (lf 1144008873016803372) (lf 12953460881) (lf 12953460881)) (node (lf 8117504253868195217548) (lf 963869283820683316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773452463) (lf 1098955282677071880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 123154966773827) (lf 7674728336952530599984) (lf 14161207443)) (node (lf 1515577) (lf 139647641436272) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 9372081002112122585152) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913337) (lf 936856480001851400) (lf 7986913337) (lf 7986913337))) (node (node (lf 19327877148) (lf 1135002774548742190) (lf 9003083065844430651448) (lf 19327877148)) (node (lf 8523341871) (lf 1144000075715706908) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 1130537656284774412) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 8707800028486463782924) (lf 3350935) (lf 3350935))) (node (node (lf 90673421238059478307651596) (lf 1008918473160097859) (lf 8781623070961850581072) (lf 90673421238059478307651596)) (node (lf 44535120453641) (lf 7084369475098456277038) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 1130512370469748792) (lf 7986815079) (lf 7986815079)) (node (lf 3506491) (lf 8707754996888236507156) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 8707836061681529323540) (lf 90117)) (node (lf 130304007577765) (lf 1135019264605519939) (lf 8781695128555888640080) (lf 130304007577765)) (node (lf 57729796874309) (lf 9297978763947629002798) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 1130534360702631992) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 3285391) (lf 1153030367264423972) (lf 11476787339)) (node (lf 12148170899) (lf 918829991159496750) (lf 12148170899) (lf 12148170899)) (node (lf 14027415751) (lf 9371954894725486215220) (lf 14027415751) (lf 14027415751)) (node (lf 62129856946257) (lf 792711602964119560) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182981059645083369476) (lf 138549405024380) (lf 9002893910262034235440) (lf 10182981059645083369476)) (node (lf 1405158271937331252) (lf 7084324429206577840156) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804250415303) (lf 1135017065582329928) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852597305) (lf 1098986069003108360) (lf 7852597305) (lf 7852597305))) (node (node (lf 319523) (lf 98961684193332) (lf 1153056756886061112) (lf 319523)) (node (lf 12819292335) (lf 8264925065921484406828) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 1130517865209397262) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 8707836057283482812428) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3408201) (lf 9076590800270807924758) (lf 1335443)) (node (lf 61026184060943) (lf 1135024762163740739) (lf 1153051261475323992) (lf 61026184060943)) (node (lf 119311039013061) (lf 9298077843139431333934) (lf 119311039013061) (lf 119311039013061)) (node (lf 7584161865) (lf 1130533262130511942) (lf 7584161865) (lf 7584161865))) (node (node (lf 95118293049477) (lf 3375485) (lf 1153055656032239652) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 1144013271063314484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395977) (lf 918834385179476022) (lf 53331750395977) (lf 53331750395977)) (node (lf 111830139851395719213236274) (lf 747680004065902600) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12282159251) (lf 900805692213452828) (lf 9076734929752535203888) (lf 12282159251)) (node (lf 516139) (lf 8264925057125391384604) (lf 516139) (lf 516139)) (node (lf 53332287348809) (lf 9298167931624653324364) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347548) (lf 1107999865461932040) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412526040113556504708) (lf 963870381587324982) (lf 8560262135479863541828) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 7896026213243641315372) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 876645) (lf 1130534358420930582) (lf 876645) (lf 876645)) (node (lf 3440925) (lf 7674584203072756809742) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 1153055655092715542) (lf 11074183301)) (node (lf 105015105872015) (lf 139646433361987) (lf 9076897092324469669996) (lf 105015105872015)) (node (lf 1663115) (lf 7084369478396991160372) (lf 1663115) (lf 1663115)) (node (lf 68727060930605) (lf 140751984877656) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956875) (lf 107212853870620) (lf 8707745999584586399782) (lf 9731956875)) (node (lf 31339772796951) (lf 1135012668878323776) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709085556881) (lf 1144014369366868022) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664576181) (lf 140748494503944) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14563860629) (lf 783720904101576748) (lf 1153056756349190192) (lf 14563860629)) (node (lf 1548349) (lf 8264961085922410414108) (lf 1548349) (lf 1548349)) (node (lf 778323) (lf 1135024762163953750) (lf 778323) (lf 778323)) (node (lf 2089087) (lf 1099009158747635720) (lf 2089087) (lf 2089087))) (node (node (lf 12416589991) (lf 963875879145463872) (lf 1153055658179723332) (lf 12416589991)) (node (lf 42336097181701) (lf 918828887621337132) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925283) (lf 1130538757407031332) (lf 1925283) (lf 1925283)) (node (lf 3260711) (lf 8781532962685419290638) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 1153018272636338212) (lf 11208351879)) (node (lf 1369155863667154990) (lf 783720902826508332) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 112713566560397) (lf 8265042163909842763828) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929839) (lf 140754334629998) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 114910844559501) (lf 109960827043907) (lf 8781713119864653971494) (lf 114910844559501)) (node (lf 135801968418983) (lf 9664594004) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726246480931749908) (lf 1135012667535818816) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310323415) (lf 1071953475719790600) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 103364630315148) (lf 1144008874291871788) (lf 8781587028970692018232) (lf 103364630315148)) (node (lf 12685058205) (lf 7896125283639350624284) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 138004279394312) (lf 6510321693) (lf 6510321693)) (node (lf 141304224555201) (lf 7674674273965792755724) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15772000427) (lf 109962102440008) (lf 9003056051943247773766) (lf 15772000427)) (node (lf 127008023060679) (lf 1135001672419770412) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 1130512369932877872) (lf 16443580645) (lf 16443580645)) (node (lf 3391797) (lf 1153052356020912142) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 9003083046053221351444) (lf 1106053)) (node (lf 6936768500368374268044) (lf 117660831105108) (lf 8781713142954398154832) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 7896071250339426730030) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 1130512371275055172) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652997285959254020) (lf 3457393) (lf 8781587017975575740452) (lf 9887652997285959254020)) (node (lf 8929043885775664726162) (lf 95667176210478) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027382927) (lf 7379562420672666271798) (lf 14027382927) (lf 14027382927)) (node (lf 62129856716849) (lf 1062927584632881160) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339626131) (lf 139647641436227) (lf 7969885249331675054128) (lf 99516339626131)) (node (lf 12953526455) (lf 7895981168451274506268) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 9371909869724328706120) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693418338862825528) (lf 972886377069330440) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1466531) (lf 1008905279020490804) (lf 8707755023276515573828) (lf 1466531)) (node (lf 17114325167) (lf 7084360466799689891884) (lf 17114325167) (lf 17114325167)) (node (lf 6510288977) (lf 140754333843470) (lf 6510288977) (lf 6510288977)) (node (lf 3293449) (lf 8781713105571002810380) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3440973) (lf 7305793441184017317910) (lf 872488965)) (node (lf 61026049777679) (lf 123156241973344) (lf 9076897081329353392216) (lf 61026049777679)) (node (lf 8560262142083443769540) (lf 95665028497454) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541542600) (lf 140754334302278) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 6346382602072256233604) (lf 3473789) (lf 7305703377987562766374) (lf 6346382602072256233604)) (node (lf 134702591025317) (lf 100065222492214) (lf 134702591025317) (lf 134702591025317)) (node (lf 1513262256791060552) (lf 963870381587464246) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577880275) (lf 1044917583901540360) (lf 16577880275) (lf 16577880275))) (node (node (lf 1761431) (lf 85767544659996) (lf 9002983982254581809200) (lf 1761431)) (node (lf 94905178124558540946620442) (lf 6715425576528734748700) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288981) (lf 9372081008709192351820) (lf 6510288981) (lf 6510288981)) (node (lf 114852565098911132447113276) (lf 1071975465952673800) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10847144907794593103878) (lf 1008913531129298998) (lf 9076770969544670511172) (lf 10847144907794593103878)) (node (lf 1153027620231119024) (lf 7379562415175108132908) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 106994141370981130044981282) (lf 140754333909014) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211553) (lf 7305658328797149446158) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1105927) (lf 3539287) (lf 7674593222366639472676) (lf 1105927)) (node (lf 8781505959783715651750) (lf 783712106733486108) (lf 1153056760509939822) (lf 8781505959783715651750)) (node (lf 59928820162629) (lf 8264961099116549947444) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 1130537662458789992) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745239183) (lf 95668451541038) (lf 7674737338654227218470) (lf 11745239183)) (node (lf 30239992635415) (lf 1008916277358231624) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309215443) (lf 8265042170506912530496) (lf 16309215443) (lf 16309215443)) (node (lf 138554908754100) (lf 936839987327189000) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 14496743572) (lf 864785690951942188) (lf 8707746009480191049784) (lf 14496743572)) (node (lf 8389140541) (lf 7379562406379015110684) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 1144037459111051360) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544365527102) (lf 140753998102536) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15637815461) (lf 105560633008192) (lf 8707800060372300988486) (lf 15637815461)) (node (lf 1026932878649893058) (lf 9371864818334892130348) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 8707754993589701623822) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13356032135) (lf 3228003) (lf 7305793448880598712356) (lf 13356032135)) (node (lf 97318524526737) (lf 900814493138354220) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724033677) (lf 9298077846437966217268) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143666995246) (lf 792710503452475400) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 114361021636750) (lf 10939924564) (lf 1153052357631524902) (lf 114361021636750)) (node (lf 135801968320663) (lf 117657408766038) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 9298122889031309770816) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050111280365750) (lf 882806686598234120) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 990895282651824268) (lf 900815587818102830) (lf 8707836081472738623544) (lf 990895282651824268)) (node (lf 16980091037) (lf 1144000075715477532) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 138005219033096) (lf 8389369933) (lf 8389369933)) (node (lf 1157564759124213952) (lf 7969876222341210996748) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 26941055131685) (lf 1135017065582231619) (lf 9076861042636729712710) (lf 26941055131685)) (node (lf 1646665) (lf 7084360467899201519662) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1130533260654116912) (lf 15906676933) (lf 15906676933)) (node (lf 3408183) (lf 7674584206371291693076) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 6493992586751244533782) (lf 1597573)) (node (lf 8707709974640019669132) (lf 138549404860500) (lf 9003083079038570184784) (lf 8707709974640019669132)) (node (lf 57730333745161) (lf 9371810776238875213870) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 1130533261996294212) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 3252619) (lf 8707836070477622345764) (lf 95118293049483)) (node (lf 29140480991253) (lf 864790094165835828) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040681615) (lf 8265006136212335362102) (lf 16040681615) (lf 16040681615)) (node (lf 62129454063665) (lf 140747017928712) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626117) (lf 783712101566103580) (lf 9002902917461288992816) (lf 99516339626117)) (node (lf 12953526453) (lf 9371720694350722990108) (lf 12953526453) (lf 12953526453)) (node (lf 972895731106496662) (lf 1135017065582559304) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1024123) (lf 1098987168514752520) (lf 1024123) (lf 1024123))) (node (node (lf 10773348927598900822020) (lf 864791194952532022) (lf 1153030369411907652) (lf 10773348927598900822020)) (node (lf 4362543153) (lf 7896017206044386557996) (lf 4362543153) (lf 4362543153)) (node (lf 141302345474257) (lf 1130534358286712852) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162383) (lf 6124994650483552600078) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 1153030366324899862) (lf 2483134469)) (node (lf 91277957943850287122169870) (lf 1135030259721961539) (lf 9003074085033454960744) (lf 91277957943850287122169870)) (node (lf 1044953874766045382) (lf 963865985285799982) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040960235) (lf 1130537660848177232) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 9076590809066900946982) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 1135007171320184886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 8265105215404137693238) (lf 14027432137) (lf 14027432137)) (node (lf 8389566579) (lf 828752495148040200) (lf 8389566579) (lf 8389566579))) (node (node (lf 12282159251) (lf 1008892084880957468) (lf 8781695110963702595632) (lf 12282159251)) (node (lf 2056381) (lf 7896017197248293535772) (lf 2056381) (lf 2056381)) (node (lf 15101272279) (lf 1135030259721961556) (lf 15101272279) (lf 15101272279)) (node (lf 141304224653533) (lf 1071984262045827080) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15503581351) (lf 1144014371850010678) (lf 9076843027138708570180) (lf 15503581351)) (node (lf 614467) (lf 8265006130714777223212) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1130511269615927332) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 7231916388498450808846) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 7305703376888051138596) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 900805697045331996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 7527136372163099492404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 1130537662727225452) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745222795) (lf 98965710725172) (lf 9076689888258703278118) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 112159850397772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327403610181) (lf 918839882737614912) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 1098969576328445960) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 1008900885470511148) (lf 7674737348549831868472) (lf 1286173)) (node (lf 4094009373) (lf 864776897878818844) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 137999715434504) (lf 1728715) (lf 1728715)) (node (lf 141304358887615) (lf 7674584201973245181964) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127555161342116) (lf 1144019866924638272) (lf 1153035867104346182) (lf 127555161342116)) (node (lf 1026932878448541828) (lf 1144008871808499756) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 1130531060959739942) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 8560226076996030562318) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188989884648439812) (lf 3211625) (lf 8781532974780047196196) (lf 1188989884648439812)) (node (lf 12953460909) (lf 1008900884195442732) (lf 12953460909) (lf 12953460909)) (node (lf 121509793800333) (lf 98963563380788) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773485231) (lf 936825693675814920) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 117657408553027) (lf 9076626843361478115376) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1135030261064368224) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 9371954901322555981888) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9372058511608756486326) (lf 1107986671322202120) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1556622) (lf 1008913530592428078) (lf 9003074058645175894072) (lf 1556622)) (node (lf 8523358271) (lf 1008892085954936860) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 1130512367516958732) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 9076689873965052117004) (lf 3187075) (lf 3187075))) (node (node (lf 59926672416781) (lf 1144024269602144328) (lf 1153056757825585222) (lf 59926672416781)) (node (lf 40136939708425) (lf 8264952088618760306734) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 140749299908635) (lf 15369543845) (lf 15369543845)) (node (lf 3359035) (lf 7674728321559367811092) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 7674593214670058078230) (lf 1597575)) (node (lf 61026184060971) (lf 139646433132611) (lf 8707908156658962727000) (lf 61026184060971)) (node (lf 128106595147973) (lf 9371846805035894243374) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 140754334285892) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 3506553) (lf 9076861023945032040484) (lf 112709673787525)) (node (lf 64325255864341) (lf 963869285968166964) (lf 64325255864341) (lf 64325255864341)) (node (lf 130855844003982) (lf 7896107283534492270646) (lf 130855844003982) (lf 130855844003982)) (node (lf 13577312605488242360368) (lf 891794094777597960) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1252047976952643590) (lf 819740898585133084) (lf 8560226095687728234544) (lf 1252047976952643590)) (node (lf 499763) (lf 7379481341585722294300) (lf 499763) (lf 499763)) (node (lf 1777753) (lf 112157702914124) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 1044949469739221000) (lf 2089211) (lf 2089211))) (node (node (lf 15369412773) (lf 900827140072210486) (lf 8781587035567761784900) (lf 15369412773)) (node (lf 141300197744817) (lf 9371756731943835041836) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589652184) (lf 1130504671606538262) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162391) (lf 6125057700878335901710) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 9002983967960930648086) (lf 4630814725)) (node (lf 131404458762415) (lf 1144037463741677664) (lf 1153055660595642472) (lf 131404458762415)) (node (lf 5167996939) (lf 9298167915131978907694) (lf 5167996939) (lf 5167996939)) (node (lf 15772246187) (lf 1130533263338471512) (lf 15772246187) (lf 15772246187))) (node (node (lf 148435076464646) (lf 3506559) (lf 1153022670817132582) (lf 148435076464646)) (node (lf 9002857884217955877012) (lf 105562780631104) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027399313) (lf 1008906379606097974) (lf 14027399313) (lf 14027399313)) (node (lf 8389566517) (lf 972867685371379720) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642887) (lf 1134996726765027356) (lf 9076870037741356564528) (lf 14429642887)) (node (lf 1466539) (lf 9371756723147742019612) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 1144052852273938516) (lf 778333) (lf 778333)) (node (lf 9445872513900345131196) (lf 1071986461069115400) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8486322024707295297670) (lf 900827140743299136) (lf 9076861041537218084932) (lf 8486322024707295297670)) (node (lf 1663171) (lf 900814489111822380) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1130531060825522212) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 1153022669206519822) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 8707655926492527198244) (lf 2617434119)) (node (lf 62126769446959) (lf 1008892088102420508) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939107644646129676) (lf 864790092018352180) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135037413930401964) (lf 140753326931995) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1433743) (lf 105562780467235) (lf 9002947947960004640806) (lf 1433743)) (node (lf 101717107859607) (lf 1135019265948090444) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 9298077853035035983936) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 936845484885409800) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537050976269) (lf 107213927350316) (lf 1153030368606601272) (lf 33537050976269)) (node (lf 12953559213) (lf 900805694897848348) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 138001863180296) (lf 1810525) (lf 1810525)) (node (lf 1148555360443678910) (lf 7674638245168773726220) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3154485291) (lf 109964249694280) (lf 9002983994349209714758) (lf 3154485291)) (node (lf 12027736542807803314182) (lf 9371909854331165917228) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 1130538757541249062) (lf 7852564549) (lf 7852564549)) (node (lf 3211569) (lf 1153040261392826382) (lf 3211569) (lf 3211569)))) (node (node (node (lf 80396297311661228071944203) (lf 3391851) (lf 8707755005684329529380) (lf 80396297311661228071944203)) (node (lf 864788446912544912) (lf 810743600102408238) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707800064226900869260) (lf 9298122882434240004148) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 666610811518697480) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161436819) (lf 123158389719136) (lf 7969876242132420296752) (lf 14161436819)) (node (lf 35737953558581) (lf 1144052853481914492) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038389123694614) (lf 918844282663174216) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986815065) (lf 972885277557686280) (lf 7986815065) (lf 7986815065))) (node (node (lf 19328139292) (lf 1135002771931029550) (lf 9076870042139403075640) (lf 19328139292)) (node (lf 12953575607) (lf 9372080982320913285148) (lf 12953575607) (lf 12953575607)) (node (lf 16980353181) (lf 140754333827084) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 8781587004781436207116) (lf 3449251) (lf 3449251))) (node (node (lf 90673421238057828838834188) (lf 1008918479804039244) (lf 9002983999846767853648) (lf 90673421238057828838834188)) (node (lf 57730333745223) (lf 819750795330633774) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 1130517868027969592) (lf 7047274567) (lf 7047274567)) (node (lf 3522875) (lf 1153030366190682132) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 9076770943156391444500) (lf 155653)) (node (lf 103915728511117) (lf 1135019269370642508) (lf 9003056057440805912656) (lf 103915728511117)) (node (lf 44535120437257) (lf 9371765740242601426990) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 1130537659237564472) (lf 7986798631) (lf 7986798631))) (node (node (lf 909820592747806859) (lf 3342703) (lf 7969930278730879074340) (lf 909820592747806859)) (node (lf 16308936883) (lf 95667175981102) (lf 16308936883) (lf 16308936883)) (node (lf 16040730827) (lf 1135006070466281524) (lf 16040730827) (lf 16040730827)) (node (lf 62129856946225) (lf 882783596853706760) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182981059645553156100) (lf 138548129792067) (lf 9076680886557006659632) (lf 10182981059645553156100)) (node (lf 106115288719541) (lf 7379472334386467536924) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441649815) (lf 1144024264971288648) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852466233) (lf 1107993268392067080) (lf 7852466233) (lf 7852466233))) (node (node (lf 1351843) (lf 107214463991860) (lf 7674737355146901635140) (lf 1351843)) (node (lf 1564855) (lf 783720900679024684) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 1130522263255973902) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 9002983962463372509196) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3457353) (lf 1153018271696814102) (lf 1597587)) (node (lf 25841409253391) (lf 1144031964036055126) (lf 9003083083436616695896) (lf 25841409253391)) (node (lf 128107132035269) (lf 9371864819434403758126) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040712) (lf 1130534361642156102) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479093893) (lf 3391869) (lf 1153056755543883812) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 864791193677463606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418185) (lf 8265060179407863906358) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577896691) (lf 882787994900283400) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642899) (lf 918823944650850332) (lf 1153035865627951152) (lf 14429642899)) (node (lf 516123) (lf 783712104586002460) (lf 516123) (lf 516123)) (node (lf 6510288983) (lf 9371954907919625748556) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050675347516) (lf 140751447654408) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1368103) (lf 963877534855512118) (lf 8707836088069808390212) (lf 1368103)) (node (lf 9445602264933595545776) (lf 8264961094718503436332) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 827459) (lf 1130537656955863062) (lf 827459) (lf 827459)) (node (lf 3490077) (lf 7969732108252646506510) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 6494001601647080685604) (lf 13221666949)) (node (lf 131404458746023) (lf 1144052854756982908) (lf 1153055660864077932) (lf 131404458746023)) (node (lf 1679437) (lf 7379517383576880857140) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 140754334449752) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956875) (lf 94568939913260) (lf 8781532975879558823974) (lf 9731956875)) (node (lf 31339772698647) (lf 1144019868133081152) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085524113) (lf 9372080996614564446262) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664461493) (lf 792724797103849480) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14564139159) (lf 783720897659125804) (lf 7305793459875714990136) (lf 14564139159)) (node (lf 4362575925) (lf 819740901605031964) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 1144031961552912470) (lf 778315) (lf 778315)) (node (lf 14093884496544902529118) (lf 1108016358136594440) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15637815463) (lf 1008911876090257472) (lf 1153056757691367492) (lf 15637815463)) (node (lf 97926681079912863791333380) (lf 7896125292435443646508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 140754334023716) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 9002893891570336563214) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 7674674287159932289060) (lf 13355835527)) (node (lf 1369155863667154988) (lf 810742500590780460) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 130305886871693) (lf 9298059832039456702516) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574767) (lf 1130538762775740532) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96766755192972) (lf 109964250185800) (lf 9076861025044543668262) (lf 96766755192972)) (node (lf 135801968418967) (lf 138548129792084) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400518164) (lf 1144019866924777536) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310323383) (lf 1098975073886666760) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 120956816359564) (lf 819750800632234030) (lf 9002947957855609290808) (lf 120956816359564)) (node (lf 16980091061) (lf 918820093407363100) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 138004547862536) (lf 6241820749) (lf 6241820749)) (node (lf 141304291885280) (lf 7969822179145682452492) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 15772016811) (lf 109958679560259) (lf 9076843028238220197958) (lf 15772016811)) (node (lf 15503909063) (lf 1144008871808729132) (lf 15503909063) (lf 15503909063)) (node (lf 15638241477) (lf 1130517867491098672) (lf 15638241477) (lf 15638241477)) (node (lf 3424565) (lf 1153055654555844622) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 9076897043945958047764) (lf 1138821)) (node (lf 8707709976289488486564) (lf 123151745450051) (lf 9003074071839315427408) (lf 8707709976289488486564)) (node (lf 57730333810761) (lf 8265006131814288850990) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 1130517868833275972) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720907) (lf 3482023) (lf 9002947946860493013028) (lf 86321394720907)) (node (lf 1482805) (lf 1135002773273673774) (lf 1482805) (lf 1482805)) (node (lf 16040730767) (lf 7527136373262611120182) (lf 16040730767) (lf 16040730767)) (node (lf 62129722695761) (lf 1071934784021839880) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537312389) (lf 139651064135806) (lf 8560181059691454447664) (lf 10537312389)) (node (lf 12953526455) (lf 8264916049926136627228) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164759) (lf 1008916275210747976) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693418338862694456) (lf 1044943972181000200) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1351717) (lf 1008913530995081268) (lf 8781541999571487998020) (lf 1351717)) (node (lf 2089151) (lf 7379508371979579588652) (lf 2089151) (lf 2089151)) (node (lf 12986944728738600517712) (lf 1130494775867523092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326217) (lf 9076861010750892507148) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 7674728322658879438870) (lf 1409359877)) (node (lf 91276186993368266130636814) (lf 123152819290179) (lf 1153055659521900632) (lf 91276186993368266130636814)) (node (lf 972891882211819716) (lf 1135002771931168814) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1925227) (lf 1130531063778312272) (lf 1925227) (lf 1925227))) (node (node (lf 7526974222789667537028) (lf 3506557) (lf 7969786164642314584102) (lf 7526974222789667537028)) (node (lf 134702591025301) (lf 963870385479794742) (lf 134702591025301) (lf 134702591025301)) (node (lf 1513271052884082760) (lf 1008906378532257846) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16577880243) (lf 1071939182068416520) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 963859940924637212) (lf 9076770958549554233392) (lf 12282159239)) (node (lf 1564861) (lf 7084360458003596869660) (lf 1564861) (lf 1564861)) (node (lf 5973385289) (lf 117655261069396) (lf 5973385289) (lf 5973385289)) (node (lf 141304224719085) (lf 1108004263508508680) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10847144912192639614982) (lf 100066497790006) (lf 1153040265016705092) (lf 10847144912192639614982)) (node (lf 1153027620096901296) (lf 7527136367765052981292) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892581) (lf 1130494776941264932) (lf 1892581) (lf 1892581)) (node (lf 3244321) (lf 7969741115451901263886) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1006706695) (lf 3211609) (lf 1153012775078117412) (lf 1006706695)) (node (lf 8781442908838841073806) (lf 810733704497758236) (lf 1153056760912593012) (lf 8781442908838841073806)) (node (lf 44535388872717) (lf 819754095744565300) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 1130538761970434152) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1187983) (lf 95667175841838) (lf 7969885243834116915238) (lf 1187983)) (node (lf 65424633258023) (lf 109960827371592) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430134419) (lf 900825486107148352) (lf 14430134419) (lf 14430134419)) (node (lf 134706416615604) (lf 972868784883023880) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14497022102) (lf 900827139401121836) (lf 9002893914660080746552) (lf 14497022102)) (node (lf 4094074925) (lf 7527136358968959959068) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 9372081019704308629600) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 9076464693983683182604) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15637880997) (lf 1135012670153392192) (lf 8781587036667273412678) (lf 15637880997)) (node (lf 918844288368394372) (lf 1008900880974118956) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315726437) (lf 1130512369261789222) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 9076689875064563744782) (lf 3457325) (lf 3457325)))) (node (node (node (lf 145136138895364) (lf 3309923) (lf 7674728330355460833316) (lf 145136138895364)) (node (lf 12953460911) (lf 918828891647868972) (lf 12953460911) (lf 12953460911)) (node (lf 130306960662733) (lf 9371864822732938641460) (lf 130306960662733) (lf 130306960662733)) (node (lf 13503584177088541540398) (lf 828739301008310280) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 114361021636748) (lf 9664364611) (lf 1153055656166457382) (lf 114361021636748)) (node (lf 7010591510958326464662) (lf 1135024763506229334) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 9371909865326282195008) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050111280234678) (lf 891813885987192840) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12751913102) (lf 900827139535339566) (lf 9076770962947600744504) (lf 12751913102)) (node (lf 1564735) (lf 8265105201110486532124) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 17181925384) (lf 6241755165) (lf 6241755165)) (node (lf 141304291655872) (lf 9002893890470824935436) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 24741897609229) (lf 1135017070347386952) (lf 1153051260267364422) (lf 24741897609229)) (node (lf 44535120453701) (lf 7527082325669036064814) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 1130534360165761072) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 7674638249566820237332) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 7674584207470803320854) (lf 1138823)) (node (lf 8707709976289488437388) (lf 138546787287107) (lf 9076870055333542608976) (lf 8707709976289488437388)) (node (lf 99135754527527676485877828) (lf 900815588623450158) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093899) (lf 3375481) (lf 8781623046772594769956) (lf 112710479093899)) (node (lf 64324987412517) (lf 900818891184865332) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040648847) (lf 864791191529979958) (lf 16040648847) (lf 16040648847)) (node (lf 13577312605488510992464) (lf 738671705165299720) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810733704834072708) (lf 810737553593761820) (lf 9076689893756261417008) (lf 810733704834072708)) (node (lf 1515701) (lf 6641611578635998052380) (lf 1515701) (lf 1515701)) (node (lf 1108004270019068054) (lf 1144024264971518024) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1040507) (lf 1107994367903711240) (lf 1040507) (lf 1040507))) (node (node (lf 12148121765) (lf 864791188510081078) (lf 7969930296323065118788) (lf 12148121765)) (node (lf 11806208975238779568176) (lf 8264952087519248678956) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345441489) (lf 140754333892628) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244303) (lf 7231799294908138962958) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 8560226081394077073430) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 1135030264486920288) (lf 9076861061328427384936) (lf 91277957943850287122137102)) (node (lf 1044953874766045380) (lf 9298122879135705120814) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15906726091) (lf 1130538760359821392) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980976582788) (lf 3408255) (lf 1153018272770555942) (lf 7527046286980976582788)) (node (lf 9002857885867424759972) (lf 1144014370574942262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206733) (lf 963870383332311094) (lf 15101206733) (lf 15101206733)) (node (lf 7852679253) (lf 882795691481792520) (lf 7852679253) (lf 7852679253))) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 8781713125362212110384) (lf 14429642899)) (node (lf 1564851) (lf 8264952078723155656732) (lf 1564851) (lf 1564851)) (node (lf 14564384969) (lf 1144037459110920276) (lf 14564384969) (lf 14564384969)) (node (lf 141304224653501) (lf 1099005860212703240) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282290311) (lf 1144014369366499382) (lf 1153049061109858372) (lf 12282290311)) (node (lf 680003) (lf 864785693971841068) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 1130512369127571492) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 7969786151448175050766) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 7674638258362913259556) (lf 1543626759)) (node (lf 1450033) (lf 918820095554846748) (lf 1450033) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 864790090139303988) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930598604) (lf 1108015258624950299) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745222791) (lf 107214464483380) (lf 1153030367398641702) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 963882480107700300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 7896125303430559924288) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896951) (lf 140748628738056) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946329101) (lf 1008900880973979692) (lf 8560181064089500958776) (lf 1946329101)) (node (lf 8389107757) (lf 9298023790048298139676) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 137999849668616) (lf 2056403) (lf 2056403)) (node (lf 1153061709118619886) (lf 7969732107153134878732) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 127555698213028) (lf 918844280247222339) (lf 8560262136579375169606) (lf 127555698213028)) (node (lf 1630279) (lf 8265105209906579554348) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1130533259983028262) (lf 7852630117) (lf 7852630117)) (node (lf 3408175) (lf 8707800029585975410702) (lf 3408175) (lf 3408175)))) (node (node (node (lf 145140366778374) (lf 3309929) (lf 1153029267752779812) (lf 145140366778374)) (node (lf 11879686289) (lf 94567664582700) (lf 11879686289) (lf 11879686289)) (node (lf 130305886822541) (lf 1144013269855010868) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 972854491231649800) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 117660831580246) (lf 1153022671488221232) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1144037460319125600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 1135012667536048192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913385) (lf 140749836845064) (lf 7986913385) (lf 7986913385))) (node (node (lf 12751913102) (lf 95668451278894) (lf 9076861034940148318264) (lf 12751913102)) (node (lf 4228309039) (lf 9298167905236374257692) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 1130531059214909452) (lf 15101304989) (lf 15101304989)) (node (lf 3195139) (lf 7969930265536739541004) (lf 3195139) (lf 3195139))) (node (node (lf 59926403915789) (lf 112155823800387) (lf 8560262142076933308496) (lf 59926403915789)) (node (lf 48933703852103) (lf 810743597954924590) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 140754334122032) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 9076680871163843870740) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 6789194535126662774806) (lf 1204363)) (node (lf 26941189316623) (lf 1008923970718318659) (lf 9076843038133824847960) (lf 26941189316623)) (node (lf 119311039013063) (lf 918829987132964910) (lf 119311039013063) (lf 119311039013063)) (node (lf 9076870068535266164902) (lf 1130517868967493702) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293082253) (lf 3539321) (lf 1153051257985663012) (lf 95118293082253)) (node (lf 33538661720085) (lf 1008905282241953844) (lf 33538661720085) (lf 33538661720085)) (node (lf 130855843971214) (lf 8265042165009354391606) (lf 130855843971214) (lf 130855843971214)) (node (lf 13577312604388730732592) (lf 936830091722391560) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10256777044238822162438) (lf 864780749122306076) (lf 8707800048277673082928) (lf 10256777044238822162438)) (node (lf 499755) (lf 7527055294175667142684) (lf 499755) (lf 499755)) (node (lf 53332287348821) (lf 1135019264605585484) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056435) (lf 1062963868517138440) (lf 2056435) (lf 2056435))) (node (node (lf 15369281669) (lf 918834384642531382) (lf 9002947964452679057476) (lf 15369281669)) (node (lf 106115557171377) (lf 7084369473998944649260) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589652176) (lf 1130512368188047382) (lf 140752589652176) (lf 140752589652176)) (node (lf 3277079) (lf 6493992582353198022670) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 9076843001849941131286) (lf 10000375941)) (node (lf 131403519221903) (lf 138549404860528) (lf 1153056760107286632) (lf 131403519221903)) (node (lf 1679563) (lf 9371954891426951331886) (lf 1679563) (lf 1679563)) (node (lf 9224444023324234301610) (lf 1130534362850115672) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1215997189164187654) (lf 3539327) (lf 7305793449980110340134) (lf 1215997189164187654)) (node (lf 9002857885867424645268) (lf 963875883037933632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206673) (lf 9298167919530025418806) (lf 15101206673) (lf 15101206673)) (node (lf 7852564533) (lf 1062939679260966920) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429905047) (lf 1134992876326379548) (lf 1153052358302613552) (lf 14429905047)) (node (lf 2056371) (lf 7527091322972686172188) (lf 2056371) (lf 2056371)) (node (lf 761939) (lf 1008923971792142422) (lf 761939) (lf 761939)) (node (lf 9445872513900345000124) (lf 1099008059235991560) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11879637157) (lf 918839882200670272) (lf 1153051260133146692) (lf 11879637157)) (node (lf 1728707) (lf 8265042159511796252716) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 1130533259848810532) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 7674728318260832927758) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 8781442902787499622436) (lf 4764917767)) (node (lf 62126769446957) (lf 85771571560476) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939109294114897932) (lf 9298023803242437673012) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298226494919463764140) (lf 140754334613612) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 97316511015053) (lf 105564056191040) (lf 8781623047872106397734) (lf 97316511015053)) (node (lf 135802102669479) (lf 1144026465202847820) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 9371864829330008408128) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826975031351) (lf 972874282441244680) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663780156267462668) (lf 1135001675037114412) (lf 7969930289725995352120) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 9298059818845317169180) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 138001997414408) (lf 6510321749) (lf 6510321749)) (node (lf 141304359002337) (lf 7969786150348663422988) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 7181033515) (lf 963880277192015939) (lf 9076770970644182138950) (lf 7181033515)) (node (lf 98531217821732469624815622) (lf 1008900882047959084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 140754334040102) (lf 7852564517) (lf 7852564517)) (node (lf 3244337) (lf 8781713106670514438158) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597722763) (lf 3244397) (lf 8781541981979301953572) (lf 9597722763)) (node (lf 1466419) (lf 819750799357165614) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 9371909858729212428340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 675618010907656200) (lf 17114718383) (lf 17114718383))) (node (node (lf 945853788350218387) (lf 10939924592) (lf 8560172052492199690288) (lf 945853788350218387)) (node (lf 3825655861) (lf 6420241642551826022428) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 9371864833728054919240) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986815033) (lf 1044942872669356040) (lf 7986815033) (lf 7986815033))) (node (node (lf 19328139328) (lf 819754099167117364) (lf 1153052358839484472) (lf 19328139328)) (node (lf 12953575599) (lf 7527055302971760164908) (lf 12953575599) (lf 12953575599)) (node (lf 1135030266232406172) (lf 1130493675953225742) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3482023) (lf 9002947933666353479692) (lf 3482023) (lf 3482023))) (node (node (lf 97318390292645) (lf 112161125695564) (lf 9076770976141740277840) (lf 97318390292645)) (node (lf 48933166964745) (lf 7896026214343152943150) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 1130522266074546232) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 7969930269934786052116) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 9076843000750429503508) (lf 90119)) (node (lf 130304007577741) (lf 1144026463994478659) (lf 9076843033735778336848) (lf 130304007577741)) (node (lf 57730333745221) (lf 7527136368864564609070) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 1130538758749208632) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3375473) (lf 8560226089090658467876) (lf 1155085)) (node (lf 12282388627) (lf 963865987433283630) (lf 12282388627) (lf 12282388627)) (node (lf 14027415695) (lf 1144013269855240244) (lf 14027415695) (lf 14027415695)) (node (lf 62129856913489) (lf 891790796242665480) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10537312403) (lf 138551552508028) (lf 1153029268558086192) (lf 10537312403)) (node (lf 12416639157) (lf 7527046286976412385308) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415255) (lf 8265105225299742343240) (lf 135804250415255) (lf 135804250415255)) (node (lf 7047159865) (lf 140750642249736) (lf 7047159865) (lf 7047159865))) (node (node (lf 1368227) (lf 963869282075697204) (lf 7969885260326791331908) (lf 1368227)) (node (lf 17114325175) (lf 9297942734051098345516) (lf 17114325175) (lf 17114325175)) (node (lf 6510338137) (lf 1130531059349127182) (lf 6510338137) (lf 6510338137)) (node (lf 3227913) (lf 9076770938758344933388) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 7674674279463350894614) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 1144031961552699459) (lf 9076870059731589120088) (lf 61026049810471)) (node (lf 128107668906181) (lf 963865983540953134) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 1130537660177088582) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835717) (lf 3416479) (lf 6789194543922755797030) (lf 112711552835717)) (node (lf 134702322573477) (lf 900819990696493110) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192781) (lf 918834387058524214) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662547) (lf 891795194289242120) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237127) (lf 918820090991370268) (lf 8707836077074692112432) (lf 1237127)) (node (lf 417835) (lf 9297942725255005323292) (lf 417835) (lf 417835)) (node (lf 5973401673) (lf 1135019264605814860) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050675216444) (lf 1044953867785797640) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 56628540203047) (lf 1008906383028650038) (lf 8781623064364780814404) (lf 56628540203047)) (node (lf 1153027620231151800) (lf 9297978762848117375020) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 827427) (lf 1130538756467507222) (lf 827427) (lf 827427)) (node (lf 3522845) (lf 1153011674090078222) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 7231871364596804927524) (lf 13221798021)) (node (lf 131403384938639) (lf 1144052852273938499) (lf 1153056760375722092) (lf 131403384938639)) (node (lf 44535388921925) (lf 7527091336166825705524) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 1130533264412213352) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956871) (lf 94567664214060) (lf 9076680881059448520742) (lf 9731956871)) (node (lf 65424767508519) (lf 109960827142216) (lf 65424767508519) (lf 65424767508519)) (node (lf 1008921229187940496) (lf 7527172407557188288576) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 138554908754148) (lf 882796790993436680) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14564139157) (lf 819749701120606252) (lf 7674728341350577111096) (lf 14564139157)) (node (lf 4362575917) (lf 9297978754052024352796) (lf 4362575917) (lf 4362575917)) (node (lf 778267) (lf 9372081014206750490710) (lf 778267) (lf 778267)) (node (lf 14093884496544902529086) (lf 140753461166088) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15637880999) (lf 1008913531800387648) (lf 7969930297422576746566) (lf 15637880999)) (node (lf 97926681115941660810297348) (lf 8265060173910305767468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 1130500274633703462) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 1153029266276384782) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 7969822192339821985828) (lf 11208417415)) (node (lf 11879702701) (lf 819749699845537836) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301381) (lf 918833285667848244) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503584177088541573222) (lf 140754334679156) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 114358941237388) (lf 112161125957708) (lf 1153051258119880742) (lf 114358941237388)) (node (lf 105015642742935) (lf 139647641436244) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 8265105220901695832128) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 1107982273275625480) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120958896808084) (lf 864786796906020910) (lf 9076734934150581715000) (lf 120958896808084)) (node (lf 12684992669) (lf 963856087936303132) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 138004682096648) (lf 8389369941) (lf 8389369941)) (node (lf 141304291885248) (lf 8707691942095406694412) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 8633859947400709554314) (lf 109964249923656) (lf 1153049061244076102) (lf 8633859947400709554314)) (node (lf 14430036103) (lf 9372080991117006307372) (lf 14430036103) (lf 14430036103)) (node (lf 15638241445) (lf 1130522265537675312) (lf 15638241445) (lf 15638241445)) (node (lf 3522869) (lf 1153056754067488782) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1153055654958497812) (lf 1204357)) (node (lf 8707655931444491223180) (lf 123158389325908) (lf 9076861048134287851600) (lf 8707655931444491223180)) (node (lf 48933703852041) (lf 864786793483468846) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 1130522266879852612) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 3506545) (lf 9076734923155465437220) (lf 95117487743115)) (node (lf 31339638579237) (lf 1144009972528431150) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040681671) (lf 864791189650931766) (lf 16040681671) (lf 16040681671)) (node (lf 62129722695729) (lf 1098956382188716040) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12147990677) (lf 774704902311346204) (lf 8707755012281399296048) (lf 12147990677)) (node (lf 1515703) (lf 774704905331245084) (lf 1515703) (lf 1515703)) (node (lf 135804116066455) (lf 9298167929425630068808) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338057388088) (lf 1062958370958917640) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10773132750418740527108) (lf 1135006073083625524) (lf 9002902928456405270596) (lf 10773132750418740527108)) (node (lf 1581121) (lf 7527082324569524437036) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 1130504671472320532) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522827) (lf 1153051256375050252) (lf 3522827) (lf 3522827)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 9076680872263355498518) (lf 2483101701)) (node (lf 91277957943850287122169894) (lf 123158389456992) (lf 1153056759033544792) (lf 91277957943850287122169894)) (node (lf 1044949476249747652) (lf 1144009971320127534) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 1130533262801600592) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 8707655927592038826022) (lf 7527046280383705464964)) (node (lf 134702859460757) (lf 1008906381753581622) (lf 134702859460757) (lf 134702859460757)) (node (lf 1513271053890756684) (lf 100063075008566) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16309182643) (lf 747687700647411720) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 963856087936163868) (lf 1153040263674527792) (lf 14429642887)) (node (lf 1548467) (lf 7527082315773431414812) (lf 1548467) (lf 1548467)) (node (lf 12691792317210438565960) (lf 1144031961552699476) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141304224719069) (lf 140751984590856) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88859811120685952352403462) (lf 1135007172595253302) (lf 8707908145663846449220) (lf 88859811120685952352403462)) (node (lf 565315) (lf 864785692092792876) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1130500274499485732) (lf 1925349) (lf 1925349)) (node (lf 3277089) (lf 8707610878401625505806) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1543577607) (lf 3277145) (lf 6789194542823244169252) (lf 1543577607)) (node (lf 8781505959783715651726) (lf 819740903752515612) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162573) (lf 9371765743541136310324) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 140754334580840) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745239183) (lf 107214061830190) (lf 8707755006783841157158) (lf 11745239183)) (node (lf 65424633159703) (lf 1135017066924834888) (lf 65424633159703) (lf 65424633159703)) (node (lf 1089988771729391762) (lf 9298059838636526469184) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135041812513980596) (lf 1044926379994693640) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14497022100) (lf 918828892922937388) (lf 9076680890955053170744) (lf 14497022100)) (node (lf 4094074909) (lf 864776895999770652) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 1144052852273938544) (lf 1810635) (lf 1810635)) (node (lf 141304358953199) (lf 6493992581253686394892) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15637881009) (lf 1135012667535679552) (lf 9002947965552190685254) (lf 15637881009)) (node (lf 8412634141899923931268) (lf 94565516869676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 1130517866820010022) (lf 7852597349) (lf 7852597349)) (node (lf 3506477) (lf 1153030365788028942) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1188989884648439812) (lf 3342691) (lf 7969876235535350530084) (lf 1188989884648439812)) (node (lf 11879702673) (lf 94567664353324) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323533) (lf 963869282075836468) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584176538450182190) (lf 882782497342062600) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1204243) (lf 13087408212) (lf 7674674293757002055728) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1144031962760986710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 1008911877164236864) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 936849882931986440) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1228942) (lf 1008901984982138926) (lf 1153040264211398712) (lf 1228942)) (node (lf 4362592311) (lf 963856089681149980) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 1130494775330652172) (lf 8389369885) (lf 8389369885)) (node (lf 141304157438144) (lf 7674737324360576057356) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 26941055082509) (lf 1144024267454660680) (lf 1153052359779008582) (lf 26941055082509)) (node (lf 48933166964805) (lf 810743596075876398) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 1130537658700693552) (lf 16443547845) (lf 16443547845)) (node (lf 3522871) (lf 1153018271562596372) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 6494001593950499291158) (lf 1204359)) (node (lf 1433647) (lf 138551552344148) (lf 1153055658985029712) (lf 1433647)) (node (lf 114912455614661) (lf 7896107279136445759534) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 1130537660042870852) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720901) (lf 3424633) (lf 1153040262869221412) (lf 86321394720901)) (node (lf 31339638464533) (lf 918833289694380084) (lf 31339638464533) (lf 31339638464533)) (node (lf 130855844004038) (lf 9371810780636921724982) (lf 130855844004038) (lf 130855844004038)) (node (lf 13577312605488510992432) (lf 747678904554258440) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 810733699330375708) (lf 1153030368069730352) (lf 1237015)) (node (lf 1581241) (lf 6715398554930970476572) (lf 1581241) (lf 1581241)) (node (lf 1108004270018969750) (lf 9372081006510169096264) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1007723) (lf 140750776483848) (lf 1007723) (lf 1007723))) (node (node (lf 11611185285) (lf 900819991971561526) (lf 8560226106682844512324) (lf 11611185285)) (node (lf 106115691389105) (lf 810742498443296812) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214430691536) (lf 1130494776001740822) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3195157) (lf 7305586271203111387150) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 8707800033984021921814) (lf 2483200005)) (node (lf 97318524477583) (lf 1144037461594194016) (lf 1153051262549065832) (lf 97318524477583)) (node (lf 1663051) (lf 9371909855430677545006) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 140754334384208) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3441023) (lf 7674674288259443916838) (lf 1171471)) (node (lf 9002857885867424759956) (lf 900825488254632000) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432081) (lf 9298122883533751631926) (lf 14027432081) (lf 14027432081)) (node (lf 7852679221) (lf 891802890870751240) (lf 7852679221) (lf 7852679221))) (node (node (lf 118209782145171) (lf 89620667564060) (lf 9076861030542101807152) (lf 118209782145171)) (node (lf 1564843) (lf 810733702350274588) (lf 1564843) (lf 1564843)) (node (lf 15101272265) (lf 138546787516500) (lf 15101272265) (lf 15101272265)) (node (lf 139104664527037) (lf 1108013059601661960) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15503515783) (lf 1144021519950659638) (lf 8781713136357328388164) (lf 15503515783)) (node (lf 1614019) (lf 9298023798844391161900) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 1130517866685792292) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 1153018271159943182) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 7969786163542802956324) (lf 2617368583)) (node (lf 35737416622125) (lf 85771571331100) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827885064449117683724) (lf 7896071253637961613364) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930598572) (lf 1108015258960576620) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1171591) (lf 100066498052150) (lf 7969930279830390702118) (lf 1171591)) (node (lf 93696104703966975552176150) (lf 1008918476381487180) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327403610133) (lf 8265060184905422045248) (lf 64327403610133) (lf 64327403610133)) (node (lf 8523800663) (lf 882802288551657480) (lf 8523800663) (lf 8523800663))) (node (node (lf 6241361941) (lf 1008913530458210348) (lf 9002902921859335503928) (lf 6241361941)) (node (lf 8389107741) (lf 9371810766343270563868) (lf 8389107741) (lf 8389107741)) (node (lf 2056395) (lf 138000520839176) (lf 2056395) (lf 2056395)) (node (lf 1153061709118619838) (lf 7674593209172499939340) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 127555698294950) (lf 918844288233209928) (lf 8707836089169320017990) (lf 127555698294950)) (node (lf 56630687899719) (lf 963864885774172204) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693637) (lf 1130534359494672422) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 8707836058382994440206) (lf 3457327) (lf 3457327)))) (node (node (node (lf 145140366778372) (lf 3342697) (lf 7674737337554715590692) (lf 145140366778372)) (node (lf 106114751766673) (lf 1135001673762045996) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132676) (lf 8265105214304626065460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 1062926485121237000) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 123156242235488) (lf 7305793455477668479024) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 138548129792112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511405016791359471638) (lf 1144019866925006912) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986913369) (lf 891820483057057800) (lf 7986913369) (lf 7986913369))) (node (node (lf 6510092317) (lf 95665028358190) (lf 1153051259327840312) (lf 6510092317)) (node (lf 8523341879) (lf 9371954881531346681884) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 1130534357749841932) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 8560226075896518934540) (lf 3219847) (lf 3219847))) (node (node (lf 90673421238059478307651620) (lf 963882476215304259) (lf 8707836094666878156880) (lf 90673421238059478307651620)) (node (lf 57729796874311) (lf 9371756733043346669614) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 1130511270958104632) (lf 7449944167) (lf 7449944167)) (node (lf 3473723) (lf 7674737328758622568468) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 7674638250666331865110) (lf 1335435)) (node (lf 61026184060967) (lf 1008923977362178134) (lf 9003074076237361938520) (lf 61026184060967)) (node (lf 128107132035271) (lf 8265060175009817395246) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1130522267014070342) (lf 1908841) (lf 1908841))) (node (node (lf 112710479126669) (lf 3187075) (lf 9003083054849314373668) (lf 112710479126669)) (node (lf 64324987297813) (lf 98965711093812) (lf 64324987297813) (lf 64324987297813)) (node (lf 130855441318030) (lf 900819988549009462) (lf 130855441318030) (lf 130855441318030)) (node (lf 1990771) (lf 1062930883167813640) (lf 1990771) (lf 1990771))) (node (node (lf 1252047979033059334) (lf 864776894858919964) (lf 8781587024572645507120) (lf 1252047979033059334)) (node (lf 499739) (lf 783712102706954268) (lf 499739) (lf 499739)) (node (lf 48934106603593) (lf 963882477960216652) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056427) (lf 1071971067906097160) (lf 2056427) (lf 2056427))) (node (node (lf 99517413499013) (lf 100061195821110) (lf 9076734940747651481668) (lf 99517413499013)) (node (lf 141300197728433) (lf 7527091331768779194412) (lf 141300197728433) (lf 141300197728433)) (node (lf 140752589619408) (lf 1130522263792844822) (lf 140752589619408) (lf 140752589619408)) (node (lf 3375389) (lf 7231862345302922264590) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 9076861016248450646038) (lf 11074117765)) (node (lf 131403384971431) (lf 138546787516483) (lf 9076870070726705397868) (lf 131403384971431)) (node (lf 13758980235) (lf 1135002771931398190) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1130537661385048152) (lf 1941613) (lf 1941613))) (node (node (lf 148437156880394) (lf 89620667826204) (lf 7674728331454972461094) (lf 148437156880394)) (node (lf 1499191) (lf 1008911879311720512) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 9371954895824997842998) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852433461) (lf 1071946878649925640) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145159) (lf 1144003926019784732) (lf 9076897059339120836656) (lf 118209782145159)) (node (lf 2056363) (lf 819740899725983772) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 9298167937122211463254) (lf 761931) (lf 761931)) (node (lf 9445872513899808129212) (lf 1108015258624950280) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12416508069) (lf 105564055699520) (lf 9003083072441500418116) (lf 12416508069)) (node (lf 1613893) (lf 9298059827641410191404) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 1130534359360454692) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 7969876223440722624526) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 9002803831672416895012) (lf 4765048839)) (node (lf 1369129474381430828) (lf 1134992877669023772) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 114912724082885) (lf 9371810779537410097204) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413527748780) (lf 1130537662861443182) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 114908697059469) (lf 105562780491840) (lf 9076770953051996094502) (lf 114908697059469)) (node (lf 135802102669463) (lf 117657408553044) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632852) (lf 963875879145603136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310421719) (lf 1044931877552914440) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 103914386137229) (lf 1135001672419401772) (lf 8560226100085774745656) (lf 103914386137229)) (node (lf 16980123837) (lf 9371846795140289593372) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 138002668584968) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002305) (lf 1153018271025725452) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11745468587) (lf 963880284506996808) (lf 1153040265150922822) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 9298167914032467279916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 1130504673351368752) (lf 6778560549) (lf 6778560549)) (node (lf 3309873) (lf 9076861011850404134926) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11476770955) (lf 3162479) (lf 9002902910864219226148) (lf 11476770955)) (node (lf 3691421747) (lf 864786795630952494) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 1008905280094470196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983726) (lf 738668406630367240) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 9664593987) (lf 8707746005082144538672) (lf 1220629)) (node (lf 4362543159) (lf 6641602571436743295004) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415315) (lf 1008916274136907848) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986683961) (lf 1062957271447273480) (lf 7986683961) (lf 7986683961))) (node (node (lf 158336117375004) (lf 864790095440904244) (lf 9076897063737167347768) (lf 158336117375004)) (node (lf 1581247) (lf 783720898799976492) (lf 1581247) (lf 1581247)) (node (lf 6510338135) (lf 1130511268139532302) (lf 6510338135) (lf 6510338135)) (node (lf 3514795) (lf 9076734909961325903884) (lf 3514795) (lf 3514795))) (node (node (lf 97318390292621) (lf 112163273179212) (lf 1153040265822011472) (lf 97318390292621)) (node (lf 57729259986953) (lf 8264961095818015064110) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 1130531062167699512) (lf 7449927751) (lf 7449927751)) (node (lf 3375425) (lf 8707800032884510294036) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p36613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49aa002c04f023a001403953eb859e4f529f4c7070e024194156908ca7cf180c27783dca7cb01cc17ac8590f150bce179833505e9015602a811aa7c7015403c8008a653060499453d583064f529f0c183043a06ac05cc0b927bf1f049eec8930f294f6e2e285b927b314141f453d7830606ac9b38072a7ab17f402d81aca7a7060c07882c5035a4f4608e87c3279f220c3ce42bd897a166215cc2bd065e0ae29e6c3e10a214b5e1c592d6a7971094368c5e50c551b2e21e84988cbf1b442d886ca8cb7197c2d7865aa79307e49e3c8ab0f9b22343e653c58d761afc67147d190161f429e1c1db04654f062f981a2a77f18cc33f53bd80fa02aa9ddc6a50d914ee61968172a76f0e141c481baa76b0edc2f981a30216009c04a83d2a76716b42d7867ea7630dfc0b9526384661c5493153af8ffa21da9d6c5eb25694eae3b988708323060401981f503214ea603e80ae8de31a9436646ed8dda16e4378511fa23a447c340911aa74f061c9d2c61903754e8e2b8859888bb0df422e53a18b32153c24b539f876e15c41e9539d81e605c29cdc37f07514e662ba8598a72f22f43fdc32b10161fea9cac2d5272722dc3f6c8990fd94e46308874f0dd54a3e9478558a5b30e2496c538f8dd61ba41758512a71b0df433f538b80fa02b29c4c4930ab14e1e0c481e1004d4e169ba9383a6b201d29c0c05326b91d4e3a983990ed94dfe16381aca6fb014c017935ca6f71e0c3b9c77310324dd29bcc0190b914dde303937587620f6a9b9c3b7079508ee11d87530cfd4dc61d8805f07b94dbe028805f1e254db60c386150b914dae0c182cf00da4da60d69367a4ce1e0a9b2c0f90a02133a9b1c7830ee620641ed5361a6c22a8435c8a98a6c31aec35f8ae48f671ecc9afc8a10f091f7644987dc8fb3227c3ec5357a68a4d5c038535d87620f6c9adc07126b320649abc89f0f0522c645888b310714d5637a8df09c6b1bd471a535388220fdc6ae535183be09229a7c4db269b22a441ec899107922263898888a697035c0688026a69305140b853478b921c743558558a68b0ec40c187bd103206b436d83dca687109c3155341808a0f4299fc6a90d8d4cf61b88394912f22a4386877b8ef6225a99dc34b0e494ce62b08722a66f0ebc1e25335913e2062999c18103211c9638987248e471c4c391532b8e3a4caa998c3af0ba2100c1e2532f887a11e2996c72d0bd21b1a995c6a70ab14ca614b85d3006e064a05ac38d0eb102c6058800d016949b61c2926ca64f1c5436b8744a64b0d5432387288e7f1c6c1c087610eae18441af85730e7e18cc1d6445d83be09a4127445788ae14fc22e45298aba14a42c653238ad6190444453218e361d8498fc3810eb14c762bb873e875b1c6439e873f0d4a17a42e443ab875a0cb41d5531b808a0f3298cc4cd262f122c289477780121ddc3ba5315a4ba216a989c50f260d4c461c5875aa61f17941e5530d909e1e22985c5d303211eee1dc87baa613140c1f4530785d64bb2982c61726071a9416f86eea6030a241a052ff85020bba97ec1e904f51d6e38d875aa5f30edc97c52fb876e06140238026a5f30f4c25983d0a5ef17ac23883ca8f2f22843cb487f913e21fa97ac4830a161562979d2ef10e54bc62f98047079d205642c8814a5df22843d952ed8d4a1bba3ddc505083a0fa23bcc7790f75213e441884ea5d715c421e84b508f14ba62458489049d4b9e2b7856317bd4b9638d81bb0c2a18643ad52e3830e06ea970c4bf0b31494e2ba9252a5bf077c133824ea5bb0c5c1ad92db84e60e8a96cc0db02e54b5e38d867d0eb14b560c3861b03754b4e1af83a8a5a3204c3ccc8830f3121f6449887c8fcf1a9436347818f021f9a967c7190e7d4b36450880ea59721f44498810908722cc42147cb914e1f2a964c8431166228a424c86310914b1e3bd8846a58b15e4961c35d02d14b0640a88590f714afe2bb847e909b203c450884c815315e405452b98af64ae295ec80f114221ca95dc25b15014ae61b58168a56f1aec1a88726a56b18cc32b52b384da4a8a953d2a70d314ac645b81170ef61fb416a52af83be092a956c60b0c554aae2d686eaa553184437552a7916222cc443488ba502190c45586990efb1df4445528186a64a02939c2fd24e54a9692e88a2a52f0d3c94b52a3862e0e8a950c33b04a54a7e0528168a53b06240c58340a537077c1084a6b94d62b3294cc71906d2194c3a0526f8e2649ba94bc7130ade1aec393529586de49ca3d0c8a70f414a4e93d8394a52306541b0820a977f0d2c1a38bbea51f03e40b8528d90021f8e45387e2a5170eec1de8558a5130bf413f82a4a50f148426484dea50b132427a5283814e067c10952818ade190c3944b5d86960d245ae527f83be0d841a04a6b84ba29aa93ec71306021aec1ca872524f722944005279899e156293bc363021e059a93ac233064e0b52939c27f05a949c6187814ca4df15bc393526d825205c2935c5ef07a149a63d89267913e1ef2932c8bd072a20263c0880890cf1dcc43385aaa4c71d2c45c87d7911a1f5a3e9c8b30fa549860798026a4bf06640ea48898d321ca444488a5914e229292ec8b31161496e19782eea4b30c441ac83a2a4af0d841065255916222cc3ff40a98152494e1b381688eff1dfc3d252518b7e16dc0b8812b02521bba927c441092d) (ReplayFast.packedGroup 6 0x183c305904b211e4e0ca1793568bab014c84485d720da175484685cb2686421403a878d0ffa2084a07908f0d4a16942d0878d0f161ff442c88210f8a0f74a1284e709d619cc8255435914221a42d5541d800602f23f8c2ad0d9906ee00e80b2823f421c08f81bb283a423c3f89065038e412c0c180510c0a512c3c588590f8a514aa16c18300a24dfe302937e8fe31fc4842941d283f1bfc84740778c66196203ac075000201daa0ec7f1210a18342f0941f20960144a2587851142203ca0e9065055e41b4a13c41b0c55507ea1a87f1210a50762f08705212250cc8465411875e00c41e347f18c1a10842f0862a8377421c0dd811e86070edca1641bba0ee014c0dd9065038e412c0c18607060650ac0d582bf0fbe50bc9c1860b21225074a2747df8c0e4e02181c053283e1ef20ddc05328224214a1780710f1a1ff4410934500a65044842942f00e21e2c42c87df0fe21e343fe88210f0a228440783b10bc2061c3078303057e0bfc0dd81c5042e415412f81e9268641b41e284450cb216fc319908b0bfe0f7484886db284e423a181c60f285e0ec42f0934320da0f142228303211e1be484690910e5a50f69fa86548607183c0e29055285e0ec42f0934320da0f1c8489433211a1afc18154338d4a1cb436346738dde0bac80a411fa10e19cca199085023e412c028943d20ca511ca255443a886087c84554478f1621643e287851142203ca23944d083641b41d78031078e13541578feb211e0b3c0a09014a89b01440c1860d289a423c302945383565146a21944fa116073c10f9054a89b0abc368c6d120d90abe1d782aea8970ee40389449805200c4836841b0bca0f42a23c05103061e2c42c87c5288b06b40d486012886422a157c031078e4e1426a82af211a0ab47f55443892a3e8c10e943f839e4152a1ed433210a014403a87851142203c3c588590f8a014437f87052122423c84686a50bc6079415f82c50882143c80a41e5830618340d6860121161d3c31583e10dd1047ea1a81872112047c0f292d48c7b033c07544418c1a0ee41f486ef08361a94836862d21190796a1990850c1a0ee46db86ff0e0a4244847908d0bc61a949c885c903ca110431e535f892a03aa93cd35f101d1cc60af81148c5b00c49c242af80624e1484685e30de1047e15f9433210a061c30683b90dfe1c14848908f211a0bac17182e90bc61a9480a81c50b92013c82a80750f0a1e343c188a10ffa227c40788850f36047c2d482af023a139ca1f83e9006250f2157c6a51b6e03bc0788feb288a18b428485590c760d0415787310d9118b635283b9088249e208fc62d211e423435290910c1a510c273811ea88b1cbc36354438dd21d0c3a7908b28831a14333543f8c1a0ee4273852107d20f1ca1ec41b20d950ce30683b908420fa42828503202a423c02794310f1621643e29433209650ee0c18605059e06b2a19c60d077210841f48503211e50cca1ac1c720c950ce37c908d2843178c3154673a112421c83b9421210e014ca1780710f1621643e28673057e50ac825860f0f1a1ff441083b1286640549f3908f286a17fc84590910e9e06c41d8867f0b7e0f6427386e8a86b421ca17938086070e4c181542d808a50b2a19c053285e01c43c588590f8a19cc15f942b20961e343fe88852866423c3019380a857060c30381ac8ce7014ca1780710f1a1ff44428821076219cc80a93e7211e50d49a246738f1621643ef878d0ffa22143c288a1101e21a43c1889f0ce64194a0b942aa68b4ddc8254673876250ec8478603268a1be4825908d0bc6071482a83930c1e061c0e290550376085c131825f0c8a18ac33983c520d950ee1d8860b2866141c82586ed0dde060c303869f0b5618bca1cd08b286f1d3c84854358c1e061c1d881bb038a085c82a9091286a17fc845874f0dda139c1ec543587620f7427386ed0e861d3c845862f0d0a19a2a19c60f030e0bac28381bb0dda071410b874320aa42443a7908b0c5e1a142ff8668a86301c4a17c029006241b41db85e5285b109c1e8536983060b149b48074a84341dc842941120ca5084a15c1c720955086a109076a85308740d5541180a60ec437f870500ea4244847908d0f1a1e2c30586a50ffa216441087c5284a412ca1382eb28224052a13c3b10dde4e44273908b0bfe0f72a12c3b10306181c0d683dd28470afc27386eea843014ca0c5383a0ee4214029908f2706503aa0fc89f0f0601d2a0ec74f0c0e060c1d893910dda16fc273867f07ba085ca0dc81f280e06aaa0cc075282f1e34a0ac7fd10424ddaa09c3b1282313ac1ec540f8762180c27483dca80b0e340b8526b8016006c93542058bfa01cc848878d0f161ff442c88770f8a18943409405211507fe10281ff06815036976908ca8174b3440d53f3a7e61f1aa04c0f11fd5501e42c87c4a80b060c0d693eb03560afc84782170c221d3c9c894038b7e19fa280c5010ab1500699a8870a7ff019c825806920ee181c0308fa327fb000c00093e0a7f7087c0d553f9830617f42d553f78cae4fd62df86c6a70b0ebc2ed84d3078d19ce75c83eb0836109c83b80530ce6422c2ff9384a7e71ff441093748ce73ae402983b7030e01d43c687fd10423ae402983b107b24214274908f0ce61a94382908c8ce71bac33985c8a7e31a942f785c8a7df13541e353ed876e)) (q (ReplayFast.packedGroup 6 0x1a3c3124775a4f201ca2d4c04f028e3fac01680f10b5241dc1dc806b0c360fa4273811d0f3a220c3c4806c8b53051c7f580f1005a013c08f83ff00e61e0c44f879b023107962b89344823f3ae4a238051030650c484381e50c1a047c1f585a9202a51c4a24908f0c0a073c82a941928c916a6a18908703ca047c3ca9447059e423ca049085081241b40e790550bca01440c183b907d651249a08feb01e2506403687850f16228442c87750f8a06ac2d48601211612547d193e31ea55066a23943103ca510c84354098f2a0afc84381e50c1a047c1f59418a7ff01a4a254795a10e50c40e790550f2a17948368031288e01440c181e527fe01947d1821d28fa06a29ffc11f210e1e542f2906d08124214a2380510306079439b93fe8f2b511c0288183210e07943ca908f0c0a06b43de889f0f06512403653ffa11e18140d69087285e1ef444f8783288e01440364795823e0fac84381e50c1a511c028818328e240549ff9085081241b4a0480651f4608740d487bd0f821f0c44f889311061e0c3ca879d2839502608f83eb03ca421c3069471202a511c0c1943128121e7444187c328894ffea23805103060794843873727fe0194a1c81a8a8e30ee4034850f07d1507608f840920da511c02881e5281201947d1821d283a01b2a04d08703ca18341dc811f07d60fa4273811d268250229ffc7c111261e54a238051210e079439b806527fe3e8aa23d0872096071ca1853d380b64f4aa1cc21d1f4550c6a18904b1d7201440f29087288e01a403290152906179483680312872423c302936aa873047c84385e520da102484285e1211216c483290152862412c1628fa300a2079430685030dd21d0ca1c81830c0208ac31781ad28f219baa23d0651d72421c0f2811f288e423437c908f0e6e51c4842544783ca047c1f590870c1a50827a9d4471ea550c6a188eb9210a0794843811f28e31024a385431a10e079403590650e6e423ca189483823e0fac84381e50c1a18aaa0fc7c111261e540605345887a15620f2d077023e0794a0f93452109507ea41941ea90b02f43c9c89f0f25520e0e790869103224c440541fa0aa421c75c8053285e507c2fa860f0c12412c8458183043e5196a3e81aa8da3014c07886d0a83f519475c53d18fb20982368c2cf09de4f44a1541e5a0ee07948329085210e507c08f83eb210e42141f786d084c7060c13141e583ca3ae2a40c66b28f31f1c3fe88848607179418141e5a0ee0794825908720ca50bc02f94790c16423ca3fd37f28fb1ef444f878300d951ee1db804107a151e683b9465a10e047c1f9906d0bca50fe1f5862aa7ff087406041e5a7fe079484253ff823e4d161fe8eb883cb421c83281e5268a423c9ff94318bc651929ffd087023e0fac9b3c60f0c551fce45987f306554d16843860f023e0fac28382eb27fd0abe3ce88830f110796843811f1d720fcc83685e50606052208fd087023e4d140f280651f463ae4034901500d6412c025943f286242149b38075059e1e143c5908f1142216440787c5285216841579471a6ae41b2a18d43f0842060c306821d28621e2c42c87c5285206a430282bf211e506628193ff8dde16c431541e580d201ac75c804b2096419480a82c526d21814300908f21164ffc842935720da00c403987850f16228442c880f0f8a4e1484690910bc61a940f253578c1a4d5a9ffc60d0842140c31585b1286e1ba29b3c183043a01d49b381a8a68b421c08f94191d7251c482590770c0e4d14a1f80611f46012ca1487bd113e1e0c9ff8070a8ef18bc8445429830650a29a2d471202a41dc82586071d72012c9a2908509d60ec41ee88199032227c3c18074a68b3ae4a17804b00e61e343fe8821268951d635286e8a68b012c83b9471268951ce84594370dd951c60e39418a8df178403b546b8536136408143d987620f62a0cd077009651ac033904b28323ae2a35d077029a012c83290151d7250bc039878b10b21f14a36946b209551b6162942aa8d7018c0b7411f823e3ae2a0ac05f282a50aaa2cc05f28b151a602f937f282b50543e35467876e0f42a32c6f92119518e1ae8162a83f182ca0f42638356098c3ecc7d90f79518637581310dd1517e44f879aa8bb0b140d6545b8aa614429c1c3b700824e0aa2cd40f280e4dfaa2bc43d09354dfe0c1937ea8ab18bc32454538d5a0d02a28c4e70dd9513e078811ca89b00f4930544b8c1a0ee4a25544987725122a25c42127b1511e1dc85e50082106c1e85417a82e01caa13c3b1059e4f9ca159407a80e207aa12c05100e54e0e23a83cea6af1794a1353098a12156239bc3b90c16108498442e98bfe4dd208fd08705d2047a339c573057918de02993748bab014ca0742e98b4e168433982e9211e1754825805128961e2c42c87c527051756174908f0b9619cca12935721091106354834085d316842e58673284a42142d382e920960144a2587850f16228442c880f0f8a06b40d582bf28a21104832850f26d24052174c1870b961754339860d077236dc315841b20da176c84686a50b9218cc31b873705c64b54375838b28661d62171c2e305d20d0239bc5cb0e6e1b1aa12c60d084218aa339d07700a601d42d0937a8bab172c84485d720da19cc2ea5383835a06ac163945120c94d5e0e386ff20c919ce30694268bab168483b80530baa) (q (ReplayFast.packedGroup 6 0x17561fe85d4a123061c9db508f830a4f020c8c5d9032142361de9364a117017c9bb50898e324c72842c3b7263541de38d931ea0db0edc98747bb80d21eea0f3c18903cd1d5638d87548eaf1c6c3ab47598e361d620d1c18503450f361db83cc87a70edc1e9473d8e321cf239dc7190e751ce638c873887d30ee41f4428b83160a2a267c3bd099d1d0638c8740a0cb0d5c93743cf876e0f3a82ac61728e102d638d80b4a09701ac96a5015876e4bc27f5c57725313e8e23583ce9ea7048401342158a1e4c12107c20f0662085275cc54f093521de01c93ee90770074055480f8a9e12623fcc5eb27051e963d2832b10c61fe23e3c7fd0f8d1ef603c80ba8f3b10f423e478b8c224e92331c633249d18862fd93f287a317ec9d543cb873e0d02102d4010c4906b62a98518823f10f424b40559d72047c10283eb08160ffc209906d20ee42141db805500960144027904b202a186c9ec40559d72047c1028413210a198c0a386631d72047c1028413210a051475c8feb005a198c08f8205082642141ff907700aa415480a80f1035a139c281908f0f7a04743ce88830f864f54a1841ad9d72081408f840b20da0edc209908507fe41dc1f58621035a423c37a908d0bde49ac29c83d107d2003c2dc84cf079506b61db861707d201940358fa3209651f40c181ad03560afc11594728cc708141f58eb9023e102c83683ff20ee104c842866320c919b6453883a8cc70edc08f87030dfa4234847926b0a06185c1f442059d7221dc825805110ee412c33693450f16198c8428eb909ce047c37d8701211e4234848850f0d4a40544078feb27d23d4c83685d10062081484485e90e5a1b2243bd4432689203e352811f005a0f6ca1c87850f1a0afc45087fd2722203c43b908b0bee4fbc83693f9211217343408624a7f317bca1953ef875e17449f75363806201ca3c5d3450cc6421475c811f0df61c04847908d27c6412c2fe80510f16405416f92ed0c2e41dc1d881411fd64d8c1ed478b823e1bec8478701211a4f8c82580510f160f6c0398feb00623d4c836478b823e4f8c82585fd0f1a1e2c3fe885910421f149ea82bf25da185c83b83b128394f8e30c82dd25d94d16331940921094cb6995855901f2133a40cd4030dd11ef616794308cc7047c75c866309ce19b4281908f0a0a405437e906500aa41540e1904b27d60b3c3de87c3113e220c3c1879d0009198e02a90551d7220643318051286121a60c1822b0355198e3319015028a206234fc4d9078f0ebc1e34663a65a19b41dc811f0f0a1e343c588a10ffa216443488770f8a4d1482581830bfa4fac0d593d5211e0afc30b92ed0dda1bbc846869f0b9e1894a1b908b0456198c7d193f900ca0ebc9f183e8a68b510c40cd06510324cb603a8eb89033015482a8eb9023e2064028804f009a412c80a8fa3046e22149a248198cda047c3c588590f8a4cb49a28617023e2064a0682bf05d6422c82585f7288f060c0d6532d8cda4cb480a5445830617f4a2e532d8f1621643e2878d0ffa21dc1dc811f0e061bf4846908f2122185c3528819281a0afc84593d50bee412c03583e9083241b42e886250d024cb4844544380aa070c82a54318386412aa0dc18305d208aca0d466d8cda41daa0cc5fb26f5503608f8703211a424435293a58e9e1ba2442c067030e0bac9d2466d9d7219b403a4819823e1c0ca06466d9d72014c3c687fd1042047c334c5fb26e90f16001807080ab506475c8055078a047c12a861f03a6047c2098075023e50c4273881920ee01ac08f84130f1a1ff433692d5042e221443b861b023e1c0484690910d4a4e44375908b0e8617dc34486690b461892336c66d023d5026a04811ea873013c1ed82af289d206608f8413076217ec029881907b919b616e9430878b50641e2811f1d72015412a861f03a601ac08f841300ea1e343fe866d28631bec847466d910a19b2a17c0d3004d0f1675c805520ee014c08f85fb0762104c1e2541d89d60f72a0cc11f00aa50263839064a7f7060c9fd53e789e2211e2a58847113221529f1c41920d94ebe2fe9428a68b1bf484752f78ba217dc344862480ab0154842508780c205ca7a9c6a50f3717bc3f843db805a01ca02ac255023e187c0ec8055028a40521e2c81907b5015675c804f04aa047c30f81d903a601541f5879b00d6106483683af0ba200c403987850f1a22843fe880f10ee22141e284451ea6423c281866c9ea7047c20c906d0ba20fac2fc86250dea1a3c3449091211a422484585e90c6636de39686548cdb061c08f82dd274a1bb410b867d0e86422c2fb86890cd91e6e02a83eb1d72013c12a811f0c3e07640e99077076217ec40c93e707ba423c273861905ba3d4a2d4c78d275e189202aceb904aa047c30f81d903a616a415f908720ee0ee4035861b25aa0fa410b84e70a06423c93c81471fd600b407893450816015483643cb823e36dc37a9091211a16442f78559087a0f2a02ac11f0a06423c2fc84fd09ce0ee40278db700da1e343c187fd113e22143cd80551f46124424a855921164bdc34494770cd54d1602780730f06227c3cd80551f46033c36c8ad0a4f319f49885087809e047c1d885fb07fe20649f383dd211e139c30c8f53a5da1bb484685cf028e3fac01680730f1a1ff484888770e9e1894344908a9033047c1ff88188f2b) (ReplayFast.packedGroup 6 0x15629aec60127f5090e01e8501226e48fc991848b241e1a2c72c821704c207a49ae948504865232a42c15f007a01f403283b9253a4f4e0838026a6bb033c9de53239fbe3cfc2809137247e4c8c7c6935d0052000c0178031005a426c8dd90090bce0c0c91093d30f0601d41f5840f1126483a9e9cf3f04460134a425369853252fa9aec501226e48fc1118f3f009a22cc3c18793000d4c8e79f8501226e48fc111804d005601e4a5688b380da3cfa280d23f296622cc7c681cb039e071484d917521ca18049ae85011fbe01e4991450187d63cfc28091eb00ca4b9424584e7241e101420791bb24420c0c9ff93d3201114061f58f3f005652cc72c83f907fa0fcc907922123760c0c804829700da1e143c192ef24ce064ca4f85dd207e490c836846708be140495b535da47e07148728f3f11663e3401594b326d2483c9eb8fdf09164d748f554bd8bbe4cda9aed23f0c024d7479f53d78c0200ac9eb5369a47e07148728601039e45d40e5909b1e7e22cc7c6802b296652f4a5c807126d247ac3c2903f259a4ffc9c791bb0bca4a7c0a754bf8bba064aa5ec3eb1e7e22cc7c6802b296648fc0388785259a4e3ca5e91baa71f177c9c754bd883647aca5dc5ff297300ac9c054b785020bc2a5ad3ff029d52c6a5891eaa9673cfc02881c521c91ede3db8102a91b439430081aa916748fc0e290e50c023cfc02881cb213600bc459948d035608ac7ef848b23d64bf4a0b548d9e7e00bca3e52fd9e7e52341f98041237522ce79f920f11660fac20291bb00824eba459d23f038a43943008f3f00a2072c84d802f039e45d490794b31fbe037445980730f0a1e0c3c392ef24ce1eb4a23949f207e4fc48f593ff2442162c0be838f05f64bf40c748b39e7e085c45954b38c0201449ebc22b27ad52c62458fdea95f4ffc91054ada90a1e0a34fc69f248552ae20d83cea91b3cfc1f583f907e65232a54c69307ee1892a53c37b24b108161029374a57b4cdc95e8624a94b00cc0f79332a94700e414b8192a943139c1ef549f80b60b14a23549d814211eaa4dc12501f9526697788730c49525e01d85df29220a5ca4ac8170ef2064aa49c05f0c0e4feaa48c4d5078d4b061f592c0a8ef1a4c3449477241d523e235920ea91b483c8dd85e51125522e304862aa583177c99992c1078d522605b816ea90f4e5c3a354838326426aa3cc877213551de244923ea8eb0c0c8dd5473838a48d2a38d2ef032551b608b816ea7a74f4c81f47b78f321edaa32c7072441517608783630af2059aa27c46b0799512e1f58419083a46ec907868726c951261f5841125ca48d2a21c7850f064bbc9338193266606aca23834d0526076c1ba87710fd60b52240c05107b50e663b7876507321d6a23dc47b0a9e1202a1cc60700be087c98e5437830e0ee430d80db02664b8a9ecc5fb07ee4dd440e9335106a21c49ec4247848e185497141338266009a08cc0f102314c1e30c9306a8670c341d140c18d261a1c82e40bf85020aca003c0c1000e02faa18c2230cd550ae96c8884a84f16dc32a541f8c7201fe03f81e6a83b1c0482f541b8a4a14ac56f540d870e0d02a04c47307a5501e2b98738a803016ca2253f98d561e2a9fbd3ef20b94fce9ba868704094fc699a908aa63f17343468624806b00d498f53ef8d4a1e2a9f4c5db078d4f86a23940707b94f662568625088a4f629edc35d02cd4f662e583cea7830a0c07e53b78c1651d29dac57902c94ebe2f29466a7570e140ba443f887e02129d2cdb50ab14e3e2269336a7074d942e8803910e64b341e3537780ae4eba9b5c5fd03554d962e88624a68b184c1f45343a83e06aa998d407249d4c7e226933080b3016498f531da63a422a9a0c5eb079d4cb61c182eea64f023401353258aea0592991c22b017a4f7c0d5531fa116181c10e931d90421f1c0d5531b9d721662987c38d02e54c2e1c28172a60b110c24d52f18c360fa2972c60d07d14b564078598a56f4a2c996529f876e4d0294ac619271d4a06027936a9f47015c9f048b380a24f5a453c18527692286389932291171c4c44547958b9a1e5240cc6111031227e2ff941a9133061c9724893876e3e8a448c04d275d2236028942891070edc9f8487b80be509a43cc05f28d921de0c0930a90df1c4c992473f8e7e4c82436c583264d21ae2f2934290c715e494f472b8e261caa0c7c181031d064e0c0819282bb05440ae43c9875e0f22430c2fb252906be0c181ae8353060c0d443dd87620f720d5c18303551d1e38a87468e9b1c543a647498e2a1d223a2c7150e892166389928090af1c4c95b47278e261c9a1efc3b107bd1ca638987288e971c543a5480b880e21da03dc80b00f51fbe40587ee8f4f202c3d347f590c61fd2417c86310c11ff6431882e8f1b1ff43c6481f90b2207a416c88d1059209644688248fcb22643f24855914e21523c7c8a70f1d1dc645387709053229c41446a391661a8a318c8b30c611fde45987f68fd322cc3f447af91061eba41ac89310691eb644987ac8f2322843c84009913e0022351c8910d4518c643c863090ab21ec31845ab90de16aa429c86d0b55214643585aa8a9721542a547f790a2152a3fac8570a951e3e429854a86571fdc19547718fea0caa03dc78f00f500263b88008a5331cb42f493f685d30164174526f80d24f6a927c05f2855)))) (q (q (ReplayFast.packedGroup 6 0xac0268070843748fc121923504361a2489b92f3247e090c91a821b0d0e483ca1b80b900023e3479f805127ae1edc7ef53df8846519a10dc21b244250dc17a8875017200047c6923f048648d42fb8f3f26ca18948dd85cb008e52e4a1891ea843750dc3c19267247e090c91a8f3f04364394028935d27bd086e12192350e0e086aa1bc0b9281301d479f446781723cfc00086671f1902f605c8f3f00023e34015804f00e6119c84d8f3f009e02e40008f8d247e090c91a85f70f0a0bd49668875017a483ca5c85a9006a47ac2e591bb008e50248ba8707244250c6a259466a813119c84d8f3f247e013c3c19267281102f63c1926708ce426c79f804f247e090c91a80bd24421c1c8ba9409839206fc89b935d21c94f7e89b8707039245d205ec2f510ea119c84d8243246a48fc05e868927be44da05ec0b9247e090c91a85f70c4a4d942e591bb084602f29efc46721363cfc02780b900023e3491f87b71fbe4f5c979c1bd21c91ede3c19335017248fc12192350bee122c3bbd37523d5119e79f804f017200047c6923f048648d42fb85d30b52483c23391eb26f602e479f80011f1a013c333c02b00e516a601585f70d0e169e2d4807088cf3cfc02780b900023e3401580710f061e4c24587bd1fbd02e61219235017240fc2d3909b0ba6119a2d3cf3f07d6090c91a840b237616962f980bd808e519a05cc0011f1a090c91a8f3f0822483c1ff91eb0826488491f87bb0c36122c8728fdf00a208ac03c80b90179119e0008f8d1e7e00ac027806d1e7e090c91a840b2376104c91083ff23d6104490783eb00023e340158e590f0a1e0c9779267032616942d384670906168a233c46726e642142f79009053e490a2d2c243246a48fc03580650b49169e79f8243246a0ffc8f58411241e0fac91f92f10916169687280bd1fbd168e27e85588003090c91a8f3f00020fac208840b241e46ec099c041289d01ee3db8192800348fc12192350bee3cfc03d909b0ba6000402890e50266070c89b86890b13189421dc87504430bd403a4133848601ec8ba81d91e7e00040268fdf00fa01448728187009e40fc0258243246a01ec84d85d3289247ac1dc923f0bee08dc82581330916010401e920f23764024343936525e6528a000c243246a01ec84d85d3000251248f5923f0bee3cfc03987850f060bd496692ef24ce21d443b81930c4a07a43448687226e483c92380e301be43940e19175052e4da438390092486488401e944d289616548dd84c7088a4cda06fd23f048648d42fb936b288e085c17e827b074245d203dc0011e7e01ec7ef804d00e601ec7ef923f048648d42fb878305ea4f7c43f8875226e1a2431285a3286101ee03d803f289247ac03e8001247e090c91a848b241e1a1c03285f71e7e2b341f08aeb01be4884a25887505ea01c40278051207e50dc87240df8d0e01d43c388350a4a12c203dc03f289247ac1dc818500ca01f401380b70002021c91f8243246a17dc79f8e5901be037490791370d0e01d417a887526ca18948dd85cb00f6013c81f80f9281101ee91f8243246a1a1c2fb8f3f00ea0bd443a86250b4e16942d18787106a1e0c43f878501de395403d8776843706fc8ba407b8cd612b425886670442086c21d85890e9201ec45e53df9e7e01341219235247e1e0c93381bd21ca02f6115936a800351248f58243246a48fc79f8e59000200a4001802f006200b484d91bb201252b47ef94bf037a439411580bd27be4daaa5fd23f1e7e44dc11180bd27ba1e1c03a54ad8be601f403292fb01ea5026a0493faa91b105c4495449a47e090c91a85f71e7e014c9ba9381103a00a40178031106a426c8dd94490be6483c343937ca89b108c9f654499e7e00bc018909b27e746ec2f9846b07a54df6256844507a54bf62fb93f28a03179421288928487140489b923f1e7e090c8f5805326fa4bf41fe83f31f1a48848dd802b06064024a2487850f064bbc933935d21ca070484d81ef031e0a5ca5554499e7e3e349c7c02b00d94df691f824323d6140489b937d287243929bed23f048647ac2ff8f3f03824df484d5323808a4fb2449c0411125090e9918501226e48fc79f848b241e1a2c1218001009e014481f90e527fe488420780750f0a523496692ef237652cc245920f1e7e4ffc910840f030e01941dc938f295a3e34804807d2899090e2809137247e4c8c245920f0d1601943068f3f04864024016806d0f061e1c933945f0fba4d7487294bf07d65124207840509ce48848dd93ff0bca40fc078811d057e519c9718041008e085c7c6909b03de0982a5fd23f0a0244dc79f8243201200b4036878324ce4d74872878525de4c8c245920f0d1652348dd94ad2967070484d54ad8bbe528ca55c1c722e952363c388350916483c20d84ad088a41b2121d3230916483c79f9475048600a40178031213646ec2f394858836519aa3acf3f081e1014a3a92208487140489b923f2646122c907868b00ca0ee479f80710f0a1e0c3c392cd24ce1f7441a935d21ca061ca428f8d00fa00f4121802701e640faa42d4850086011484d938f237552162568445089a46ec2f294aa8487045c91f8501226e4d7487281872646122c907868b00ca18341dc807d007a090c9718027038203d414381c7290a0bc41968337041a12b422280b2a90b39640b093fb8922) (q (ReplayFast.packedGroup 6 0x43940168fdf009a0004036878324ce50a4174c60705d1070e79f9009005a01fc87281bb22ea3f7c026806d0f06499c3c292cd038648d421f9137043a50a40d48607058a47ac81f93ff2442103ca4891bb08362adc0e882fb14d6065454a443f838648d479f9009005a01fc87281bb22ea3f7c026806d0f06499c3c292ef048a085c0d581a9058a40fc21f8607081e52bc8f5443f837645d403f90e51e7e40240168fdf009a01b43c192670f0a4bbc0e19235048a085c0d482c5207e4cd4966908b23d64ffc91094912376106c55b81cb05f6520a122c27b039607a4999909a83873cfc804802d00fe43940dd91751fbe0134036878324ce1e1497785fd265209149b59447213644dc10b827b05fa0bfc0ca8a9283773cfc804802d037648d4122913700fe43940e19221082612047ef804d0bfa0be472a8e570392426c2e99443022e052a14ec27b039207a4a3c41c38a3606ec91a8245226e01fc87285fd1e7e0be401681831fbe013400086611cae070c03887850f064b34977926726d6511c11282290cd247ac21f920f0e620b2c26891bb08320a742e986a8853b0be414e8631053e1aa2318cf3f005a064c2d2909a853b146c79f802d1caa395c921870d0bde2254a3387f3008e426c14e819289a30ebc2e883c7266e136426884470e1a225431886a310cd1cc67ef81bb246a091489b8f3f005a013403f90e5038601c417c85fd0cd247ac0008e551cae40fc0348505268a10648dd85d128861aa60e4909a887f1224000424580fe439479f802d1fbe0134a3e937683773cfc0168fdf009a01b403f90e51e7e073484d80010c1200b47ef804d0f0a1e0c9669267039e44dca1480b90b42181c92191eb0bc60914910943f037509160008421291506ee79f802d000252448dd841b291505e684591ea81d352448dd40b98bba0a7c03687b3032501fe07492351fbe000430a807f207e02e48dd81c722ea52cc79f85e5009a00bc21f8297116640243c18303008a4cd4910946707d6106ca0991ea817303a491a8f3f1fbe013405c924329563cfc01888b30f0a4bbc9b494b2817303a491a8fdf000218540e391750382426c21f8f3f00623f7c02680b9226e000430a80e9246a08fc037878525de070484d85df294a3e3407492350e620a3479f80311fbe0134000861501d248d411f806f0f0e1eb43c292ef259a4cdc222824524425244804803d0382426c99981e902f206ec08a424581d248d42f180b90002185431581c10852426c99981e902f203ac058423f8bc650fa0bcc0b9226e03a491a815302f20e4ca55407f81d248d479f8fdf017244dc0008615009a396403381c722ea01fc97181c1042e091411f909b005e01b43c2878725de1f749b49243087e0a3414b900901e60e4c12f81ef1f1a1a7c1a086a9051510fe79f802f009a01b43c292ef26d2490c2f18783266a064c2d082e78bbe46ec170c62b1e7e0134170407f81d248d47ef80010c2a01fca598f3f009a00bc03687850f064bbc99a81930b42172c2ef91bb0c560b8620d83eb0eed01fe17082e71e7e02e489b80e9246a071c8ba8fdf000218540268e59087e0d0411f81c1213600bc14c806d24861e143c1942125de4cd41f5807f0b42177c9ba91bb083647aa03fcf3f005e000431c9333294a07a403f8f8c8e63177ca59443f86620a3409180e9246a071c8ba80671e7e3f7c05c9137030e013439891bb076e17940e0909b052e4024022869f004e10fc1e94731851a048c79f81c722ea00c4036878525de070484d82970bbe4024a528f8d0d3f00f439845a98b52528c84d45a98b9617cc2f8869f2375070e79f83ff038647aa074c0010f6e47ac24487b723d6070c79f8fdf009a02e489b80e9237600c4038920f0d2617443c292cd266e111c1e385650f0e20d472a8e57096214ac2d480eb159a0f8457545a98afe13249f3448f908a13c2074c0010f6e47ac03581c31e7e3f7c05c9137009a3964a3b85a9244210649788acd0912123c2d180e908e64df602083cc8b53070c79f93d700e251dc3c388350f0a4bbc383870122ea490c0df85ef213616a47c6948d241e01042f7937ca7af3cfc014802f213606fc2f9917526f7519491fc41928cd1ede79f83ff0bf63f7c026937b281119a60169380838700040e18f3e8b53174ca5242438be6011c1e940b9a8e600047ef8f3f0172090c233c41107fe483c174c48923d5090e79f804d037a426c10dc02f00e102e605c81bd2135070e20880df8912483a05cc00104723cfc7ef804d0c2a174c017878525de064c14681c322ea4da49219329201202e48f5904b1cb2123c05e867f070e1d5ca32865f0e5e15642d1932b01ea133a05cc783266a02e479f40bd8b7e16bc36640b987fe19a2000d23f048648d40008f8d0172086c84d82e9226e037c87284671fbe02f40e1917488cf4f5c1219235247e02e410d909b0ba617dc2d486250d0e483c3db8466a7af48fc12192350172086c84d85a90ba617dc3128687241e3cfc0268053296116a605c843b1e7d0ba62e985f70d125264a5240df9e7e48fc02880b900023e349eb8fdf048648d410d909b0ba616a490780e10056491c23387850f064bbc9338877032607a406f40bd848648d410d909b0ba602f481f80b900023e3491f8f3f009a4bcc2d48783241e4cd417491eb0e0e186c3dd9220a5e7) (ReplayFast.packedGroup 6 0x18a41f5815b0006000424684950926483c8f5807127021e142d08607259a4bbc99b90e5088a11340e081c71f1a426c8ba807d2666064c9b494a303d20a3492190090d9a00f499581610165056e000800302b63cfa0bec00300023cfc0be815b80a6056a0bec0030002056c91a85fb1e7e0ffc9ba8f3f246a0ffc410878d281105e6031824682b712548f54119806203a63ba938481bf21d4312408b807e03b203fc4d927d100d627382bf27c100262f984231125000e0b780351e7e3f7c0268003237600c403887870f5a1e14966800901e6050c9109385248603a406f807f011605ea082c5bf0d99022e0048153020a045203fcf3f000646ec01880351fbe01340388783266a01fc04590e481bf03a401a8f3f1fbe013400191bb006201c43c292ef00120a3406f41059e7e000c8dd8031006a3f7c02680710f0a4b3499b92ef0012010c01e909b1f1a0224999408b8b16022c90740e9806a3cfc7ef804d000646ec01880710f06499c03f90e50b42177c2e89429213648d40e5913681bf064c158909a811700042448178806b000479f800323760fcc8f5840501bd000e004807f21ca3cfc7ef804d1caa395c01a8f8d0116488418192350006426c01780e900e20fac208948f210903a62e9802f0bfa01343c2878325de499c43b819311224daca23827f069a089411480bb8fe61f240fc400380fe439400480450116488418192350bfa3cfc7ef804d0be648fca3391eb07d6422c40e938127ba000c05d408b806a3e34004808b246a14049079475281203a4045923481d31e0c99a80351f1a0024022807f21ca1794280920f28ea422ca4291ea811700d47c68009008a1c1c3809175248617bc3cd83d308e6118c99540358012011401a923501164fb492180e90e024882074c035246a0024022808b27da490c79f8fdf0056013400094670be6426c074878508ce01c2074cf3f00564bbc9b4814722e9022e03f90e51e7e3f7c1f592f30f064cd40459221083205e2045c07f21ca3cfc01a92350bfa0fac015870722ea022c20b8480811701fc8728f3f1fbe013401a92350bfa4bcc3c19267111a44dc0d582170f0a4bbc0158087248e0e84073829c806b3cfc015800900fe43941819221006a47ac30383fd270101e62f2929e806b00242f280452909002603f90e51e7e3f7c0269009005a06ec8ba806d0f0a0464966903f0012168430385fd23d648d49ff9221006a4d5c8dd4035805a1024a4840099fbe3cfc026807f21ca402401681bb22ea00240368119207e1e0c99a92670f0a1e5ca149137006a48d403c91bb0116483c202908b23d64ffc074408b8002182479f802d01c63e340aa808b2486178c11f862b085203a60e59221292e426a045c4d90536041203cd0091e7e00b47ef804d00da00d491a85e5000218243c1933505c100d603f90e5037645d479f8fdf009a4024016806d0f06499ca149137266a1e149779329213600d48dd80470be60cac907841121164dec8f5403580fe439479f81bb22ea40240168fdf009a01b408c903f081600d4174920e806b06ec8ba8f3f201200b403f90e51fbe013403682f510ea102c2e88785259a1e0c933944705fe4cdc9b287870f5a129c0be4009a0123cfc0dd917500fe43940168fdf009a022c0ad8009241e01b43c28783259a499c0749429226e091491a81d500f246ec01a81c31f19091679f802d009a01b43c193350f0a4bbc00086090396426c14b81930b960b9a074cfdf1e7e013403f90e5201200b40dd91750012483c0368119207e1e1496685a10c0e17f48f5923527fe4884207824501d104663c1945f058a0462122c079246a3cfc804802d00fe43940dd8fdf009a01b43c19335211647ac20d94b522ea439481f82f3058a2a9a03ccf3f201200b403f90e5037645d47ef804d0012483c0368783266a1e1497784112652422c84d91eb0be6011c9bd4009887e44dc804815b01163cfc0dd917500fe439401681831fbe01340368783048a3e3403c82a721360cac8dd83af001203c481f84d1039648d2268cf3f005a17f420582e985d212069c091ea865717cc02381cb246a1c1c9ef9220854f1e149778f3f005a000414b9329032648d42ef8609279646ea122c78525de3cfc016824521360a5c9948193246a177c28091ba848b00fc9f981c38f0a4bbc9668f3f005a070c2e585e70b52102c91a41c3807e1e140008e5903460d6413681cb283e48d40e1924707360d020e1d2ef259a3cfc016840b0ba216a41e381a309b20a9c921415b83d2022c1c790091e7e01fc872802d1fbe013403687870fba056c89b821d04bd056e139808ba0123cfc0dd917500fe43940168fdf009a022c2d0806d0f0a1e0c9779267285206ac89b821704f607a40e1815b2135070e79f9009005a3f7c026806d0f061e4c10087bd1f19056e14b818e8117402479f802d1fbe0134036807f21ca091491a85fd0386483c21f913720123cfc0dd9175005a3f7c02680010cc2395472b87850f060bd43c892ef24ce21d4994936b288a511c84d8217044a08a481f82c104f607a41008f8d00f2022c0ad832b0efa0ba48f583ff0d321892174c0010c261eeca3242458386483c21f913720123cfc0168fdf09021e143c192ef24ce091410b82e889033cfc02688b285d301fc8728f3f1fbe013400082e9035510fe8048f3f00fe))) (q (ReplayFast.packedGroup 6 0xa7c03d52818c0a4a02aabca6501122a5aaa1c5ef2a8555569349332aaa70fcc9ba55518b9a1892aa7c56f06ae1ca23edc7cd100909863ed8260aa9b11445be54bb87f252ea9e8c685043e4f449ae554b87721262aa4c3b9092d551e18a81d0aa8b1a2c256547d80a251f49ae554388464dcaa9fd53f2a8229a412c8ac0aa83095c12d8a74aa7f298c545825d14fd4e062ff9380aa7b178432c85b70c550ac602182b0aa7723d428e88eeaa6317aca9855398112298aa9bc05307b954d6319936caa6712ec076553188d24dcaa97c5eb084611a41e7552d80a601caa95c5b70cb954a62f084290c55549e3d9806caa4b013c03645a780a61a3c2e683ff0bf6169aa91c45108164cdaa90c60927951dd63ba93368fb74bbc3ed551f80a24d723ecc21f0c02014413087d9035554761dc849eaa3712ec315477387d61dcaa8cc7ed1005545e0c481870491545695c803d29a904ee09a813b004d53662c0871502a2158c3c742b185625362a89c385027a05c2a88c57f0b0233b2a87c5b90b5a1b32a86c12b02dd542e095817082730e1409c816caa1317bc9919467014a05aaa83c37f071a1db2a82d1971e360fcc8e4550387da10147765501880a100c79c54ffa3423c1c20891b48feb1c4c3fa54fd84de03aaa7dc5a3093153e61b5873ca9ef13fc2ac54738af651caa7ac801072953562bd94d4a9e70d1c12b94f2a9b317c40d144478af65362128c549088e1372126c251066e0932a59c363296521be2af8f8d10dd53ce0ed81f8a9e314cc15e47f58fea1ca2a60c6e7298153be18082ff188953b632f9140a9d714cca5654e9825e0532a73c5e7034547ae3a486a3060247aaa72c61f0e11538e36b9448a9c30b9ca2554df908a22943c854dd8aea49daa6dc8b70e91536608794d4a9af15cc3ae859ca9ab0dac0b3508986d64ae42379088a9a7027c0b254d187021d84a6254b18ae652c2a67c08702c5422e35d908aa99b05e407554cb899a03f2959c37d2565532625a8598a98f153428a52618aea0d740b383810ec249841d354c586b20c4c1d354c384b2076c322808903f15116a2288a8a98304c417854bf87021d7c1d354b988860212a5ac37d04e20e8aa59c10f02c551de2538e548f4f0df4a3b472b86a6118c36087a7115e1caa082c5e9020a1962a58c763259d500e2dc9402a95f15ac39454ad8aea0af2a55c279286102ee0ed80baa94b1c5436c827f272e1d22a51c64519f9526635584cea033096480c54978ae61d8c89b5491912e4192a47c70d0d461d22a42c7f30f9207da2a2c575226d0a4e149815c88b311642a2858ca90719943a354798aba14ac2c652c5813e4b12a3bc27124b151d60ed825903f11cae323856b0e5551ce1b592cea8cb15ac437544f887a11daa26c315029d512e29086b90e195126264852109e901de2f48076a88b20f426f53d388864f4aa21c373248f160c923543786e61d22a19c35b254550c61bd9432a83f033c124541384fe0bf491f54098cca22829f9c19505060aca9f4c58108e522c626485210dae137c4588748a7bf0d849ef53a389864e8a9ebc09927ad4f860ef826b019e19f41c5824ea7bf0a040ca82b2a7bb19943a553d7811e009a9e9c0c501094dee13a819503a14cae2f594668feb1fd445653298fd24bee36d886090834a4c39347818f022102979c6c1247d4b0e1ca927b0e510a9e1538452a53f15d494f52a78eba166a94fd25302ce00f404993d2a4c3051c2cd523f86a248fa14ec3670539492e3d38840913b202444e52478dae1d2214ec5750539490e4518856a47f0a943f2923591521c9a910c1950569162e1ad82690b15483e04e92b8a3d71afc38651bb832a08328bac6d9193544de25e859ca1cb14cc2cd509b862e0eaa845c6bf1a0540fe2998598a033199472a50098d721aec6304fdf84320b4a7c6c8ad105e163279fc6a908e539662b388569caf0ab432f4e55a54e1d2a2d4c7150dba09fc2d4432b87120caa535d32b0d9922ce45a88a510ad224619d820c8f7b0e8c3dbc33704190ea61c0876107511e5e2b386b90e4d1e4635c90648eef1b64925473185c21d32354c70d0d471dec45b46698fea22ea318c83d09b516a69cb874c8b170df41d444d18aea4f6a240c6dd0e9111ce1bb86d90e91119e13f87f288c70d342b28089087f04040ae432b819605ca174c31704f20eaa173c77b11510b8642488ba854f1ff4456429d813a05a2123c20b03c61952122c045268108fe2ba92c2837715d40b4417d82fa06ec02f805d1d4506ee0be8ec900b63a9a0bec04f00a2014c80c416180a20ff4303807326b20f720adc04d00d9000e0309260800306ec0be8f3f000200a40178031213646ec2f39466800305840008003092a47ac79f848d241e0fe40ad807082c3000400181bb092a47ac79f848d241e0fe4249815b02fa39643c28783259a4bbc99a908b26ea43942d0818700c607140e081c7226e426c8ba94a5005e4da499981931f1a490c0f4829700fa402401e93ed23764cdc22280b302c24a2c2ac80f5004d06ee0ad817d00063cfc1f581bb076e106c21391eb244208fc3c2878325de4cd4845937507b243942d084eb030e018c0e281c1038e40fc89b909b22ea529401781931f1a0a5c03e804124c2402211fc3eb281108a603080f325f5070e30381aa83773cfc8dd803102fa) (q (ReplayFast.packedGroup 6 0x59e62468758acef3f7c3f95675891a4c3ab39c3870dc219c43ad470d8db61484386446786ea119ab38c6bf1a6559be35c8c708dc3172437086770eb5312eb378c4b18b159be18082fd192559b613f82a2acd7542c37655178712036ca8b5669803a003c056445d81b611722c5c7650b151d362c1874cacc709fcb3156678fd2567ab32c5ad0cfd4a8e1bf92a2acc71c5436c82268ef31de49995661a4ba491ab2fc0b5047a4c3a35ec8b5248d1ade35286ea8b571adc35e85aaacbb040435f82a4acb718342e44c4b85fe312a41dd25d27b91a7e01e883b0d3d4e561af83a68c7308f413d4241848218e22d4c3750cca160c2d447fb86ee1b749ca848086471fec4578724846b19948be4231846a0c8c1185659a52e595e9529246acab179c10752f38ade040497956538bc61b22b28c56f247d593e01f803d0565582e6a0960b197d350636c86db1a81593636982d4ac971b6435456498ba6064ab23c49f07c2131ab22c2b700860ad2b21c015001602bab20c021002602aaae5c1992b9558fe3238d20ac7b179c2f182b8ac7716fc2db86eeac7317a432b53c7a78e1c920fdd3c703f558de2f686568e9b1b743a646758cea19ec2e44f898b6e195a7b4cf690e063e22ad3c71d2b4d58d601e803f057158ce22195aeaba715eca3995d30c6602d2b18c6a525561b1ab17c2e109e1576e94595daac5b1994728562ba51615e44fd5629856617c415b562786aa1e5a2a4c4db0a92114ab12c2550755588e2f692b4859b0de43e982ccaba30444ae8422786ea49743f482270fe5588602093bcac3f0de4b0ec6650465586e311869ca7574eac69f413d827a05d2b0cc6170dd54eae9d58cbcac2f186437555ff8c1257faacfd59f02e15856093816e840f15ec95c82070e81574e38c958b016a1844ae947b78f6e0e92b09c375290558461bf83a6ac1f185433f560da69605bab05c6d7196558261f88f08ac0f0a041765087a10e05c2b02c3610226028c0b15603914649742405601a69605b20d0c361034157fe305875a844b0b0411255fd87c2125aafdc33b041557e6330925d0e8d06860d085e3056957de45a8480abeb182c37555f3899e1562a43c379248d08961ba82c7044a521aaebc1712bae05caaf8c7ed05ad57be1c083a69123068444855ed84e64962af5c37f24b157a62699150abcf160c9ee527f871249faaf2c5790f3922661c68898a4eb02d4ac5817102e619843698117016e49d2af1c34b0e4d57862a38748abbf1b645d255dd86920d1c58655dba69605caa41c6d92905089e1138746abb3184437955d782424d2a0fcc63f03f157561f0842c8c7318e4ac355d3a5160eb2ae8c1990571573e39682b6ab9b1ac4ae1422d816e08b2ae5c111056557262a6855308fd571e09595988cfb11448a3438b8cfa0e2a0f1c71f03c50b36166822e9ea7049c7a955c58c86076c0fb542f84fa1fca113c327044e0b4a06ac0d5285d570e0cf8111057157063f788aeab7f0bfc5a155bd8d8e0ad2965c6c7056d19269658648ab77042c0898026ab7317c4363538389b24e0a44cc8992b6f018c0b941e383c60d02adac33b06620ad2ad9c109004d54761dd951c945f28ac51785c8a5bf190c5e3438b8716036c96f55b18506009a372c36124fe4a7414285c88dc31b9437055af82ce56bc0b455a986e256a2ad7c03d015d56b60b48167007a4ea2ad5c19503a556a61b78bfeab4f0a141a055a58b6216b4377554987765522ad1c067113156869348192ab3f045c16a55878106079aabdc38d0eb51b8637085c8a95f1904a575577832a076280cc379203102e601b80b8a55f19e495742d987e20b62aa8c3f72aed14fe2fe955084a314fc128552d87fa54b297ec3f725f952a62fd94a8914f011445355098bde54229eec37927b94a162bf9284aaa71774abd54c180a6554aa14c387298148861b0922090ab015ca1447178e2e21520d9c267036512061bb8480ab0715c4ac354bd807652f20e1c05f038552fe1af94be8c5b1024316407f807201fa953c573254d49f61a5927c88e317b423854f98bde560aa58c35f29614bc62bd94f8a11f01ac978464f808e423a325c71906d61d04327864b0ab2132c2e452af816a562c93686110ddd19e61bf950a83670e2c33c81b3255d56760b49515015d12062c18480ab3710f425a849aaa134dcc2bc9508ab330e2406d81748a13185c28483e8a53f0d9c94f5597813a52ca9d5c13d275556562b884b50b2d0b3692e874b0e8e151c16687f2ab270cdc19682750419564606680e6ab1f096c99e558d819a05ca942c51d250939561b9866504b63952ac5c38d0ead46ee19d832f237522461b08891056956261a58796ab0f10f425a847cab0b15e40b45537871a05d2238c03f0412068a1e3c46108e2156216cc0310ba217ec03987850f064b3499a83c70a4254da16bc2d906420b5a848d09102e14dae028936aab0701141e955818076177c1e3557f8a061bb2a1ec5e9287955f62ca8764aaf70a7c0c95579851a197aabbc05f25f955d62348654aae70c5c0e8557181421952ab7c2f120954c7602f931c913f017c44f556d8076177c999537980364de2ab5d3e50f714c76303931caad317ac020847507a5559e2e89336aacb181c4465563882e55862349014aabf17ac9b9555d902e556e3c68074aab30fac038407b8bba) (ReplayFast.packedGroup 6 0x184c6f657618e3e1c740c283b70be61722bafc5f10df2392abaec7952eb71c0c72957598c2219fababc7070df6381abaac6f51c095d4e37e8e40aea3388470883f31ac55d3e2e885cf1c2d5d362d284bf04855d2e303885524d255b2b95c35f2e555d260f893329eab07c47aa57478b1e168a5dfd4c502292b665df8af70c8e2b625dfc6450c862b6a02ec05d09de0f7a5aecbbf053a2d72ba2c2970532403aba1c41b20a95d0642384faa6e3181c9b8573f80764da2b9ec5ff10cd5cee99a83deabd357a48b75739916a2294aa755e9abd24602b9bcbcf0c8e346ab98d73124895cd61ac96f107495cce02a9217053245a23dbc35b0f6d5cc691184d323795cbe1ac96f1074d5cb61af873aae571d8c39e572989721662af1c8972bc5112629586b90ad61c4c264857f28f2216c42e866d114a136c3938723063e11243fb572784e60d6ca18572587124c3c0b8812101a95c8e12e8394ae4349b4527571f85f60e5244dc849113519de33b8496ae3b0c0493253978e2a076c9cb93dca88b39643609444ae371b5c27c56f9adf2102c1ff90f6840f0da410342d980a60b62a96c02f2a595ba61a496e8aba30c54ae8571986ba5842aa9c0372aa55c5e01780548c9715ec32547f586961fd2458c583116152961bb94a4a3d70dcc8f5571586ee2fe2448c5e311215c4e28296feae230dcc1b8836f18095c3e77d84031e4d5aa686e8fad1fb2087c7da50dda1ba5aa4856570d86aa1c9ab85c32d05e1552e1dd954aadd30d4cb7457098222067c1595707802a002c0595705819a03aa157c109055d5c0e5618ab928ca29a2b80c55709355bfe03483e8adfb005400580aaadf7186c2e456f9a1fa0fcc88656ddadb63becb6e8f26adef3b7c76b83f11db15bd62d683e8ade70d943a056f1866a0cb415a56458d625912b70c1852dc15bbe2bd8740ac6b58d49c556ed87725bae2ab8496add30d5c5db56e788164652b72c3bd0b8a16ec3758510ab7756ec0b356e3877a17142dd86eb0a315b6eb6d91a307e64752b70c18904195b7eb6d8efb2dbb0fc478556db87fe102c8c3549bac6a4ea2157c4cd2935046e157811aadb3157c2ae8ad29ef307c40f78f78ab3b15ec95c807d2b394fd62f493f50cb95b5e2f185e705695b561888768ada729e4547825715892d862b1855f0aba2d82b68c5250a5634bab67ce731e3a114477c56cd8ac6157452b56cb8aee11dab5fc283067a0a14af9561b871a586c0b848858c32221484856bd830a5af2b0dc38d2af6542c93696bf2c355b26b2780b2ad8f026c013549b8506526aa95c5ad2a555b162b0855f15b55b0e55b817714a55b06abd838d20aa05c2b5fc5c70b7a1bbab52c3152d4a07440c295b28cfb19f48b055b3807a56cab5ec18703a15aee8e391f507fe3c62a2dd45b092d01260888048ad730d241a3834b1621503638d828128195ade088810926955ad68dd96b3862a4882b58c5250a56337ab57c3e90b72133ab56c12b0a6a144ab03c06100c6581ab55c34706962572ad8c363253a56c41a050dd8446087486e56a9845644a2b53c5b90b5a1b1aadec185031656f2aa3c1952a8d561604f9584ab7b171c2da95bcad4b0c540a781d727fe0522b51cf5d03ea415ab50c3e9092d5a6e01585a69a3b15842af855d1a39599e2a680fcaca30adc35292caac530d1c1a58a76a59758a4965561d8afe13c2b0dc12b2bae17142dd86eea7374b249425395819a54329c9c0170016045296fc4a52c3549961b99265248d4b5e2e285b30d9908961129474a5630e14ac6483b819a4c3a03bd2f100ee51ca112c83b0f9104f611a813d24da2abc54e82fd044a5a6c9cd4225953a296c1a792d7151249b4557837504fe0e043ab86d315c2040435f82a52cce1f8209ec13d05f20c2c11a82248fab4f7495294ae8a8f1aecb28423586fe5632112caf5153a2bc4557827f0db20ddc1bf817125b2045c54482d52726584a09ec3ab04f22bd41368a8906f22bc454e837f027a0be41858aaf02e209fc36c92b12c2504f61bf827904e609b454e8255272a29cc54481db15ea0de45788665069a1c545798643046a4b7c45a87d527ba579cb0e822f0a8e2ba405b8225027a2abab23c27f2c8d5a7e1c094c4ace317c4364566facde59c4640566f8d7659baae9c38d0e360dac94e95d2ad3b028c172c10d02c503de17280f6ad37562c1ae9611071a05c416f930f016a1c6c07b834104e60902b4cc317297d03de07b86acad2f0c540cc81d08d5b1ab4145443f869e10fab4ad2d918195a0696c827a887f15a421f5243ad02490a0b2c579021a0592b49d26509015a461a582fb1cb25a3e93d933cad1b584c351870e8b53076c2d44235846a4ad48bb474d86fe05c2191c3770e9907b61a681ed05320a3c19150b5845642d2b45c34505495a2608b8860ad0f190c93e4165814a0592af0cbf305f62ffa113d25d0e2a5784113568586961ca267dc44b19f55a0e2ee9332ad030d44b31d25d2cc6151c23942d184320b42b32d34b2c2a009a9a3c617268d591e0ed834d0ee14e6e1ae939aac7f591c24d42958f961dc414a81f6a5bf190c1aa88a525be150439452b5a56a18ccb3252df83b60d5438987cb0ee20a3cae24d23a5be348c5ef86451a914b7eb1f864125bd58feb1f8bdcacff4a742bc8863087a4a3caed567d86d20d02b3dc48d0f39))))) (q (q (q (ReplayFast.packedGroup 6 0x35e423a8e529b4f08146d282031b4e5df4720c5f30e3a377e38c86c69b4f0ffca344da58be6080c38e87191b371b1c43dc7031ad108162f983b704061c7c2ab8551030a08146ae934704431bf46b542058c3e075c102887b0442388a43dc2050406187c0eb85f3076e1c7c2ab8551030a4d1c11086fd0001081610182051b4a17cc0c283b70aa21c7c2ab93470dfa5d5c72042058406187c0eb82052ec217d40028dcd00a21bf4714887b10e221d493382f5288e0afc6cd8da71c3d366e38d85070dd921ee6ce853e840b5d8411082051c461a0471286112ed50816bb085f3076e1c7c2ab8551030a4d1c30986fd1cc21a0400042039ab237241018df72ec208146fc860d0c26075c6ff8e031b365d843068dff10f621d417a8da51bfa369e20980749b4b10642d2487baec218346ff8d9d10f508161028dff039635c64ef8e08840b080c6fb97611ab23724028861f07fe075c10283d110f714fc6b8420584423804340868d1c0638246fd86111c0e1c6438d957d2ecd080e6e482031bf221ec0eb8dff0ba235641f9860700a208146ac82d91bfa1c6438d82211c021a34704957d1bf521ee6ac82031bf20fcc6e481cb1bbe3694304887a9b4b377c6e482b110f750e470142b18e3e1c6c33f82172639080e38f871d030a0ee41018dff0bce596a101cdc9000a35641018e070c0a0ee430f840b03ae0ac43098e0310f64d946cdc6811ae30884700487b881600c41edc05127ca21d2158c71f0e3a06142e4819b1ae1080e38e871b0a1e017630b86e8800b0ce419e82ed00ba072c0028d591b9237fc02885fd0406381c1ed82b11bee21ec38e871b26ca08849548da71c0121ee43a82f513350ac66ac81cb1bfe0f6c028871f0aae15440c283b70be64d1c6fc83d12ec218447018185076e154438f85570be64d1c6fc80471ab2072c6ff83db0e3a1c6443d8e0505620654b38487b8bfa173c38095510c4a37f46fd86812a5e3802158c64f06661c6419e82b12ca10f6e20583ff1bee37e430b9760840700146ac8dc900a2366c02e81cb1bfe4fac3e282f504060f6c1f5840b0b4a37da1edc6f51c0a0ac41ed8d8e840701740e580051bfe37246cd93eb24ce21c42fe8d59040621ec7008411263d35c638e87190dea59c4702487b80ba072c0028dff1b92366c9f587bf259a356410182011c0235c46cb8df71b3a17346e48d9b27d6499c43886d30bfa21ec3128da51b4f1a047014d9780561734a91400580ba072c0028d971b4e374c028942d0f8a0bd49e78e11006201b29e7c1cb0e3a1c642f993638df21b1c7254da78dfa0012110c71f0e3208826d2c6132ec25dd26d1ce1f1c1e38f430997609b2f072c37e8d6287bb1c7c38c86811aca08861019636800b01740e5833d06720bb438e871b000a0884b0c8d6a84430ee438f85570e3a154438d81850442374c6cb8ddb009e185c9a397610de617c46e585031bb2266c6e883dd0f09088602882210c2e39346d394010f8a0bd44cd8e1900ea36761f585a49337102c9b1422180a20ee438f871d0e360614bb085c90be20884bbe86f30a061c7438d85550dd61452110c2210e3a1c6c7268e111c961bcc01880730a061e1471c83dda59a18b2110c71d0e3608847268e110de610242818e3884431c7438d84130816386470785030de5001602e81cb067a0ce417682212ec20014ba883dd0f870ffc2058e0a87bb266c6ae400582fa1c7438d80050dd635aa002c7c3000a0f723e1c71d0e361bac6d34005858a001443c94011c41001638e871b0f861f149e782f5000a01cc27380310de638621eec71d0e365db2110c17d00ba072c19e833905da1c6c2fa82211ba635546e68ddb07fe36743c1933528a20f726cec3ff00e9088602e81cb1b3a18447268d6b1b4e38a41ff940104421f126cec17d00ba072c19e833905da18746ce82c51b4216b438e87190e061b1c6d24d9d8bea072ca2387c30f8a4f3c17a881f2ee6139c6d18e211b3a35740028dd787d6102c2d28e0a9b470f741f5899b07fe36662d2975093370fac6b183f10b4a356a02ec33d06720bb42aa81d72bea266c2fa86090c1a146402e89df1cd101760be8339067a0bb4bbc805d067e0ce4125871b1bc6373471282c7043e5e1202ec33f0672092c38d805d1b2e375c16484ef2f0a32e43328cb480bb1c6c9bf82c70f8a207c02e8da32f0a087c6cc578597fa1b5c6025779867e0ce4125833d05da377c6e48d9b1bf2380c16784ef2ef15e0e70d83f31ad9266e0c2833d06720bb40eb85e72bea1c7c38e97610b9215541dc8519067a0ce4176978313365e14bc38d6b1c520fcc70c57878e36269416382cf1b355e166aa8dcd07e6372abc1c3b9067a0ce417683eb10f6277c6ee85550772146438d8e69058e26964db86d71349277e19983390e321c6c1d1876690f737246cd8df910f6381a4cdc5550772146419e833905da1c6c4cd89df13e61b747038ddb058a369abc0d77f1ac2387c1f98e0eaeff5dfc6ad83fd1c155dfe1f784091ab957d638e871b2be95deebbd8df8aeab5d54703977d8e063992baac6fd2ea95dee3818e26aef3087c5fe57779c121bf47345753aeae5d4abbac4891c195d4eba98dfcaee71c6c37657718d0a30aabb7c33902e15db63758ddaaed71bf471457699bf2017c6e457678dfa1bec6fe57658dfa37c2bb1c6871bc6) (ReplayFast.packedGroup 6 0x199c20c87f91af10aae15584110c4a1a4cbb142ab8e3e155c2a88e1d1c664d1c71a4219800a0844100926710e21f1417a805903925d3c10c826384c610442058e0c84c717f431282631bc21a4c7064219800a084410087c505ea014402c899b0e321c6c7058e170dea386c70c85952afe0c2c3b4420180a2016400281c904020fac208841308160ffc10c8211078a06640cd82ab08723784705935d056110e60288439055737949bb935d055510e680a83b700a215440c2952f00120f449bb935d07b61224b3d8d8087b71c7c2ab85511cbe38949a386f51cc10f4638f85570aa2378c6f7934726a90f161e28de102c237921e2d37726ba0aac0b08e0b0563122470a416182c2193a155ce311c3a12546c14161808e0cfc1998160845317342e78e531c66558c71342199bce4d746d14201800a1c7438c805d000a072402c82010452086443a82f504c6014400281c900b20804114887126ba4ddc70a8d7f092a4fc470542638062509210cd74f00a24d749bb85fd288e0afc10186250d260aac37a82b100620ebc9b5825b043201449ae85fd288e060ca12878505ea4b34ab3826328210ac638e871b1c324aa470a42ab9cbe38cc2468d8884c71c6438d86bf0d721ad442984390e2e22d4b098cf906223222114c5fd00a2511c15f871d0e3608446f786f50e0237c46f386eb2afe08a46f142118e3a1c6402e420180b200140e4871f0aae1c742a88719030a0edc2f9820104224d1c6f886f500ba37ba108d76100a2378c11482111bdd08a638c871b0b9e1bd43808df11bce18446fa8ded0eca4bf42ca8de4842317cc38e871905561b3a100c05100b217f4002935d040208a4718869304220aac1548e5f1b26173c01683db0c490846028935d0be60edc2fe9447057e1c7c2ab85510e3606141088e61268e389403a8783266a51449b8421180a24d7438e87190dea0842114c05900a20014114941900e908a6bb086110c261c7438c8e290dea0174713420180a24d7402c93772ec20804438887505ea199c114861304c612346c0426380b201441e88200845317cc6bb948d27e23892100c05126ba5d842f9804700b200140e681c90e3e1c7438c820304021844728952f08d238f432e87012b560846b388e5e8403080c028935d26ee5d842f9871f0e32084430982012aea0002108d7610c3a558c72842038d1e14fa100c6f52ec21c7438c861d091a362402ec2ab2ce101661008005039a358c6e98051039237a438e871b00b238b402e82031c92125471094150fbe0afc018802b005a4aa47088d751b22393403e82cf04523682101c7190e36180410f935d0d16098c3e0838f106a12c42c287691c9d017600281cd039237a46b18dd304020164716871f067e155c38e83390aa21c640c282491b0e5c0424c954b043a184cbb085c91c2217b42f8819b1c8e513c725844b18461aec5f6405980a201647108489091639246c3860126ba1f147d182f507890166a1c805900ba3922100c005039a358c6e98051039237a46ce8e112ea200c42028e2d091239249ae87c505ea122c0ad8d8682c30024a97821080bb12346c340058562017410180050e3e1c7438d818502c208041dc85c90be2392c313850f0dd1189e37c8e4c84030ac402e81612ec2374c1018e212ea200d4726975f0c4d05863c5805d0562374c02881d7000a1c6c2fa85bb0b5a189c30b86111c4239240b086ed057e511c3e282f5040235d401588a780e2227e1f58d9884033924710803f0402068c4538d87113e0fac1fc9751112638b2453c201007e0ccc2a8818500c201f406e95bb2779058627385071c720ff40b0889f005200c4015802d1b0e38446ba8d9100c2080406e88a72779189e02e82b10406393438e871926c50ac6101800506660ce419e8555030a072c2f382050562182c31382ef1c824f3c28889df074a4cc438e83330e320cf40a192caa79f0ccc19c871b13be0e949e78ca119364f9636b8e68a79f1c6c17f8cd10db239a2998d4ef19160bf46284e41830a179c10285a513be5e0c71542b1830a179c10281cb0f16080c002871f0e3a5d842e482b11c1600c4a1f871d0e3651846e68e29136f50b43e282f528490ac672083f326620ac419e833905de1c6c4db89df1bb926de16389b70dae4c72158cdf11bb60ac4a1c8e60a6631c7438d9460a63b4cc49b84e4193be386a3c5c05d040600140c28d630396179c1028d5d1c825d843c54e419aaa181c02f8d57067e0ce438d833d0c1618241778d6b0496359c9bf82c7043e1f14bc2881f29411e2e1028d5d1aaa1c7438d878b1ad600d4bc08da78a0e1ba201ac60700be1c7438d86e9006a1baa3c5cd5d1aaa0b1ca1f9414840b1c7c38e83b92cb5017610180050c3e075c102878b1aaa01746ad43dd807e0804110c0dd275101761ee8d5d0e0e358428282210e3a1c6c02e43dd8bfa0fc437e8d6b1b4e1c1c9b287031ac20f746b48d6d0a0e4fbc6b34da787e2017c1e8478b840a080c002871d0e321c1c37e87032b721c7438c871b2e9e38fc7328e671bb2141c3c580510dd2397c30b8e2725fa55f47194205840608147208da58e0e1c0c71f42058be6080c38e8719040a1c0c3638dd8840b369410297610be6080c38e87191b4e184436385f3008e0f4c2d28423263a4c7e3818e32a63b0ffc9f888710e06397c34394bb0a7e)) (q (ReplayFast.packedGroup 6 0x155c24f4005867e0ce419e8005038206f40df804707d6002430d908f2ec2017406f8d63080a102471680591c71037e1f5908f0c360cfc19c833d0816101c2018d6100b2357a02ec3eb211e186c19f8339067a356c7088411082638347078059a5d25c4c281956e8013011c0048005038235746eb8e20808f002400281bf0382037c6fc8e21008e066c0794047833a017400281c10012037c71080591c3a06f46f180470392389421d92f683931c7c38e936d120212ec4f3419d80b2002406f8e1d000a06f46f181c11c421c7c38e87190d1e1a247118e250bda1954a9a84b709662392079c71d0e321c0cb388e2681bf00140e081bf008e01640c282110be2017430d976f01be38b498f8dfa81bf1eec03f80311c9638e4aae938480ff369470287011bf9017603f8009000a06fc0e081851c1637dc70882110be2017203fc009000a06fc0e081850be65d8410886191bf25dac7104059801200140df81c1030a01642f882111bf2388403f8e0b2ec21864bb5407f830a001402c85f10422002403f8e2303823884023871f0e32037c222844d0cba08246b940df8ba200c4aae933680ff00140e08009030a01642f882111c4206f46f186930942155c2a8863f00fe11dc2178cfb1c1501fe0238005037a00240c280590be208446f181c11c425d842fa843b0f2901660238005037e06f40e0818500b201fc10c861b04225d842e5819d01be03cc346858881e738446d080310896013c3ba40df8422172c03580f30452072406f8dff1bee38146c7868d2705037e1318691055212b403a844b05ea037c70842a9aab620da131d7651bd108a6035814f01e70ee40798027067203440b9421980fe18fc02c8047001200140df81bd038237e471082291bc501fe03f8059008e00140df81bd043217b47008deb045310ecbae421980fe002400281bf030a5dec108c71f0e3a0ee4b7d407f801200140e0871f0e3a06147108e470772186c1084059808e002400281bf037a070438f871d030a17d4bb0805900fe388472383b9042317b42e4407f800a07040de81bf008e17d4bb0818500b201fc250871f0e3a08442f685c9077210bc4f34211aeb6380203fc009000a06f438f85570aa2061403f86930bf2378c6f88deb077217b49a3407f801200140de81c10e3a37a47108e470d160ee42f695351c91016602c86910d1a37a202cc0591bee384402ec7031c2d01662d0803108964cdc40888350959011e0048005037e070438f871d030a358c6ac8d5d0772186c02385c88013002400281c11ac606fc6ac871d0e32366c00281c10012358c0df8d59008f17c443d400987aa00140e08059113e00140de81c100b237a40df8dff00a60f5438f871d008e0edc2f9976126da18647248e4d00fe207441088350f1a01740158d750012080e37f8e38801300247168243088a551203fc0472ec217d431b4047800a070402c805307aa3844018804700bb00140e088a6808f014c3c19335008e39343019374808f014c02384e707b1016602c8005037e06f402e807e8393141c023407f93be399a02ec71d0e3256e202cc005037e06f402c40478e3a1c6c02340598e0635c2023c6190dd1001600281c900b201746e38d55008e372c1018dcd05b237441088873259a01fa108c5d10e321c6ca548dcf2afa377203fc05d00b235540238dcb081600141018dcd05b237441088dd900fe051c6c64203840637441088dd904321bd46ed42198e3a1c6c10c420387721c7c2ab8551030a1bec6ed93470be2098a023c05d000a01640238dcd076e06142f985510e3e155c9a38ddb04221bd46ec4047808e01746aa80050392371c02c81cd07aa014c10182290866373c34993d88453017400280590392371c6aa82031ba208a4015802d1ade363423594f904c71c046ec422980ba001402c81c91b8e35541018dd12ec2073438e87190b4e375423487012a563764ad59670840717cc1018dcf0846224cab08d6f2d363752101c2111bb2173c1ff843b2951080623880ec82c31c7438d961880bb05844389267000a072402e8d5700b208446b486f50e0235ac6b08201057e0b7c9ea8d5084031c7438d957f25523574a498d6682c300140e4805d1aae01642fe871f0aae154438c871b030a08046ad83b70be6080c1088d690b9e1bd438086251ad635846b6934726a6357c2ca96d502c1080e38f87190d261a3c6af95751ac9080600281c900ba355c02c82011ad21c046b0871d0e361bd46b58d6d04060fc46ae82198c2e140c37442038e3a1c6438d92f71ace1d9c18592a884030844002405d80b2080402e83ff00a2188202ec20124ce21c43e282f500b217f400281c90e3a1c6410c820304520174bb085f3076e1c7c2ab8551030a0aac2e78e271c7e4d1c37d8e648453080c108974f04c5080e101821100a2266c70b87011c1d080e38e871900ba08a42d28203082e378a114d5631c4e1c0470f42038b4a0fac20b82031c450866100926710e21f1417a87bf00b217f400281c905f20ccc2a881850a36084410c83b7008e17ccbb0822905560584a978009060e0aa40b583d105620f1424486111c4e1bd471443c58d1e17f40c1833f06721c6438d824b07b6087c317897718822c9461f8c01286a1b64359949085631c7c2ab85511ca6388c9a386f5000108a602885cd0b9e08a47138e530822) (q (ReplayFast.packedGroup 6 0x1e9e51a89fb0b8216cc2e29597130a197450786c70d720c548b9464fa9aa1714327830905020d8c965464f938e28d42d985c5131a1b2418086bb061e13063b7918087b715e4a6942778da60ee41de817124da14641c68d41135505fe4ed893480df23ec174827713f605fc51a806f126a17142d985bb0b8228bc3af8a3b141e04044c687a712e619fc33285a10b8a16cc2dd85c1145e0edc4f0862b0782188c8d8427782fe28d4037893502a203fc13b895706a627fc13b895706be17142d985bb0b8228bc18987a705d252fc4b98a3b0e2a0de412c81db07b618fc39682b9056e063413e948487b716ec2d983b907760edcb6592bf0982038c4f0862b07b509de1dd83b70ca6028495f417f80de24d42e285b30b76170451780ff06ae283c080898d06261e9c4b98359141e1c842d985c50d8e4b2c3cb82b9066a22ac0c683a30f9a095413b95c512ad01be07f94d506ba059c2bc864f0b8216cc32a85512c5628d4a318087141e17142dd8a2f076e01bc4f083c1094a466422b84c7105a0274455946512ad01be07f94d506ba059c2bc864f0b8216cc32a8a35141e054c2e2838f07720edc1f586c70d7247a48dc80391e7a014c0bf806f0f5e1e22420c34b108126461a892931cb11f0e07f85b30b8a285c4c887c3138e0c4c3648a0b141d285e07f8a0f142e263408094d51269285e18a89908f870be407f8a0f146a0ee41de85cf13c25ab450f85b30b8a1ae4ac486c711521dec3e18521289604a48ed84ef2075282e18686790f8527fe4c689db8202283a4c8c0ff029d1f0e4d585bb0b8a0edc50f86ef0a421b6c915900509b246aa1d2c3a50e671c642bd928a874b00940098a0f022a0d94399873d074a15dc4fd4733804a004c08a8a0f07720ef44c88143028e1cccb7185190ea2542a399c719135616ec1dd85c5077a287c37786db13b61ccc3e189fa93b716ec00d83b7229e40bc1629091218d1cce50f89ab0db614e42e285bb0dde1ccc19a81708e6724d44ed873313fe022491089568e671c6422580010e664a2a4edc44513b527fe7bf8f9108523da24edc0130042488405949918e3226ac2dd80130b8a0edc0108991143e1bbc29086db23564a2c2bb873313f60004228844b1f0e47f405680b301c65ad24ebd1bb244126462e789e107720ef4b5643a593560ee41db83bd074a264428996e5028252fcaf482ff138d26464d585bb0b8a287c37785210db648ba1d2c9ab0b7617140a383a50782278429a8a1f0dde1b6c8c182ff2c22271a39dc6b9141d0e961db91c30d7e26341b2873b13220c541db91c322a20ae415b8703066a0a048da89ab03960bfc1d289c693230edc1dc91930b7617140a38f0722a21be438191c5236a54a48d083f913c214d493686ee8c931ae43244985946a191c4ab453f8a7e4a2a324c6bb130914fe19e8333000a14fc4a88991000a37141db8e1b0c9236524c8c33912ef050c0b849518576051c15a48a78dd24f9229fc3b71c3639142698e450e36082450783b9077a14fcb7281310a2522861dd83bd1cce156244fc85d0b191b3e98a858c841308242dd85b30d9e18aa43dc67f2c591b3e25c867387720edc21645978ae61d742cb4499891a167a236c575096110ae2b98719251508262e7820911ca0ee41db84b90855082610483b9076e11b4262842a88db19cc2e789bb13ce2d744f6832b12da096c41d89f30cca126425084c31142275a104c3170b66009400985c50412167c1d5887b27620dfcb8c80e10b360e9c2b9846d06b60d645df86cf120e16cc00981a30c420edcb98909d22ee5d144c2487bab2a082610485f98ae25322104c763062e173c2e085b3077217141db8655041210ac4f389ed13ae190436389db0d7245cc9198707243d08262fc8763062e12e410446218c4227fc323895a8c4319043218950841317042d986550b9e279c4f689d70c8238ec1048e4688db17042d9846d0c4121c6887905303ea3d62429c35b0f7920de1be935090230d6c95147df872643da3e1c5770ab11e562ba859a8f1707c4ab6477583e25d2a394c48d234d17c62ff85f08e2f49b4971462783de3e0a2e7c3b70772189c2e786b5adb60ff4209840923111ace1f783fb1df9199e50b86bf1321193e2e085bb0b66171451789fb0c8228d2324c4d9053e2612313c5b30b760fac31383b707725b7c3158f268c4f16cc2dd83eb077219241f786268c930edc1dc83eb0b7616cc77b8efb07f618ac77e4637880e3c32313c4070c563c32310c5730ca911ceb2584728c3b0e240b945fd8c5e19222fcc3bb077a164c2ac45f3a4d24da22f8c05f043e52049ae45cf87d616ec2d9862a8b9b102cb0442a78ade0a9caa745a784ea065410745a1897612622c4c591251512661dc83bb019a126229fc525141512c638d928a895b13641e444778b5a16dc32c421b809e086a21dc5d30c4910e614686c887b75be4b7b43d186aa190c2b08728878b49b4b3542d98bd21cb49dd42b18bb25d22155c5732e550aa630b888284c713ac6d542299c121c1c72742198aaa14446aa8d6b1aba358416384e9193508263838e00839301449e841bf8c1600d20ded3350bf653020cec71d0e36186416e86ea83371c7c38d82392c1d03ce02c8e5c81bf1bdc00040598b2a016202ec7c31aba0fc46ad40598e321c6c3b24047a6a6357c1ff8e1c8013) (ReplayFast.packedGroup 6 0x37146b6802f0e3a1c6c17a952d1c8a05d473393690f62499c0e1949f1b5601842838d8b0de608ac3088e6282eb1c6438d9630809737740258e09000a37146b6802f058e4dfc3df92ef26d2399c0ba80691c561884a0a41759c1200146e28d6d005e3774025937f0f7e4bbc9b48e670f8a0bd46d5821b0c4205d47154621a4d65e0a0bac33900ca05d22e7c71d06721c6c19e82ef05da182c6d345c58e3a1c642f186c68b7700146e28719051a0a6432f8e668b6716b437445a18c2200d2258d08b20123192236c0f5251e0cb40b3433b86760cc4159442b8e321c6c3b343b980260244b6343a58026025c9934277802617b4a9a4209841209dc7ba844b1ed509de2278451232908268fb8f83089a4692037c38502520c24a5b40138b761714009806f041214cc236857529ba4b5c374926d0856269494583a51cc9068e36b91ea80df01bc1dc8277002612c44868373130a23d4a9d81a311de1b5c92391eb116a235445284472b12241a009c01307721ccc03789e1118509de2d985a10b6609dc2e7806f097a55222e7c013096226ec2e785850c9117f6065930a8b8320f441545b3802623821ddc6b90ace22c21dcc27707720eec066849e8a7f1b3c9ee446f8cf2506a182c30525fd03ce2c093dc80bb3edc85a913c80270174139801280bb0dfca198012804b027410540218d9e4fa200dc75f20ed004e258802500260c5c39987652e31004e1ae801b01e6004c01092b90af6111c057846f25ae1d02012c02506be006c01085c125b2079c02e873300de14fc1bf86790682068c13e88c91186233c486890102a20d4c2c4c379272d14feb4c8025804a12c613b873a804b1ccc0798317004a004c3b2837f0cf212c45df814e89631d942dd85b30b8a1ba429c84290d8e12c20d1c5810afe28a200dc01b062e0ba413c80f30e6616ec2d980130eca0e0492c81a32a36076200dc31704f203cc2dd85b300360d7c959943125c6546c0eb44b3914650bc1a0447f86ba50c21dbc1f503de4472079c2772a91017613b83b92dd61c6438d873300ba173c03780f3094212cc4a689ed13e6279c2c0864320324b644b640f38e321c6c39985c10b66195c31087651cb901762a885bb12c201742148059284214fa02ec7190b8216cc32b847f01e611141dc83b712ee0174222800504ee0edc2c48e151bc236cc708868103e2256a2c4c00504ee0ee42fe89ab1c4a36d434085f70b1117f62eb80051c9236ec6f48685297a07c42fe49ab8bae001413b85fb135636bc6f6803b0d024af24d5c5d70d1e162495e80050062354a4bbc00504ee0ee41db8deb1c4639446de8e131c8e1a242ff803b0bbe0fc495e447f81e626ac4b085510e320eec1db80e1138e11fc4bb9640938f17042d9865692ef0ccc19c855112ee059a079c0f312c1197619c934881e7170438c85b30cba188407949ab84ee54724b0c2772dd91cce13b83b9077608243998595092d248619f89aa8e6709dc10483b907761ccc2c7849691cb0fdc2088ef68e6710ac39948a1a54a5192399c5b30b8a1b1c29fc53f114119ce002820a8ccf45a41c991248c93261429c45898ba200ec95e44c18ebe4b4a258c4b1098248f437c917089831bd438191828963460492686fd24750e96324866684ef23941d2827711ca19cc258859100de1ccc260892110762782260c177098111ee25a94d684ef23944e382350b1223943af871b04ee1d844b0967508f525862be928a8c43188452089610c8a28124e3c5c5255d09de472871b04ee23941c089c704f227ee18b8934938f16240098021015e23941ae83810ce605c40a181628b1323944e383810b1219cc9a482731269276e9f887b10f15271e472858908da1ccc1d24589938e2394339858900de230c4ed89e182ee23824edc67311ca0d6c1c0934925b50ea61ad83a8938f20ec47245898e3616241d249a5934a1b6436d8a2893570014106498daa0253fa02ec05d2ea123962e085bb11c91cce399876e8ce716ec2e0867311cb4b6433f483784d220da23dc5c10b660eec1db964108f211ec2bb86568ce74c3c472848d0ce524d61ae83a291cb173c41d88e491f7032c98747c3869652ba3d3c3ff1df11cee009961a898320ec46143a5ab1649b426042778af24a2a037c06f0f4e271a037c06f107623ea037c3a504ee26341c7806f0b66171439d8a350ed21f0c49a86c7021e403a3e1ca3b06e60e9483288a3130a49743e1473b8e76283a327d585241e193a39dca3b06e60e9413b898d00de111c4c28935143e15a445843a5871e01bc2dd85c50d621cec51a88fb107628ec4c286e90eda287c36b901124da0e924c2c3b90256544cb714277941e09dc51a86c10ace01bc1809589247e22a413f883d13564a1ca898a1e84ef1ccc13b49738ad2255e35f928684ef0a340378025002649b44d584c1141e4b5c08a86bf201a1b6c13b812b143d1f0e9238a1e8f5f09fcb3b47a7846a23ea327c65928e505fe1b5816a80df05fc4c6831500dd13062dd85c50dde1bac1dec38d2a1501be03780ff138e0ef417f89ab025205221dec0ff029223ec2dd83b90b8a0edc094812b13561bbc50f86db22b23bcc8a783f30b4227820bfc06f01fe1f0c47d817f138e146c2d983b90b8a0ef4a6a83db146a27ec2b5864f13560bfc3d3898d0d921aecaf186d30db6287c26081450a31)))) (q (q (ReplayFast.packedGroup 6 0x46608c818708260ffc2058e3f1c3e06d47074119830e35846b483fb080e35740da8d5a80e700d430f804b000a075202ccdfd053238fa023c04700b22e3c3208b9680b3191c3218c68808f31ac5cc8645190900d6023818f009600d402c8d611ab2001438e833306721c6419e81c500e635a4b2994210566182c306932305de5dfc10c40739ac21c146ac40599ab217140e28d690b9e57d437c8d6a806b011c01a818f00961c7c38c81c500e610ac2e785c504f209ccafa8059023238146ec8e651ca60b1c5588ab30c86299a08cc5c5000a0cf419982b50e324d82039c047031e012c0e2800500e636e40ba81ab023237020bac0051b5a36c419f8339067a103c20483fd00aa36cc6da848b0912179413182051afa094c6df82ef1b8608ac1638964823300146d680511b62155c2a88555023236cc2f28175274a51640df8dc282eb00146d68db106720cf4131820505de370c163899680e7011c0c7804b038a00bc0ba81ab0386098c17680731c0e080c6ed4073805e070c13182ed067a0ce4177800506660ad40398dfd1ba20a641638c4480e7183437f807285db38146ec89b71cc9098e19c833d20aa0bb4afa4073805e38146e4805104c61e1403942638026177438f871d0e324b349779385266637dc0f485e500b2172470089e30c8627a20e1c02f038637f471f8e1f26d2014cab541c3805e070c6fc8dc92ed2505a0e1c02f0386389c6e68203a6d21ecca1241c3805e014ca9687850f064bbc99a9369281e37640df8e64835717140234175808e063c02581c5000a1c741998719067a05d4bc081ab26460accb2941ab805e06ac6fe8e3f1c3e06de9b480532a4d06ae01783fd1c4e37e46e6936900a2549a0bac047031e00d402581c5000a1c7c19f83330672154438c871b067a1834a1082b50ece1d949ab817504f209b40d585990916070c2048e171c2a372c0db8d7e838738fc6e88e3d1b0a06de14c822b14f506ae6fe8df7081235620c7c0350096277a02cc5e10cad011e002804b006a075419c81711bfe011c82a908f0a0a080c7264047800a36ec6b1802f1bfe1c647108053008e01cc3c292ef26d2392c02c8e110bbe063a02cc0050e3a0ccc38c833d264617bc15986c8808f38846b183fd008e016471c4047808e38b46b183f91c410676b898170831f55e40c9416180a205820bac60d092a19fc3b3826d049105860f893d0809700d438d8719062e1d9a01ac0351c9e0584715804b0aaa06dc0e1819d2bea06ac6ee82df0c0e144c0b08e2b00be05d401a8e4f009600146e281cf1ada5e0c6fa802f07f217941818e37112636546bd81ef031e08a6b9d87b0831f00146e2871d0e32554c0c784391ccd070e7348175006a393c0b08e2b0096070c6d582291c8a071c6ee8d6d0da2051c6ca41c382ea058471581c31c8a08a61fe8d6c8387051402541b7806a393c0b08e2b0096139c0d58e6909d213bc72281451b5506ae38e871b0c161ba20bac0351c9e012c0d580130096058471580351c9e05d438f871d0e3606dc7318609039e37d40e185c913de139c38e871b114d070e0028dc50bca178470d89db1cb906de01a8e4f02c238ac02581cf287237d20bac0351c9e0584715804b02ea398c0db88210f8e071c6ee805f26ba073c6fa41b7a6e206ae0e38ddc82eb00d472781611c56012c304871f0e36071c6ee860700be4dc441087c70356085c33f403582ea39140db81611c5605d472283fb00961c6c0ce8ddd006a16b40e186ed057e0b7c131931c8387058471582291cc605d472283fb000a37142fd84e726e2070c0178d6c8453058471581751c8a1c7438d85550452377494a8175036e3912114c1b707f616820e1c0051b8a1c7c38c881b103e4bbc43a8877087607a434086571cb906d62f7821082c3058472281758cba012a0b0c1611cd20ce419e85550a3606d470d81751b561454276908f1bba0bdc16781c3193505d60da8e1b02ea070e2048d6c82eb004c03481611cd21bec72792e50c1a1c7c38e81c302ea17220e1c5e30dee399a0dbc6fb1cd106d60b08e6926ae1bec72741758e3627bc36c8131132d058682a976e8097012c70481612bea39a437c85c51ccd058670487190e36393c38197772c62399a025c16102ea38ac847804b1c9e08a4bbb85031c89012e0b0818702ea38ac108861b009638240028dc51ada00bc19c833d0bc617947338e1b26d21ee440a862d1c8a1cdcb8982f082eb004c0b081871c1200146e2871f067e1c74199833d02ea393c30785c90bc617942f096d7038a399cbc18e5d1bea083414c81f1171905d670480051b8a35b401783ff0ba605d46d5821b0f0a4bbc2dd819282eb0584175977682c30afc70480051b8a35b401783390e360cf46ee82ef05da4154715924f0f7e1f1497782f526d254b47338e450b76141c0c993b70ba6393a025ce09000a37146b6802f06721c6c19e804b057e05840ba8ddd05da04fc0348e2b249e1efc97793691cce4edc2dd96491c9d05d60da804a82c30ce419e82ef00ce0bc2025ce091ada1c7c38e8555009601ac0338e2b1b5605847348519059213bc64d81b72f060ffc9bc85e51c9d058638e871b2c2d012e0258e6902ea05847154175809639a46ee8e090e3e1c6c30381750f8a070ca4f82171b5601846c5822b2eb2398a0bacddd0c0e012c7348e09000a) (q (ReplayFast.packedGroup 6 0x4c6a127d26d049e1d441c882f90496061c17f85570602235c4d788b512fa2294aa7937b128d1d4617f89b2849f093c5228a2513661b6c4808a18849f0dcc12785578b7a006492389a111e21b643a38661019a12f424e931b0a6e0fa2127c8bd101222d4452837304960d241ca87511312092c48a9065049e06140c482552a9e18fc92b80cd0aad1d46125834906e622f44048395116a22942e385bd0dd21d44066891592061e4447548d58ece166a3a8c255116e1fb445a88a5049605bc9dc8173022e155cb70863f2a9e26bc46a82d710c208744c783151f71155e30e838f058d092e9368919127616d40c385c705fe155c48a824b125a24a436386b921720b3c09590288497155c936891905fe24ec1b785bd0b6a061c0c485c70dd624a436385670d7242e48c088410ea24e4412a91790496087c488492d8aae49b448c82ff127616d42e389290d8e261248ad26d137e155e49d926d12320bfc2ab892d0db624a4480c5670d721484af14557825624ec9368919120224c42b08315122a25e428d85572a161b641c6893e920324ec29989db0ad624024edc533062a25e6936891905fe24ec48a897904fe48fc4e3c0ff029526fe48c892d125224ec2de85b50b8e1b1c37782ff0db6261635c917e928f26144a3496586de0dc44dd896483d7264c2de85c7030a274437586d9294a450c0f590a49377061c0c48389283d26de38a81db0cca0b324d6c75d25e126ae31581d292eb1c6c1c6929c82ff15ec0bf495991ba231412e88fc858f0b1c4a1896704ba25d2163c2c71292096c4ac42c784ae09644e442c593560b14163901c858b0b3c16290a6935743cc1629022934b198402e8223043e3ec24cbc27f0b111e963d2846293131b644d7494f931225744ac8641129d26264c48a3d0c8a28024c4c6470c8627f24c2c9af0c8626b2127c6bb049d26060c381852ae525e635d893a92a728c4321895292ef262435d8a3092db240c35d88d092c3194c1b496e092b70dfc1af929c929b051439d46d18ae21b42492d255267924361b380ae8ff7045c3fd4907a5e626fa480c5f9124923d62e185b501520d9c32a96e091df061c0c5932c91c30dbc1b8896491ab0e244bc48cf8e320dac94e48c9897e4e62461c5b50b8e377c2da8011031200640c5801f056a0d041b593ba91631db496742898512093c4c742898d761afc509424f8d722602124c38303be093c1b38341050e0a2412480930146009a453c19703a1224e57a86d9155d2216442916b0dee45ca442c6f90dfe487a034c06100d2203a439cad914da29d43208a76903f1acc77b481b802a002c05646e5802a002c372473f86e60dc466188fb1801173e39f85cf296631322e7cab10e7e173c65d92b9198232bc72c88ad105e20ecac88cc3094212ec2c08529193d201625b879c8e7f26b45588097011a094c39dc0cd02dd1cce1c480cb02d91cc61c6930f037e10f4947471f871217122e7c5cf15611c5e1a2971c8d03095c99e45cf995e537462685750d02330c2e791368d0326b43408cc129aa545495c8107011a0e94372c253018e05ba340c57529ba313472c94f1196a228c3408c9506e65982371c5e30fcd1b861be826d24b11b7e250859c89db13b43ab46d1896a1672325c35d0aea06ec32581668d0308d45584675899a04d428a465d8dc61b7c039464b8e9a15549d8464986fe59fa13bc3e10a2509260ef8249253609dc10540d383be024c06994b88c43123405a45d38ec20e043ab45cf935a1d7466085670d823964454883d071a05c4843950b024232d494380ff02022d1499283a51561172606794fc8b8b05cc00181708b771d741b2873c8b4315cc3ab84ed0eb1155e35d83012bc50b2601780512aaa511a162c2c9058a42ca163d023058e405a2aac07d007a000a0b4c173065a05a22a8c57306d6059c0dd951502e605c403e800289db18449678633023510ee319861300e510e6026938e88570dcc2c1873109f50eb6264857f09e50cfe2b884c30b390cf6091812d07710bde377940d0dd1004e020956907a617bc3a040038026000a178c0132e490bbe00996a485db004cb5b42b5802656c2154c0132b65098e009966484a7004c7a9423980261b8210dc0132ce50866009960c8423004c33a4203802658020e1c0132bad06fe009934a81ab004c06a41b580261b920d5c013253d0676009864a8277004c09d419b80264f5a0c7c013270d05d6009873e8237004c1d6407380261722013c013004d01661d8973c8097013c078811b043500d61b887d7100a0e52004c0730012012c002833306721c6419e8035056a5a9cadb8716806b012c01a80090e32197c19c9087110a5d52004c0590012063a03fd6572b11002603f8239046e002208cc567288901fe30d83390339016601a804b0e3e01cc0c380592ea601fc154819a80b304640398187006a012c00281751b72383c0cd821100b21e14ba990551b3e086c6b04059800a36e401d85d30e324b3497794bd2ada064c02c85e91c7619143238d1282eb01cc01a804b02ea066e38e871b0aaa4a54ba94175806a012c00281750e0e36c20bac073023200d4025818f030e08443838df7007605d42e587191a26066c70185f70e024d9495e8e0510e617a49778e010c8e55b20bac19b1c061a043808e010bd2381208cc04b006a01cc08c86b100fd) (ReplayFast.packedGroup 6 0x56341c4867f04ea081c32b894f1222439c7f0822b2481008e0dd80ab096e008c04f80b32b1a02aa011c5bd0b86127411d818b015606ec2bb8805096e4cbc38c843d0b6a004401185c728ce57f426783c6893b02ac0c581bb0aee201439a87192539062e0558275015609bc43d818b093a27220c5c87b015606ec2da85c30cae1fc40c5449d90f602ac0dd85b50b86195c3f8824b12922734321849d2a9d1fc625b809f2bc9092e125891c893b16d42e1865710f606ec05587f112ba2734b55849d2b0620ec3b547f1915e2024455877d10f602ac12a8187030a1fc44a489432d564cf417c81d50c3e1a5c332883b12c51fc62da85c30cae21ec0dd8355093a560c3b7449d91561f340558087013e51d448841bb815609e40dd80ab0b8616f496c883b12621daa0ddc1bb107602aa0ddc8c51186232c4d285bd0b86233c11d836b015616d40c385c7030a007c3b684bd03762464a6a80dd0fe212740ea84212841232e05582072b19231613a80aa918702ac2e185b504ea196243dc27901551d4611d849c816702ac06e85c30b7a004400f82750476515c05946398b8616f4ac5867f28ad0e764a98a2a872f191c9e4946485bf15847c68e58847b15d4008801f02ce2434992418b849e1dba055c751015623741cb839d031502ae3a882f90156095431c836f06e20dcc46b88cb12124c3ca02823d05be4c4231cc8fd12060d2c1c783951002229431c8903069652bc47380a9118a190c47596848ea323f4055825510f6230cade863911ba16d42e388d10d9225b447783011c0a1d42477c8d1120627844b3856b12fa2312461c8fd0156240c43d88dd04aa170c2da80110312006400f832d0666278c32b88c504f6190c31c82b511a2230c46b836f24f9230e46888dd120623bc93e8391118625b48b949e3815621ec1b3863890f7278c1cf839b031723f405589030b8616f42da826d04e6232c32b88c50c86062c94e887b1211278e4f183592c21278e47e80ab1206170c2da82730cae231432185b50b8e1b244b6924491d7159c475492986c624a24f0c90311a225b44efc3011081276e1c48974937f15dc3a049b38a621662130c2b103e209824d7c0f100f5269e2b086bb112e215a4d2c36b2ddd263e2f185e10e710c3618686ec81d300c420480e8876f0edc7ad469f8b065c6a0afc15f0d3d23d632788f4875b14741d64973820225ca256c03909591ace1fe86b28b9b100c2e6492584b224922a8c8cf0aa10c161bd8304930b173c5a2492186662482002c0051b5d25be1ba9274852b0d3414a41ed83ea07b2166c715059916a61a685a892cf0974b434239870e08e2492c3552b8922462f08890917f0c54ae544ed8ebe13b400d45a18eba16823b8c2550c9e1dc231cc8dd117e093c31c47718ee2249412a88f512ce4a8ca8b891092cf095447a835b12220954a8b49119222259c0bb824f12dd1dc6492898f0ee2261446e477184aa193c3b889a1865a56324c7c35b04aa4a8a4c4c255134a3f8c10e90ea831706240c5871b07020d024c2c25b11f925d638c967c92b70c3c46b4929862a56f2012c3670049249612a898125b20b1a48cc5750bf20af4ad7477787024e323b8c5c30b6a06240c2820b2ae25b82103c64f015609bc2e185bd0b8e1dc448c87430cfe2494a838929070a1bac103817712de269c3328776924b193c055826f124a246249bc4c50a6e1662492c5c30b7a1d0c49849198ee2193c055826f04ea0cb449289370ae602ac2e185b5123124de2e185bd126319fc2de8019019a155c9ca84bd0a6e24b61f4849c924b0e344964771926e193c055826f12ce09d44a481db123a0d4c3b849198eba4b3c19f86588ee324740a8896713920db42e185bd030e171c1c6838513a219fc4ad86eb13261c54b0986d921d222d43b882c104fe45ec18a897e91ef0af42de85b5030e061429b89aa8c9f16f42da8187030a074c327862a91e314dc2cf464f815612ecb8242078b8e16f437585c30cfe24c43bb8918815b02ac2e185b50c9d02ae4788909040e24dc05688dd117e25d41b4836501561d7431cc17711ed02ae008801f01564c3c45f8023016a18e47af8155022a3fba478c207117e24dc46e80ad11fa23c41b9834907120e1446588d705fe2494a4148f1926e237410388bf069202b4a85926d11e2235c4acc2ff24c9081e49b88dd119e23f42e185bd0b8e0e241c2838d1196235c33f890904b619944c286eb0db244ec4ac8206930b23f446e88cf071a24241c488cb2572021c47b89850c7e1db4a39498581e622d43e5858129e6395446284a712fb02a447342278db2089a4bcc2fb04fe5a2a4b0c5bd0b6a061c0c2814703a6166425c862a840f081c13d49598b6a171ca6e86cc92770d9436640ad8022007c12a893b12b22584056495b9392259c33289d0928f14cc81f812b2a1a122c28b493f93260dd44b3493b8312061412a898112b20da410549378e32256a498c911126e199449f492d927e05dc51b4929926e05dc51549158ae616623a8c36d2539093e3a8824f0a660e3c2de85c724da04ac37585150a9a23523a8c3bd049f24543a8824f0b8616d432b85bd0b8e49b4377883b11ae231447e88f10db6190c00049158496093c3a88975071a49b40b88361022e20ec46b88f112da234436d90652b8221823a8c24f1076240a2abc0cd097a))) (q (ReplayFast.packedGroup 6 0xe1452396131361188627189eb094a0ebc1d9845308aa1914043925312bd02ce15384e3075e0ecc320856b069652bc455882d08a6116c25280871246238c2ba80b288af191412e845725be1ff444742a7854e18c4987883b0aae2414215c75d0c42535a153c4e3054e27c448584a5097a4ac439d93950aae26d45138a470ae60af40a286ed05fe1b6c8b342a7a5b215b40a884e3076a0ecc38a82a711c62334252926d0cca155c46c8905085623cc2c18669090110ae2b984e311c60ec4299950d207e122c24691d90a5a23b2153d2d90ada054422284e3076a0ecc958873b0e9610ac32087f5054e160c09589dc8857045c1b9897b0cca04ac2158a228e971cec08b80cd097a0dcc1d783b10ae6166428d874b094a220c20ac6230829220e2b683af0766208c4148455010e039a3a5c4e30a6623bc4ee463189c6129441d88e28aaf0ebc1d98630854f0ebc1d984a5054d10ae1da83b10b0610ac3a586dd116a26c44ce88a50f85138e473890911060e3c47384c511ee241c2718557144d138e47384c511ee220c1c7890d0ece138c2cf89118a3623d2486c8e7121315cc49b49078a6226cc481c59f11fb15cc3b348499092201a47bc83b11cd155e47384c5019a155c29883e125a9155e441837311ce1cec08b88ef2562288c50489a30a96562436c851b114657e42ab48ef8b06491c17084fa89c70ebc1da8a471436159c2a595890d72146c29088a9144e20f409589c709c5239e25c853711ce23ba47ac3730f1d23be48a89048f1f0ed41d8878e91d758bc923478f8dae491c2c1962e8d7b1e3c35e48e791da239c441854b0a4223cc2cc812b0a9a09da473c8830a3623762a588ec9107220c1d388e7120a237447688cf0a4219e447948e7846a220a470c6c9108a13ca46ec883056a0dfc464d58d1181220e1d783b511be13144e08883123e15d49cc829d1366146c4a588c9139e159c1aa86b9269e1e5a464c9c329ae23244e9488391be13144e0832b12d20ed41d981510ad2220c4e7857329ae26cc4e989cb13861c542c186692bcd220e4e08569075e0ed429b86b90f2222a441e84e301fe136c0a585211105235e9ca89c2918712e446148d1822e5012467c56f075e0ed43c886b9269d232e2ba859c91931b5c2c183b507624e6428d92d909e225a496388b7290d231625c83e113661534b5648c38a6e4e62459c5730ec616721d3c76306be15cc1bf874d074e05142cd48838256270a43dc36b058d13ee1da83b10dae13ea3f8c3b507621b7427d47718ae24b82398d5fd0e9e4f3238fc56f0ad6249a379c6412a9d1bc648f8761128118c632082a68a970ebc1da86b90ace4d3cac4453d8d72159c26d44e58c62152a270c4e10a7a1392372c2cf05911b261d983b50f1d197629e853b0dae13c232bc06525c9192e2b98740876f3de41db4649820e0aa231cc05f07de503ca0595808b8f15cca9892cf0e720cb41b285ef0de21d5a236c3472e450cce2b088b327d1061e01d8186800710f42bc81bf08da0ce419981710006059a236c46d0ab117161ae86488b870dacace401187020d7c2bb80108b7b12d436545b5866a4a822d0c4b5023d155610e8057035113b620880748023004427644418022155221dc0110dc90cf6008833c8773004421d43a5802219721cec0110e610bc6008871e85db00442e242c780221682124c01104910ad6008864a855300441d2428980220ee2001c0110005098e00882f0840b0044102425380220bb2127c011055108ee008826284730044129421b802208e210cc011043508460088218840f004410842038022080a0e1c011038507ae00895da837f00440df40d5802203520cec011033904ee008813a833700440cd41ab802206aa0c4c011110505d600881748237004408d4073802201ca013c011004d061eac085df2929061602d943a804b110439e402382c60cb40b8401f806e26ba00cc7b32aa5004610380110032093c0118189030a009200cc1870b0a08ec127876f0b6a08ec2e3820712521b240118288802316d411d85c7040e24a43648011030e1dc401188d1120625b41808561108243c41b7895a8023081c0c3823b0022008c47a4011849e27343b88585004625241aa801113a21da42c08df3125249b40f5897e8023093c4e680230b6a00440c480190b8e007c38d838d056a1b2431c876f228108f61bc9262830f1dc40c34025804a26ec16341878476081c1ce82070aea008c2de85b5030e061447b81d112c2059c11e832d269223244d5439d849e008c2e185b511ea195c1ce864f8ede44e231cc6bb12fd12762ba903e85130a248a0424b92761ce2103c23b040e092c127c0231301092e1258187030a008c0e8424ba4da264c48e831512fe09fc4e6831512fe0be44834207840e008c1c7823b0496093c0bb8a312d7a0c542b7897705f21dc4420423b8046193a103d26d00462604103823b13260ddc4e888fb11b908ee011836f12ca235a103c8e1127d06ee1b19584815b076cb0f40aba9fe2634904840b1e49008e01180ad015609bc25b85bd0b8e4e5495880cd10761bcc31c418b813e15e4059c0cd02d102b605580230166170c2de85b5030e06240c280cd25b220ecac6867f065a02b432a818b129e0274109418ba1ce3f8492080570c0208ac9a140b390f6008c05585c30b7a16d40c380cd1076) (q (ReplayFast.packedGroup 6 0x114c28f87951245114e20a84fb0aae1e54497441582b2155c271841513ba14b420a855710460f145138175144605642b484fb01660ebc1da83b30da227dc510864108a620acb4f883d130e040426e4415878a13ec41184e30cba27c499093b1082a146c24c465d82b2147c20ac3c5104623ac41193b102b20ec43a681170ad2138c1d783b52642174c46686d309ee211433684dd091a13ec05984e3075e0ec42ce91850ae205549be8f6e878b208c0ac83c5082a05442b4865d0a3e23dc441465d8b061c5436488451046138c3a681170fe249b44cc441589f61b4420a88230de21b7c32e82b5124d197620a83c50b06208c38f882710860ad4411815909c60ed41d889230a3e197238fc0b310460ebc1d9845308aa1904043823f12711b7e36f88228de30f1427d85730de2146c2cd46f190460aac358858302b20ebc1da83b109b620e4421865d91ee13ca20ac3c509f6208c0ac83af0762156c2b28567082a1b444938a0327b60aac07f86b109c220e4421865c882b05642b3856509f6138c28d851f0b3e27ac491908913a90f162ab8415078a24ba20ac1590ad2155c27189dd0166208c1d783b50a5a1c7c51182ab0d62136c41f8825082a288227dc82302b2155c2718763078a13ec47089dc89f702cc1e284fb10461d8c0ac84e30de2248c49e851f0ace1e3a378c0b3078a13ec0ac8569111d13ee41187610ec605642ab84e3144e27c452389410fea147c3c884fb08290f1615a88228167208c0ac80b30ad2159c1e287630dbf0ad449e43c58166156c36f40b3904605642ab80b309c61d2c3b18761078a289c4f887f5148e147c252853d0d72242c503883d258a22a483286f0878b208c3b181590aae138c46789dd14461c7c1e248cf82b2223e290878f911e0c943c7474b89421d2c2ce84e30b3e146c0ac85730aea27ac46789228e9712842ce81590aae15cc2ba874b11c324bc38f8a228e9712842cf851b11c202cc2ba874b111d23862b8882311c208d447448e1894a208c47088eb846a242a470c8230702563447f482382b2155c05984e3076a0ec44dc89c30a3e208c4e9858324da2654423c3770dba23aa411c0b31076237a27dc8a51045056605981591381130e3688a06891f0ed41d8848e82b3056450d8175070253444c18a150cbe1aec2ab8a0909c62764293815914360ec4466926d23b6267c9a482fd22ad11d624693b082b3056426184750aae1d3415a8117125e13ec96388b725b2521c48944c38166270223ac5570b060f1615a892e82b302cc4e088e10dae23bc0a981510e861d3408b8847098615bc1bf874d075e0f140ac8157028628544fa8f4d1fea11d4a5844c38ab6166425a84c291df05442ab856d141223bc42388f7822e1d32477c5570166138c4dc89c30a4e223a423c715076a0ecc2c1884709f523862ab8a08911f1c541da83b10766160c36b93e691071c542c184568b83159422a85c109b910561d783b1082914f61d783b50a79155e29985568e7354c4aa187388aaf155c15a85570aea02cc15e88de8feb1d8452145578aae220c47f8939292e28fc2718a110fea233a441c0b313951c7e29688ce8aaf17e405984e30e3e19e44dc88df137a0af425285730aae273a3e8c5730ec6166a38fc0b30e3d1d2e0a8871f918208d448f44c38ab6166c05984c30ec6247c2b689bc89871c7c49e856d1405115e1da83b111c102ce3a584c301661f442b98883140e0dcc22b888f13ed220e47b84e30e96220c21e87d10ae60024477890a91ef220c2fc851b09c610f43e88573001223d447988ef8e7610ec06681210b7a5abc2ac48e7928223d449748838a6617e23e8c74b098602cc1c7876711061f443688a0291070e3c3a587670da2220a447d4f111d11f46296854a8e971d2c059883b11d11d2e3a5851b0bf11d2e2fc874b280a130c3e8862309c60ebc1d8838d119a49b40a2847b13620bfc8a2888f22a9238eaff862a8e971c8441d874a919b4c3c24a96c0911f57fc4354831a9ae1d7484447d1896a15c42cc94d71061130e27180b313aa17e428d84c313e223d429989dc8987138c05989d50bf2146c47184c329ae1f42441c0b313e919ee02093ec8a1704ec0b740db887a15c4acc80db2b3616f433d96ff0a161a6e004855888af149c3c740b38d3602cc22b85730b3212f447f4457910602cc22b4887875e0ed472c86c1269d220e441852d09c602cc4f24883816628423fac52d13c91a6e34d80b30fea290a247c6c9091d20c628d84568feb146c059842b08ad1f464f5854b13b11d2e476854b12091a6e299851b016623d45104669822e1cea318d58d11e515461e6937300165bd222bca110a9628fa153c3af076a0ecc2b2851f08a6170426d40b381660a9c271845712461294215894125b2244c12d86650c461a6c443925d2c26579c48d9513125d10ae215930e88af02cc95c80870aa20e242b98445071e138c318845704b65454a6a92b906d61c641d783b1020e0bc40098211002a0234221812b04f61564b5790f688af0ebc4b58945094a115a318c0b30c434ae4a8a94d501260bc6083823a85db0b343e440b381660a9c49e82ed0c42159450a42ed81660a9c49e8575104e20c492e87d105da257c322834705e205a4066890485e3257c043947525b225ea176c57506ce494c049816701460bc4176897b071a) (ReplayFast.packedGroup 6 0x151ea6a844125710b969368aad25b22a1c0bb8a5906960b9453881db04ae0e5c2e28a9a85cb49b455692d9150e50149878adf09822a6c172969089835814a59807d0471123e23f838109822bb424789fb14b113061c084c0891f11fc1c09259153649b455682fd069e09fc4088a71252e22ac2a387cd02aa2bac3219475089111fe2248ae915de11fc55e817714b2123c576834b098629c40ed8257072e2a6c9368aad0b8b5a4456f4397a9665174043839715a9130e0bb8a590aae130c54d4557ac0a49dca59810f0a9a024c11c8171066a03f411d448f82ee29645778581088e2a6c56f852b23d61b64247453b82ee188452c447f95de2ba42c0853b14b22bac33280f3116a22e445d88a50efa20bc23f8aed0ac20f4453880a915aa190425387230d2a1c042c6447f95d22bbc57580f3117620bc29d8a590b0211fc53880a915aa129ca3c8ade88ff2ba4577853b14b24ae404394d501fe15ec57580f3116a1f8c1ae8581088e2a6c1a682250c7e1d04358847f25122ab229ec797254a4fa229dc58102a20dfc92c8a9b069e2bac279881114e113ce33281db04b2162411e827f016e4c2c55644c38666123e9368aac88d70da4163445b8aee3fac21e86530ab21a9cae4879d0bde4be400784ce88af03cc224445386fe1c642e285c302e5025604a823888934b6454343b3a5b22a1c9368aad06de10ac57682ff15be1ae42b3884105cb096c57542a785520b9211fd57b092a54da0bfc5ef26e502ce0bf80b302ee08fc1d988df13a60a9c46b43b3847e0dfc1d9958d12150ece153950b0c610a9e0bf80b30ac614943c7423f9076501408b817f016605dc2b1815111be49b433c88d911e61b6c292857f047e123c482875f297e051472140b381660a9c51c83b30b0628749ca88f887670ecc18780b3089226a21d9c0b3089226a405983b3138a0a9c51c8129070a542c0a689111439112605983b3138a0a9c51c82ff0db250dc45e880911f211241958970889302cc1d989c502fe0d24ac78a2c876702cc1d98a0c876b1b6493943b3816605fc2b482a71472223c22942a781660a9a1d8c71b0eb20cb408d85590c6a4b3a11fc17f0ade1c4c0a883b507620eccba0417f816605fc499823f141a148450e84e311f10eb622d94d4863f4a344bc417f863e08fc295892a802711ac009412f86d6130ca84844902fd029609792b9012a029401343258bc617844d2431f847e0c7c292852b14110c7e11f852b09c623b2001c0d1000508fe18f8325047e115c1d684e30cf2237446f44e389c604aca85950d00460cd419680c702ce599c15444e3821a041c2a5950c89870114991932b1349116e08681070256084222bc325063e115c51183c511e5115e095950b2a1a0cd4196845729aa008c0b38905012e153407e854a88af043422d423f864a0c7c0598a1d08ae543411f8a3329aa545422dc107037d115e059831f08a719e450e4449aad226921d7d3b106fe4ae4a6a844102e10eb62b08a090a7a1ae4443883d130e22a4a2e933913ee190451043298ede1d5a09ad46504ae5a3a085c4cd026a042c9e0432591820c7c9ca892e863f02cc1da83b1075a24cc2bf83af0892247c1bf845b128250149368117123613cc229884510960c9418f8329114a1fbc36d82d508ae0be4a5f893c88af02cc49987270d76245c92c893904e6115a22dc3ad08b649b448d445787a2243a229c3ad0892247c1d780b3126615fc22b8713127a1d7ca5f8e43028a36a2224c449075a0e344644449875a139c47343af875a02cc499855d12550eb605983ad11f2114c1d6844911d2157c2bf83af076a0ec4a6a80ff021a041c47684dd1072210c2798455822e0842224c9050986138c224857f11d214ec1d783b30b1a21bc42e88c710520d9ca67845488931124482823f816608fc506445b8b060ed41d888468893138c48284c301660ebc1d99463010e11244fc855708b6191c4aa80a3012617aa2abc0b30cba2832224c90511da23a4224853b894e23fa271c905021e130c476888711a5130e05985610ad627e21d6c453075a0f16a6a92b9011a545417843ad81660eb42ad853b0a82347493b84c314650eb605983af076a0ec436480ff021a041c1d68a33142a152c2ab84dd261e26c441c8a4710861b74b0e43ad8d92041c08680ff075e0ed438983c509ba20e4421810f01660eb4271898a875b041c08683b1075a045c36fc54b02dd0f160598a0d0a96155c987899f14361b741e246c98d9226840b146c9812e023411c873a8cbb20ac41e853c8bd708e43a644c381662834261898a88a715e4229809f07b6059408385c182d2152e063854a8aaf4c2c09c854b8186009a229c453120a23b4a2e84e311a513ee0b284e586fe070a271c567110d130e38983af076a0ecc2b386c109c9114e22987190b89114e46f88f5257254544858095082b08e4a024139818e04e21e2c57f076a0ec4b0e848f258e0c94a6d401386d615ec009817f008a53e41e985eb13490a9e41d88f8847f02cc2a589c482b3501495c94d508824c3a059c8230aae0f1420a80b3144e498449740b388a610541e284fb0166208c0ac82a7128215d411f93db010e03fc26183af076a0ecc2e042a79046498441180b302ea105427d815909c6248c49e86d1124e24e432082a70d82534448b4453882a13ec0ac84e30a36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cfe1b7873e910f1904b4247a58ac6157c58e46df83b61e92340c08914d1142e17f93e924aa04ee1a38680826b0bfc089c34b0269042e0858113012e02342a5850a8227042c08986df0276152c04247a586a6054413f87a482270d8c089816280431604010488397ca19045f3487d86de0dc4601408582e60cdc042816890ef4c3c3b643b9a7660ee2433c37706f229f205cc04f01712146192862a908f2be42538adc804b1c64a39857b004901764c4805c841b073410644cb8996145a41bc2cf1801086e09d8276804b009410d42698c0e0f7a124c269106e06e4124483f8bc259521f1c3e30c16145a375c5b12555132e26586ea9073412c41c47a7a5c61e9a41cc7a70c1a075a3d3c1d70f4e0742123c5e9048d20ae2d694268d13447c41492010d12482a414c6850d1e480a123c247041d209e0ca95b52521209682593a70a2d09de29a827690470d441a78b549023104c2038ef88feb0d8494147798ef2562a3f8c36f06e229f23dbc6170c1610ca3d5c5630aba2d3a3d3c5e70c551e3e0ef89da8ef3141ca02475986960d2452f4757a42e45a437c92188e9701140a546e5886610b42f283d282d70d9c0138093021a05aa09fc6050bbe1b9209bc13f026e009a391d3c518ba1ae462a471f95762b0c72c8a9284cf15842ae8ae48417077c133820a89bf1ae426f471daa0a17343d391848d8b0dcc1bc97148bbb06fc26693fb0a2516ae8a88ef507e6456a042c54f0109028e26593cc8127024c0514287850e25d2294c76d25e1063e19b9087031d0b4e1c092dc8543128c29441dd8a6a53a40134033806614ec0d3d50b066a543409580d104760bc4a654033a5b219e4a8680b7077a544c0198a4b14a2293c53082ff27d2160445e880914ba199412d85ab2b1d00ce1de81e902ee00cc29a86c480670ef40bb8ac52a262a949f488b70fda22d43f187a10b021b6446d8a7f02a25b34a85836d0256052c0a680ff05f20c54549834f04fe5294150815d054a0b4c0ee85dd0066069c3bc80b28d8b5b0c53f8ac515822aec2c080f309524c5429446c3a73a07aa355d621289d193629686bf0e2118d60588f80893718d424d445b802e0fa2051c0a3004d0a0635580f9099d086e328864d00e5029e053845a83c70da418382812442078c36286c304351bc667686d919211b266a286d919691a9eaf888b68d3319940ed82cd11451a5e13f92f28d2b0d6c13992a28c630bfcac741ab8aea14ec1b381ab02ce005417845798d761ae463742f786e20bda29dc3672d390e7629d945482cb15e438d839c812b024c2a6823b047203f2001c1650af2000c0b7809502d116ae18e823c8a831c74980453b90fa14ea059c0b30b5514ee059885089e702cc43344c3816e51b223fc6230e1d115e8ba8d0a8893560c99592ea876b00249fd43b3a3ee557c8ca4295914a1c4cb42933b0a820a5217bc36f17f90b9696c8b208547569c17b423184e61eda113c23105462bbca02930f0a8e29642158ae9044e05dc55e4227876a0a8c577930f0462089cb40801b871a1c641af801b0ebe4abc12094532b150a8e118822704aa0a8c1d38abd06e62bac9368aad05fe18c445e8809072a0d241a28a59088e2a6a151c23115d20a8c172853b15790b961da82a395d20a8cb40822685474b6453882e515360d341188aeb0b022a1c279815105450b965388231088e29641a9815115d60dfc1af8581044e09b4543858904fa22fc0e142a388a62962118c3b3157a08c457482a307661d0c3b3844907662af456f926d155a2bb43a1822704aa5a4454d83150dda1b6417f918284630ecc55e823115da0b942618aee87670ed411843a1ab86070a118c22704625a021cbc6bb13bd08c65388aed15d608c49d882b5016e296442c88a311561f4c3be839715de4c843b0866107650e5e1138255015a1122118ca7115da2bac113825515d20f4445188ab24ba1f4c3f487cd08ae2bbca02930f022e02dc118839f074249b455692d9150e076c1ba8233072e198454d957b05fa09fcb26439783b60d54113825508fe0e5c52c447f82a20d5438981db124a0dd40c687f304fa094c159423195da29c4575864307a2228c92e845715de4c3c05b88ab0efa1f4c1138255016a597c3308a870d3208c40ed969f095208cc54d849506ea1aec98e865f23e10ed613982268767089c12a864311161a5c25086230b3e14dc564422788fe0ed455e822715360d1457583b324da2bbc55682fb0db218c445b88bd0fda2024430958f022e56645434227844e1c641da8abd08fe537452c8349076649b45778aad06e60bfc36c8aeb0c6222dc45e87ed101211b4ac78a71150e49fc1c4827d2b3d18c6b098448844f0ed455e847f044e0a8e1d98aee844f2bb423f863129ba2a6c0a983b5157a0d2c2c2837306021aec0bd926d0f562ab4977827f0db24b6454382270fc21ffc44a897905460e54385803704ae21da318caed076a2af452c926d155a18c454d82fb04fe4bcc56f40d5871218740b8812101a9197642c927b08d918c61da8abd08fe0ecc577926d155a1bb417f86d9076a1d9c2f5c3152305171604494f2876b11fc1da87612135123e360856728250ed623f82b508fe0e9c52c8aef15da0ed4af58a9a876b4a5c45187e90e9a49b408b8aad06ee0ed223fcae908fe123c55e817714b2501498782e515da) (ReplayFast.packedGroup 6 0x1ee180827525b2001c0c5834504aa172403d8c3b267a1ffc3e9925d10022f7c6a48b7502a220ec6a680ad0b4e579c05b93aa80f709d496c800704aa02ec17d81f7051e062c03d428fa5622e9203dc39105f60d14147807b02a24ac45a1428fa56257820fbd2b1197502ee0c585c901762e0c586837125ce0e5a05dc34503ee0a3c1b8933d01762002147cb230cba49b4ad441f798720dc44c88d3080f7076c321871300f502ee32181db052901ee0fb828f00f602ea0fbc713290a0a449e381f6800f09e400347d58faa2046443881111dd221e200840d081e3bf2402cf1b2d760fec78447d5ae1e3c621e7c045079d152eb379180855f0374987424f90761db2067c0cf040e093207ed50d055e152a063c2390a9a05c40b78335018e152c12780fc82731bb42f540c3a61604a409c830901851cc61a688f50275172611a85c90e62001a3e4c353298502ee12c80ba8037006c987473190761cc23d4c0cd096e20141dcd45707721b2a3c9c3651161172600384b70b911cc62bb8719087a033425b93950e76515c2ac81210e611e0692e825d136e24aa123c9b7048d1aa64b98781124d11fe293847e8c230d1c47f45c58fc2245a176c6d70d52521a061c0c302120522166d30f071a562c05a95870c210b0e1a582fb052a53d2003c00719ae1d1c690883b1a4a4b645e3825d068e307c0ed866524da329416682478ffe18c2003c2470b8a001c6778cf1058652bc451925d0f921f5460695c70bfa339c2408c9285870d441ab835518b22d44acb8bb2800f4b6412387430b8a1dac0038c390e8e35242b5834b06e61c5432d8d2317ba396cb42811303b6228c95887f324ba32ec1618481208204ac69e40078e8e091c3a185c50ed6196c6918f41000e5ae43c9856b110e228c92e92b11256120449787a905da24c23d4d39517a91e4eb5c8b7518762f7c176926d1979001e691865b06e6054c0bd87a90f5a1e4c3c38075094a4844488834b0ad6221c457880912460e4c89c940901c2001c7f049119876138c72a85831a7d032606480268f93160c9ca8ce68b8b171412387472d2a33bc5d986450cca0f145a8891106a651d43e4925d0fa602b405b930b2a1a324c1918ce69267563439d83370242049c11c819b27a524ae5ff95e71265241e1b996928b8b091c96c85c50e8f09d448245c5925657742e28c3917ba095c9588cbb05fe49949ca8d3c85db199412d82ec8b8b577495887472b7e241c17f893885db076c17685c492732e943228089044a160c499d39519651d1eaee837312461d1c5c1825d24ca24c69ca8c308e8f20043e587ff24ba0dcc33295e70e8e24bcaef85c58c8a1712497d39516d924ae3a18447020b1db408249058e760334090812703360392123c2471209249e1a7965c923b10fc9258972920b20ec6794247920a249c123883b1a9a19046a542479076091c39980cb0242049c0cd891c848f35341a58d4b0ad630f41b8825b25860be4958958d0e7632fc1968121024e0bec1238c8292530d9c29d809d02c607840838027019209d40724927920a196c691883b1a9a352c3b58be11cb6097489c892704de30f2493c34b295e22ac3e688a30e260dc40ed811328ea24943f9808701120a3c5bb94b31905248e236839504b62e0a483c2ff17fd2416482890710764b6461e825b0eda4ac49ca8cbf0dda350413a9142922f040448b44bb8976237a483c907120b20ec6a547e38fc6241248fc7e910c1247613780e492370c042364907a5b2246c1a4883b187a2f8495880890c8a241c65f491b90762ddc61e8be10af64ae493b83470c8a021c64194f30f96200448cc3012b1d04260848111004d245e35f8978922715ec93b8105a8e6041497840e78976039a0f0c1e127a524465d9808916a1243e3a68117121b160c36b944925921e5a485c5830dae537ca24490992e6492c23144df8992137a450c8a1248d01fe1b9807e80d31cec06680691d724d1440744c3ac0651920f6d33d0ffe1f4c3f481ec863b0bfcb0988bd101222e43eb88b70fda1b64ac7831d0636587c26182d48e63500c2674531936614c42a6854f0e62167a483c2ff11ff23fca3a4905900204ea47fc7db027523e61b282c68c671b6417e863304fe3f7a35ec71509921af247ad6630ffd18ce1a794a489371cf496785e90cb218cc24d48f3897214c4aea465186d219442f1874091df465c8fa84091e350a1e0ef8383050d207eb6e86b5103d23b630f957684170d8410548eb8db6269a474c25b15ed091e13a824686770f5427c41fd83fa0cea308c611054519ce1b081df0ce649fa105c1950415239e96c8a7e8a531ac429448e18e3215eca8a86c329a9237e06480ea91bb0d1c1a28b8e91b70d1c1a48b068b1716142c5486f897603aa0d8c1b103a91ff6253886e8f9f0d4c044864508b3129c22c87cf28e911662af882f0ffa11623a2c5810d9e1d1246cc4a71515209e3238d4e8947128c56745a786f21c54b234247832a066c2d38247104d235e3208645174d234e13c9258919f4ecca4548c9ac6658fa463d53914952306530808914f10a9e00782a685e30434178488f807251aa1dcd403077120a6348882888a70d849f940ad84b202b2092c23508a5029609280a49047178495645db868a208a256c5db095907b61c6896e80f71c4c0f64037806e01ea445c3f92701)) (q (ReplayFast.packedGroup 6 0x31420fec097018d078e1bc81ed012e314a063c0a70092031c34a8a92818f029c0248a9306fe29940ed8a9f018e078c38d926d261e501400d8899152202dc0908aa106ea0f4445188ab0fa61f3411989250cc20634abd90770d5a0c5c09a83cb03a1078e053804915262a8c33c822715321b5ca4388b7258e23dc942419fab4a55ea0ccc1990682079c2df84ce83331abc145416586ba218c0b240c784b22992053c0c7071a56340534135a61e0e34ac3824124a255ea053c0c7071a16141de819906c2029c189926d24b24c3ca5f855709ca094c0cf95c303fa0acc99f95a50bd255ec3fa84930269029e0cc8049018e0ef4113838d0a4a155c3d58a511582099c05381e30405029e113857f0b1a129c0e180a71571080e1de8227154a1b6c44c8abb099214942bf838d10b6217c421877b261e13d4129820284cf49b41334203822e0c5422983a104061ac4a72925e84cf2a945618abb0db623441214199818e099c1ac831324da006c987889909ca094c0cc88bf2ba20a560ea8285850a58f43634267818e49b413d838d11325a5c0e14243a7361e4209ac57d2d7d031e0248135046a030c046858504862d5c64b8563272a1cec04b95110dda33b466e85250db61db467b922f094e05142c680c710ba2ee43e587c88487030c2c2876d272a1bb4149858106f21d2445d882f116e4b1c39d81172b1a0cb419a8097272a033404685852d621eac917858d0a72050c0a284a10566031c07582430396099c19d842e85271b5c378426786f233a466a81ed176108ee1bc8b5316062d340f6c25904cd04d60248585047604d41bf83590cf24964a62822703da09cc3b28af914f2139493688bf2ba22ad4376872d0e5e1b6cb5f8001087a191456e42918db62ad20f6c37f298a19e4113857f0ac616143b285250dae521c45b88bb258e1dec417858d09ca49b40b886ed022e5124ae886b10e5a1c24000868d15c504d611d85630b0a2b14560866501e622d445281ed0066089c36b85250e8a129c55c813515861e4455d41ed958a2b0407988b5114a0de42c2953f14d2099c1e88ab9158607b42bb8792847708ec11e8a61047a0dfc33c82270afe521c45b92c702e2045ca718a56847b0dfca628585088e1d9211dca51158a0de42ab8581088e517411d82270dae1d2445a88a52e0508ee1b1950b034e0cd445f41ed8c7e54fc2c08ac114d219940ed9019047a128405b83b8822703fc1dd4049809207b40898177024e2c520f6c11310760124089817705224e5411d81270abe2cec59b81ed16650a4604b811283db149436b81ec82730bfc09c423b965e049e066958d0e760cb4090812705520a9c042823a84cf1604332864528ed01260898049012e05dc04687a5163a20ec04680c3162e2ca42c093e9117620bc1338b210a4a00842538b2484cf023407e8535163e0a8458d4049822620ec1c78585011a030c3b6817700922d2417f939516e21bb429286db245e25348c1404984ce0d84066958d12660cdc04c819f2b22039c02495310425099e04680c302ee16149ca8187117620bc45b92c70b020e3c3b680cd2b1a025c39d832d04ce045c1478b610b1a128424d880f07aa1a7c5b784a716c50a3e292852b16cd099e376838f0b0a1da41338b0b16021b5c135c2ff0bd5099e1b8850b16822cf44508b4683db19942538744830f03cc4c2848116dd031e1b0958d12660cd4b844097a72a033439d8121024e061a046d2772966025c04680c681fb03f4088818b8256052a0c3c4b70d960a24a2b80e72689044e0898a7b0226061c223818a830f044c0c38557031705dc525418782262a340c58a8f06960e3c5318a8d0ac216143b78a8b04f654fc05a86432272198433896232c724eb444490632282441c25486b9030d062e1a58a8524da14f453e41358aee194c3c94113826a044c0c581590c4249b45518a650a162a420c5c1771499044e09a8177149a2a84001926d152e2a4417f811314ca00cc1138a9902731b6c4804135826a0dc41c78585088e5b340c58033044e15fc0bb926d14ba293c29282ff0db604e41c694050386045c0538a55094e163442d88650fd2202416a831b0c61029e38c80a682731db409c418b888e5b341b8838f2a7e05dc9368a4914ba293c1a3826b05fe142c318822714c21ffc40188070afe149436d930f0fa61dec417870f016e4f0c343858c826b062c2ab954124da0e3ca2e81ed2c52099c1b183710b0a0a3c1138291026a0e34194876f2c760b3209aca79156a04d456e429180fe499417f8aaa851f52cc0878363034e542c095803f066a052415d82f90d6221020f6d629071e161453b8ab304ae0bfc28581ed15f509ae1de951314c207ee2858a4e831707ec1a5817724da293c0c58033044e09ac12d8a5c84d70bfc1c7858524ca29840f6c76f03d9062e0bb926d149e29242858a611132062a0fdc17714bd07de36e848105c24a120c5c38d071e070c13d969681775174a4d94b2815b18bc1ce407b8ade1c4c1a6808900f6519445188ad0fe61dfc149407b8c8e02240fd9464800f09e413a80cd00f633bc62c8bb30b92001c678835104aa4c3c679818b25b24ac45a88c0d19261a6442c407b800e01ec13580a1107612dc06687a901ce4e54034407ba5b201ec5ca800703162fcc2e48c81069631fc59a8859114620ec64192b10f01) (q (ReplayFast.packedGroup 6 0x2a145728379066622845559513044d006e03d800d067616142ae801b0b02047c96c8049020a049411386792a1a04aca859513065a56b42a6865f0ed2069c13b810d0046010401f814b0a36008436082df201e410c8e190a31e921014025402195b62acc2518020833304340a54125809249b443382a9090222dc3bd8010820b003408f833b0b0a0494082401b80f6006c0cc86791589066603d822725b201240cc926d0a3a2bec23c8ab48333003403d801b024a2b1200dc11f00f6003496c838f0092006c9368afb151e5b4cb488ab480370124a6a92b90b8603fc043930b0035047e001800c823319b44ab401b94f22a3c00d8ab480f7049c006401b83b6095c1a282fb0fc604ec4bc88010d621f2c0fc89a480231afc11e400d801a004408f926d023229bc96c8049033205440bb8ad315562a1455d81db06ea006c03d8ae48333004452b8119823e0ef4008800d25b201240cc81770202089c28e84c9023207b400d8a8d15b629dc3e78af683db14745348ab914fe1f3c5604199a5b2012408f83bd24da004414781990036089c0248a4f08f2297a0ccd405022e0ef49368198823f004419d81ed14de295c0a88177023d07b6008800d03da4b6493681fb009219e4113837f04760b140b8811703ee242453342c59182247211dc3d1155107ee0bb833b073a29a45498ab90e2a4b649368a7f154a1b1436f41ed802200340f692d903f608ec128c679044d08ee1ce823b163107ee0f6801114a249b41bf8171022e29840fb8a4e83db00441c7839d14924b64525926d03f5004641d8010830f149423c40118022061c0bb81ed046a4e5466f41ed830e05dc00881ed046a054419d8c5525b24ac46048c8f077257da0f6c23519c9061e0088b6b272a2d9c0c38235169d061e19d8b3116120d3496c92b1163e2cfc12b82fb120d00460068b61002205dc11a833b030e07b438a825125b256349ca92b106da33545d88c0b0dbe3242128c0492b8e315a0f6c187272a33b20c3c1510afe147426481870e2a0b3408092b10e76045c0fb8c8d173a118c3cf87a30f421fdc41e885d04a216320c3c33b19ba2ee44848c5e802308d495892d9001a2d84008958d272a0db45b88b6316162c840f68b6e80230b342bf851d0e76045c21f81870ffe216c2c681f716020b14253834d130a2d4c0088b24830f139c0c3443f96262d245ab8b2905f604ec1d0d3290ffd0b161a68b1d169a2cf4008c25705f64cf2006c00d012e5b32006c33b012e00440bb800d24da0ef411382c515322aec555801b15ca506c23c42c5812e00440068177077a089c264851d24da0cec162801b25b20124080811907a22aca162c22715260f44552400d802205dc04b800d058a11bc55d42c58b0e05dc0a8833b0a3a089ca8986792b8e2a941ce8a69152629fc13f83530b122b02006c01102ee054404b833b001a29bc08fca9915ce2aec5718679044e4b649368a850b522aaa006c01102ee054404b833b001a047c33c822709924b6493680490202046453b8af715f62a342d48ab2823f0e7438f8ac10b02228c92e811e801b49b404b8011001a05dc0a8833b073a29a45498ac10b020d4c16282272a26571c552899714fd0b162c0833b152615dc264843f023f4f744734011812e295c08f8097280a045c98780b7077a49b4008822725b2012452f8e5911461f4c42192850da655ec3308a5d1492292c527825906ea4f0a008d405022e0cec0088a4d0333089c1d086db250a212c3f7886114a1047e04b8a57023e19e404b822724da047c33c809703324b640248a6114be39644518187a4ba061c2408b168333047c006c67906fe0cec38c857706be4b64272843d251e15640068198823f025c08f82272b8e0cec526858504f654fc162876b14be1b04a7642c5887a542c196833b0b0a15dc3b6873d259e17a4535411f812e047a11ec2fd0e19047e264851d09ce0e742c0858525b249b413d953f047a0e8425084810dba22dc963928509e2045c1ea816f02e2047ca0181792bb20b143a9914288f30bf4475443f820222d445d87a10cda5364417843f09ba10dc2c68087077e128423c43d184fe0f421eec2fd05d90f4617e86a8879709fc35443b9975e169c647423d8afe08f41d0caa502ee293a1ceca6102ee2b121c8c6a709010cee14682cda5b2012215dc8972e190aa65338ab311422aa2153c88317950a86029935b29810a5625692d1111d06a602895a103510a2eb6e881f0d6a1acc31b426787f24752121c4cb0a2507f6220814c83c701f401340c7ad4e5082053c8d91505012602480a703c607f4063423d8d9e12020fec23501862fe441d8c1327d222ec4178581181e3024a3c84a7012e301a0f1c0a7009229ec0fe8a7f0d2a078c11e85630cf2089c9368a8b151e29f45418525094e00820f1c23d0cf2089c189926d280a52fc0f1423d848608f4525424386fe496418983590e3649b49878135297e22641a08a4b021e52cc05d83dd052907f653f837f298a16140fe87650aee19e41ac84e5087a5afc45f4203aba213920fec679044e004493681fc83c7045c0f141fda80a045ca2e8a4b03c72a3453e86db04862a12063c23517d5029e053883b018d029e0638235018e029c0248c5b18be03cc2c088bb105e078c5c58929165a158c0fe8c53094e4e5406689330b1a315c04c852301ce) (ReplayFast.packedGroup 6 0x4f487f40a9804a537406c8aa3152202a417f8a6504ae241a089c36702ce044c62a40a9804a537406c8aa10aea0d9c0548167152e4d8454c80ff0ad61c9c08cc521269a0d3205dd6030e4d009600680d909ce00940f08363088e52cca2e8c3b183e30a49368bff0db604e4606837f06264ec40e185570176593c5c1933f27ea191cad28000804b0364012872102ca04641bf81df0eca531208cd26d004a003455f811915c10596012872101b249b4a02930f113206ac1ae816503be043ca59831309824ea405d82852c9d06ae1c6930f280a009439084e703560d8ca2e94b309824ea409a832905465a9cae841ab801a036454e4025801a0364012837f0356111c57941ab801a23846404025801a139c06c926d050e1bb40c381ab004a111c65e876904d500960068c831902312c638852100490a16142925e850f00340ac8af2847b003457041df801a2a720d5c00d19e2111c62c4119801a04e455740d9850e077c08c8575056a49b406c87210356235428d8c2f18122fec2c186bb060211ca0efc0d9023206ac11e8287000649b40ef4291ae6e190c3208bc2850f036400a811903560ad414687210cbe1b04138c76704f654fc8a0423d81b204640d5926d056a039400a823d04a30ad40018ce5175e2284669423d823249b415a84e701b206ac1dc86ed002a0a34390865f0d820ad411e953f227d092617e9662847b0ad413d41df95a62aac573856b05f6490a0d5c2b524da1c84146838d1132005413d953f1186070c4668029021a4c94020865f0d763b9485891132206181c09ec3f30541046600680d9023230a42b386c124da2ffc00a86db05fa148415d8b828233036408c837103bd046600680d90e420a3408c8765027a2afa08cc0d9001a49b455f8aaf0db6059417e811929c22b82079c1a31855036600680d9151a2a240ac82b5151e2a141038a7e81b308f4079926d049206ac93681b909ce1bb415a953f04f6450c3b3871701b109260ac9405156623a408b83a1024908f607982b524da2a945618159158a2aec35f852107b903ce0068af302b22bd42c183af01e62afa103c5830345077e0068a8915e2096c180899115c106e636b8290830f0034b0541778c8619045d6416b8a420d3208cc00d10ae39642b58d1881e700340d18ae081b31d7457c8ae729aa03fc18082c50d7e148440088030cda1dec4ab84e10e2215941df861f0c462b7425a8ad10a6e10d2024c5990e523efa019c00d0279009629482ec801b4b6406c8049004a09c40068033044e15fc0bb82f10346295a06cc271001a00940bb8187002a2982012c2cd25b2003434a800d04e2009453f8153030e0e740198227290e22d433680d392e62aea012d2d9004a0bc4024828d04e2158406988b5114a08f2069c271030e29840068033044e1204b90402582320364012827114a1009601280f304e22bdc2c0800d05a6034c01996c515b62b945468227094e147429f40f388a600961d782711582160400680a900662aecb6c8ab9044e1474253858d10b64974079848114fe009455241198d2a003206cc0d904e205aa06cc271030e2bec5308ac501b2535407f84e7030e111cb688ae702322a8a0b5c18704a22b1206cc18709f6211a069c00d030e162a012c00d01a615ec38c81df030e16141c18287037205ac2d680d9004a09243b641b981a615ec0ef836707060a1c2a0897502d6081c0dc80d90b6904de09b8514830f061c166446395661f0c55442f1802a0032169c0a90019061e41d818724da0ef4a028227022e15fc1698177149e116452b42d385a6061c1de82270afe501408b926d154a11641788a5688b31b6ca24889b00210bc61e88aba830f0564138800d00660bc4113801505a609c4936845902ee061c5274459830e2a92178c00d08b209c40bb82f088b30b4c229c27115850bc600a8a5e85a70b4c00641a7a52e119c451409581024ada042c60f05e5005604a810705e2021400a8092812b14ec0e1833506ce058c04a8166810b043408382f1037e02120ccc1a70256066221fc32f2e150ee636b86db192d08e611c816e81cb1b146098375192d007600e80e4813324cc04c959081cb0c54084845281930394083808f0191086e266821a876f54cc25d819a87231b741c841a38a42068a0d4c02f03510a4e3a1829287630c04398434d8ace137a012c367004904961a281248677160ca7143338a36204218fc4bd2e090b7e25c8530858b0d1448c41e180922fca047c08f03c10aa62118738851f0ec43aa42778eba171a138c747001908f642b8a4c84770edc02a41fd910a000208cc55d0afe046444f41fb83f65a8c0f98f5483f7424c313912683f307f40a741f784e218f20f6c13124e106c618f812586de5c7a08fc6431a55041618781b0814f49b4552407ba5b2292a025c8c115b9008e17e86db08fd00868b081f121dd006e12b8716801b003400d8159077a49b4001802100f6089c2bf82cd15ca008c537941b0ffa2b8a011c18719450086006801b000650140908117261e49b41c683bd02b24b64024807b044e15fc28e8021037e04340119463010e012c16f84790b9e129c554404b8a3a2b6c53b887315ee0d3422c40238b0a0ca43699285108a212c45287ef1cb22b0c4308ab2804314742bf8049151a029c16f401b80f6006c96c811f020a01245738a6f15a6)))) (q (q (ReplayFast.packedGroup 6 0x196c8cc4113801a52b467840f3801a33c4262859881974654065908502aa3ff2065d19526fa3dd2054c4910b4502963b0859e80e3006c96c800d000e3034482800d2562324c2e48cf10e2631645a8834f02a22ecc0ed81a6804700345ea8b832bce2f8200dc00d014a006c01185c918ee2db469f8301252e228c45787e9101204ec61885fd11f61ccc65981872d11008e41d801b014a49b41958071015215cc49b80cb0046006c936832b014a01c405480cb060215cc49b82f7057a146c0ee891b025e200c311877b0c9a1c3c36c8caa81970bdc1388c7c81530cac93680a90602054417b8347050a095c0ed813b0ffe032c12484670e26351a065ccb7132232aa054c32b24da0bdc6248bf118f60bfc12b856f0af22102038cb7116662d041d88b20803720ec00680110b9202941a3876901e60c0400d85fd0e66032c0c386ed1fce3d2c8c1804d028a050491790110a4e148401680710f0e1eb40bd81572cde02a465680bb1a69006e0068301000e172400d8113061e0592089c00d2b52061c376914304ae30ecb2c8c3c81e700342e48c83190201fc638401b801a2ddc00d8b22802320ec195926d014a044c079825d0e2e00440cec4c50a6e240c49b40f3a4da0674079871704a103ce195825704d60cac2c180f2833b0cac0ce82570e2e2de20cecb29040e2c7a089d26d065602941a3811304ba067404b9711068e06c46278bf718da18c43ed87c8836309741a3924724ca22d417f87cb17d21f24623419d967625645954113865649b41a38c4d17ea321c12b8958814b06c40ce80a5022620ec6a34113814a044c14381b1065649b417b8301054615bc1cb825b05090a8e590825b060226445b341b183620a1c089819d014a49b419582cd10760a8a166c87d06020d145bd8b47164e501436d827f0c62045c162d51905a906c641d81b085432c2409c8b0083631c4c089819d0362054494b88a3115222bc41e880912e649b419582a08363067493681b0850f044c0ce80a5050e350c3898301068a2dbc0a89297114622bc3f488091a8a49b41959405196a0bdc619811704fe119c1688124850f0a1c0ce80a5057720ec6a742a3998a0f4469d4287822606741439297115220f44b988af1012228c3f481510e2649b419582a1195e501436d968885431fa41808345185e32c4b88933d0db61eba143d26d16d204e44c241b196d604e45a44113833a0294089883b1911044e0ce8113107631f2089c19d24da20ec089419d814a06740d88373050e0a84936832b196e059c61a42a1850e0c041b982a10ade0e5c12d926d06560a12150c2a1115e202416282e4854339645b3428786020d141b986d70e2e491c12d88b5116e22943bd82870b06068c1958c2c850f1aec392868f0e1506c60068287014a06741b982a124da0cac0d842a18e861d9c15082a303d62e62151c373248e22d4452807f0de60cfc63342a1967201fc598419d814a0674150800d000e0a8c4828bd4854700341b9858303460a8cb2c8d32854700345b942a1801a0a1e003890517290676052819d050e07ac5c9428783d62e6403f8b90833b02940f58301033a2c2c5ec856f24da0cac5d19243050906761b985830e2e491c0d188b70fda49b41958b7f161206745d04285984e30d434b8bfc814b00342e481eb014906c60d88c4884e3312463c81b182ce2fc2011c34504a200446978b71197230dc08086bf04b606c2008c02316922ca45b5825b0021008e01182c504d730141e88c2e80472004401866d0ef625cc65880231a0909466a28cc31a720f445bc41eb897a02620eec345196a2dbc6198d2d038709242e2419d82a218ca097c3731936059c60b40a5814a2e4c097883b173504be1b99247116e4b1c5c8811b8cd20cea052d26d014a20ec5ed8b1317520f445e940a5865649b4052837317ae2e8c0b38b80814b160c38b81a3179e096c5bf4081804a089c00985330aea166c04080a3877a1d9a040c025075a089a00ad4a31781004e0068015004a089c009865f2cde0ef40f54013802602040e192f12a1e2142040c013064a0dac2bd8025044e14d404092f12a1e02f408d40818eda0094113853529aa004c19292b9002a028c4d2808102820f8c05289a508ca0672052c9a506d615ec2e1946f1191020601282270a6a53540839515257205340ee80a50a8e0204a37963e814714d405e86cd074a028a009c00d002659bc32f8025044e005409781ebab8e09c2097c02501570ef41134013802a070c009800d025e244c84480aa8387009411383bd0ed9046e08d80a30d99004e01282270a6a4ae41f08433002610c2055c0ab159506ae3ea8333035623bc20291a283571044b734165801a197c2a540e591d22a3206cccf5176e191466d40118022227409240a9801a139c0c38d4d1a6632f429085831e7d009696c8003004a537406c8a7a8007009415a802501b249b400181650e4203941a580a8822731d409c8c4e81cb059406c8025000649b42ba94dd01ca317c9238113116a2e2c452962704a105960b280d9004a000c1b8926d29ba2a8c5488a9f02cf096c18e4165804a49b406c800329ba317c62e8c4329aa54540838c5518b6584c45b92c708aa0cea001d26d0aea537438d8159280a0e3444c8015024254fc13d81eb0006230c014810d0cb6011c4669325215e443c02086071dc2) (q (ReplayFast.packedGroup 6 0x8cc56084e115c649b45588139044e04aca8685330b3e166c2a69316815708cc560812915621c843b38ae3027202aa094c2330e421d9c094940484670d9c52e874d022e19e411382c3001a08cc57c890b15c50b0e9368ab10cf2089c1b38a5d07a22b8a15bc5730b7508cea6884e08337066c41f40bd817a0e9412d84f4806b0c9c18d803504650ace232825b09e103ce321825d227102f612c825d05c901c60c380bd0a4a08d4ac6883b003a1cec04b8127272a0cd4196876b0a2a196c03880f32446513408883cd1e8210248de40f3828605141598f41202a46f420583f3246e4ffc8f640bd90764e5404b81eb087608d419584bd2b1a033439d813b024e56440348335065a0ce40a181450b3a025418f80f3017a1d0423b93bf125902f6a8780bd07d21d42149c293077233b20c3c83b272a0054958818701320adc1b8873b022e0b0c64d92470dae160c45b92c728923262161c187056e005415080988583050c04a4015830e07ac04b8bc12562328415b8187046a026400a82c316be0b9c3b392b9010e0b02173c545030d0b0e67e92b119420adc0c3809901120b0617f8610856f4ac40c382351916026466886650e7604ac6648323116a1f2c09381eb012e2d2c5d587c9198d08b62cf88fd0b3104ee25e813a830f08b496c8186845b149415192b109460dd4116834f06ce114c12d82b702f6076c32182c3011a069a15bc22d12520d3a116c2350a4a0a8c1ab81512562128c1ba871308a6096c00e817b03b6197442c88a30fa626dc3f981dd058208b4987410d887615d4324810d0b8104be89d869124290266195926d10760e5c11a84bd2b1a1cec04b9395013256440938335065a0ce408b812f05ce01a415e8143028a025400d8beb17f2302c2c18458812b5b2404a82b6825f049c25e8099272a025c11a839710760cac6098c25186e2e2400d812f033a306a097c6452b1a0cb419a84bd2b2202649ca80970e760fac252851f078201a49be83b3226e04bc8cc8143028a573a1cbc83b24da0cac1cb853d185e2fec36c8235097a1cec04b939500d20af46048c1d0dda051417f84a522cd14f61cb832b18290e5e41d82e7898a24dc29b85730b3e08d43b342a186ee059a13bca4925b22bf413b8b1305422c0c1b992b11602059c58742a18cf209dc5898b0b0b061d3408b86d7161e0b9c13b8b1327ba0a82173c8b7258e512458442a1a5b22bf213bc39704ee1d8429e82770cf22c2c150839704ee05d458885d30da62c242b3944b05ce215a150c2fd24da2c0213bcb03071a0e5c843926d1602542c17f82a116221d7495394d7016a14dc9a48277268a16ac58242a1871a542c585926d054114f6b4f8afe85c30b8419d429185222f42260c26d04f213ec1d384c104f209b454644c1898209cc136827914c514c625a85710d56560a260c5310982190c390827904e609b41b386d10cb602c47c788c7150514eeb7e93450b7914c63b0839b06aa09e41368a85151e1d3408b890d2a16089a297c5ad1f11130613c826d151512ee2b8944e854f0a9c5c2864718410a9e321864116f9047e15384bb0c8a047a25dc8271a510ede43994b109820f7432284e086cf19e411a8163804a089a098c2490fc1043e265926d05fe142a064c025021e089c0988148813b0bfc8b6401d846a4e5413a809d00e209d4064801d2aee551c4489366803b09d425d801d076d032618a8275272a0c5c038809d8a7602741b380c902c514ae41486890d161a4c91842ed85da190418e4529865e57ea1f1c34b25850ad6203880b109a12ba006c3e3001a321415a83a718b50ad61c782b5166e049c04042b5856a31e49ca8a9e856b054c1c784e700362a7a006ca9f18e6003462d926d189a0ad459b84e3027231e215ac00d18b6054c9ca801a801b0f8c33c874d056a31e408b8b3718e6242c41d8c86800f00340034525801a1722291c00d11251476006966e8a2b00346914513801a56a2285c00d155d13ee0068a8889eb00345c144f1801a30ea255c00d095513860068af089bf00346a444dd801a2dd2265c00d157d13060068ad6895f003429744a9801a2ffa253c00d1685128e0068c9c893700346494493801a32f2248c00d19fd11fe0068c2888f300346834473801a339a237c00d1a79119e0068d3e88cb00346784455801a335a229c00d19950f8e0068c7e87bb003453943af801a2f7a1d6c00d178d0e960068bb2874300345ee439d801a2f321cbc00d16190e0e0068b5086c700345bb434f801a2d621a2c00d14b50cce00684ae86530034579431d801a307a17bc00d16450bc60068c3085db003461c42e5801a3032169c00d1a410b460068d30859b003465d42a3801a343a143c00d19e50a160068d4a84e300346a6426b801a2bd2128c00d187908960068d0c83bb003468841b1801a2b2a0d3c00d18c5061e0068c1882f700345de41658dd64ab2065c57524ee0202051c00d19e2032c051853319d5055e36c86232d19028e00680a319e2139c079c4bd00d203ca09dc0690b3104de373813682274214022844881970034678813b0146333c9d18cdb19c60f040898b5519ea129429680ca8277003425e8cf081e7167406cc83b0ecd028e0068cf519e2131429b80f30b3e15c42ba8b55065630440518ceb2b2207ac41d8087176e5ba406c8cf90b060892097c4a50c8a) (ReplayFast.packedGroup 6 0x20cabd958b02f21dbc0c687ff10061fa43bd92fb05aa077c13e8365068208f4120870d2b9a063a0c6c4cb0a160dbc1a483950c6211b412a84fb07ba229c13140838a160ef411386db071a043c92895a50106086c19440838a160ef411386db280a048408b930f071a1c6c265836f031a1ffc40187e90ef64bec16a81df04fa0d941a0823d01061c34b228414831b0e3438d84cb0a160dbc1a4863108da13ec1ee878f036606d435641258a1602341a2813509960d24087826b0a46091ca1b88bd1012025c318876d09f6460cae386ec811b49b42858135099606341358523048e50dc45e83151012077c092808d012d0636936850b026a132c1de9405062a089c08b81df25f61fb4401831503be142c2658125012e096c12e84fb07160f7209ac345045e04d419494bf0ebe0c4c0194135a80a045c936850b0cf2089c04b837f031a077c1ac95eb09820dd434a821706ae1c4c38d815107ba04d40ed84b310b106361ab86db04fe0bf494b86bb114622a43f487e50ef60b5416b966d0e160dd40d2818d0c3e13040e9422f845e49b4285422f868a090c04b822f098257ac0ef83d1047908be1358665048e0ddc36c874911721f5c45b92c702a21a541ee835303b609642c4822f05960cec11e408d84b602320c5c18b0019059e262816684a75014030930e849312a417e81e0848f160c121c013044d025e094883b012e04a20b2c27d117e139204bc165050a004c237926d059a00741d084c3012e046a10dc23d03f31ae4290949081930c2406441c385ce0c6c13383231e1504be09786850d06448a0ddc1d926ce07420ccc5b10b65062e35d86bf1a6d059e29b832703f203aa0abd1310d0644ca098c5730a49042e25e852481fb180443440e78cca3dea06bd14722a60fcc77740c381860b941bc828681870dcc1b88250811b4b6427d40138cf2571c9ca80130a6614d41de95130a36043c27d826b0a1606c40ab81288027004c09580e701fa053417c818b0086543412980c32b8e49b406b88252a160db40cc83bd011a4e5433c822d0916145c121860b03a60a2c12a8aa702160d241ca87ff15022b441248a9482172d7c58d816716b503f6009950d02560ef433c81bf263208b2073c8c50025034626a82b4818704ac0a595c70256004c936950d03320ef404693950cf203fc129814d05f22a9454988f30186122c28b82430c160a2c55b40c384fe16642ad85730e46176c91f82a519f204c460840138cf24e5406183bd2b8e544c2658013069213ec13581df0a16070c11e401380260d12061c12b2a1a02f6129814a811b0ef4095874b2a1a03440df821b2a2619d4375946680472a545638e59159d001e11a801d00460e94003826f011a0e0c0dd810b256220ec22a84730936130c143408d804608d4137801d074a0d5496c82e5017a2164451883b25620a1c4db849a804709bc011864301860d2c046885911561f34a3a808700e20334073402384de02340a980fd25b20074292883b0046025c28a408d803a08d496c80bd000e030c95882b3011a129c41d824706c5023604680068567023413b40c3800e4b64061808d05ed030e96c801d09ea09bc00382b30cba030c17f84a885674b6400380c30a2503f607e8007812e007411a852525b202f428a865b000e149432740fd80e214d407e4271860e4f7a137d2d90a4a09c40668525046a0acc278826f0e8619943b5913d28064c2c9ca84930e86119caec86dd228509be29282710a4a08d42328275075e001c12a826f09e2091c0618492848f0d1c123402380465ce413b4271907609c2193c4c501d90c8e18d83f71e4d0c6e1738267081a0fd478642678822103c13342e7900a5aec20983fd239108960c3822485c315342cc42d38ae6194215dc2bb0e3a173447242d1a29645842268f668587168cb5742c1802234b215dc71d057610141f68f0c85773bf41fc918884af004468441bd837a1e0a119c54f0b39068ea63903e833b14cc09dcb5300222dba08dc13b001a046c66c8129034603f40ce41a3823604a466c82d30a66067208dc2d302760034a6e811b16c904ee09493950276347c0088128833b004468f413b99b219e466c813b24da329a09dcd1f06ce2d941e88d1a82370b4c18994d106b234a43a696110cf2045c3b18d1f1a4e242c68d40119076068c936811b195e1b6c17f823316d20d241958c2b0e7e0e3c27380111a72067492392651a0222dc12a82570a4e1dec18a8bcf11da1c3a08dc1a324da1cfc1c7813b1076067408d8d1483d714dc116413b87d600240d18233071e139c008873b097a563404b81eb027656440348335065a0514160429d85c2491a08dd247116e4b1c08d42338466068e29281a305a108ce0a9829d29ba00341198bcf24da0cac4c28c2b076220ec69c4233878a054ca6e800d053a49b4195898502722f8c61f83b10575068e26f883b00fe0a120b2c52509bd04a60b280ab004a2972055c16502522be42c184e101562bdc27383a715820dcc571857302a215a41a481a30a4208cc93286d7248e1af4006948f116e10dc35892c72d7e512408b817107125acca9f412981562bdc270875d2ba629741c688f9001a059457183d102510596113951309c202ac57b85730e3214cc1de903f02565434b9485dd128e122c566874b02ca0a2a119c2ff025349b455840ab8156))) (q (ReplayFast.packedGroup 6 0x131c2928169803a1452071c077003a01fa03bca6d25b22df408d807701c620ec5e54077916a22f4404807705fe49b45cf40e3ac264ac45cf407782d222941d694dd01c623745e5807717921e5c5e1416991b6563c04c40e3875a53740718b8f116e1dec0b48bc5040e2f0a0b4c3ad093a13145e182670d7e0b6c38840e3875a510ca758bc481c30cbc2ba80e301c205a2038c32f04f207ac03841bfa48e06fc45a80ff114a13441948796868b3cd490282a523c50d0695a879c800715d400190e5044d04de26681368673184cb7f411982321e5a197c007012d0cae0d282670d390ca61ab835504ed0b1e1638ab908f601fa163c329044e0b1c1b5836506d22944549890914d10b1e03f838d058d0ca603f875d0ae61de42cd42478d621afc35c8a93048e092a191c5952cf1092625c88f0816b501405a958b261e09249c4407782f61d743ca883100ed0c6e1338128860f0c1c18d919d050e47ea18dc29d050a46a2183d1db231e086c8e742fd87d6189217bc3eb09550bc61f584ae85db0fac99b407587d601d2174c3eb26e90b9e1f583d8802b102400a42e588160052170c40700290b6e296801485af101400a42cd88060052165c3c300290b0620780148577149c00a42b787fe005215ac3fd00290ace1fd8014854b0fe400a42a387ee005214ec3f500290a3e1f9801485170fc400a428787de0052142c3ed00290a061eb801484ff104c00a426f88220052135c40d0029099e3118014837f14840df40bb8ace02ea0d1c5330345098e31f83b684af109c83642518e9e1d920cdc275033504361b9829c820f041c086401b871e006a07ec05701f9000e10b80028497028c56142498a1a0a02123c2b702e9026604c8006848323e40ba423d82625bca117c05701fa1f04440822b0c0218bc33742258bca0f3a10dc401002907ce2d2810e83bf00344eb8bb483bb092c96741db8ae2083cba6847c838710c409e84bf29f106fe1dd834d0d72159c18c883d246906d6075807e82af14ac34481570d121a1c346913483631834054c0a907d106aeaab8a4c81eb03d407c814a81af035c00a41a7835610d400a41a5894a0052008c29300221b220c7c2c119c1061e227867c82f70334085827501d505d6292807e826304c42b9807e8187030c27841658372089a0a8c87102a23d440f88f7082a307bc0f9907a81af035ca818eeb07f2451209ec4330386005209ac2d11ec2112c7b1410f885e0aec00a40c985160052041c3c1002901fe087807f0192020a087c10f0479049e27c854309ed043e08784cb024e0ca428581390485049e03f8447010501fe08780810105005600a807f036902ee35c80ba802b19e4936813d026a05440c780150ba61b4c0ba828d09624c8417e8127034a4c3c0c3849907a2146ca488d02802b04f40c7827f05fa00543a687fb030d04f609a8151024e06941bf83a724da1d349d894c5030e045c0908c6118ca197c258890b0ad21484264801520ca4c8446688a902f247c441e81bf1e9243b430384db005204f209ac12702a20ba409a4151a4da063c0d887630ebe0774093867908f2120445a866d034a05440d38973092105460d887630ebe0774093867908f2160c0d2817b06a6025c1af81512bd613040b28588836349b40c78679030e06c415187610e9a345c08b8481116e4b1c19d8d02836319e40c3926d031e049c0d281b10ec21d3400a811706ee242c0ed86951775061e11381871a11076e09381a5248e242c45a88a510b234020d8c127044a020a0bdc69502f5049e0d88367024e032a0d8c07f06ce114a03bc75d28e626b42f4887b070e15cc32c847700ee0a3c3aa84ff2c7502ae25a85310f3a14ecacd407f815620ec03f926d031e02ac1de838f0196089c0d281b1159e04e456341b1a4da063c1c688f9152a0f4456340ab802649b40c781b1034a076c56882ff0692089c93280ab25b24aea0d8c12703be01fe0d8852500fe20ec0ee41f9871e1dba03fc1db159e2b1c03f824283bf53741c78080802b2b4400a8d1483b7061c9ca8256836b33340c38ab6836743ecb5481fb2a9a449a0d2ca53030e2d6a0c7caa7030e327a0c6c2e10a21008e033802305b6049696c92e28047008c30d86190c2a516a011c02305b64b648254023838e0b6c0d2811705f206342198023031e008c16d822d276205e49d04023824a071c219818d05b6045c0d98597034a061c1138aa705f21b6c16b87eb114a0c5401141b3830e06c2092c125038e10cc0c682db034a045c17c8d09193e1b6c16b87e9112a025c2cb8d131a12327c36d944b1a0104960e38433031a0b6c0d2811705f204940c7c47909460e440ee4125a732071c219818d05b60be42cc8573024a34245ad8d0103f2344a0c6c1c70385049622b86d70db63282061c4fb0186049417440c389f608d4128818d05ee4a5c451925d0186491c00982f0831b13ec12886bb06a24ac425484e3031a02ec178418d8ace11fa092c4c107020c5c49a8083012e0c5c2608381126a0bdc3af84f10d2a13d442c88a90fca234c0f081250952092413f892708fd04963af84f10702234c0f084c1062e0e8c1978097126a0bdc34a84f510b222a441e942905e225cc23f410f86ce020a046c2ed09e1020e9368125011a0d1409a80970a160ef411386db280a048408b930f071a1c6c265836f021e) (q (ReplayFast.packedGroup 6 0x1b6c36b8cc280e73c54796806b850e3c1202ec24d00fe44e402e84b70119016602c82c104363b5a02ccedb002a43e2011c0050302008c0e3807300ea016415a8015222a01ac85590f70bc618142809521222e3d6488894210b6e02cc88781510bb2064431782c90f621b54279405980e60b6c7628ed91dce18e437b8ed71dd23b942f285012a4250847358ee30b6e016477080b388d236da02cc60700be06042ec81910c5e1ec493380590daa511a03ac0730576001441180751d8a3b64770805f0c0e0a1c76b85011cd608a40c840758c160ad400a93cb21ed01ce0398edb056a4422039c29d05823b62035d1130dee4452011c60d000a071c0118ec526ae3b5c10d803b0bbe3b6c2458e830c5617842f18ee11dca00b42448ee2805b060430080fd0c5e1efc3e380b328e1008e0e3801500464d5c854402380460054160800503024d5c87c860d2842440c37b91050c56178487f85b10916071c16d8fb3062a0c3c9c89101049a180407e822b0c5e1f1c0598bee804700549ab9106800b01ac82b8eb1000a09fc16082b5002a416402a905320a218349e54005800a3ac4035804d009e01440298f9d20264114829802d209e122c011402d9d620144822805320a6186c027901300d6415c38286ff20be4c4c830400580e601fc01690591d6201d4829841b20a200c4039806b20ae001483086f720be1bfc82780c10a4a55643c4884f027a395c7f44073805a41640359057000a418437b905f0dfe413c060818920a6106c20f905100e60344156865f034615cc15e822681a301ac0a540739d6200c40359057000a418437f904f018205047f484d505e24c34aac40059d6206d401690590c160304758806b20ae001420d841f20a200c4074955920be1e242f186a5109e01cc17884d50dc608bc3668fe90b2e15cc1b282ad276e1adc98481d10c760b8a016c06b20ae1c0482f86fb20c21c1c827818d20c60304758802d082e414401885d101a2266c7f48785055a4b3416c82ed20b611146cb865f1e9e05d401e84c529620204b348114805b01ac82b870120be1bec8308707209e063410a90130c2e1a9430f80c11d62069c3cd85ef1fd200b407895590f06517c08e82bf0d6e1b1c2cb822e836b01d4829413d89aa0bc2060c06b036a06f403590570576139c0e180c1202613ac829841f1d6204f4827870520be4edc2cb86e28183030475841c380d6415c15d90610dfe1bdc827906320be5ca439783150cbd06f60de8eb100d6415c15d807520a6107c0e190610dfe413c831807f0a4a03ac24a8398838701ac0de8eb109ce030409e814c837b01ac0dad05709ce416437d87010e0e418482f904f27c6074a0c6d053031301d4758413d80ea414c1a580c12026013c03a90530c1a01ac82b830f01d24bb482f40c180ea414c82a80c100ea414cba19051006241540359057028204f4aac8785259a18b482f930703a101d6035905700ea0ad209ec05128564112060c07520a6106c82880310c1a01ac82b814f2606071c82f90450c5a01440de407580d6415c060901309d6014c173935900e90306060905100a60f540358189084a416409e85fb031a070c103418d83120304828842520b201aca0e9056831301ac82b818d0282413c03a81890e0a417a0c6c055031a014c03590571fd200b4aac87830f12499c4278251036a062482f84d705e2139c37690630e9e222c82e425180a63fa401695590f064cd40359057202613ac1734189831a01ac3db80c120a206243c1933524ce014c0da963b09ce0b9a0dac2bf05d606d209ec18d01824144035905704a2413c09e84250e0e416209ec3d500d6415c09e85e50e0a08bc82f4251a0c60634060905104a2417c03f85250a3a0c4c3b742518bde08be0ba87e6831b014c035905720c2175441086ff0dee1e34827905f031a01fc29295590cbe00b41568fe8831b0304828906100d6415c37d9059084a015427485d50dee417c2f1881d106a0f540c68227064e01041e9844505ed03060188053018206f640b878d2ab1030603590570c5a417c01880532ab21e0c99a85d520c2418c17482e70bfe139c9fb406b80d6416411780c1083a108c758905320a2014c0de899a836b493c82240c1845e14dc758806b20b20154060887505ea13b2060c1b50616414c035905904a241442e88055045e1254060905d0bee0bf2185c25100d60f540874251845e3ac420c905300a601ac82c85fb0a6a09440a382079fd200b4103425180aa416482786fd0e06418c830905f27de030404b422f80d64164117805504de3ac2117c25106523ac40359059056e0b94137905320a20154aa1905f0aa2140c117430386161db2117c6f520c101ae758834d045e0154035905308520a3c8288501060601fc83685251e9e3fa40aa8469276a416c107809709ba190c13b434d845e0154128c59520c508be0359053054a14dc831806b20a60a9421390510062014caac888b00fe1e0c82e8525266a0944830860305d1081eaac87730f0506be93381ae80d73ac43068421040e418439b8503255a21ac032806b0bc206648288f9d208a416c3a182d7045e0154244905c840f3ac410393ff20261834210834d038e21ac822905100624a021a6c1d10a66423a103c20700aa108475882d706974d5c82842078c1a54a482d8421040e0ca625b807e840f) (ReplayFast.packedGroup 6 0xa440d98f1d1e320ac426987b9102a0f24040c007010201fa0d9c19302da005486b91f705621ec4933951f23f212547e8855510aa0afc30291fd272208520c9c16d23323be485f82b10f621ee493382f52a3e466c24a815b1f7905b60b691951df20ad48c2416d82da005414791c682db3c241438f18823304648cc4141a17e0a3c865405d85da466a02cc68504c1008e0e7806f0bce17942f18629000a008c87c912100b244640cf93ff203e007c0a38fec803f136400f40238bce073c2f2862900ba122c011814103620c5c2f085e30ede042c1969348828318a42f285e7039e017424580230b2a06c2011c023027f0504885405da7620172085c525137e131a02ec1cf038e17942f08629027e21dc0d8807f0912042c02e413f839e1794314813f0b2a0c140d8413f8bce073c00281c70bca17842f186290b960784011912b215a449c76e90fb00620a3c8858fb5005a122489441078c5211142638081000e11140e381cf0c52122c244813f064a0b4c08380b102d904fe04084890916001c3148083038e073c2f385e10bc604fc2c783150326008c9b0912a83274d840c9801502523cf43428f42827f020424581c7039e122412684830c5200240038083088a179c2f085e30196041c0b680b110360c542ac81e925ca142497a813f26c2064c00a8f3d1da63d0c10f977083270934b548a84827f00140118edd215a44b409f902082db09342f385e50bc220fca9f802303663d72083c08109160c12040c0070c520b2c22281cf00de179c2f085cb00aa041c0b6831704ba1efc977956d032607a411d828d010202c20b6c4450bca17842f18719064a192c2b982d3065a02c4b67801504124ffc0c6816c84bb041c003862900de17942f1831704ba0c14987822c860b4ffc0b7425d838e073c24a86570a66078412e90db1e42547c90942919e4200548fd41078bce01bc02a80070c52020c22281cf0bc204642288107033e0c140f880b1064a0a42182c62905a6001c2f185e500e2097618a936084b309647848ecb29263c7a12cc28f05da547c865419f9db60a3c8844007800e073cb8240998b261a6a003c099097a001a08cd1cb051e3c72083ce73051e3dba079c1071e1e0a1c79440e38eba501a06cd07f051e3b0204cc097039e0c7a037c06f012e04a4034831e80df06d42f084a10bca12ec037806901321c8431481a50bc2036408c845501c61dbc079411980de01a431484a10bca178408c80eb05ee125432b853301c207843458f3a8233036403780990c5206942f385e10c8601dcac9958c80ef01dc5d640d9846a01be04c8629034a179c2f285e10bc6187c0cf806f06ce295406c822715a60d5c08c80ff02022a5c18b82b881b301fc56982db0d721e44454877b0e121b4c2e98add0db2544c554406f834a01fc25080d915a60b6c35c958911521dec388870906020bfc3698a9700de2aa20cfc07f094217942f084ba813318a40d284a10bca17842f18099033e01fc15584bb15b5067e11a8099833e18a40d284a10bca178404c80d9097617842f18adb0ae6194411e94070eba29b454b8add04ba1c5c81f822681b312ec55c40998bc2179425084bb00d218a40d280d90132028c0bd8bad04b218f4603409984b6026206cc5e500d218a406c910705ae3ba206cc0d90bc2178c4d0864a85fb0bdc348868322020b5c77142f785ee0a141528efe85ef462c16b8f0e85e30f7c3038ecb051e42fa176c28f05ae4732174c28f20610b9e2b883412b061124297800b07d21682171c00d0c8a314a170c2e1050a0a9478342e19e2e0b5c8c9407180e2473c790828f233907b629981ec85b3480416b8f3085a30b341728f1c8567469c8c682b51e010abe36b92470d461c22156c315003509d613a82ad05660adc79442ad9e1e09fc8eb42799e2a0b948c842759e62486c15a91e084a33d048f6828f237907ae2e788d71952190c5cf418783023ca477f82e11e6106060c091a504fe46ba0c0c2e5002a486a09dc13b1e1e3ca41438efe8277041c8d282b52315041e00a828f23ad038616b82c1234903768f291b3051e3cda068c5b90b5a11dc0ee409580aa5c5c01d8ef880e301c48c782a51e0501c616b80d080d34e541978069098a09e441d81ea80d30cbc25e959104f2002408380e102a601c4197827501ba0abc0b793b902e608b419a83850286051409d8069012904ee0a9801b001a325467483d119c1041e41d8107065d01d603a86c8820f09e40c0833e81c320ec038827901c2004c09d40e1865e038446582790ece041ca6a4071907601c209ac2d1030e04d2038c071045f12f4197422b86920d1c13b4229a3ee472cb899036842b08548d691ff05ae3cba10ac21523420b047834215843600547924207838a0c120f9d37d01d9078602c90fb22320b5c76e41c3851e3bd20dec26705761c3a0dac32f00fd06c68839117051e3ba20d1cf25051e474a0cfc00700fd063603281b0824f0bfc36d933d1092049a0c0c7670e324b64066818102dd06267cb8f95051e39f20a8c1fb056a05420c0c4b528ae07942fc94032119050676e828f21f504f615a82871dad038e0718454823b39bc73882871ce9045678282851e2903a68cf91d1051e3c8a068cf13050a3c82061d5a5255903060eb81d9211e07ca059c38d2bfe12e4246819f0c55023606181e080eb))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0a079c07f096e0c72046c6290092078400a802303921e2c3dc88150f6a1f740f8803b009e0624079808d0b26015c01b81c70bc6172c24482bd02521a147a18ed109a6087408383c883c3012401181c90f161ed43ee81f1009e0624079808d0b26015c01b848b038e073c24482bd096a093486e8a83020f097c1c781068393013c0c480f3011a164c0118049006e179c31481e109120af40e4909483c3005424482bd1d7e07263428128811b0624079808d00fd062601b93ff009e0586245816e81e703cc02b8049009e00dc01181c70bce3b54761878b0f62499c07e84891e8d03ce02485e70c52005484b80230c52012400a81c721c2013c01b81f10392122491440578092015c018804f006e122c01181c70bc203cc7d7947d09123f72079c04900ae00c43148015009e00dc2458023038e179c0798f9b1f5a1e2c9ff87b91f260bd4a9240f38092015c3148015009e00dc24580230bce16b4244816f2dfe14147d281611fb1015e024804f006e122c01181c70bce17847408e7f1d161e2c3d8887f0912064c746404980ae013c01b848b0046071c2f385e50bc201247cf8fc11f5207c40e484891f85012602b8037009e008c0e385e70bca17840799071218600bca3e804881e7015c0268037009e008c0e385e70bca0364823848920e618049fe947c81b300bc0f04057809e00dc2458023038e179c2f285e11d6a3b1c77f8e8503e2015c9e884891e01012624491b6806f013c01185e70bca1784314803701b20124835918b1dee00bc02881e0809306cc02780f30b2a008c2f085e5006e012477f85e71d6a07c42f18f030b6218a406c805f061e06249c893d11e01062677d86f71e0903ce01185e10bca00dc0248eff0bce3ad42f18f03036616c4314804f01b2025c3428f0103123c1407986f71df503ce7818607091a3a1442a87bf25de554c0a38e98809306cc01b804f0bca178431482b5009246942ca807f0366013c2ca808d8a4a0c5c3b740498c520ad40d985e10bca179c011804f006e036404685950b2641bc01781f103920ac43d892672aca0122046c1750046025c3428629036616c42f085e50bce013c01b80d90ede1d9418880f320e6062424692791f3e087404640f3812e1a142f285e3005e0ac43d892672aca147407941b3806e179478391930bc2179401b91bd006e179c2f290750c5217842f285e70046013c01b80d9005e0ac43d892672a3e55947e3848d238103ce7e2848d237d03660e390c31d8e411c01782b10f720bd486481c7217a3b1c15a90c10b2a025c34290c5091a056c7d44037809e008c0e385e70bc218a401b828f006203640799049219e1e2c3dc82f503664344246815b1f5506ce34280970b2a4352079c0d90c5200dc147804f0046179c2f080f303f216548f7951f0f7e4bbc0d941f9806e014401881f90f0a01b20fcc09701b200dc314828f0046179c2f085e325de07e48f4907b2aa6051c7fc41f98f161a1483e40f3806e00c4314828f009e008c2f3848d01e61efc3e292ef05ea07e43c5815b1f4107e601b80310c520a3c2f0815b1f9506ce841878b23d903ce027848d01b218a401b828f0046073c2f085e301e606cc003807e836712340d991f3090a163c25e84b5280e07e47e58e230ab2155427f82bf2b4907e67e785ad0b62155443982bf124253dc37741b38c0a22347e740f381b200dc314828f009e008c2f385e10b6216540c480f3030a181444681451f2d06269c8874f060503ce84080011f9a07c43c5821d0f6a01fc3ee852503f2097a06cc629006e0a3c00a804f0046071c2f385e10b6203cc86690790f161ec4933951f23b2477c2468fc90aaa215415f86052722477201bc04f0046071c2f385e10b6200dc75b8ec91e1e06cc3c54037806e071c3148287031203640a38ecc831300dc2f387b10312051c75d4189804617843c581471e5103663148023009e0a1c2f29267249e0afc0c44037809e008c0e385e70bc2178c3148209007200dc06c8f131da63cf4158877526de1ec4747926726ba12347a142099d363a5c74a8e9f00be00ec15887750f6239ec933935d091a3a8201bc04f0046071c2f385e50c5213641048287061e09740c48ecd1d5e051401b80f11d45097618a804f0bce18a43d8880d2aa612b475d8445000e131c2c78595131e4d820c4c60700be499c99a924f26ba215404084e72b4a06242468f2b1e8a05141678eac83133a247488145059e0622104c04f0046071c2f385e10b623adc7648f0f2aa606ce3d8926710fe064c788848d1d0e155442a82bf0c0a3c549c88f1683271a14317821f0c0219aa040c05f04d1013e01181c700de179c2f285e10c52015404a8193009e046415887b124ce4cd41048081028a06ca040c6290bca01bc0e380230bce01540c98147009e178c03880950bc2046415887b124ce4cd410487b9102a0a3c7fb80810959082677c90bf230a014492782bf05e2139cad286db01d1013e0c981470bce01bc02a85e50bc64ffc0278ef9233a3fcc05c902c809f064c1ea81470a36179c03780550bc2178c31485ad009e4834114801f1ffd013e03781c703264ffc0d9804f0bce179404a805500460786a9382b0809f0144027901a8367064c0a385e700de01542f18f211d3a007c75441938bce01bc2f2809500aa008c0e385e10bc618a42d885cb0326) (ReplayFast.packedGroup 6 0x179c0378055004217842f1807f2422485c29281f1003a06dc1d74033ae6a00ca011c06f00421784908802300fe01a489240238bc2179425d85e30bce01bc02a80070c52172c0119165228e0784877803b038a097485b93ff204e007c7f8808f0f62499c0c291670e6e140c03295370331023e0348dfb03224ccc7b181e9007a02c4b218221015e15d4972844329f5008e2f085e5097600842f185e700de01542e5912500d20254011819126d24ccc7be81e9119602c2011c5e700de179404a80210c521ee417a8f25042a068c9ff952520710086010883b004501de03480a303be19040bb89d718a5008e2f3806f00ee008c2ca80550b2200843a186290012001c2f285e10bc6023c07183d501ce07e403887b124ce21fc1048141038a067c085805d0e9e1be4074410b8c5e17fca2040e781c60f5431485e500de001c03b80230b2a0782071c6290bc617840378007001201dc01185950b22179c01080e301ce063408581432809042e8e782b926c1039e9878020811f45848cc920d00764da43dc82f5011e472c0c68fd502b63c72047c3d50231008e0108077011e008a049c39303bd023e009926d01664c3a011c02100ee178c2f0800700de179404784bb01c620ec4398022811f039c010800700de1794314816d07ce024c034808f27c2066c41c800f026d024e31485e30bca01bc12685e701ce05b41f380070bc2008403b84bb01c64d84ada96f106c206841418213012658d40b940e780ee1794037862901ce195c0b640e7800e18a42d692d52dfe053203bc07f046a093a011d161241a1c148fb402182ea17840378021004616b4314800722c217948cc85e700aa178c906803b26d21ee417a87051e3a0a3ca928228808f122c9d840238b2a178c2f08021000e07f40cc81ed0dd50086003806f0bce17942f085e30c52172c023810b00aa047425d80e7065a00843b3823d064a0b4c0f5802300ee01a40e2827b042e07dc14c81ab026a39cc7ab82ff035107de8a382911ec507aeac680b0826b0b8c5c5407780aa08ec03b813500460a64ac68a64804746741488f7c8043039c2f085e50c52178c023810b023a12ec1ad82630042178402386290bc6042c073839f01d900862f085e7000e011c314806f023a17942f1810b09760aac073835900460d6c1ae839f0b2201540108009016207dc07588cf031a09a4097c685033d039e2f085e50c52178c023810b00de047425d85910042002400385e70c961d9c153811f0406087407384d1007a0a5c2f085e7000e011c314811d0bc6192c3b382a7043a179408584bb023e00842d785ad074650c43bb86eb03d61b6409742a784e61ef210ec5e10bc618a40378047023a192c3b385e5021612ec01080070bce16b408f820301ce02c4b838069296a52ac3d342038bc2178c314806f008e047432585e5021612ec08f87670bce015401080070b5e16b40fa8203043a0e8c011837d0eee09a433282a7170d09a6909829922c5080e034826281cf1d9c02a8f7d1ec60a6401196f124b21b8426088cf01cd04760098538821716543b2876d06be042a023c5e10bc6011c0ba820304d208f4192864b05a61d8c25a82bd097a06ac05885e70bca17842f186290596071408e8f851eda005473c411d897a12d40d580b10e0a0474a9f8f5c8597001c2f3968103a1047625e84b5016206ac198832d25d204740a88a64857b12f4b4085e30bce12f42f28629057a4b64a9f42bd800a0a648958ee5002a440a134c76702ea080c2c98268852f0e6c36142038bc617842f285e7000e011c0ba82970ece12ec15e820300450af62f3806f00aa17942f186290532093214bc91502eb05d43b24047800e01bc2f285e10bc618a402387650eda0d7c085825c808f001c03785e50c5209742c980470ece09a600386290b6200240a680132762048424395f2808f12d425e80070bce17942f18629064a1f4416980b1008e09a41488f65002a39b2148c45103ea01da134d067002a3aca023ceeb229a452415a914505761bdc0a682270a1e453a011c767008e09cc42940218042025c3148009000e01bc2f285e10bc609a42ca859103c206340114269812e001c03785e50c5204a425e825da28e457400a8eee804300840348128849b0a448ce4021800e179c2f085e3049a18a42f185e10bca179c03780070042025c12e8261897a04a212ec097051a01542cc8299052e15d418390012726004c9724021812e165402a821d001a0a648ce9121004207c41c987b50fba0992126c00d043b08f4b7892590ecd017602e8f1e82830504765420982da017c43c924f26fe0afc07495a50a0e3aa4147902c833f067c87c41a383464682010c03b2ada00849b4912103e248320fcc055012a01c49b481e1a28e454c1478eee8393456c85d90690eea3eea0dbc0970c861ae41ce4107805e041a0c4c18922a241d48c9802f036d06260468031051e01448ad9083020f549c9b4405780ae3d22079c031051e3f3c8ad908326d21ecc0ad408da1aa0a3c76a4057a3860a3c8f8404f9dea3d1c7a48f071d8603f401d85f28093012415a80152325012678b82871e0d00de14791de80474ec498793b90c961d9a003c08d00ae00dc0278023038e17842448007044608748714007809e00dc24581c7039e122412680490c5203cc0038083150903ce079959b097a)) (q (ReplayFast.packedGroup 6 0x11dc0bd882a82170b0490d41078bf206d2080d3a3036903f607e81011e460b3479b410185ca0b5c90340fda3663c14137919e81e70a8c15b8f22815706d421e84b50ae20b9c05596fd256a14bcb5040e7809a043a071c0cd00d221ba065d583036900760b2801c819314dc0da40bb836a14dc00440af8b3a06d2040c0810041028e21880c8807700ec9604097800618aa047c13f011e04f487b409386f6496ca18408f827e04f400a8ed8811b01a410081d281134ebc026c069009902161428ea6808707440eb804329cd020e9b9810e810306940944077861e000c03b407fa45a47c414391c280ef015c042862a80bf0b0414e821b1ded015e00192ac800f04a401086f311561f34320805702a601fc003804f0162196c04487c91f1e1d845738a8f0e561b8455140078252008437988ab0efa190402b805f15ce001c080848f2e4e2ad202fc07f0ec20ea412a82490655001e0038aa280af04a41ab8021295e228c92e80570cf221b4113405780420d5ca5788a324ba1d0c330866524da19e411381650dda120400e845d14f9008603f805715720e9c56d836714aa0d5c93680210cf22aa456e822701762b4a02bc05f15ba49b45548077044e571c02b407795a6017c56e926d1552043408b81710712015e02b8a8280bf01dc1c6807f00be29b42358adb2a16020c113405f82520e3402f8a9704820202041c13915a5008603f842b010229b41c6950b02c629549368aa9044e0d6ca688021152e0be41e58ad2810301fc1c6950b02c629549368aa9044e020455c94d1152e0f445694081871a542c0b18a5515b649b4554836f02520bfc32e405f8102017c52a808315b6197417d8076810710ac03f408186de01de9368aa880bf05644b38ada809b0104076401f9e2e007c8e982e1009a09bc8f3886b0c12168200fcf1700ee007c02f9192803f0b94018801f23ce456c00192ad0c5647cc30790d500a251fa03bc58f226d007e0a38ffb028a40cc17291e7039a420c0d98315003e18aca8791f0809b3c5c137804d05c1017e18d91e7096a41b2027c04f0485015e1508128809f015c5348a6f00be0dfc027405f80be29e403f876314ee06fc18c890e809f013ca628a6480bf013c53294d100fd016600188e280af015c53b926d14ce04e4537405780ae49b4533405780ae299417f805914f2510c45b92c700ee017c1c48171022e0cec5374077871e01be065807e80bf0e3c115953f24c901661c6824080af013c03f80cb04ee49b453383d114dd013e0128277009e29dc94b88a9107a25cc537404f874e01fa026d06d23cd012e8ad81c322a100ce0f39587260900b604185488047000ca4540218ec257ba00ec2630cb60002003c359062257b40ca96f1287a0a9a002c2f70231000e2f085e7000e008400282310bc201340198023003a00842f185e7000e0014016807f096a16bc2d683ab2e5e1304136867f00fe000c058804f00963e3a027c0b1009e00340d586651f15013e8bb8299213901360198023003a00842f185e7000e0014016807f096a1784b9685e50c5216bc2d683ab04e61304136811f0cfe5cbc9d8848b0316199403791c0806700842f185e50c52015c00280470039008e010800500460072016c069097a00ca011c47520ed00160118629003a00842f385e50bc2178c00291bd248a427401d93690f720bd40168fe109160942016c15b1e810016011801d0042179c2f285e30c5216b401680050362016405b804d003a0084011804f097a12d42f085e3280e16b431485e50bce001c016800500ae03cc761829907262a4c448887280b318a4010801d005a16b42f185e10bca179c0038023000a013402f805900ee07c402b8299012501de841828f1d8501663148021003a00b42d685e30bca179c011800500b2017e2f281b080b3013400e8021004616b431485e30bca179c01680050d0a0164246806e80b300843148fcf051e3a4a026c021003a013c2f185e10bca001c016804c809f01fc29284b702d101368e19407096a12f443989d726c100162458489000a3c1c88390751f8e4704017822300b10016244804f000a1a1492490a11e8e01dc7f14005800a0134774803b0f72005417a912f0f765494812404f84c2025a026c0052e7e4502016c023003a008400385e70bca178c31481c5009a3c1c8e190c920ea00bc9b487b124ce4cd4a1691c5009e464c245848920aa00b48e0404f8b5a16c49279423010101362f185e70bca0134046805703123b0c78b803b26d2017c027406fa3de0a3c7a3404f8f62499c99a937f249e02047a582bf09ce5692026c5e30bce17942d6848b0912013c0188015009a48a43dd816e809b122c2f185e70b5a01bc026808f209a041c876406f9fb63e9c3dd806e811f03f43e282f502b5013e749804f1da901be037802d21da3ec403bc04d020d01be3df87c525de0bd49b4815b1fc900b630080fd293e3e62011c6290012007401080070bce17942f085e30b964604834915122ee00ec01190f5038a3bd485d828f22b6122c2448fbb005a45f2011d0690f161ec443f80231dea0a3c00a915b22de1224241908f22fa5d1c3428096804742ec0c9917d091212340e4401d8bc2179400e84bb0042178ca03802304aa179c0378055000e589490891a1242e5ccc0f8859d0aea199c391807711220a4431a401d8046) (q (ReplayFast.packedGroup 6 0x1a402b8097023603d42fa860f2a1e527404d8ec900e2539c0c186a101ce02b2085c10b050a0b5c76c410b9dae0a9487b40e1800a1a34348822f00d2055c76f82a526be4432065c0e3045e01a4065815701d6125408785a503a607641178069061e5332065c0e3045e01a401180970c1a0224036407980d2072200cc18902a5001603c80cb003204bc00240cb80f200640658f0f1e3a0a8c79840cb819609bc15291e08197480415b91ca80f30064065807904ea04fc91b82b723d901e603c8019027604fc128407981c200640658501045e025c0008079029e07340a8820f009d03860b1825681970064065813b0216117c07082750a0239dc11781cf039a3b840ed8ebd03de013a085c019019609d4836813a81c3006406582750276058c06fc225029d032e09f8f408033006402583bf030e032c04c81608197012c00c82d105b1006600c813501c2037c0b180cb03ee01040c593af0215062e0b181f7087a04742d1818081bf006406f80e19c8e384c2f2820481bf00640708483032205fc2a881a120da486c0c580df2465064600c804b235d03860c88135233203840c28135233200648d792e50016005c07093ff0421064609a8019027a41b4085c10b240104d600c8eff1e6204be2f293730bca51ec065401980323bfc0978f2904d63c7409a8f3d02c605fa0c5c16320aa42140a54135825e1c04794412f827a04bc27e8d6503c904be6b281138302154200cc12f04fe09bc09a91f70b4a424c0998f830916058c0898fd702fe400c21c8019243d04d6137813d026a38bc0c584fd03c9062e09e81351c5e060606581e50082519c2d885ad08b6133a09ec1850aa104d609f81a2825f187c0c0826f233204fc8de4099826a49bc241908d0131045613c828b056e3c12079c0f31e2a09bc8e84101a38a47cc1478f4a81d303a407ac11505ae0a948c840e79db23c3c0f88eb68177479c1378f16806f00dc1178069020207ca047c68b0fb100de01b822f034d012e30680968093183c04b4037845e017c00980508057023c01b802902761a1401582b3050e012a00fc01f00920a2c15b8f06813302642ac80bb02b1012679c828f236900de02491ad006e3cba066c13f019a01a4075406d85fa017400282fd025d00a6014813f01ea039c9a0813d023201b4b89810e827b039c9a080f5005204fc0c880e7005202049a0813f021e178495680232a7a025c30780e900ba07a441581410e5a01c40c5819f043e06b43df87c125de1f7409e81cd03c20e4c12f41ad8282017412c951f1df1062e08781cf0df20782073c0f5005204fc0c2955f01ce02040d6810f0bc24ab404b80e9031620aa0d6d55f03230614b8993ff20aa20ac07e818b832601aa073c0f5005204fc08c806d2e26039a0bec10f211e075a0b6cea91d4a0b3475540f5aabe1cec07a8029027e05b4a9e810e82db020407a8029027e198c0b685ed0caa064c08792ad0046025c30781cd01d20bcc24b81ad02c905b60f48029027e020407a8663021e17849568023012e183c32a80e9092e17d40be81410e5a154c0388519027a089c3d892670db6511a09ec0952d06015207ac029027e03d441581190c2e18341f2819302e20e14aaf816501f9048687e868b236103d60148137001205bc054c065015100a6aaf8121012e00a407a4121aabe028caaf81a709165854aaf81a70242004c1f441218906122c09e800907ca05bc2ac81212d5d03d6415813102a500a60148487012e183407a80988053025c306806d2a62008c24f8443012e03d409f882b031617849568511044e183c000816d061e023c11c82bb02ca00a491390df28fa3cb20b6c13f012e0004a9e8023093e110c30788a70471047e15d921c81eb04fc0b680970b7203d408f416d827e028a08fc013099d01fe3ef914480db046404b405f82da017c0b681fd1df60a14785405180d2195c075404b851e3caa015c05123b100060008069009600ac0bd801300d749b40b2402b8c12012c015860b2af61d9a025c1cf0b5a18240d5815902624dcc00096a700961be403f405185660054788402b839e053409582730056182c0d280010c1201a40d581b31056089c09d86d7023d000600082030c1600ac0358f14805700ac1128208805718240d5400184060804307860b002a0ad4869919100a214047b981cb210200ac036878525de06440008469048a0822101c60b04063cb2104c1cf029d080e8ee828f235618242d681ab26e508063048069040206ac04042018c1647f48e882b51e4507f60b682a505ae461a01dc4d5007507e68fd922522561a2c09441b5885606d200fc01f036907de25d81b4813302640da40b3816606d20f6c3230369076e0ed81b483d74e840da41e583ca06d20b3c1670369079e1d381b483bf08cc0da41d1845a06d20cec19d0369029605281b48227044c0da41c9863e06d20e2c2df0369070e45981b4837f230c0da41b78a8a06d20d9c7d10369036e06d81b48363192c0da41ab8b4206d20d4c771036906962e981b483471b440da41a1ae8e06d20cdd59b0369064ea6b81b483174a9c0da4189a73e06d20c2c533036905ee3ae81b482ef1d8c0da41758ec206d20b4c4b90369058e25a81b482b7167c0da41598b3606d20a9c599036904fe2ca81b4827b164c0da41378b2206d209ac58f036904762b881b48233) (ReplayFast.packedGroup 6 0x403480ed11be03ac04383e9268a031408c80cd02ae06dc177800c8017032400481850016079400b80fd006604740648009030a002c997818b211e01a404888df05de0232002c0c9000a00440408009030a006400e81a303564fe40f2401d8032001400880c9010200240c2801703c900660c28005002203240408009280a01ac07e800b011500160648009030a3c6c0029035211e436400c9207003a002c9408031232d00ce11f806a803b03240028185027a465c78d80310032481c84790d9250240d200cc61707d20194a448fd2800b00748e480c9030a006411382811e36043c2d2937d2abe4dcc02a8f77000a172c0fa8033240e569415f82c921b20b7400e80c9021e4dcc0c28033240e569400c955f000a169402a937d1eee07d478d91c9044e0a042e582bf059243641759085029100ce064810f003a05fc90280192392061411384ef206a051437c915e80334724064806922363c6c08780ed00a61694ab4801900a900760c28e2d03ca06ac00e93f903450076903843d239203240c28f1b021e014c2d28055003a01ac9368253071a036c9a4867725c6075200ecf1b00d203b488d95690033036400240178a12005ca4c400f80ae008c3aa40018026000406492d924da003c1bf81e7046a0d9c96e80ab06fe08d496e81e70002032432d88730009003e1bf93b102ea069402c88cd2b4a07b40d18082800f099c08f4001862e001c00080a3008e069a003c14f008a1392000d26d020e001c00c801300d2003c139801d02b605a400080968033001c007801321360c5c08380c1003100ae01e938a803300dc01180df0055003e007816900ad003e00980a500ae0664186842d029e011400c400780261834025841f02b606fc0528007061a1bb4374814f029a0dec17585bf2e4e003c1cf826d0a822064019400fa94e010a003c04b083e003c0ad8013062e041c003865b2e4e09cc06040078096107c0098317020e056c01b800724da09cc00e40078096107c0098317020e053c0ad8037044e003c06e94310186024c1ad815f0382001c05440dd80260302015c02b0251032e2908ae68187081ca53403780d2059c01b40c18192059c1bf81a907460d6c00ec177034a007205dc56b0aca2b9205cc68114a102a610780a8815b0d1405682b705463c82056cf1304de473a054c1fb009d028608a80dc8113008c0d5400f82ee056a005c11d03020f1c9958089001e002c161408f8672023a04dc0090142044c04d40a185ae0b3479c409b9e0e09bc8da407580ea40b41748ea880eb01d415282d72055001e2908ae5000e295a028c0510136454c137915481370adc152915e811f49bc2a8819b211a04741da408b81e6481c79b82a523c90226230955e810b0104a3385b1211a4df400481e480ff1bb407e4075810a3a92031c0e9027e040202dc0630176016c1528f3880c748248e982b71e49016e15180ba80a33bbc77682a31de1006e11780690216067a008c0c9045e061402d80510112006c00880690186025c085807f01ea0e4c37c80712d4e070c031405b802203240c2802f845e01a4060401b802203241178069003601dc001812d024606ecac880eb007e078a00dc011005e006c03483ab02ea50c40c280c9045e07cc0269467033210fc19e9590805f0044064822f00d200bc2d281f3009a4fb4995959101d60384043809f01220cf400681492de2581c084402f8022006e0c280c9045e01a40be4011830a03241178069028a5644043801b03e60c5c0088077061200ba01cc0cb0019004618b8069019208bc00d81f32b22021c0c28315002200be087908f011a033406581b70019004618b8069019208bc00d81f3030a014401180c3012e03d408c802f01961d54008401b862e08bcac880c90036169402d831508e1006e11795910142051c1ed811d010e01a4075814500720324004818500361fe403a810f00ca12549fd96af034602a407d92990a5e1cd44a8800d04ce048203ac22f2b221fe402880770186025c15680f50a5e018e0c98292803708bcac8809b028e01a40758145030a032402d93af0cf6519c070830f00c500360c2801b031e0674006891d19d1018e2d680692b4a074c0318179211e4b8c045931100e9022e11780f3207a401c91c8f370172426202dc22f03ed00e601c83bf011500e606482cd05ae0efc1178009030a01a40478445023a5644075803900a2423c032934507d24fec76f8ecf05123ccc2fa8617043e03e434580fd02da0ccc167805b035e20ca01cc22f2b22023c22280c905ae0a141df80ad00e2038c74d8039095a1364409879901ce051475380f102060a3414f84711d6d039e74d8069045e03acac8844502923bb4030829501de0a22071c22f01920efc056807105ae0a140a38eed077e08bc08785e1255a1be407a40ad845e023cac880a12532068a047c0c900520b3416b83bf030a08bc79c805105c1022e11780c90196001422581f7023501fe03f828505ae3bb203fceeb054a4512017c0e3045e01a409b800901d6063411780e3011201a401180050196042c0178285054a3c0431780231e0217c40248ec6805f08bc04480690216008c00280ad231a3bdc017906b01160704a7390bd03d2023a017c069005e07c415887d90f6a42f43ee8265038e01fa056c023000a175c16b844b1e2208bc0449591000a)))) (q (q (ReplayFast.packedGroup 5 0x6c0b4848b001e46aa003c07924da04ac376838f00de059411380150066007400181d1001602c4094817327720cdc00d922f02d200a400381cf0419007603c800303a249b4011822702ca1bb48b6801b82d20aea00ac079025249b418a801b0046045c113801d0c3a4c3c01a810d002a0a84542401d8882007201ac079044e000c55a81650dda032c04e403380f20bfc180926d152100c61f08226805f0714113402780f21d62011c12b0035007e001944c803b000c0a7401b8006053200cc3210069005e03c80b90041005603c8aaa802301040f1400f80e6005414791dc801b10b402f400b8006041a002c68b0009002680591bf244a00ec84f4005812a436c909947d1e41000e0008185019200140a2800b001201a411780ed01d6064c042807d00c200bc02b8003009606ec074801b01ae00fc1c9802702460a4a004c00b000a03240c2800d001204fc0bd806b24da1bb4045808f01f900260058131015e058c0068005001604c40648009030a0aa493680b50132059437680a0801b00140a1800b0262051406480970006012c2dc800d03ba003ca9881a301a20da439e950f032a02fc00c400f801a002c09880ae801b0324025813f001a0224836400d8192002c006804b00ae061403580e8801b05ec007400b819200040058767001a008c02b957a801b001400580c9028a00043b3800d002216940ea81d9261e08dc44c4011800a0324005813f028a004402b804b018e03a406b86f900e1004600080c9001604fc3b388cd021d0036000800b0ece04fc00280c9070e0164006810f24de5c4c82a85ad043100360008005028a03240c2800b0ece0e1c02c813f005e050c2d2808f020a07540ec805105d609ec04582710df2197c056400ba4da003411780c90022002c0028145002e006412b85a503a900660648185003e015c00781650201005e00280c9002e012400f401780ce4dcc2d681248023058c006c1df0016032424b802300b5002e0028145019206149ff971320aa02640d196a71056026c3ab40058192001403b80970046015c001804b0b72183c0d5906d001601a411780110232006c067806d01d201d40a0805d043e20da005d40501920014011804b035641b402b8063030a01aa002c185000a08bc064926d280a05bcacc817100d61bb4245832d066e028409f822f019200042d295310266084c13d953f22850016064818500020014005810f001a005c03480ed013e021cab4802f062a00e200bc00b01920614936940500d61bb4045400d819206141e69373009a49b4a0295a500d603ca005c0c9030a002c09e800d24da2334035807e801b002c0648185211e) (q (ReplayFast.packedGroup 4 0x1e4936800d156a06d41de822700f249b4005812908c622a441e802115661904003856d000a000c55586b9001100360068079048601e4001838f03a20bfc003834924da04a40dc92d9151e18c4401800f8ef6003a006c079001a0ef411386db261e02dca028117036a0bfc003834902522b9429092d9151a00441628630802301e436d82ff000e0d240018129151a03943188019024e200c33083d50ef607ac007c1690379003603c83bd044e1b6ca02811705fe002c01080070ada001409486410f8619741f181391146013c12a825b0fd20b5497d827d001a19cc542400d80f22a62003c07924da0e3c037800b004204a4527836f001a29840da9405077a009c52f8117044e1f0c00386db1146247c526400d80f20e3c037926d149e04a4150807a80134a1c29081551f0a50f47c1400780f204a400580210f8622bc4048005071e01bc17f863108da292c105804e800b4b6403c838f002a49b4005806f000e5014987938b007e0ef4113966910360044220838d036a1c6c01980b103d2000c09480210fe2568c006875b01ee56940ff93bb03a602cc02c80bb26c200240fc80050a422104572400d891a1254006400780f20e3c03780030016001c0b7802b0295001e03c838f00de002cb34881b000e0044936812b0dda0594113800303a2) (ReplayFast.packedGroup 3 0x294437988ab105a22a441e800700f20014004800d152600bc03c8005049604a4005802114a21bcc454883d01a5003603c8169000a000c1258129001600840048a510de622a441e801f01fe044455d86e502d600c2003cabb00f200141238006801301e4037400780f2002c010856b02521904040802c800b01e4094838f000600243a1837303a2001417f86d90026089c923800f116d001603c824300f200241b9926d0006491c0028aab021a045c05e816e800b01e4936800b025222d44528463117a20240048373000e0d2400280332b1e11b41ca8a7d009e095406a878f032e14a2004c07924da002496c87f08013))) (q (ReplayFast.packedGroup 2 0xa415d8267248e0abc45a88b70d621e843bd81b1047a06f41a1836915260a6c00b815c801f01e4003800506ee029a006c0790485002600180070e860742003c00100f200145628079000e00141638aba800f01e4002800700122aec290802e801301e400282db1575001e03c8005049604a400580210012) (q (ReplayFast.packedGroup 1 0x1e4003800500160084094800d004a294400780030496595c379400380f2003c0058021000a00340128a510ada00240018007025204c40ac86d702d2) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36613 : (runProg 6 (evenMask 217) (s36613,get4 s36613 0) p36613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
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
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h64 h68 h76 h79 h80 h84 h103 h106 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s36613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z7269,(R u1 Z3 1)⟩,⟨Z1133,Z4614,Z7803,Z1133⟩,⟨Z1829,(R Z5528 u120 120),Z1829,Z1829⟩,⟨(R u49 Z2588 49),Z6516,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3821,Z7537,(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),(R Z4816 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z5645,Z1976,Z1976⟩,⟨Z2841,(R Z6735 u68 68),Z2841,Z2841⟩⟩,⟨⟨Z478,(R (R Z4036 u8 8) u120 120),Z7648,Z478⟩,⟨(R u60 Z1426 60),Z5090,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2219,(R (R Z5770 u106 106) u120 120),Z2219,Z2219⟩,⟨(R u60 Z3066 60),(R Z6844 u68 68),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4442 u106 106),(R Z7731 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),Z5425,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2385 45),Z6136,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3339,(R Z7015 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7336,(R u65 Z30 65)⟩,⟨Z1157,(R Z4679 u120 120),Z7825,Z1157⟩,⟨Z1852,(R Z5555 u120 120),Z1852,Z1852⟩,⟨(R u60 Z2636 60),Z6580,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z289,Z3868,(R Z7563 u64 64),Z289⟩,⟨Z1328,(R Z4836 u8 8),Z1328,Z1328⟩,⟨Z2030,Z5671,Z2030,Z2030⟩,⟨(R u49 Z2895 49),(R Z6760 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4148,Z7664,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u29 Z1473 29),Z5109,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2245 60),(R Z5807 u120 120),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3158,(R Z6860 u68 68),Z3158,Z3158⟩⟩,⟨⟨Z927,Z4490,(R Z7747 u64 64),Z927⟩,⟨Z1650,(R Z5447 u106 106),Z1650,Z1650⟩,⟨(R u49 Z2490 49),Z6272,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3452,Z7086,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R Z7391 u64 64),(R u65 Z68 65)⟩,⟨Z1190,(R Z4716 u120 120),(R Z7845 u64 64),Z1190⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5583 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2748,Z6648,Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R Z3979 u8 8),Z7590,(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1362,(R (R Z4855 u8 8) u120 120),Z1362,Z1362⟩,⟨Z2069,(R Z5703 u120 120),Z2069,Z2069⟩,⟨Z2965,(R Z6803 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z594 76),Z4187,(R Z7686 u64 64),(R u76 Z594 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5132,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2301 45),Z5856,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3209,(R (R Z6877 u64 64) u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4527 u106 106),(R Z7765 u64 64),(R u84 Z1019 84)⟩,⟨Z1723,Z5472,Z1723,Z1723⟩,⟨(R u113 Z2516 113),Z6392,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3501,Z7132,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,Z7510,(R u65 Z125 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4767 u8 8),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1956,(R Z5610 u106 106),Z1956,Z1956⟩,⟨Z2787,Z6696,Z2787,Z2787⟩⟩,⟨⟨Z389,(R Z4008 u8 8),(R Z7617 u64 64),Z389⟩,⟨Z1400,(R (R Z4884 u8 8) u106 106),Z1400,Z1400⟩,⟨Z2160,(R (R Z5734 u106 106) u120 120),Z2160,Z2160⟩,⟨Z3038,(R Z6824 u68 68),Z3038,Z3038⟩⟩,⟨⟨Z715,Z4364,Z7707,Z715⟩,⟨(R u93 Z1531 93),(R Z5158 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),(R Z6004 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3300,Z6982,Z3300,Z3300⟩⟩,⟨⟨(R u93 Z1076 93),Z4572,Z7782,(R u93 Z1076 93)⟩,⟨(R u103 Z1796 103),Z5502,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),Z6456,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3563,(R Z7166 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z7285,(R u1 Z18 1)⟩,⟨Z1140,(R Z4651 u106 106),(R Z7807 u64 64),Z1140⟩,⟨Z1833,(R Z5535 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R Z6532 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z3827,Z7541,Z267⟩,⟨(R u93 Z1293 93),(R Z4821 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2009 103),Z5652,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2847,(R Z6741 u68 68),Z2847,Z2847⟩⟩,⟨⟨(R u76 Z488 76),(R Z4046 u8 8),Z7652,(R u76 Z488 76)⟩,⟨(R u76 Z1442 76),(R Z5095 u106 106),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2229,(R Z5775 u120 120),Z2229,Z2229⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6848 u68 68),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4450,Z7735,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5430,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u16 Z2444 16),Z6160,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3355,Z7025,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z7350,Z35⟩,⟨Z1165,Z4692,(R Z7829 u64 64),Z1165⟩,⟨Z1861,(R Z5567 u106 106),Z1861,Z1861⟩,⟨(R u84 Z2670 84),Z6596,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z293,Z3876,Z7568,Z293⟩,⟨Z1347,(R Z4840 u8 8),Z1347,Z1347⟩,⟨Z2047,Z5678,Z2047,Z2047⟩,⟨(R u113 Z2928 113),(R Z6771 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4162 u106 106),Z7669,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u29 Z1478 29),Z5114,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2253,(R Z5813 u120 120),Z2253,Z2253⟩,⟨(R Z3182 u64 64),(R Z6864 u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z957 u20 20),Z4495,Z7751,(R Z957 u20 20)⟩,⟨(R Z1656 u80 80),Z5453,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2497 49),(R Z6291 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3469,Z7097,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3722,Z7492,(R Z87 u68 68)⟩,⟨Z1195,(R Z4753 u8 8),(R Z7850 u64 64),Z1195⟩,⟨Z1930,Z5592,Z1930,Z1930⟩,⟨Z2757,Z6660,Z2757,Z2757⟩⟩,⟨⟨(R u103 Z333 103),(R Z3992 u8 8),(R Z7596 u64 64),(R u103 Z333 103)⟩,⟨Z1370,(R Z4862 u8 8),Z1370,Z1370⟩,⟨(R u45 Z2084 45),Z5711,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2994 u124 124),(R Z6809 u68 68),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z4326,Z7690,(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u29 Z1503 29),Z5137,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),(R Z5864 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3234 u64 64),(R (R Z6882 u64 64) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4538 u120 120),Z7770,(R u84 Z1026 84)⟩,⟨Z1737,Z5479,Z1737,Z1737⟩,⟨(R u113 Z2521 113),Z6408,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3527,Z7138,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R Z7521 u64 64),(R u65 Z129 65)⟩,⟨Z1229,(R Z4802 u8 8),Z1229,Z1229⟩,⟨Z1962,(R Z5621 u120 120),Z1962,Z1962⟩,⟨Z2809,(R Z6712 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R Z402 u68 68),(R Z4015 u8 8),Z7628,(R Z402 u68 68)⟩,⟨Z1404,(R Z4889 u8 8),Z1404,Z1404⟩,⟨Z2197,(R Z5739 u120 120),Z2197,Z2197⟩,⟨(R Z3046 u124 124),(R (R Z6828 u64 64) u68 68),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4379,(R Z7711 u64 64),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5174 u106 106) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),(R Z6020 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3313 u124 124),Z6990,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z1095,Z4582,Z7788,Z1095⟩,⟨Z1815,Z5509,Z1815,Z1815⟩,⟨(R u113 Z2553 113),Z6472,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3572,Z7203,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7292 u64 64),(R u65 Z22 65)⟩,⟨Z1145,(R (R Z4659 u106 106) u120 120),(R Z7811 u64 64),Z1145⟩,⟨Z1837,Z5540,Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6548,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z277,Z3833,(R Z7545 u64 64),Z277⟩,⟨Z1311,(R Z4826 u8 8),Z1311,Z1311⟩,⟨(R u103 Z2016 103),Z5657,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2856,(R Z6746 u68 68),Z2856,Z2856⟩⟩,⟨⟨(R u76 Z499 76),Z4134,Z7656,(R u76 Z499 76)⟩,⟨(R u84 Z1450 84),Z5100,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2236 u111 111),Z5782,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6852 u68 68),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4464,Z7739,(R Z906 u20 20)⟩,⟨(R u16 Z1612 16),(R Z5436 u106 106),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2473,Z6212,Z2473,Z2473⟩,⟨Z3373,Z7034,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,Z7362,(R u1 Z39 1)⟩,⟨Z1171,Z4702,Z7833,Z1171⟩,⟨(R Z1868 u68 68),Z5572,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2705,Z6616,Z2705,Z2705⟩⟩,⟨⟨Z297,Z3880,Z7575,Z297⟩,⟨Z1353,(R (R Z4845 u8 8) u120 120),Z1353,Z1353⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5692 u106 106),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2946,(R Z6794 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z548 76),Z4170,Z7673,(R u76 Z548 76)⟩,⟨(R u93 Z1486 93),(R Z5120 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2273,(R (R Z5843 u106 106) u120 120),Z2273,Z2273⟩,⟨Z3197,(R Z6869 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u84 Z967 84),Z4507,Z7755,(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5458,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z6360,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R Z7106 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,Z7502,(R u1 Z91 1)⟩,⟨Z1199,(R Z4757 u8 8),Z1199,Z1199⟩,⟨Z1943,Z5598,Z1943,Z1943⟩,⟨Z2778,Z6676,Z2778,Z2778⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z3998 u8 8),Z7601,(R u103 (R u79 Z341 79) 103)⟩,⟨Z1381,(R Z4867 u8 8),Z1381,Z1381⟩,⟨Z2145,Z5716,Z2145,Z2145⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6814 u68 68),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4336,(R Z7696 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),Z5143,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2316 109),(R Z5968 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3244,Z6950,Z3244,Z3244⟩⟩,⟨⟨(R u84 (R Z1036 u68 68) 84),Z4550,Z7774,(R u84 (R Z1036 u68 68) 84)⟩,⟨(R Z1762 u106 106),(R Z5492 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2525 49),Z6424,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3534,Z7145,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3793,Z7526,(R (R Z164 u8 8) u20 20)⟩,⟨Z1235,(R Z4807 u8 8),Z1235,Z1235⟩,⟨Z1967,(R Z5633 u106 106),Z1967,Z1967⟩,⟨(R u103 Z2827 103),(R Z6722 u68 68),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4026 u8 8),Z7640,(R u1 Z408 1)⟩,⟨Z1409,(R (R Z4894 u8 8) u120 120),Z1409,Z1409⟩,⟨Z2210,Z5745,Z2210,Z2210⟩,⟨(R Z3050 u124 124),(R Z6833 u68 68),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4403,(R Z7722 u64 64),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1555 29),Z5182,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6060,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,Z7004,Z3317,Z3317⟩⟩,⟨⟨Z1108,Z4587,(R Z7795 u64 64),Z1108⟩,⟨Z1821,Z5515,Z1821,Z1821⟩,⟨(R u113 Z2557 113),Z6488,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3586,Z7240,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,Z7323,(R u65 Z26 65)⟩,⟨Z1149,(R Z4670 u106 106),(R Z7817 u64 64),Z1149⟩,⟨Z1846,Z5546,Z1846,Z1846⟩,⟨(R u113 Z2616 113),Z6564,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,Z3861,Z7555,Z285⟩,⟨Z1322,(R (R Z4831 u8 8) u106 106),Z1322,Z1322⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z5665 u106 106),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R Z2864 u64 64),(R Z6754 u68 68),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4142,Z7660,(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1468 29),Z5104,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2241 u111 111),(R Z5797 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6856 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z923 84),Z4475,Z7743,(R u84 Z923 84)⟩,⟨Z1639,Z5441,Z1639,Z1639⟩,⟨(R (R Z2483 u80 80) u111 111),Z6248,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3417,(R Z7067 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R Z7376 u64 64),(R u1 Z44 1)⟩,⟨Z1181,Z4707,Z7840,Z1181⟩,⟨(R u45 Z1879 45),(R Z5577 u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2720 113),Z6632,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3884,Z7585,(R (R Z321 u8 8) u15 15)⟩,⟨Z1357,(R Z4850 u8 8),Z1357,Z1357⟩,⟨(R u103 Z2061 103),Z5697,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u60 Z2958 60),(R Z6798 u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4175 u120 120),(R Z7681 u64 64),(R u79 Z555 79)⟩,⟨(R u93 Z1492 93),Z5125,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5849 u106 106) u120 120),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3205,(R (R Z6873 u64 64) u68 68),Z3205,Z3205⟩⟩,⟨⟨Z979,Z4515,Z7760,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5463,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),Z6376,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,Z7126,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z7506,(R u1 Z101 1)⟩,⟨Z1205,(R Z4762 u8 8),Z1205,Z1205⟩,⟨Z1948,Z5603,Z1948,Z1948⟩,⟨(R Z2783 u120 120),Z6684,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4003 u8 8),Z7606,(R u103 Z345 103)⟩,⟨Z1385,(R (R Z4872 u8 8) u120 120),Z1385,Z1385⟩,⟨Z2156,(R Z5721 u120 120),Z2156,Z2156⟩,⟨(R u60 Z3006 60),(R Z6820 u68 68),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4354 u120 120),Z7703,(R u16 Z686 16)⟩,⟨(R u93 Z1527 93),Z5152,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z5988 u68 68),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R Z3261 u111 111),Z6973,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u84 (R Z1041 u68 68) 84),(R Z4563 u106 106),Z7778,(R u84 (R Z1041 u68 68) 84)⟩,⟨(R Z1787 u39 39),Z5497,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2529 49),Z6440,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3545,Z7154,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3801,Z7532,(R u1 Z195 1)⟩,⟨(R u84 Z1244 84),(R Z4812 u8 8),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1972,(R Z5639 u120 120),Z1972,Z1972⟩,⟨Z2831,(R Z6728 u68 68),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),(R Z4031 u8 8),Z7644,(R u65 Z447 65)⟩,⟨Z1413,(R (R Z4900 u8 8) u120 120),Z1413,Z1413⟩,⟨Z2214,Z5752,Z2214,Z2214⟩,⟨(R u60 Z3056 60),(R Z6840 u68 68),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R (R (R Z798 u8 8) u12 12) u15 15) 16),Z4414,Z7727,(R u16 (R (R (R Z798 u8 8) u12 12) u15 15) 16)⟩,⟨(R u29 Z1568 29),(R Z5189 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),Z6092,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3328,Z7011,Z3328,Z3328⟩⟩,⟨⟨Z1119,Z4603,Z7799,Z1119⟩,⟨Z1825,Z5521,Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z6500,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3595,Z7260,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z7273,(R u1 Z4 1)⟩,⟨Z1134,Z4615,Z7804,Z1134⟩,⟨Z1830,Z5530,Z1830,Z1830⟩,⟨(R u49 Z2589 49),Z6520,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R Z7538 u64 64),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),(R Z4817 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2004 103),Z5646,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2843,(R Z6736 u68 68),Z2843,Z2843⟩⟩,⟨⟨(R Z483 u12 12),(R Z4042 u8 8),Z7649,(R Z483 u12 12)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5091,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2223,(R Z5772 u106 106),Z2223,Z2223⟩,⟨(R u60 Z3067 60),(R Z6845 u68 68),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4443 u106 106),(R Z7732 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5426,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2394 45),Z6140,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3351,Z7017,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,Z7341,(R u65 Z31 65)⟩,⟨Z1158,Z4687,(R Z7826 u64 64),Z1158⟩,⟨Z1855,Z5557,Z1855,Z1855⟩,⟨(R u60 Z2645 60),Z6584,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z290,Z3873,(R Z7565 u64 64),Z290⟩,⟨Z1329,(R Z4837 u8 8),Z1329,Z1329⟩,⟨Z2041,(R Z5673 u106 106),Z2041,Z2041⟩,⟨Z2916,(R Z6766 u68 68),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z541 76),Z4151,Z7665,(R u76 Z541 76)⟩,⟨(R u29 Z1474 29),Z5110,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2247,Z5809,Z2247,Z2247⟩,⟨(R Z3179 u64 64),(R Z6861 u68 68),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z934,Z4491,Z7748,Z934⟩,⟨(R Z1653 u80 80),Z5448,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2491 49),Z6280,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3454,Z7087,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R Z7396 u64 64),(R u65 Z69 65)⟩,⟨Z1191,(R Z4719 u120 120),Z7846,Z1191⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5587,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2749,(R Z6651 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u79 Z328 79),(R Z3980 u8 8),Z7592,(R u79 Z328 79)⟩,⟨Z1363,(R Z4857 u8 8),Z1363,Z1363⟩,⟨Z2071,(R Z5704 u120 120),Z2071,Z2071⟩,⟨Z2979,(R (R Z6805 u64 64) u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z595 76),Z4314,(R Z7687 u64 64),(R u76 Z595 76)⟩,⟨Z1500,Z5133,Z1500,Z1500⟩,⟨(R u45 Z2302 45),(R Z5858 u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3211,(R Z6878 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1020 84),Z4531,(R Z7767 u64 64),(R u84 Z1020 84)⟩,⟨Z1725,(R Z5474 u106 106),Z1725,Z1725⟩,⟨(R u113 Z2517 113),Z6396,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3503,Z7133,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R Z7511 u64 64),(R u65 Z126 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4799 u8 8),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1957,Z5612,Z1957,Z1957⟩,⟨Z2791,(R Z6700 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z395,(R Z4011 u8 8),Z7623,Z395⟩,⟨Z1401,(R (R (R Z4885 u8 8) u106 106) u120 120),Z1401,Z1401⟩,⟨Z2161,(R Z5736 u106 106),Z2161,Z2161⟩,⟨Z3042,(R Z6825 u68 68),Z3042,Z3042⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4366,Z7708,(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1532 93),Z5159,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),(R Z6008 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3306,Z6984,Z3306,Z3306⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4574 u120 120),Z7784,(R u93 Z1077 93)⟩,⟨Z1799,(R Z5504 u120 120),Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z6460,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3564,(R Z7169 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7287,(R u65 Z19 65)⟩,⟨Z1142,(R Z4652 u106 106),Z7808,Z1142⟩,⟨Z1834,Z5536,Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z6536,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3829,Z7542,(R Z268 u8 8)⟩,⟨Z1304,(R (R Z4822 u8 8) u120 120),Z1304,Z1304⟩,⟨(R u103 Z2010 103),Z5653,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2850,(R Z6743 u68 68),Z2850,Z2850⟩⟩,⟨⟨Z491,(R Z4047 u8 8),Z7653,Z491⟩,⟨(R u84 Z1444 84),Z5096,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2230,Z5778,Z2230,Z2230⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6849 u68 68),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4451,Z7736,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),Z5432,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2453 16),(R Z6168 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3357,Z7027,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3674,Z7353,(R u1 Z36 1)⟩,⟨Z1167,(R Z4694 u120 120),Z7830,Z1167⟩,⟨Z1865,(R (R Z5568 u106 106) u120 120),Z1865,Z1865⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6600 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z294,Z3877,Z7569,Z294⟩,⟨Z1348,(R (R Z4842 u8 8) u106 106),Z1348,Z1348⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5687 u106 106),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u113 Z2933 113),(R Z6773 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4163 u106 106),Z7670,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u29 Z1483 29),Z5115,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2254 60),Z5816,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3183,(R Z6865 u68 68),Z3183,Z3183⟩⟩,⟨⟨(R Z959 u20 20),Z4496,Z7752,(R Z959 u20 20)⟩,⟨(R Z1657 u80 80),Z5454,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2505 49),(R Z6292 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3470,Z7098,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z88,Z3724,Z7493,Z88⟩,⟨Z1196,(R Z4754 u8 8),(R Z7851 u64 64),Z1196⟩,⟨Z1936,Z5593,Z1936,Z1936⟩,⟨Z2768,Z6664,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z334 79),(R Z3994 u8 8),Z7597,(R u79 Z334 79)⟩,⟨Z1374,(R Z4863 u8 8),Z1374,Z1374⟩,⟨(R u109 Z2121 109),Z5712,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z6810 u68 68),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),Z4327,Z7692,(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R u29 Z1504 29),Z5138,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2312 45),(R Z5865 u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3235 u64 64),(R (R Z6883 u64 64) u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4539 u120 120),Z7771,(R u84 Z1028 84)⟩,⟨(R Z1759 u106 106),Z5480,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2522,Z6412,Z2522,Z2522⟩,⟨Z3528,Z7140,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,Z7522,(R u65 Z130 65)⟩,⟨Z1230,(R Z4803 u8 8),Z1230,Z1230⟩,⟨Z1963,Z5623,Z1963,Z1963⟩,⟨(R Z2810 u39 39),(R Z6719 u68 68),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R (R Z4022 u8 8) u106 106),(R Z7629 u64 64),(R (R Z404 u68 68) u80 80)⟩,⟨Z1406,(R (R Z4890 u8 8) u120 120),Z1406,Z1406⟩,⟨Z2198,Z5741,Z2198,Z2198⟩,⟨(R Z3047 u124 124),(R Z6829 u68 68),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z722 u77 77),Z4383,Z7713,(R Z722 u77 77)⟩,⟨(R u93 Z1536 93),(R Z5177 u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),(R Z6024 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3314 u120 120),Z6994,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z1096,Z4583,Z7789,Z1096⟩,⟨Z1818,Z5510,Z1818,Z1818⟩,⟨(R u113 Z2554 113),Z6476,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3574,Z7207,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7308,(R u65 Z23 65)⟩,⟨Z1146,(R Z4666 u106 106),Z7812,Z1146⟩,⟨Z1838,Z5541,Z1838,Z1838⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,Z3854,Z7547,Z281⟩,⟨Z1315,(R Z4827 u8 8),Z1315,Z1315⟩,⟨(R u103 Z2019 103),Z5658,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2859,(R (R Z6747 u64 64) u68 68),Z2859,Z2859⟩⟩,⟨⟨Z502,Z4135,Z7657,Z502⟩,⟨(R u76 Z1451 76),Z5101,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R Z2237 u111 111),(R Z5784 u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6853 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z907 u20 20),Z4470,(R Z7740 u64 64),(R Z907 u20 20)⟩,⟨(R u16 Z1623 16),Z5437,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2475,Z6220,Z2475,Z2475⟩,⟨Z3382,Z7055,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R Z7369 u64 64),(R u1 Z41 1)⟩,⟨Z1172,Z4703,Z7834,Z1172⟩,⟨(R Z1869 u68 68),(R Z5573 u120 120),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2708 113),Z6620,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z298,Z3881,Z7576,Z298⟩,⟨Z1354,(R Z4847 u8 8),Z1354,Z1354⟩,⟨(R u103 Z2057 103),Z5693,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u60 Z2947 60),(R Z6795 u68 68),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u79 Z550 79),Z4171,Z7674,(R u79 Z550 79)⟩,⟨(R u93 Z1488 93),Z5121,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u76 Z2275 76),(R Z5845 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3198,(R Z6870 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u84 Z969 84),Z4510,Z7757,(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5459,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),Z6364,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,Z7108,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,Z7503,(R u1 Z92 1)⟩,⟨Z1200,(R Z4758 u8 8),Z1200,Z1200⟩,⟨Z1945,Z5599,Z1945,Z1945⟩,⟨Z2780,Z6680,Z2780,Z2780⟩⟩,⟨⟨(R u103 Z342 103),(R Z3999 u8 8),Z7603,(R u103 Z342 103)⟩,⟨Z1382,(R (R Z4869 u8 8) u106 106),Z1382,Z1382⟩,⟨Z2150,(R Z5718 u106 106),Z2150,Z2150⟩,⟨Z2999,(R Z6815 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z671,Z4350,Z7697,Z671⟩,⟨(R u29 Z1508 29),(R Z5144 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),(R Z5976 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3246,Z6951,Z3246,Z3246⟩⟩,⟨⟨(R u84 (R Z1038 u68 68) 84),Z4551,(R Z7775 u64 64),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R Z1763 u106 106),(R Z5493 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2526 49),Z6428,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3536,Z7146,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3794,Z7527,(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1238 84),(R Z4808 u8 8),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1968,(R (R Z5634 u106 106) u120 120),Z1968,Z1968⟩,⟨Z2828,(R Z6723 u68 68),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z434 65),(R Z4027 u8 8),Z7641,(R u65 Z434 65)⟩,⟨Z1410,(R Z4896 u8 8),Z1410,Z1410⟩,⟨Z2211,Z5746,Z2211,Z2211⟩,⟨Z3051,(R Z6837 u68 68),Z3051,Z3051⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4404,Z7724,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1557 29),(R Z5183 u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2358 109),Z6068,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3318,Z7007,Z3318,Z3318⟩⟩,⟨⟨Z1111,Z4588,(R Z7796 u64 64),Z1111⟩,⟨Z1822,Z5516,Z1822,Z1822⟩,⟨(R u113 Z2558 113),(R Z6489 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3589,Z7249,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,Z7324,(R u65 Z27 65)⟩,⟨Z1152,(R Z4671 u106 106),Z7818,Z1152⟩,⟨Z1847,Z5550,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R Z6568 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,Z3863,Z7559,Z286⟩,⟨Z1323,(R Z4832 u8 8),Z1323,Z1323⟩,⟨(R (R u103 Z2027 103) u111 111),Z5666,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R Z2865 u64 64),(R Z6755 u68 68),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4143,Z7661,(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1469 29),Z5105,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2242,(R (R Z5798 u106 106) u120 120),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6857 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z924 84),Z4476,Z7744,(R u84 Z924 84)⟩,⟨Z1641,Z5442,Z1641,Z1641⟩,⟨(R (R Z2484 u80 80) u111 111),Z6252,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3422,Z7082,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,Z7380,(R u1 Z45 1)⟩,⟨Z1183,Z4708,(R Z7841 u64 64),Z1183⟩,⟨(R u45 Z1880 45),Z5579,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2726 113),Z6636,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z3885,(R Z7587 u64 64),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1358,(R (R Z4852 u8 8) u106 106),Z1358,Z1358⟩,⟨(R u103 Z2063 103),(R Z5698 u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u60 Z2959 60),(R Z6799 u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u79 Z556 79),Z4182,Z7683,(R u79 Z556 79)⟩,⟨(R u93 Z1493 93),Z5126,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),(R Z5852 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3206,(R Z6874 u68 68),Z3206,Z3206⟩⟩,⟨⟨Z988,Z4516,Z7761,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5466 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),Z6380,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3496,(R Z7127 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,Z7507,(R u1 Z102 1)⟩,⟨Z1210,(R Z4763 u8 8),Z1210,Z1210⟩,⟨Z1949,(R Z5604 u120 120),Z1949,Z1949⟩,⟨(R Z2784 u120 120),(R Z6685 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4005 u8 8),Z7609,(R u103 (R u79 Z346 79) 103)⟩,⟨Z1394,(R Z4874 u8 8),Z1394,Z1394⟩,⟨Z2157,Z5723,Z2157,Z2157⟩,⟨(R u60 Z3009 60),(R Z6821 u68 68),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z688,(R Z4356 u120 120),(R Z7704 u64 64),Z688⟩,⟨(R u93 Z1528 93),(R Z5153 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,(R Z5992 u68 68),Z2329,Z2329⟩,⟨(R Z3263 u111 111),Z6974,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4564 u106 106),Z7779,(R u29 Z1044 29)⟩,⟨(R Z1788 u39 39),Z5498,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),Z6444,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3546,(R Z7157 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z218,Z3803,Z7534,Z218⟩,⟨(R Z1251 u120 120),(R Z4813 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1973,Z5641,Z1973,Z1973⟩,⟨(R u103 Z2832 103),(R Z6731 u68 68),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4032 u8 8),Z7645,(R u65 Z452 65)⟩,⟨Z1414,(R Z4903 u8 8),Z1414,Z1414⟩,⟨Z2215,(R Z5757 u120 120),Z2215,Z2215⟩,⟨(R u60 Z3060 60),(R Z6841 u68 68),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 (R (R (R Z799 u8 8) u12 12) u15 15) 16),Z4415,Z7728,(R u16 (R (R (R Z799 u8 8) u12 12) u15 15) 16)⟩,⟨(R u93 Z1580 93),Z5192,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2365 109),(R Z6100 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3333,Z7012,Z3333,Z3333⟩⟩,⟨⟨Z1120,Z4604,Z7800,Z1120⟩,⟨Z1826,(R Z5525 u106 106),Z1826,Z1826⟩,⟨(R u49 Z2578 49),Z6504,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3596,(R Z7264 u64 64),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,Z7276,(R u1 Z5 1)⟩,⟨Z1135,Z4616,Z7805,Z1135⟩,⟨Z1831,Z5531,Z1831,Z1831⟩,⟨(R u49 Z2590 49),Z6524,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3825,Z7539,(R Z244 u77 77)⟩,⟨(R u93 Z1287 93),(R (R Z4819 u8 8) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2006 103),(R Z5648 u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2844,(R Z6738 u68 68),Z2844,Z2844⟩⟩,⟨⟨(R Z485 u12 12),(R Z4043 u8 8),Z7650,(R Z485 u12 12)⟩,⟨Z1440,Z5092,Z1440,Z1440⟩,⟨Z2224,(R Z5773 u106 106),Z2224,Z2224⟩,⟨(R u60 Z3068 60),(R Z6846 u68 68),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4444 u106 106),Z7733,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5427 u120 120),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2435,Z6144,Z2435,Z2435⟩,⟨Z3352,Z7019,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R Z7342 u64 64),(R u65 Z32 65)⟩,⟨Z1160,Z4690,Z7827,Z1160⟩,⟨Z1856,Z5558,Z1856,Z1856⟩,⟨(R Z2651 u20 20),Z6588,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z291,Z3874,(R Z7566 u64 64),Z291⟩,⟨Z1330,(R Z4838 u8 8),Z1330,Z1330⟩,⟨Z2042,Z5675,Z2042,Z2042⟩,⟨(R u113 Z2921 113),(R Z6769 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z542 76),Z4154,(R Z7666 u64 64),(R u76 Z542 76)⟩,⟨(R u29 Z1475 29),(R Z5111 u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2248 60),Z5810,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3180 u64 64),(R (R Z6862 u64 64) u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z936,Z4492,Z7749,Z936⟩,⟨Z1654,Z5449,Z1654,Z1654⟩,⟨(R u49 Z2493 49),Z6284,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3456,Z7088,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,Z7489,(R u65 Z70 65)⟩,⟨Z1192,Z4730,(R Z7847 u64 64),Z1192⟩,⟨Z1924,Z5588,Z1924,Z1924⟩,⟨Z2750,(R Z6652 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u103 Z330 103),(R Z3990 u8 8),Z7593,(R u103 Z330 103)⟩,⟨Z1368,(R Z4858 u8 8),Z1368,Z1368⟩,⟨Z2074,Z5707,Z2074,Z2074⟩,⟨Z2990,(R Z6806 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z601 76),Z4315,Z7688,(R u76 Z601 76)⟩,⟨(R u29 Z1501 29),(R Z5134 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),(R Z5859 u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3232 u64 64),(R Z6879 u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z1022 84),Z4535,(R Z7768 u64 64),(R u84 Z1022 84)⟩,⟨Z1735,Z5475,Z1735,Z1735⟩,⟨(R u113 Z2518 113),(R Z6400 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,Z7134,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,Z7514,(R u65 Z127 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4800 u8 8),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z1960,Z5615,Z1960,Z1960⟩,⟨Z2796,Z6704,Z2796,Z2796⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R Z4012 u8 8),Z7625,(R (R Z400 u68 68) u80 80)⟩,⟨Z1402,(R (R Z4887 u8 8) u106 106),Z1402,Z1402⟩,⟨Z2162,(R Z5737 u106 106),Z2162,Z2162⟩,⟨Z3043,(R Z6826 u68 68),Z3043,Z3043⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4374,Z7709,(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1533 93),(R Z5161 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),(R Z6012 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3311 u120 120) u124 124),Z6985,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4575 u120 120),Z7785,(R u93 Z1083 93)⟩,⟨(R u103 Z1808 103),(R Z5505 u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2551 113),Z6464,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3566,(R Z7171 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7290,(R u65 Z20 65)⟩,⟨Z1143,(R Z4655 u106 106),Z7809,Z1143⟩,⟨Z1835,Z5537,Z1835,Z1835⟩,⟨(R u113 Z2604 113),Z6540,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z275,Z3830,Z7543,Z275⟩,⟨Z1307,(R Z4824 u8 8),Z1307,Z1307⟩,⟨(R u103 Z2013 103),Z5654,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2852,(R Z6744 u68 68),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z496 76),(R Z4048 u8 8),Z7654,(R u76 Z496 76)⟩,⟨(R u76 Z1445 76),Z5097,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2231,(R Z5779 u120 120),Z2231,Z2231⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6850 u68 68),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z883,Z4452,Z7737,Z883⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5433,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R Z2456 u64 64),Z6184,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3359,Z7029,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,Z7354,(R u1 Z37 1)⟩,⟨Z1169,(R Z4695 u120 120),(R Z7831 u64 64),Z1169⟩,⟨(R Z1866 u68 68),(R Z5570 u106 106),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2681,Z6608,Z2681,Z2681⟩⟩,⟨⟨Z295,Z3878,Z7571,Z295⟩,⟨Z1349,(R Z4843 u8 8),Z1349,Z1349⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5688 u106 106),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u113 Z2934 113),(R Z6775 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z546 76),Z4166,Z7671,(R u76 Z546 76)⟩,⟨(R u93 Z1484 93),Z5116,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2256 60),(R (R Z5839 u106 106) u120 120),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3195,(R Z6867 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R Z960 u20 20),(R Z4498 u120 120),(R Z7753 u64 64),(R Z960 u20 20)⟩,⟨(R Z1658 u80 80),Z5455,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2506 113),Z6352,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3471,Z7100,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3726,(R Z7500 u64 64),(R u1 Z89 1)⟩,⟨Z1197,(R Z4755 u8 8),(R Z7852 u64 64),Z1197⟩,⟨Z1937,(R Z5594 u120 120),Z1937,Z1937⟩,⟨Z2769,Z6668,Z2769,Z2769⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z3995 u8 8),Z7598,(R u103 (R u79 Z335 79) 103)⟩,⟨Z1375,(R (R Z4864 u8 8) u120 120),Z1375,Z1375⟩,⟨(R u109 Z2122 109),(R Z5713 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6811 u68 68),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),Z4332,Z7694,(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨(R u29 Z1505 29),Z5139,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),Z5868,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3237,Z6915,Z3237,Z3237⟩⟩,⟨⟨(R u84 Z1030 84),Z4546,Z7772,(R u84 Z1030 84)⟩,⟨(R Z1760 u106 106),(R Z5489 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2523 49),Z6416,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,Z7143,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3773,Z7523,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1232 84),(R Z4804 u8 8),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1964,Z5624,Z1964,Z1964⟩,⟨(R Z2812 u39 39),(R Z6720 u68 68),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R (R Z4023 u8 8) u106 106),(R Z7631 u64 64),(R (R Z405 u68 68) u80 80)⟩,⟨Z1407,(R Z4892 u8 8),Z1407,Z1407⟩,⟨Z2199,Z5742,Z2199,Z2199⟩,⟨(R Z3048 u124 124),(R Z6830 u68 68),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4384,Z7716,(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1553,Z5178,Z1553,Z1553⟩,⟨(R u45 Z2338 45),(R (R Z6028 u64 64) u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3315 u120 120) u124 124),Z6998,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨Z1101,Z4584,(R Z7790 u64 64),Z1101⟩,⟨Z1819,Z5512,Z1819,Z1819⟩,⟨(R u113 Z2555 113),Z6480,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3575,Z7230,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7312,(R u65 Z24 65)⟩,⟨Z1147,(R Z4667 u106 106),Z7813,Z1147⟩,⟨Z1839,(R Z5544 u106 106),Z1839,Z1839⟩,⟨(R u113 Z2614 113),Z6556,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z282,Z3858,Z7548,Z282⟩,⟨Z1316,(R Z4828 u8 8),Z1316,Z1316⟩,⟨(R u103 Z2022 103),(R Z5659 u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2861 u64 64),(R Z6750 u68 68),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z510 u106 106),Z4138,Z7658,(R Z510 u106 106)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5102,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R Z2238 u111 111),(R Z5785 u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6854 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z920 84),Z4471,Z7741,(R u84 Z920 84)⟩,⟨(R Z1628 u64 64),Z5438,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2478,(R Z6232 u64 64),Z2478,Z2478⟩,⟨Z3385,Z7058,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z7371,(R u1 Z42 1)⟩,⟨Z1173,Z4704,Z7835,Z1173⟩,⟨(R Z1870 u68 68),Z5575,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2713 113),Z6624,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z299,Z3882,(R Z7577 u64 64),Z299⟩,⟨Z1355,(R Z4848 u8 8),Z1355,Z1355⟩,⟨(R u103 Z2058 103),(R Z5694 u120 120),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u60 Z2949 60),(R Z6796 u68 68),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u79 Z551 79),Z4172,Z7678,(R u79 Z551 79)⟩,⟨(R u93 Z1489 93),Z5122,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u76 Z2277 76),(R Z5846 u106 106),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3199,(R Z6871 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u84 Z970 84),Z4511,(R Z7758 u64 64),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5460 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z6368,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3491,Z7111,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,Z7504,(R u1 Z99 1)⟩,⟨Z1201,(R Z4759 u8 8),Z1201,Z1201⟩,⟨Z1946,(R Z5601 u106 106),Z1946,Z1946⟩,⟨(R Z2781 u120 120),Z6681,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4000 u8 8),(R Z7604 u64 64),(R u79 Z343 79)⟩,⟨Z1383,(R Z4870 u8 8),Z1383,Z1383⟩,⟨Z2151,Z5719,Z2151,Z2151⟩,⟨(R u60 Z3003 60),(R (R Z6817 u64 64) u68 68),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4351,Z7699,(R u16 Z682 16)⟩,⟨(R u29 Z1509 29),Z5146,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2323 109),(R Z5980 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3258 u111 111),Z6952,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z4555,Z7776,(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1765,Z5494,Z1765,Z1765⟩,⟨(R u49 Z2527 49),Z6432,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3538,Z7147,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3799,(R Z7530 u64 64),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1239 84),(R (R Z4809 u8 8) u120 120),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1969,(R Z5637 u106 106),Z1969,Z1969⟩,⟨(R u103 Z2829 103),(R Z6724 u68 68),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4028 u8 8),(R Z7642 u64 64),(R u65 Z441 65)⟩,⟨Z1411,(R Z4897 u8 8),Z1411,Z1411⟩,⟨Z2212,(R Z5748 u120 120),Z2212,Z2212⟩,⟨(R u60 Z3054 60),(R (R Z6838 u64 64) u68 68),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4406 u120 120),Z7725,(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1564 29),Z5185,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),Z6080,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3319,Z7009,Z3319,Z3319⟩⟩,⟨⟨Z1114,(R Z4595 u106 106),Z7797,Z1114⟩,⟨Z1823,(R Z5517 u120 120),Z1823,Z1823⟩,⟨Z2575,(R Z6492 u64 64),Z2575,Z2575⟩,⟨Z3591,Z7255,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,Z7332,(R u65 Z28 65)⟩,⟨Z1154,Z4675,Z7821,Z1154⟩,⟨Z1849,(R Z5552 u106 106),Z1849,Z1849⟩,⟨Z2626,Z6572,Z2626,Z2626⟩⟩,⟨⟨Z287,Z3864,(R Z7560 u64 64),Z287⟩,⟨Z1324,(R Z4833 u8 8),Z1324,Z1324⟩,⟨(R (R u103 Z2028 103) u111 111),Z5667,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R Z2866 u64 64),(R Z6756 u68 68),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4146,Z7662,(R Z536 u12 12)⟩,⟨(R u29 Z1470 29),Z5106,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2243,(R Z5800 u106 106),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6858 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z925 84),Z4479,Z7745,(R u84 Z925 84)⟩,⟨Z1643,Z5443,Z1643,Z1643⟩,⟨(R (R Z2485 u80 80) u111 111),Z6260,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3427,Z7083,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,Z7386,(R u65 Z66 65)⟩,⟨Z1184,(R Z4714 u120 120),(R Z7842 u64 64),Z1184⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5580,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2731,Z6640,Z2731,Z2731⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3886,Z7588,(R (R Z323 u8 8) u39 39)⟩,⟨Z1359,(R Z4853 u8 8),Z1359,Z1359⟩,⟨(R u103 Z2065 103),Z5700,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u60 Z2961 60),(R Z6801 u68 68),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u79 Z557 79),Z4183,(R Z7684 u64 64),(R u79 Z557 79)⟩,⟨(R u93 Z1495 93),Z5129,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2298 45),(R Z5853 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3207,(R Z6875 u68 68),Z3207,Z3207⟩⟩,⟨⟨(R u84 Z1016 84),Z4519,(R Z7762 u64 64),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5468,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),Z6384,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3498,Z7129,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,Z7508,(R u1 Z103 1)⟩,⟨Z1216,(R (R Z4764 u8 8) u120 120),Z1216,Z1216⟩,⟨Z1950,Z5606,Z1950,Z1950⟩,⟨Z2785,(R Z6688 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z382,(R Z4006 u8 8),Z7614,Z382⟩,⟨Z1395,(R Z4875 u8 8),Z1395,Z1395⟩,⟨Z2158,Z5724,Z2158,Z2158⟩,⟨Z3018,(R Z6822 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z696,Z4362,Z7705,Z696⟩,⟨(R u93 Z1529 93),Z5155,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2330 45),(R Z5996 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3293,Z6975,Z3293,Z3293⟩⟩,⟨⟨(R u29 Z1057 29),Z4567,Z7780,(R u29 Z1057 29)⟩,⟨Z1789,(R Z5499 u120 120),Z1789,Z1789⟩,⟨(R u49 Z2531 49),(R Z6448 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3547,Z7163,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3813,Z7535,(R u65 Z221 65)⟩,⟨Z1254,(R Z4814 u8 8),Z1254,Z1254⟩,⟨Z1974,Z5642,Z1974,Z1974⟩,⟨(R u103 Z2833 103),(R Z6732 u68 68),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4034 u8 8) u120 120),Z7646,(R Z455 u77 77)⟩,⟨(R u60 Z1417 60),Z5088,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2217,Z5760,Z2217,Z2217⟩,⟨(R u60 Z3061 60),(R Z6842 u68 68),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R (R (R Z802 u8 8) u12 12) u15 15) 16),Z4422,(R Z7729 u64 64),(R u16 (R (R (R Z802 u8 8) u12 12) u15 15) 16)⟩,⟨(R u93 Z1581 93),Z5422,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2381 u106 106),Z6116,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3335,Z7013,Z3335,Z3335⟩⟩,⟨⟨Z1122,(R Z4606 u120 120),Z7801,Z1122⟩,⟨Z1827,Z5526,Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z6508,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,Z7265,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,Z7281,(R u1 Z8 1)⟩,⟨Z1137,Z4619,Z7806,Z1137⟩,⟨Z1832,Z5533,Z1832,Z1832⟩,⟨(R u49 Z2591 49),Z6528,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z3826,Z7540,Z247⟩,⟨(R u93 Z1292 93),(R Z4820 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2007 103),(R Z5649 u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2846,(R Z6739 u68 68),Z2846,Z2846⟩⟩,⟨⟨(R u76 Z486 76),(R Z4044 u8 8),(R Z7651 u64 64),(R u76 Z486 76)⟩,⟨(R u84 Z1441 84),Z5093,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2225,Z5774,Z2225,Z2225⟩,⟨(R u60 Z3072 60),(R (R Z6847 u64 64) u68 68),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4447,Z7734,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),Z5429,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u16 Z2442 16),Z6148,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3353,Z7020,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,Z7345,(R u65 Z34 65)⟩,⟨Z1161,Z4691,Z7828,Z1161⟩,⟨Z1858,(R Z5566 u106 106),Z1858,Z1858⟩,⟨(R u84 Z2664 84),Z6592,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z292,Z3875,Z7567,Z292⟩,⟨Z1342,(R Z4839 u8 8),Z1342,Z1342⟩,⟨Z2044,(R Z5676 u120 120),Z2044,Z2044⟩,⟨(R u113 Z2927 113),(R Z6770 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4155,Z7668,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u29 Z1477 29),Z5113,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2250 60),(R Z5812 u120 120),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3181 u64 64),(R Z6863 u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z954,Z4494,Z7750,Z954⟩,⟨(R Z1655 u80 80),Z5452,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2494 49),Z6288,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3458,(R Z7094 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,Z7491,(R u65 Z71 65)⟩,⟨Z1193,Z4731,(R Z7848 u64 64),Z1193⟩,⟨Z1925,Z5589,Z1925,Z1925⟩,⟨Z2754,Z6656,Z2754,Z2754⟩⟩,⟨⟨(R u79 Z331 79),(R Z3991 u8 8),Z7595,(R u79 Z331 79)⟩,⟨Z1369,(R (R Z4861 u8 8) u106 106),Z1369,Z1369⟩,⟨(R Z2082 u120 120),Z5708,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6808 u68 68),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z607 76),Z4322,Z7689,(R u76 Z607 76)⟩,⟨(R u29 Z1502 29),Z5136,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2305 45),Z5862,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3233 u64 64),(R (R Z6880 u64 64) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z1024 84),Z4536,Z7769,(R u84 Z1024 84)⟩,⟨Z1736,Z5476,Z1736,Z1736⟩,⟨(R u113 Z2519 113),Z6404,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,(R Z7136 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,Z7515,(R u65 Z128 65)⟩,⟨(R u84 Z1228 84),(R Z4801 u8 8),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1961,(R Z5618 u106 106),Z1961,Z1961⟩,⟨(R Z2808 u39 39),(R Z6708 u64 64),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R Z4014 u8 8),(R Z7626 u64 64),(R (R Z401 u68 68) u80 80)⟩,⟨Z1403,(R (R Z4888 u8 8) u106 106),Z1403,Z1403⟩,⟨Z2189,Z5738,Z2189,Z2189⟩,⟨Z3044,(R Z6827 u68 68),Z3044,Z3044⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4378,Z7710,(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1534 93),(R Z5172 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2335 45),(R Z6016 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3312 u120 120) u124 124),Z6987,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨Z1091,(R Z4576 u120 120),(R Z7786 u64 64),Z1091⟩,⟨(R u103 Z1809 103),Z5508,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2552 113),Z6468,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3570,(R Z7172 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7291 u64 64),(R u65 Z21 65)⟩,⟨Z1144,(R Z4656 u106 106),Z7810,Z1144⟩,⟨Z1836,(R Z5538 u120 120),Z1836,Z1836⟩,⟨(R u113 Z2605 113),Z6544,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,Z3831,Z7544,Z276⟩,⟨Z1309,(R Z4825 u8 8),Z1309,Z1309⟩,⟨(R u103 Z2015 103),(R Z5656 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2853,(R Z6745 u68 68),Z2853,Z2853⟩⟩,⟨⟨(R u76 Z497 76),Z4131,Z7655,(R u76 Z497 76)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5098 u120 120),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2235,Z5781,Z2235,Z2235⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6851 u68 68),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z904 u20 20),Z4462,Z7738,(R Z904 u20 20)⟩,⟨Z1606,Z5434,Z1606,Z1606⟩,⟨Z2472,Z6192,Z2472,Z2472⟩,⟨Z3370,(R Z7030 u64 64),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,Z7360,(R u1 Z38 1)⟩,⟨Z1170,(R Z4696 u120 120),(R Z7832 u64 64),Z1170⟩,⟨(R Z1867 u68 68),(R Z5571 u106 106),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2682 49),Z6612,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z296,Z3879,Z7573,Z296⟩,⟨Z1352,(R Z4844 u8 8),Z1352,Z1352⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z5689 u106 106) u120 120),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u113 Z2939 113),(R Z6793 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z547 76),Z4167,(R Z7672 u64 64),(R u76 Z547 76)⟩,⟨(R u93 Z1485 93),Z5118,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2264 u12 12),(R Z5842 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3196,(R (R Z6868 u64 64) u68 68),Z3196,Z3196⟩⟩,⟨⟨Z962,Z4506,Z7754,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z6356,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3472,Z7102,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3729,Z7501,(R u1 Z90 1)⟩,⟨Z1198,(R Z4756 u8 8),Z1198,Z1198⟩,⟨Z1940,Z5597,Z1940,Z1940⟩,⟨Z2777,(R Z6672 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u103 Z336 103),(R Z3996 u8 8),Z7600,(R u103 Z336 103)⟩,⟨Z1380,(R Z4866 u8 8),Z1380,Z1380⟩,⟨(R Z2133 u106 106),Z5715,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2997 u106 106),(R Z6812 u68 68),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),Z4334,Z7695,(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨(R u29 Z1506 29),(R Z5141 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),(R Z5871 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3242,Z6947,Z3242,Z3242⟩⟩,⟨⟨(R u84 Z1033 84),Z4547,Z7773,(R u84 Z1033 84)⟩,⟨Z1761,(R (R Z5490 u106 106) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2524 49),Z6420,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3533,(R Z7144 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3774,Z7524,(R (R Z163 u8 8) u12 12)⟩,⟨(R u84 Z1233 84),(R (R Z4806 u8 8) u106 106),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1966,(R Z5632 u106 106),Z1966,Z1966⟩,⟨(R Z2813 u39 39),(R Z6721 u68 68),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z406,(R (R Z4024 u8 8) u106 106),Z7635,Z406⟩,⟨Z1408,(R Z4893 u8 8),Z1408,Z1408⟩,⟨Z2209,(R Z5743 u120 120),Z2209,Z2209⟩,⟨(R Z3049 u124 124),(R Z6831 u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4402,(R Z7717 u64 64),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1554 29),(R Z5179 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2339 45),Z6052,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7001,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z1107,Z4586,(R Z7793 u64 64),Z1107⟩,⟨Z1820,(R Z5514 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2556 113),Z6484,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3579,(R Z7237 u64 64),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7320,(R u65 Z25 65)⟩,⟨Z1148,(R Z4668 u106 106),(R Z7816 u64 64),Z1148⟩,⟨Z1845,Z5545,Z1845,Z1845⟩,⟨(R u113 Z2615 113),Z6560,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z284,Z3860,(R Z7551 u64 64),Z284⟩,⟨Z1321,(R Z4829 u8 8),Z1321,Z1321⟩,⟨(R (R u103 Z2024 103) u111 111),Z5662,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R Z2862 u64 64),(R Z6751 u68 68),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z512,Z4139,(R Z7659 u64 64),Z512⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5103,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R Z2240 u111 111),Z5788,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6855 u64 64) u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z921 84),Z4474,Z7742,(R u84 Z921 84)⟩,⟨Z1637,(R Z5439 u120 120),Z1637,Z1637⟩,⟨(R Z2482 u111 111),Z6244,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3413,Z7059,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,Z7372,(R u1 Z43 1)⟩,⟨Z1180,Z4706,(R Z7836 u64 64),Z1180⟩,⟨Z1871,Z5576,Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R Z6628 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z3883,Z7580,Z300⟩,⟨Z1356,(R Z4849 u8 8),Z1356,Z1356⟩,⟨(R u103 Z2060 103),Z5696,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u60 Z2950 60),(R Z6797 u68 68),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z554,(R Z4174 u120 120),Z7680,Z554⟩,⟨(R u93 Z1490 93),(R Z5123 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u76 Z2286 76),(R (R Z5848 u106 106) u120 120),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3202,(R Z6872 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u84 Z972 84),Z4512,Z7759,(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5462,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),Z6372,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3493,(R Z7117 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,Z7505,(R u1 Z100 1)⟩,⟨Z1203,(R (R Z4761 u8 8) u106 106),Z1203,Z1203⟩,⟨Z1947,Z5602,Z1947,Z1947⟩,⟨(R Z2782 u120 120),Z6683,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4002 u8 8),Z7605,(R u103 (R u79 Z344 79) 103)⟩,⟨Z1384,(R Z4871 u8 8),Z1384,Z1384⟩,⟨Z2152,Z5720,Z2152,Z2152⟩,⟨(R u60 Z3005 60),(R Z6819 u68 68),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z684 16),Z4352,Z7702,(R u16 Z684 16)⟩,⟨(R u29 Z1510 29),Z5147,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2325 109),(R Z5984 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3260 u111 111),Z6963,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u84 (R Z1040 u68 68) 84),Z4556,Z7777,(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1773,(R Z5495 u120 120),Z1773,Z1773⟩,⟨(R u49 Z2528 49),Z6436,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3540,Z7153,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3800,Z7531,(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1241,(R Z4811 u8 8),Z1241,Z1241⟩,⟨Z1971,Z5638,Z1971,Z1971⟩,⟨(R u103 Z2830 103),(R Z6726 u68 68),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4030 u8 8),Z7643,(R u65 Z446 65)⟩,⟨Z1412,(R (R Z4899 u8 8) u120 120),Z1412,Z1412⟩,⟨Z2213,(R Z5749 u120 120),Z2213,Z2213⟩,⟨(R u60 Z3055 60),(R Z6839 u68 68),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4407 u120 120),(R Z7726 u64 64),(R u16 Z793 16)⟩,⟨(R u29 Z1566 29),Z5186,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2363 109),Z6088,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,Z7010,Z3320,Z3320⟩⟩,⟨⟨Z1117,Z4599,Z7798,Z1117⟩,⟨Z1824,Z5520,Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6496,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3594,Z7257,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,Z7335,(R u65 Z29 65)⟩,⟨Z1155,Z4676,Z7824,Z1155⟩,⟨Z1850,Z5554,Z1850,Z1850⟩,⟨Z2628,Z6576,Z2628,Z2628⟩⟩,⟨⟨Z288,Z3866,Z7561,Z288⟩,⟨Z1327,(R (R Z4834 u8 8) u120 120),Z1327,Z1327⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5668 u120 120),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2893,(R Z6759 u68 68),Z2893,Z2893⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4147,Z7663,(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1471 29),(R Z5108 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2244,(R Z5803 u120 120),Z2244,Z2244⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6859 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z926,(R Z4487 u106 106),Z7746,Z926⟩,⟨Z1647,Z5445,Z1647,Z1647⟩,⟨(R (R Z2486 u80 80) u111 111),Z6268,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3451,Z7085,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,Z7390,(R u65 Z67 65)⟩,⟨Z1187,(R Z4715 u120 120),Z7844,Z1187⟩,⟨(R u109 Z1906 109),(R Z5582 u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6644,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),(R Z3978 u8 8),Z7589,(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨Z1360,(R Z4854 u8 8),Z1360,Z1360⟩,⟨Z2067,Z5701,Z2067,Z2067⟩,⟨(R u60 Z2962 60),(R Z6802 u68 68),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z558,Z4186,Z7685,Z558⟩,⟨(R u93 Z1497 93),(R Z5131 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),Z5855,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3208,(R Z6876 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4526 u106 106),Z7763,(R u84 Z1017 84)⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨(R u113 Z2515 113),Z6388,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,Z7130,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,Z7509,(R u1 Z104 1)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4766 u8 8),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1951,Z5607,Z1951,Z1951⟩,⟨(R Z2786 u120 120),Z6692,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z383,(R Z4007 u8 8),Z7616,Z383⟩,⟨Z1396,(R (R Z4883 u8 8) u106 106),Z1396,Z1396⟩,⟨Z2159,(R Z5732 u106 106),Z2159,Z2159⟩,⟨Z3037,(R Z6823 u68 68),Z3037,Z3037⟩⟩,⟨⟨Z714,Z4363,Z7706,Z714⟩,⟨(R u93 Z1530 93),Z5156,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),(R Z6000 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3294,(R Z6981 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u93 Z1070 93),Z4568,(R Z7781 u64 64),(R u93 Z1070 93)⟩,⟨(R Z1791 u39 39),Z5501,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2532 49),Z6452,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3550,Z7165,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3818,Z7536,(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),(R Z4815 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,(R Z5643 u120 120),Z1975,Z1975⟩,⟨(R Z2835 u120 120),(R Z6734 u68 68),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z459,(R (R Z4035 u8 8) u120 120),Z7647,Z459⟩,⟨(R u60 Z1420 60),Z5089,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2218,(R Z5769 u106 106),Z2218,Z2218⟩,⟨(R u60 Z3062 60),(R Z6843 u68 68),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z4426,Z7730,(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5424 u106 106),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2383 45),Z6132,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3337,Z7014,Z3337,Z3337⟩⟩,⟨⟨Z1124,(R Z4608 u120 120),(R Z7802 u64 64),Z1124⟩,⟨Z1828,Z5527,Z1828,Z1828⟩,⟨(R u49 Z2587 49),Z6512,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3614,Z7267,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36613 ok36613)
