import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s21457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648446742556) (lf 57349) (lf 57349)) (node (lf 15906218125) (lf 1107960283043332104) (lf 15906218125) (lf 15906218125)) (node (lf 6241755165) (lf 1071964470836396100) (lf 6241755165) (lf 6241755165)) (lf 3490077)) (node (node (lf 11342520455) (lf 123156577386536) (lf 11342520455) (lf 11342520455)) (node (lf 8523341879) (lf 1098956382189060110) (lf 8523341879) (lf 8523341879)) (lf 7047258181) (lf 3375457)) (node (node (lf 10182981059645083369476) (lf 117659421818926) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 57729259970569) (lf 82469278122006) (lf 57729259970569) (lf 57729259970569)) (lf 139104127639725) (lf 783718705078321192)) (node (node (lf 55528894275589) (lf 117661435084876) (lf 55528894275589) (lf 55528894275589)) (node (lf 1744981) (lf 91264834273318) (lf 1744981) (lf 1744981)) (lf 13798732086115580952630) (lf 6198817663272125448220))) (node (node (node (lf 1335435) (lf 7084333437505344225310) (lf 1335435) (lf 1335435)) (node (lf 532525) (lf 675616913677795340) (lf 532525) (lf 532525)) (node (lf 8523604055) (lf 1098987168514900038) (lf 8523604055) (lf 8523604055)) (lf 3424565)) (node (node (lf 5167620109) (lf 7527091331768779194412) (lf 5167620109) (lf 5167620109)) (node (lf 1613893) (lf 675621313334919188) (lf 1613893) (lf 1613893)) (lf 16443547813) (lf 3211631)) (node (node (lf 47832447049751) (lf 116560312827956) (lf 47832447049751) (lf 47832447049751)) (node (lf 1679563) (lf 140747555340310) (lf 1679563) (lf 1679563)) (lf 16040911023) (lf 11677491246)) (node (node (lf 88859811084653856798556166) (lf 90165322481691) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1098999269653250196) (lf 1044926379995103270) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1711436586065756252) (lf 6715389547731715719196))) (node (node (node (lf 11074084997) (lf 123155906297886) (lf 11074084997) (lf 11074084997)) (node (lf 31339772698647) (lf 76971719983116) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585320401457348696) (lf 1108019656671526992) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567)) (node (node (lf 25840603750407) (lf 8265060173910305767468) (lf 25840603750407) (lf 25840603750407)) (node (lf 8412670172896167502018) (lf 1044916484390191124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577847527) (lf 3187075)) (node (node (lf 1237141) (lf 117659958689846) (lf 1237141) (lf 1237141)) (node (lf 130305886822541) (lf 9002758795676143108132) (lf 130305886822541) (lf 130305886822541)) (lf 17181819112) (lf 954873077803057219)) (node (node (lf 7046766631) (lf 7231763262812585050120) (lf 7046766631) (lf 7046766631)) (node (lf 1108007568553951430) (lf 108857557303352) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17249067233) (lf 98966515908636))) (node (node (node (lf 2617434119) (lf 7822239234749645635624) (lf 2617434119) (lf 2617434119)) (node (lf 1581237) (lf 1044912086343876620) (lf 1581237) (lf 1581237)) (lf 876611) (lf 3375445)) (node (node (lf 5435924489) (lf 9371765740242601426990) (lf 5435924489) (lf 5435924489)) (node (lf 1646665) (lf 1098959680724205588) (lf 1646665) (lf 1646665)) (lf 15638012073) (lf 900805692213452828)) (node (node (lf 14966579343) (lf 117660629778496) (lf 14966579343) (lf 14966579343)) (node (lf 130856783495310) (lf 9002902910864219226148) (lf 130856783495310) (lf 130856783495310)) (lf 139104664576213) (lf 14227767331)) (node (node (lf 92919873962120) (lf 882780298319167496) (lf 92919873962120) (lf 92919873962120)) (node (lf 1827037) (lf 891820483728162884) (lf 1827037) (lf 1827037)) (lf 3383707) (lf 7527172387765978988572)))) (node (node (node (node (lf 548871) (lf 7084306415907579953182) (lf 548871) (lf 548871)) (node (lf 7449468967) (lf 140746615881736) (lf 7449468967) (lf 7449468967)) (node (lf 16980386013) (lf 8707908145663846449220) (lf 16980386013) (lf 16980386013)) (lf 3490079)) (node (node (lf 13490266249) (lf 7084333445201925619756) (lf 13490266249) (lf 13490266249)) (node (lf 1581121) (lf 891790797451083790) (lf 1581121) (lf 1581121)) (lf 7315693605) (lf 3539297)) (node (node (lf 117110136283283) (lf 9372080992216517935150) (lf 117110136283283) (lf 117110136283283)) (node (lf 57730333745161) (lf 7305793441184017317910) (lf 57730333745161) (lf 57730333745161)) (lf 16980484301) (lf 1008913530189774888)) (node (node (lf 88255274414894044026257412) (lf 9372081008709192351820) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 64327135043605) (lf 7305793449980110340134) (lf 64327135043605) (lf 64327135043605)) (lf 140204310323383) (lf 7822131141761518780444))) (node (node (node (lf 872488965) (lf 7527082316872943042590) (lf 872488965) (lf 872488965)) (node (lf 31339638579221) (lf 675616915825278988) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843423) (lf 9076843028238220197958) (lf 1843423) (lf 1843423)) (lf 3227961)) (node (node (lf 112711552835723) (lf 7379562415175108132908) (lf 112711552835723) (lf 112711552835723)) (node (lf 97926090784102505085681668) (lf 738671708118220820) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7047274567) (lf 3342703)) (node (node (lf 10256777044239291965446) (lf 138550545711156) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1663115) (lf 1098960780235833366) (lf 1663115) (lf 1663115)) (lf 17114718443) (lf 12080144436)) (node (node (lf 96218610196615) (lf 6124949611188743929864) (lf 96218610196615) (lf 96218610196615)) (node (lf 48934106488855) (lf 8781695105466144456742) (lf 48934106488855) (lf 48934106488855)) (lf 141304224719069) (lf 94568469331996))) (node (node (node (lf 13221601413) (lf 7084324435803647606824) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407855654) (lf 7305793435686459179020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17248821471) (lf 1108013059601662040) (lf 17248821471) (lf 17248821471)) (lf 3293509)) (node (node (lf 96217938911367) (lf 9298113870836938735660) (lf 96217938911367) (lf 96217938911367)) (node (lf 8412670172895966150788) (lf 882786896731209748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577781927) (lf 3416479)) (node (node (lf 237595) (lf 9372080996614564446262) (lf 237595) (lf 237595)) (node (lf 1062970472097464460) (lf 90165322645540) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 111830139851395719213236274) (lf 1135017065582231619)) (node (node (lf 3825541157) (lf 8559928836122088685576) (lf 3825541157) (lf 3825541157)) (node (lf 1108007568553853078) (lf 1107994367903711288) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1157564759124213952) (lf 7527091322972686172188))) (node (node (node (lf 10134560903) (lf 8265006128515753967656) (lf 10134560903) (lf 10134560903)) (node (lf 1482925) (lf 140746884251660) (lf 1482925) (lf 1482925)) (lf 1990885) (lf 3539287)) (node (node (lf 1543675923) (lf 9298023799943902789678) (lf 1543675923) (lf 1543675923)) (node (lf 40136939708425) (lf 738672807629848598) (lf 40136939708425) (lf 40136939708425)) (lf 7449960523) (lf 13087506460)) (node (node (lf 1581215) (lf 9371954901322555981888) (lf 1581215) (lf 1581215)) (node (lf 6510223437) (lf 1071946878650286116) (lf 6510223437) (lf 6510223437)) (lf 134705544077493) (lf 1144030862041055299)) (node (node (lf 127554691580040) (lf 7305793433487435923464) (lf 127554691580040) (lf 127554691580040)) (node (lf 1827019) (lf 9002902928456405270596) (lf 1827019) (lf 1827019)) (lf 3293449) (lf 7822338307344378200092)))) (node (node (node (node (lf 1138821) (lf 6641602572536254922782) (lf 1138821) (lf 1138821)) (node (lf 15973343398) (lf 639588118269378572) (lf 15973343398) (lf 15973343398)) (node (lf 14832803997) (lf 1044943972181082182) (lf 14832803997) (lf 14832803997)) (lf 3260709)) (node (node (lf 5033287691) (lf 95669054717996) (lf 5033287691) (lf 5033287691)) (node (lf 565315) (lf 1098956382189256718) (lf 565315) (lf 565315)) (lf 15906709733) (lf 3178857)) (node (node (lf 14295670933) (lf 7527136372163099492404) (lf 14295670933) (lf 14295670933)) (node (lf 128106595131529) (lf 891795194960723990) (lf 128106595131529) (lf 128106595131529)) (lf 9298226494919463764140) (lf 783720904101576748)) (node (node (lf 99517413499013) (lf 139652204838996) (lf 99517413499013) (lf 99517413499013)) (node (lf 117112149942421) (lf 9002893904764476096550) (lf 117112149942421) (lf 117112149942421)) (lf 1144050111280365750) (lf 6715371533333206204444))) (node (node (node (lf 1409392645) (lf 100066161770526) (lf 1409392645) (lf 1409392645)) (node (lf 64324987297813) (lf 738667310071709708) (lf 64324987297813) (lf 64324987297813)) (node (lf 14967038111) (lf 130849266401360) (lf 14967038111) (lf 14967038111)) (lf 3391803)) (node (node (lf 918820095354028164) (lf 105564659515436) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 117111747322053) (lf 7305658332095684329492) (lf 117111747322053) (lf 117111747322053)) (lf 7449927719) (lf 3162487)) (node (node (lf 10671546503) (lf 7822284278442500816950) (lf 10671546503) (lf 10671546503)) (node (lf 44535388872717) (lf 9076843001849941131286) (lf 44535388872717) (lf 44535388872717)) (lf 16040960233) (lf 954868679756505152)) (node (node (lf 8486322024707295297670) (lf 630578719991365640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103367511432038939215151174) (lf 891820483057057848) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14093884496544365527102) (lf 7084333436405832597532))) (node (node (node (lf 7231862348606289805445) (lf 9297933724652820332584) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 135252212498582) (lf 9076680866765797359628) (lf 135252212498582) (lf 135252212498582)) (node (lf 876645) (lf 140753863868504) (lf 876645) (lf 876645)) (lf 3260743)) (node (node (lf 783713206178758790) (lf 138550008840236) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 98531217821732469624815622) (lf 81369766690836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1621353597059760168) (lf 3359103)) (node (node (lf 1279072873654468620) (lf 9298059838636526469184) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13624729743) (lf 7305793448880598712356) (lf 13624729743) (lf 13624729743)) (lf 135256306770130) (lf 1008918479804039244)) (node (node (lf 57727112224777) (lf 7231862342004387381256) (lf 57727112224777) (lf 57727112224777)) (node (lf 53332287332425) (lf 134148203872312) (lf 53332287332425) (lf 53332287332425)) (lf 3219847) (lf 9371765730346996776988))) (node (node (node (lf 11208351879) (lf 7896107275837910876200) (lf 11208351879) (lf 11208351879)) (node (lf 2072749) (lf 9076842996352382992396) (lf 2072749) (lf 2072749)) (lf 1892547) (lf 3293529)) (node (node (lf 14161207443) (lf 109962840309806) (lf 14161207443) (lf 14161207443)) (node (lf 57730333745223) (lf 747680005273993238) (lf 57730333745223) (lf 57730333745223)) (lf 1941613) (lf 774708756708950046)) (node (node (lf 1843393) (lf 112163608428616) (lf 1843393) (lf 1843393)) (node (lf 5839167571) (lf 1044925280483475492) (lf 5839167571) (lf 5839167571)) (lf 1103514964915290292) (lf 15033720928)) (node (node (lf 1417261) (lf 9002893888271801679880) (lf 1417261) (lf 1417261)) (node (lf 6510321749) (lf 1044942872669454404) (lf 6510321749) (lf 6510321749)) (lf 3162391) (lf 9371864809538799108124)))) (node (node (node (node (lf 1138823) (lf 7822194193255813709854) (lf 1138823) (lf 1138823)) (node (lf 385069) (lf 666609714423037964) (lf 385069) (lf 385069)) (node (lf 1826911) (lf 1107994367903793222) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 111060205011083) (lf 7527082324569524437036) (lf 111060205011083) (lf 111060205011083)) (node (lf 1614019) (lf 6051207677487115059220) (lf 1614019) (lf 1614019)) (lf 16443613413) (lf 3309929)) (node (node (lf 30238650327059) (lf 9371810779537410097204) (lf 30238650327059) (lf 30238650327059)) (node (lf 127556839325832) (lf 9002902903167637831702) (lf 127556839325832) (lf 127556839325832)) (lf 1648386740300103726) (lf 11543273516)) (node (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (node (lf 1098999269653364932) (lf 91265371340838) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1024123) (lf 9297915703657241051164))) (node (node (node (lf 4630814725) (lf 109961766567966) (lf 4630814725) (lf 4630814725)) (node (lf 134702322458773) (lf 747674509326467084) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843297) (lf 1062977062656868432) (lf 1843297) (lf 1843297)) (lf 3408193)) (node (node (lf 1171471) (lf 109962706092076) (lf 1171471) (lf 1171471)) (node (lf 125907571875973) (lf 882786895388934164) (lf 125907571875973) (lf 125907571875973)) (lf 16040927463) (lf 3277175)) (node (node (lf 14429905047) (lf 112162400469046) (lf 14429905047) (lf 14429905047)) (node (lf 130305886871749) (lf 7305658340891777351716) (lf 130305886871749) (lf 130305886871749)) (lf 140753462198504) (lf 12885450816)) (node (node (lf 22542605918217) (lf 9076428662987640897544) (lf 22542605918217) (lf 22542605918217)) (node (lf 135804116164759) (lf 1071964470836232248) (lf 135804116164759) (lf 135804116164759)) (lf 140754603131102) (lf 9297942725255005323292))) (node (node (node (lf 2617319431) (lf 95668786282536) (lf 2617319431) (lf 2617319431)) (node (lf 11511056563710617616424) (lf 8560181039900245147660) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 942183) (lf 3293515)) (node (node (lf 122889) (lf 98967723868206) (lf 122889) (lf 122889)) (node (lf 127008023060679) (lf 1107966880113098772) (lf 127008023060679) (lf 127008023060679)) (lf 15638257865) (lf 3539327)) (node (node (lf 10551816850382935736334) (lf 9371864829330008408128) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 130856783528134) (lf 8781532974780047196196) (lf 130856783528134) (lf 130856783528134)) (lf 68727329300565) (lf 1144026463994478659)) (node (node (lf 92919941079177) (lf 7231871349203642138632) (lf 92919941079177) (lf 92919941079177)) (node (lf 1549291054346977352) (lf 134148203937848) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3391749) (lf 8265006121918684200988))) (node (node (node (lf 13356032135) (lf 9371864816135868874792) (lf 13356032135) (lf 13356032135)) (node (lf 4362592303) (lf 738668409583337486) (lf 4362592303) (lf 4362592303)) (lf 8929278100447367282850) (lf 3473755)) (node (node (lf 46731190509587) (lf 9371864819434403758126) (lf 46731190509587) (lf 46731190509587)) (node (lf 57729796874309) (lf 8707610882799672016918) (lf 57729796874309) (lf 57729796874309)) (lf 68726792233005) (lf 10603749406)) (node (node (lf 352291) (lf 9372081006510169096264) (lf 352291) (lf 352291)) (node (lf 16309215443) (lf 9003056033251550101540) (lf 16309215443) (lf 16309215443)) (lf 69826975162455) (lf 16913031292)) (node (node (lf 7315234829) (lf 8560181037701221892104) (lf 7315234829) (lf 7315234829)) (node (lf 6241820749) (lf 1107993268392165444) (lf 6241820749) (lf 6241820749)) (lf 3326231) (lf 9371900838335818137628))))) (node (node (node (node (node (lf 155653) (lf 9372080982320913285148) (lf 155653) (lf 155653)) (node (lf 129753983254668) (lf 140746615816200) (lf 129753983254668) (lf 129753983254668)) (node (lf 8389369885) (lf 1098986069003272260) (lf 8389369885) (lf 8389369885)) (lf 3522845)) (node (node (lf 13490004103) (lf 138549740404776) (lf 13490004103) (lf 13490004103)) (node (lf 4228243487) (lf 882783597659455502) (lf 4228243487) (lf 4228243487)) (lf 7047258149) (lf 3408225)) (node (node (lf 12147925139) (lf 123156980039726) (lf 12147925139) (lf 12147925139)) (node (lf 57730333810761) (lf 1044917583901818902) (lf 57730333810761) (lf 57730333810761)) (lf 130307900154029) (lf 819747502097350696)) (node (node (lf 88253503491431971867082756) (lf 123158993305676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 64327403610181) (lf 91265371144230) (lf 64327403610181) (lf 64327403610181)) (lf 140204310421719) (lf 6346391615862070296604))) (node (node (node (lf 1597579) (lf 95668115193886) (lf 1597579) (lf 1597579)) (node (lf 532521) (lf 7231799293808627335180) (lf 532521) (lf 532521)) (node (lf 6376054815) (lf 1107994367903858758) (lf 6376054815) (lf 6376054815)) (lf 3424567)) (node (node (lf 5167751181) (lf 7822239236948668891180) (lf 5167751181) (lf 5167751181)) (node (lf 46734412161093) (lf 9002686729286012026900) (lf 46734412161093) (lf 46734412161093)) (lf 15369543845) (lf 3244399)) (node (node (lf 10256777031044682629126) (lf 9298113875234985246772) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15772262603) (lf 1044917583902081046) (lf 15772262603) (lf 15772262603)) (lf 2089199) (lf 819754099167117364)) (node (node (lf 88859811120682653817520134) (lf 90168208523300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1761367) (lf 1062940778773020710) (lf 1761367) (lf 1761367)) (lf 1711436586065690716) (lf 7084324429206577840156))) (node (node (node (lf 13221568645) (lf 138549069316126) (lf 13221568645) (lf 13221568645)) (node (lf 65424767508519) (lf 1062926485121597452) (lf 65424767508519) (lf 65424767508519)) (node (lf 1585320401457348688) (lf 140753863868496) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178821)) (node (node (lf 96217938911371) (lf 112161729380396) (lf 96217938911371) (lf 96217938911371)) (node (lf 7822338331541218279556) (lf 1098959680723943444) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911047) (lf 3219847)) (node (node (lf 1237129) (lf 123157516910646) (lf 1237129) (lf 1237129)) (node (lf 1062970472097464516) (lf 1153012775078117412) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 17181802728) (lf 13423108168)) (node (node (lf 31338833174537) (lf 7305550239107557474312) (lf 31338833174537) (lf 31338833174537)) (node (lf 999917328870719638) (lf 1044943972181000248) (lf 999917328870719638) (lf 999917328870719638)) (lf 17249067201) (lf 9297969746852769595420))) (node (node (node (lf 4764917767) (lf 100066832859176) (lf 4764917767) (lf 4764917767)) (node (lf 1581229) (lf 1062926485121794060) (lf 1581229) (lf 1581229)) (lf 942147) (lf 3424597)) (node (node (lf 663565) (lf 7527136368864564609070) (lf 663565) (lf 663565)) (node (lf 44535120453701) (lf 1107966880113164308) (lf 44535120453701) (lf 44535120453701)) (lf 1049465172316979368) (lf 954848888547205148)) (node (node (lf 122056462221454) (lf 9371909865326282195008) (lf 122056462221454) (lf 122056462221454)) (node (lf 1071978770662473870) (lf 90165859713060) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 134706483601589) (lf 14227767363)) (node (node (lf 127554691580068) (lf 74772159856648) (lf 127554691580068) (lf 127554691580068)) (node (lf 1810643) (lf 891820484265033796) (lf 1810643) (lf 1810643)) (lf 3178761) (lf 109961632350236)))) (node (node (node (node (lf 286739) (lf 92369580261406) (lf 286739) (lf 286739)) (node (lf 7449468943) (lf 9003056017858387312648) (lf 7449468943) (lf 7449468943)) (node (lf 15101304989) (lf 9003056050843736145988) (lf 15101304989) (lf 15101304989)) (lf 3522847)) (node (node (lf 900812293645844612) (lf 7379481350381815316524) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362592313) (lf 8560181040999756775438) (lf 4362592313) (lf 4362592313)) (lf 7852564549) (lf 3195235)) (node (node (lf 14295474325) (lf 7527091336166825705524) (lf 14295474325) (lf 14295474325)) (node (lf 128106595147973) (lf 882787995705966614) (lf 128106595147973) (lf 128106595147973)) (lf 16980484269) (lf 11274616867)) (node (node (lf 99517413531813) (lf 117661971955796) (lf 99517413531813) (lf 99517413531813)) (node (lf 102762974726248130400632900) (lf 882796791798988838) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140204310192311) (lf 86871887822876))) (node (node (node (lf 1409359877) (lf 98966650126366) (lf 1409359877) (lf 1409359877)) (node (lf 31339638464533) (lf 9076473701182937939980) (lf 31339638464533) (lf 31339638464533)) (node (lf 17114603743) (lf 9076897071433748742214) (lf 17114603743) (lf 17114603743)) (lf 3277113)) (node (node (lf 112711552835717) (lf 7527136367765052981292) (lf 112711552835717) (lf 112711552835717)) (node (lf 97926681079912863791333380) (lf 738671708655091732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274535) (lf 3482023)) (node (node (lf 10671546515) (lf 139650057355316) (lf 10671546515) (lf 10671546515)) (node (lf 15772246155) (lf 1107967979624792086) (lf 15772246155) (lf 15772246155)) (lf 16040943791) (lf 1144013269854871604)) (node (node (lf 6715398561535624495238) (lf 630578718380752904) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 65426915254295) (lf 9003056034351061729318) (lf 65426915254295) (lf 65426915254295)) (lf 1153060609204256988) (lf 9297933718055750565916))) (node (node (node (lf 11074183301) (lf 7527046293573482151976) (lf 11074183301) (lf 11074183301)) (node (lf 135801968320663) (lf 882782498147827724) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821469) (lf 1071986461069115480) (lf 17248821469) (lf 17248821469)) (lf 3342661)) (node (node (lf 10671480967) (lf 9371900847131911159852) (lf 10671480967) (lf 10671480967)) (node (lf 1630279) (lf 891794095985967124) (lf 1630279) (lf 1630279)) (lf 15503777959) (lf 3441021)) (node (node (lf 253979) (lf 7527172407557188288576) (lf 253979) (lf 253979)) (node (lf 8707854107422429315212) (lf 90165859516452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577896691) (lf 1144024264971190339)) (node (node (lf 2751766537) (lf 666607517010395144) (lf 2751766537) (lf 2751766537)) (node (lf 9076798001593970114710) (lf 5906235448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371) (lf 7822239228152575868956))) (node (node (node (lf 11208302727) (lf 105564391079976) (lf 11208302727) (lf 11208302727)) (node (lf 1482909) (lf 1044912086343942156) (lf 1482909) (lf 1482909)) (lf 1876163) (lf 3178841)) (node (node (lf 3422740499) (lf 9371810776238875213870) (lf 3422740499) (lf 3422740499)) (node (lf 48933703852103) (lf 738672808166719510) (lf 48933703852103) (lf 48933703852103)) (lf 16040960235) (lf 1134992876326379548)) (node (node (lf 1843359) (lf 138551351017536) (lf 1843359) (lf 1843359)) (node (lf 6510223433) (lf 1098968476817162276) (lf 6510223433) (lf 6510223433)) (lf 1135041812513980628) (lf 14362001475)) (node (node (lf 127554691563656) (lf 882780299124572168) (lf 127554691563656) (lf 127554691563656)) (node (lf 1728715) (lf 9076689904751377694788) (lf 1728715) (lf 1728715)) (lf 3326217) (lf 8265060165114212745244)))) (node (node (node (node (lf 1204357) (lf 7084324430306089467934) (lf 1204357) (lf 1204357)) (node (lf 15973343374) (lf 639588118806249484) (lf 15973343374) (lf 15973343374)) (node (lf 16980353229) (lf 1062958370958999622) (lf 16980353229) (lf 16980353229)) (lf 3309861)) (node (node (lf 9597722763) (lf 9371729710346070769708) (lf 9597722763) (lf 9597722763)) (node (lf 581699) (lf 140747018469390) (lf 581699) (lf 581699)) (lf 16443580645) (lf 3211625)) (node (node (lf 117110136348821) (lf 7822284277342989189172) (lf 117110136348821) (lf 117110136348821)) (node (lf 127556839325892) (lf 891795195497594902) (lf 127556839325892) (lf 127556839325892)) (lf 1957999) (lf 918828887084392492)) (node (node (lf 8412490009117514285188) (lf 9372081013107238862932) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 134705007206597) (lf 891803991053746214) (lf 134705007206597) (lf 134705007206597)) (lf 1144050111280234678) (lf 7084306414808068325404))) (node (node (node (lf 2483134469) (lf 7822284265248361283614) (lf 2483134469) (lf 2483134469)) (node (lf 11363716797751741530132) (lf 738667310608580620) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2089183) (lf 134148203937872) (lf 2089183) (lf 2089183)) (lf 3506491)) (node (node (lf 918828891447050372) (lf 9298023798844391161900) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 125907840344261) (lf 747678907372978196) (lf 125907840344261) (lf 125907840344261)) (lf 7986798663) (lf 3211639)) (node (node (lf 12282224791) (lf 8265006136212335362102) (lf 12282224791) (lf 12282224791)) (node (lf 59928820162573) (lf 9076897045045469675542) (lf 59928820162573) (lf 59928820162573)) (lf 17248936173) (lf 963875879145463872)) (node (node (lf 1384489) (lf 630578720528236552) (lf 1384489) (lf 1384489)) (node (lf 103366625961301253300994070) (lf 107757508788280) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 115457101795695841518534718) (lf 7379481341585722294300))) (node (node (node (lf 1105927) (lf 7084333443002902364200) (lf 1105927) (lf 1105927)) (node (lf 35737953558581) (lf 1153029266142167052) (lf 35737953558581) (lf 35737953558581)) (node (lf 942181) (lf 9003074085033454960744) (lf 942181) (lf 942181)) (lf 3293511)) (node (node (lf 1006739465) (lf 139649520484396) (lf 1006739465) (lf 1006739465)) (node (lf 12027736550504384708614) (lf 1044916484390387732) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13282128667113555558440) (lf 3383707)) (node (node (lf 10537312397) (lf 7822338327135587500096) (lf 10537312397) (lf 10537312397)) (node (lf 16040845511) (lf 882795692287361060) (lf 16040845511) (lf 16040845511)) (lf 2007157) (lf 13690830915)) (node (node (lf 3825541129) (lf 738665111048454152) (lf 3825541129) (lf 3825541129)) (node (lf 12691792317210438565960) (lf 135247849717816) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3260675) (lf 7379562406379015110684))) (node (node (node (lf 13355835527) (lf 109962437656616) (lf 13355835527) (lf 13355835527)) (node (lf 2072733) (lf 666610813934665742) (lf 2072733) (lf 2072733)) (lf 1990891) (lf 3342681)) (node (node (lf 115458788458643) (lf 7822338317239982850094) (lf 115458788458643) (lf 115458788458643)) (node (lf 48933166964745) (lf 7231871356900223533078) (lf 48933166964745) (lf 48933166964745)) (lf 68726792478797) (lf 900806791725080606)) (node (node (lf 123158188507292) (lf 123158724870216) (lf 123158188507292) (lf 123158188507292)) (node (lf 14430150867) (lf 1062939679261392932) (lf 14430150867) (lf 14430150867)) (lf 1135041811574325428) (lf 15033172035)) (node (node (lf 7315234859) (lf 1153029265873731592) (lf 7315234859) (lf 7315234859)) (node (lf 6510321741) (lf 1062957271447371844) (lf 6510321741) (lf 6510321741)) (lf 3211543) (lf 8265096193911231774748)))) (node (node (node (node (lf 1204359) (lf 94568603549726) (lf 1204359) (lf 1204359)) (node (lf 385065) (lf 7231790286609372577804) (lf 385065) (lf 385065)) (node (lf 6510338135) (lf 140750776565830) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 1155085) (lf 7822230229749414133804) (lf 1155085) (lf 1155085)) (node (lf 1630403) (lf 6124994653782087483412) (lf 1630403) (lf 1630403)) (lf 15906676933) (lf 3342697)) (node (node (lf 47830836371475) (lf 109963242962996) (lf 47830836371475) (lf 47830836371475)) (node (lf 127556839309448) (lf 82469278318614) (lf 127556839309448) (lf 127556839309448)) (lf 1958123) (lf 1135001675037114412)) (node (node (lf 30239724216359) (lf 138553498501216) (lf 30239724216359) (lf 30239724216359)) (node (lf 990909030104334484) (lf 1044926379995037734) (lf 990909030104334484) (lf 990909030104334484)) (lf 1040507) (lf 9371702679952213475356))) (node (node (node (lf 78582687194285503361908741) (lf 112160789856286) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 134152566636692) (lf 9076545758776975998988) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332690018385) (lf 1099005860212703312) (lf 53332690018385) (lf 53332690018385)) (lf 3440961)) (node (node (lf 2080497675) (lf 9298059827641410191404) (lf 2080497675) (lf 2080497675)) (node (lf 125908377247941) (lf 891794094777892884) (lf 125908377247941) (lf 125908377247941)) (lf 16577798375) (lf 3309943)) (node (node (lf 118209782145171) (lf 9371864823832450269238) (lf 118209782145171) (lf 118209782145171)) (node (lf 112713566560397) (lf 747687703466000420) (lf 112713566560397) (lf 112713566560397)) (lf 140753462198504) (lf 13087801408)) (node (node (lf 57727112241189) (lf 1152998479547695112) (lf 57727112241189) (lf 57727112241189)) (node (lf 135804653068487) (lf 1107993268392067128) (lf 135804653068487) (lf 135804653068487)) (lf 140754603065566) (lf 9371729701549977747484))) (node (node (node (lf 4764803079) (lf 9371729708147047514152) (lf 4764803079) (lf 4764803079)) (node (lf 1405154423445291048) (lf 8707754992490189996044) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 843843) (lf 3457357)) (node (node (lf 5435940873) (lf 9371756733043346669614) (lf 5435940873) (lf 5435940873)) (node (lf 15503909063) (lf 1044916484390453268) (lf 15503909063) (lf 15503909063)) (lf 15638257833) (lf 711654507528044572)) (node (node (lf 10551960982613777399830) (lf 116561118134336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 122059348295822) (lf 891802891542118436) (lf 122059348295822) (lf 122059348295822)) (lf 68727329300533) (lf 963886874261880899)) (node (node (lf 128104447402149) (lf 747672310303211528) (lf 128104447402149) (lf 128104447402149)) (node (lf 1549291054346960968) (lf 135247849783352) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3416479) (lf 105563585773596))) (node (node (node (lf 1122313) (lf 116559507521576) (lf 1122313) (lf 1122313)) (node (lf 4362592287) (lf 882783596854050830) (lf 4362592287) (lf 4362592287)) (lf 1876069) (lf 3490139)) (node (node (lf 29139004465157) (lf 116559910174766) (lf 29139004465157) (lf 29139004465157)) (node (lf 44535120437257) (lf 882787994900561942) (lf 44535120437257) (lf 44535120437257)) (lf 13429720636300764741676) (lf 13087522846)) (node (node (lf 417827) (lf 116561923440716) (lf 417827) (lf 417827)) (node (lf 14430134419) (lf 1153049058962374692) (lf 14430134419) (lf 14430134419)) (lf 69826975031351) (lf 17046683715)) (node (node (lf 59926403915789) (lf 74772696924168) (lf 59926403915789) (lf 59926403915789)) (node (lf 8389369941) (lf 140750642348100) (lf 8389369941) (lf 8389369941)) (lf 3375389) (lf 117658213859356))))) (node (node (node (node (node (lf 548869) (lf 6420223629252828135454) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 1044909887320686600) (lf 1433647) (lf 1433647)) (node (lf 15101305045) (lf 1107993268392230980) (lf 15101305045) (lf 15101305045)) (lf 3359007)) (node (node (lf 11342520453) (lf 139649252048936) (lf 11342520453) (lf 11342520453)) (node (lf 8523341871) (lf 882783598196326414) (lf 8523341871) (lf 8523341871)) (lf 7852630117) (lf 3490145)) (node (node (lf 14295408787) (lf 138550143057966) (lf 14295408787) (lf 14295408787)) (node (lf 48933703852041) (lf 1098960780235571222) (lf 48933703852041) (lf 48933703852041)) (lf 15906676941) (lf 918841537642201128)) (node (node (lf 88255274378863047984037892) (lf 138552156323916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933972254741) (lf 1044926379994841126) (lf 48933972254741) (lf 48933972254741)) (lf 135805995245751) (lf 6641539521041959993372))) (node (node (node (lf 7158066364012550996100) (lf 6715425577628246376478) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 7305586270103599759372) (lf 3691421747) (lf 3691421747)) (node (lf 8523603999) (lf 140750776631366) (lf 8523603999) (lf 8523603999)) (lf 3178809)) (node (node (lf 42334217805837) (lf 100067101294636) (lf 42334217805837) (lf 42334217805837)) (node (lf 42336097181701) (lf 7231862348601457147924) (lf 42336097181701) (lf 42336097181701)) (lf 7449944167) (lf 3285391)) (node (node (lf 10256777044239291965458) (lf 117659824472116) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 13758980235) (lf 1062931982679998486) (lf 13758980235) (lf 13758980235)) (lf 17114718383) (lf 1008913530995081268)) (node (node (lf 88859811120685952352403462) (lf 108859906261062) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 65426915254355) (lf 1098969576328855590) (lf 65426915254355) (lf 65426915254355)) (lf 14020088513050675347548) (lf 7527046286976412385308))) (node (node (node (lf 10000375941) (lf 139648580960286) (lf 10000375941) (lf 10000375941)) (node (lf 65424767508503) (lf 1098955282677432332) (lf 65424767508503) (lf 65424767508503)) (node (lf 1585320401457315920) (lf 1062977062656868440) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195205)) (node (node (lf 10671480971) (lf 9371864818334892130348) (lf 10671480971) (lf 10671480971)) (node (lf 8412634141899923931268) (lf 7305793440084505690132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911015) (lf 3375485)) (node (node (lf 1220745) (lf 9371954895824997842998) (lf 1220745) (lf 1220745)) (node (lf 990904631520952460) (lf 882795691481956388) (lf 990904631520952460) (lf 990904631520952460)) (lf 1990771) (lf 13422362691)) (node (node (lf 57728185999399) (lf 639585919246123016) (lf 57728185999399) (lf 57728185999399)) (node (lf 1108007568553951382) (lf 1062958370958917688) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249050849) (lf 9371756723147742019612))) (node (node (node (lf 4765048839) (lf 7527136365566029725736) (lf 4765048839) (lf 4765048839)) (node (lf 1581213) (lf 1098955282677628940) (lf 1581213) (lf 1581213)) (lf 106994141370981130044981282) (lf 3359063)) (node (node (lf 663561) (lf 7822284274044454305838) (lf 663561) (lf 663561)) (node (lf 48933166964805) (lf 9003056024455457079316) (lf 48933166964805) (lf 48933166964805)) (lf 1925227) (lf 10469269532)) (node (node (lf 1302685) (lf 123158187999296) (lf 1302685) (lf 1302685)) (node (lf 53331750395977) (lf 1044925280483409956) (lf 53331750395977) (lf 53331750395977)) (lf 139104664461525) (lf 14228676692)) (node (node (lf 1044928033423917192) (lf 74772696727560) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1810635) (lf 8560181070686570725444) (lf 1810635) (lf 1810635)) (lf 3211529) (lf 9298059818845317169180)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9297915704756752678942) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 639588116658765836) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804045) (lf 9076843027138708570180) (lf 14832804045) (lf 14832804045)) (lf 3178789)) (node (node (lf 1138699) (lf 7527055302971760164908) (lf 1138699) (lf 1138699)) (node (lf 175926223028280) (lf 78071231807502) (lf 175926223028280) (lf 175926223028280)) (lf 7852564517) (lf 3228003)) (node (node (lf 12147925125) (lf 100067638165556) (lf 12147925125) (lf 12147925125)) (node (lf 110514274869385) (lf 882787996242837526) (lf 110514274869385) (lf 110514274869385)) (lf 15906480301) (lf 13087604776)) (node (node (lf 125905692598437) (lf 123159530176596) (lf 125905692598437) (lf 125905692598437)) (node (lf 102762974726248130400632852) (lf 882796792335859750) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 135805189939383) (lf 9297870667660967264284))) (node (node (node (lf 2483101701) (lf 9297969747952281223198) (lf 2483101701) (lf 2483101701)) (node (lf 64325255864357) (lf 7231862344203410636812) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827031) (lf 127550328864848) (lf 1827031) (lf 1827031)) (lf 3309881)) (node (node (lf 112711552966797) (lf 7822284272944942678060) (lf 112711552966797) (lf 112711552966797)) (node (lf 97926681115941660810297348) (lf 8560027921910960783380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986864231) (lf 3359091)) (node (node (lf 12282159251) (lf 9372080995515052818484) (lf 12282159251) (lf 12282159251)) (node (lf 1679437) (lf 140747555405846) (lf 1679437) (lf 1679437)) (lf 17114718439) (lf 12214362166)) (node (node (lf 8486285992611741450374) (lf 7231754255613330292744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 65426781003799) (lf 9076843010646034153510) (lf 65426781003799) (lf 65426781003799)) (lf 2089087) (lf 9371720694350722990108))) (node (node (node (lf 13221666949) (lf 8264916056523206393896) (lf 13221666949) (lf 13221666949)) (node (lf 12282282134) (lf 882782498684698636) (lf 12282282134) (lf 12282282134)) (node (lf 140752589668572) (lf 1099008059235991640) (lf 140752589668572) (lf 140752589668572)) (lf 3162439)) (node (node (lf 11745222791) (lf 117659287601196) (lf 11745222791) (lf 11745222791)) (node (lf 12027664485213765386246) (lf 8560181044298291658772) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1908841) (lf 3506557)) (node (node (lf 1286173) (lf 7822320312737077985344) (lf 1286173) (lf 1286173)) (node (lf 1062970472097415308) (lf 1044925280483213348) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16443662547) (lf 954875276826345539)) (node (node (lf 7046766629) (lf 6125057697579801018376) (lf 7046766629) (lf 7046766629)) (node (lf 53332287348821) (lf 127550328799288) (lf 53332287348821) (lf 53332287348821)) (lf 3187075) (lf 100066027552796))) (node (node (node (lf 13355786375) (lf 9298023796645367906344) (lf 13355786375) (lf 13355786375)) (node (lf 2072757) (lf 1062926485121859596) (lf 2072757) (lf 2072757)) (lf 1925351) (lf 3211609)) (node (node (lf 10134659219) (lf 7527172397661583638574) (lf 10134659219) (lf 10134659219)) (node (lf 57729796874311) (lf 8560027923010472411158) (lf 57729796874311) (lf 57729796874311)) (lf 15906726091) (lf 1144000075715338268)) (node (node (lf 1581213) (lf 139650862661696) (lf 1581213) (lf 1581213)) (node (lf 1513262256791060552) (lf 1107975676206120996) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1135041812513980596) (lf 14362894422)) (node (node (lf 3154485291) (lf 882780299661443080) (lf 3154485291) (lf 3154485291)) (node (lf 122060556353738) (lf 1153030369411907652) (lf 122060556353738) (lf 122060556353738)) (lf 3195157) (lf 112160655638556)))) (node (node (node (node (lf 1335429) (lf 7379472335485979164702) (lf 1335429) (lf 1335429)) (node (lf 130853629116558) (lf 8559928838321111941132) (lf 130853629116558) (lf 130853629116558)) (node (lf 14832738461) (lf 1071965570347958342) (lf 14832738461) (lf 14832738461)) (lf 3162407)) (node (node (lf 13624254603) (lf 6715425585324827770924) (lf 13624254603) (lf 13624254603)) (node (lf 614467) (lf 1044913185855569934) (lf 614467) (lf 614467)) (lf 15638241477) (lf 3228009)) (node (node (lf 7822230220957683957892) (lf 105565196386356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 110514207752328) (lf 8560181045397803286550) (lf 110514207752328) (lf 110514207752328)) (lf 69826438324271) (lf 1008900885470511148)) (node (node (lf 8412526037914533249156) (lf 123159664394326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121510330671253) (lf 891803991590617126) (lf 121510330671253) (lf 121510330671253)) (lf 1112522164304265398) (lf 7822176177757792567324))) (node (node (node (lf 2483200005) (lf 105563719991326) (lf 2483200005) (lf 2483200005)) (node (lf 12148056213) (lf 1153011673955860492) (lf 12148056213) (lf 12148056213)) (node (lf 1826975) (lf 135247849783376) (lf 1826975) (lf 1826975)) (lf 3350935)) (node (node (lf 918828892453707914) (lf 9371810775139363586092) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 125908377215173) (lf 747678907909849108) (lf 125908377215173) (lf 125908377215173)) (lf 7986798631) (lf 3228023)) (node (node (lf 14429708439) (lf 105565330604086) (lf 14429708439) (lf 14429708439)) (node (lf 59928551661581) (lf 747687701855387684) (lf 59928551661581) (lf 59928551661581)) (lf 17248936169) (lf 12885426211)) (node (node (lf 2751782949) (lf 8559919828922833928200) (lf 2751782949) (lf 2751782949)) (node (lf 135804116164807) (lf 107758045659192) (lf 135804116164807) (lf 135804116164807)) (lf 141304358953199) (lf 7822203199355556839452))) (node (node (node (lf 1006706695) (lf 7527055300772736909352) (lf 1006706695) (lf 1006706695)) (node (lf 35737953558569) (lf 891789697402585100) (lf 35737953558569) (lf 35737953558569)) (node (lf 827459) (lf 9076897090125446414440) (lf 827459) (lf 827459)) (lf 3342663)) (node (node (lf 122893) (lf 9372080991117006307372) (lf 122893) (lf 122893)) (node (lf 14430052551) (lf 1062930883168305172) (lf 14430052551) (lf 14430052551)) (lf 1621353597059530792) (lf 3408255)) (node (node (lf 1286285) (lf 8265060184905422045248) (lf 1286285) (lf 1286285)) (node (lf 14966907023) (lf 882795692824231972) (lf 14966907023) (lf 14966907023)) (lf 68727329415253) (lf 13691805772)) (node (node (lf 7046897705) (lf 9002749773083725561864) (lf 7046897705) (lf 7046897705)) (node (lf 1549291054346977364) (lf 127550328864824) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3285391) (lf 7527136358968959959068))) (node (node (node (lf 11208417415) (lf 7822338313941447966760) (lf 11208417415) (lf 11208417415)) (node (lf 1135012671294636188) (lf 666610815545278478) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 1990851) (lf 3359067)) (node (node (lf 1220629) (lf 112161863598126) (lf 1220629) (lf 1220629)) (node (lf 57729259986953) (lf 747680007421476886) (lf 57729259986953) (lf 57729259986953)) (lf 68726792478765) (lf 918821190502998046)) (node (node (lf 303139) (lf 138551887888456) (lf 303139) (lf 303139)) (node (lf 16309199059) (lf 1098968476817227812) (lf 16309199059) (lf 16309199059)) (lf 2023543) (lf 15033983072)) (node (node (lf 3020201997) (lf 891787498379329544) (lf 3020201997) (lf 3020201997)) (node (lf 8389402717) (lf 1071964470836330564) (lf 8389402717) (lf 8389402717)) (lf 3277079) (lf 116558702215196)))) (node (node (node (node (lf 1597575) (lf 9297933719155262193694) (lf 1597575) (lf 1597575)) (node (lf 532527) (lf 666609716033650700) (lf 532527) (lf 532527)) (node (lf 8523620447) (lf 1044943972181147718) (lf 8523620447) (lf 8523620447)) (lf 3326247)) (node (node (lf 1946263563) (lf 98967589650476) (lf 1946263563) (lf 1946263563)) (node (lf 1663171) (lf 675621311724306452) (lf 1663171) (lf 1663171)) (lf 15906676901) (lf 3195245)) (node (node (lf 30238650327047) (lf 7822338320538517733428) (lf 30238650327047) (lf 30238650327047)) (node (lf 1663051) (lf 1044917583902015510) (lf 1663051) (lf 1663051)) (lf 16040943791) (lf 954858784151683107)) (node (node (lf 88858040197222780681601030) (lf 139653010145376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1098999269653364884) (lf 1062940778772955174) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1007731) (lf 6420241642551826022428))) (node (node (node (lf 9463472261) (lf 116558836432926) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 882782497342423052) (lf 1499191) (lf 1499191)) (node (lf 12986944728738600517712) (lf 1108013059601662032) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506497)) (node (node (lf 2080497671) (lf 9371846803936382615596) (lf 2080497671) (lf 2080497671)) (node (lf 117111747289221) (lf 81369229623316) (lf 117111747289221) (lf 117111747289221)) (lf 15638257863) (lf 3342711)) (node (node (lf 118209782210711) (lf 116560447045686) (lf 118209782210711) (lf 118209782210711)) (node (lf 130306960629957) (lf 747687704002871332) (lf 130306960629957) (lf 130306960629957)) (lf 15973843176) (lf 1135012667535679552)) (node (node (lf 3825541159) (lf 5460875831733246869512) (lf 3825541159) (lf 3825541159)) (node (lf 122609976533143) (lf 140750642249784) (lf 122609976533143) (lf 122609976533143)) (lf 140204243271902) (lf 7527082315773431414812))) (node (node (node (lf 1543626759) (lf 98967321215016) (lf 1543626759) (lf 1543626759)) (node (lf 1405158271937331240) (lf 9076689873965052117004) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 843811) (lf 3178833)) (node (node (lf 663567) (lf 7527091332868290822190) (lf 663567) (lf 663567)) (node (lf 14430036103) (lf 1062930883168370708) (lf 14430036103) (lf 14430036103)) (lf 15638241481) (lf 756694358065217564)) (node (node (lf 10551960982613777399822) (lf 9298113881832055013440) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130855441318030) (lf 891802892078989348) (lf 130855441318030) (lf 130855441318030)) (lf 68727329169461) (lf 963886881576763476)) (node (node (lf 128104447402121) (lf 8560036922513145774088) (lf 128104447402121) (lf 128104447402121)) (node (lf 778333) (lf 1108013059601662008) (lf 778333) (lf 778333)) (lf 3514795) (lf 9298023790048298139676))) (node (node (node (lf 4899282953) (lf 9298113868637915480104) (lf 4899282953) (lf 4899282953)) (node (lf 8523358271) (lf 78070694739982) (lf 8523358271) (lf 8523358271)) (lf 7315726437) (lf 3539291)) (node (node (lf 46732801187861) (lf 9298113871936450363438) (lf 46732801187861) (lf 46732801187861)) (node (lf 57730333745221) (lf 891795194289520662) (lf 57730333745221) (lf 57730333745221)) (lf 15906726093) (lf 1144001175226966046)) (node (node (lf 1351843) (lf 9298113888429124780108) (lf 1351843) (lf 1351843)) (node (lf 16309182611) (lf 882796790993584166) (lf 16309182611) (lf 16309182611)) (lf 13798732086116386258998) (lf 17047249022)) (node (node (lf 11611185293) (lf 1044909887320621064) (lf 11611185293) (lf 11611185293)) (node (lf 6241820701) (lf 1044942872669519940) (lf 6241820701) (lf 6241820701)) (lf 3391773) (lf 123155772080156))))) (node (node (node (node (node (lf 155655) (lf 6641584558137745408030) (lf 155655) (lf 155655)) (node (lf 3154436111) (lf 1098953083654438920) (lf 3154436111) (lf 3154436111)) (node (lf 15101305037) (lf 140750642413636) (lf 15101305037) (lf 15101305037)) (lf 3408159)) (node (node (lf 13490004101) (lf 6715398563727063498796) (lf 13490004101) (lf 13490004101)) (node (lf 8523341855) (lf 891790796914212878) (lf 8523341855) (lf 8523341855)) (lf 7315693637) (lf 3514795)) (node (node (lf 99516339626131) (lf 139649654702126) (lf 99516339626131) (lf 99516339626131)) (node (lf 57729796874249) (lf 1107967979624529942) (lf 57729796874249) (lf 57729796874249)) (lf 15906676909) (lf 1008898686447255592)) (node (node (lf 88255274414891845003001860) (lf 139651667968076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 64327403610133) (lf 140748628885542) (lf 64327403610133) (lf 64327403610133)) (lf 140204310323415) (lf 6715326497336932417564))) (node (node (node (lf 1089541) (lf 7084360459103108497438) (lf 1089541) (lf 1089541)) (node (lf 1482805) (lf 675616915288408076) (lf 1482805) (lf 1482805)) (node (lf 15101321431) (lf 9003056051943247773766) (lf 15101321431) (lf 15101321431)) (lf 3211577)) (node (node (lf 112710479093899) (lf 9297978762848117375020) (lf 112710479093899) (lf 112710479093899)) (node (lf 55530505150469) (lf 7305649324896429572116) (lf 55530505150469) (lf 55530505150469)) (lf 7986815079) (lf 3309935)) (node (node (lf 10256777044238822162438) (lf 123157382692916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1925323) (lf 1071939182068957206) (lf 1925323) (lf 1925323)) (lf 1958063) (lf 12080021539)) (node (node (lf 100617059377319) (lf 5239505895649074839560) (lf 100617059377319) (lf 100617059377319)) (node (lf 65426915254343) (lf 1107976775717814310) (lf 65426915254343) (lf 65426915254343)) (lf 141304224719085) (lf 7822194192156302082076))) (node (node (node (lf 11074117765) (lf 6420241649148895789096) (lf 11074117765) (lf 11074117765)) (node (lf 65424633159703) (lf 1107962482066391052) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401323098192) (lf 1099005860212703320) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260741)) (node (node (lf 11745222795) (lf 116559775957036) (lf 11745222795) (lf 11745222795)) (node (lf 8412670170696942895236) (lf 882786896194338836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781959) (lf 3391869)) (node (node (lf 10067542152) (lf 138550679928886) (lf 10067542152) (lf 10067542152)) (node (lf 1062962225558880396) (lf 891802890870915108) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986913395) (lf 13423370312)) (node (node (lf 57727112241161) (lf 639585919782993928) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108003719927611542) (lf 1098987168514752568) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17248821441) (lf 7084369465202851627036))) (node (node (node (lf 9597689991) (lf 7822284270745919422504) (lf 9597689991) (lf 9597689991)) (node (lf 2072769) (lf 1107962482066587660) (lf 2072769) (lf 2072769)) (lf 1892581) (lf 3408215)) (node (node (lf 1204243) (lf 105564793733166) (lf 1204243) (lf 1204243)) (node (lf 57729259987013) (lf 7231862349700968775702) (lf 57729259987013) (lf 57729259987013)) (lf 7449976939) (lf 10469531676)) (node (node (lf 15100797085) (lf 9298167925027583557696) (lf 15100797085) (lf 15100797085)) (node (lf 5436448841) (lf 1062939679261327396) (lf 5436448841) (lf 5436448841)) (lf 139104664330421) (lf 1135023662652096579)) (node (node (lf 1044928033423917192) (lf 1044909887320424456) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1827027) (lf 8781541999571487998020) (lf 1827027) (lf 1827027)) (lf 3260681) (lf 9371846795140289593372)))) (node (node (node (node (lf 1106053) (lf 6420241643651337650206) (lf 1106053) (lf 1106053)) (node (lf 11745411214) (lf 7231763265011608305676) (lf 11745411214) (lf 11745411214)) (node (lf 16980353237) (lf 108857557385286) (lf 16980353237) (lf 16980353237)) (lf 3195173)) (node (node (lf 1006739467) (lf 7822203208151649861676) (lf 1006739467) (lf 1006739467)) (node (lf 2105537) (lf 1044913185855504398) (lf 2105537) (lf 2105537)) (lf 6778560549) (lf 3309923)) (node (node (lf 14295408773) (lf 7379562419573154644020) (lf 14295408773) (lf 14295408773)) (node (lf 128106595147913) (lf 9076680872263355498518) (lf 128106595147913) (lf 128106595147913)) (lf 130307497500845) (lf 1134999476013858856)) (node (node (lf 99517145063557) (lf 138552693194836) (lf 99517145063557) (lf 99517145063557)) (node (lf 134704470319301) (lf 8560172046994641551398) (lf 134704470319301) (lf 134704470319301)) (lf 1144050111280365782) (lf 9371657643955939688476))) (node (node (node (lf 4630585349) (lf 9371756724247253647390) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864341) (lf 7305649320498383061004) (lf 64325255864341) (lf 64325255864341)) (node (lf 17114587351) (lf 129749620555856) (lf 17114587351) (lf 17114587351)) (lf 3359035)) (node (node (lf 774704907278172292) (lf 8265006130714777223212) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97926681115943859833552900) (lf 7231871355800711905300) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449927751) (lf 3195253)) (node (node (lf 14429642899) (lf 7527136373262611120182) (lf 14429642899) (lf 14429642899)) (node (lf 59928820162629) (lf 9003056025554968707094) (lf 59928820162629) (lf 59928820162629)) (lf 17114718383) (lf 918839882200670272)) (node (node (lf 8486322021408760414342) (lf 7305541231908302716936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 65426780905495) (lf 1153049059096592422) (lf 65426780905495) (lf 65426780905495)) (lf 14093884496544902398014) (lf 6641611578635998052380))) (node (node (node (lf 13221798021) (lf 94569274638376) (lf 13221798021) (lf 13221798021)) (node (lf 16510279830) (lf 8560172032700990390284) (lf 16510279830) (lf 16510279830)) (node (lf 843877) (lf 1108019656671527000) (lf 843877) (lf 843877)) (lf 3211591)) (node (node (lf 11745353871) (lf 123156845821996) (lf 11745353871) (lf 11745353871)) (node (lf 12027736542807803314182) (lf 9002902902068126203924) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1621353597059760200) (lf 3539325)) (node (node (lf 1279072873654468628) (lf 109964048269376) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 16040681671) (lf 140748494667812) (lf 16040681671) (lf 16040681671)) (lf 16577880275) (lf 954875284275494988)) (node (node (lf 57728185999397) (lf 738665109437841416) (lf 57728185999397) (lf 57728185999397)) (node (lf 53332287348809) (lf 129749620490296) (lf 53332287348809) (lf 53332287348809)) (lf 3195139) (lf 9297978754052024352796))) (node (node (node (lf 10134610055) (lf 9371810772940340330536) (lf 10134610055) (lf 10134610055)) (node (lf 1417373) (lf 1107962482066653196) (lf 1417373) (lf 1417373)) (lf 1990887) (lf 3277145)) (node (node (lf 14161191059) (lf 7822320302841473335342) (lf 14161191059) (lf 14161191059)) (node (lf 44535120453641) (lf 9002749780780306956310) (lf 44535120453641) (lf 44535120453641)) (lf 130857723322570) (lf 756694358199435294)) (node (node (lf 1843357) (lf 9372081002112122585152) (lf 1843357) (lf 1843357)) (node (lf 1728595) (lf 140748494864420) (lf 1728595) (lf 1728595)) (lf 1135041812513849524) (lf 1135024762163740739)) (node (node (lf 90068884478223274941366282) (lf 8560172030501967134728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810525) (lf 107758045757508) (lf 1810525) (lf 1810525)) (lf 3277077) (lf 9298077833243826683932)))) (node (node (node (node (lf 1597573) (lf 7527046288075924013086) (lf 1597573) (lf 1597573)) (node (lf 4362461229) (lf 1152999579327774732) (lf 4362461229) (lf 4362461229)) (node (lf 9298167940976408625308) (lf 1098987168514834502) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3211559)) (node (node (lf 13624270987) (lf 7084360466799689891884) (lf 13624270987) (lf 13624270987)) (node (lf 680003) (lf 1107963581578280974) (lf 680003) (lf 680003)) (lf 15638241445) (lf 3260777)) (node (node (lf 1237015) (lf 9298023803242437673012) (lf 1237015) (lf 1237015)) (node (lf 1044945627757707400) (lf 8707754997987748134934) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1648378493627318318) (lf 11544059948)) (node (node (lf 8412526040113556504708) (lf 138552827412566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 134704470204565) (lf 8560181054193896308774) (lf 134704470204565) (lf 134704470204565)) (lf 1144050110474928310) (lf 92369446043676))) (node (node (node (lf 4630683653) (lf 9371810767442782191646) (lf 4630683653) (lf 4630683653)) (node (lf 16443154597) (lf 7231871351402665394188) (lf 16443154597) (lf 16443154597)) (node (lf 17114587295) (lf 17180590160) (lf 17114587295) (lf 17114587295)) (lf 3375425)) (node (node (lf 918828892453707908) (lf 7527172396562072010796) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 117111478853765) (lf 8560036929110215540756) (lf 117111478853765) (lf 117111478853765)) (lf 6912794663) (lf 3252619)) (node (node (lf 14429642887) (lf 109963377180726) (lf 14429642887) (lf 14429642887)) (node (lf 100344237589254090412032012) (lf 7231871364596804927524) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17248919785) (lf 12886237248)) (node (node (lf 31338833174565) (lf 9002641686692668473352) (lf 31338833174565) (lf 31338833174565)) (node (lf 118211661586583) (lf 1062957271447273528) (lf 118211661586583) (lf 118211661586583)) (lf 1153061708850118878) (lf 95667980976156))) (node (node (node (lf 1543577607) (lf 7822203205952626606120) (lf 1543577607) (lf 1543577607)) (node (lf 35737953542185) (lf 891789697939456012) (lf 35737953542185) (lf 35737953542185)) (node (lf 827427) (lf 1153055660595642472) (lf 827427) (lf 827427)) (lf 3244363)) (node (node (lf 5435940877) (lf 7822230230848925761582) (lf 5435940877) (lf 5435940877)) (node (lf 15503794375) (lf 1098959680724140052) (lf 15503794375) (lf 15503794375)) (lf 1621353596925313064) (lf 3506559)) (node (node (lf 1302559) (lf 112163071557696) (lf 1302559) (lf 1302559)) (node (lf 16040648847) (lf 8560172045895129923620) (lf 16040648847) (lf 16040648847)) (lf 68727329415221) (lf 1135019264605519939)) (node (node (lf 7046766601) (lf 747672308692598792) (lf 7046766601) (lf 7046766601)) (node (lf 1549287205854937160) (lf 129749620555832) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3326211) (lf 7822284264148849655836))) (node (node (node (lf 13355901063) (lf 112161460944936) (lf 13355901063) (lf 13355901063)) (node (lf 4362592311) (lf 7231862345302922264590) (lf 4362592311) (lf 4362592311)) (lf 1990819) (lf 3391835)) (node (node (lf 29139004465171) (lf 9298077843139431333934) (lf 29139004465171) (lf 29139004465171)) (node (lf 48933703852101) (lf 8560036930209727168534) (lf 48933703852101) (lf 48933703852101)) (lf 68726792429645) (lf 954870333990141982)) (node (node (lf 319523) (lf 139651399532616) (lf 319523) (lf 319523)) (node (lf 14295916691) (lf 1107975676206186532) (lf 14295916691) (lf 14295916691)) (lf 69826975260759) (lf 16912449603)) (node (node (lf 7315234853) (lf 891787498916200456) (lf 7315234853) (lf 7315234853)) (node (lf 6510321693) (lf 1098986069003206724) (lf 6510321693) (lf 6510321693)) (lf 3293463) (lf 9298113862040845713436)))) (node (node (node (node (lf 1204363) (lf 9371720695450234617886) (lf 1204363) (lf 1204363)) (node (lf 368681) (lf 666609716570521612) (lf 368681) (lf 368681)) (node (lf 6510338079) (lf 1071965570348023878) (lf 6510338079) (lf 6510338079)) (lf 3195179)) (node (node (lf 3020136461) (lf 9371756731943835041836) (lf 3020136461) (lf 3020136461)) (node (lf 1728707) (lf 7231799298206673846292) (lf 1728707) (lf 1728707)) (lf 16443547845) (lf 3162479)) (node (node (lf 47830836371463) (lf 112162266251316) (lf 47830836371463) (lf 47830836371463)) (node (lf 12175328511995280900106) (lf 1107967979624726550) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 1958119) (lf 11678277678)) (node (node (lf 88859811120685952419553314) (lf 139654889193596) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1098995421161226388) (lf 1107976775717748774) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2072701) (lf 6641602571436743295004))) (node (node (node (lf 10000343173) (lf 117658348077086) (lf 10000343173) (lf 10000343173)) (node (lf 65425170178103) (lf 76971183112204) (lf 65425170178103) (lf 65425170178103)) (node (lf 12986944728738600517712) (lf 1099008059235991632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522881)) (node (node (lf 3154370575) (lf 7822338316140471222316) (lf 3154370575) (lf 3154370575)) (node (lf 125907840311429) (lf 81369766494228) (lf 125907840311429) (lf 125907840311429)) (lf 15638257831) (lf 3449251)) (node (node (lf 7896026205551422750854) (lf 9298113876334496874550) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 121509793800333) (lf 8560036937906308562980) (lf 121509793800333) (lf 121509793800333)) (lf 17181819116) (lf 1144019866924638272)) (node (node (lf 2751782921) (lf 639585917635510280) (lf 2751782921) (lf 2751782921)) (node (lf 135804116066455) (lf 108857020432440) (lf 135804116066455) (lf 135804116066455)) (lf 17249067261) (lf 7822230220953321111580))) (node (node (node (lf 2617368583) (lf 7527091329569755938856) (lf 2617368583) (lf 2617368583)) (node (lf 11585104751532353863706) (lf 76971720179724) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 942187) (lf 3244369)) (node (node (lf 106505) (lf 100067235512366) (lf 106505) (lf 106505)) (node (lf 8486466154191170060422) (lf 1071938082557329428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638241449) (lf 864776894858919964)) (node (node (lf 10671546511) (lf 9371900858127027437632) (lf 10671546511) (lf 10671546511)) (node (lf 130856783528078) (lf 8707755005684329529380) (lf 130856783528078) (lf 130856783528078)) (lf 13724904574675183108148) (lf 1008922877850550356)) (node (node (lf 128104447385737) (lf 9002758780282980319240) (lf 128104447385737) (lf 128104447385737)) (node (lf 104576584825608356753915930) (lf 140753058463800) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3547567) (lf 9371810766343270563868))) (node (node (node (lf 9740205152082650513412) (lf 117659019165736) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228309023) (lf 78071231610894) (lf 4228309023) (lf 4228309023)) (lf 7852597349) (lf 3318163)) (node (node (lf 10182981046450943836164) (lf 9371900848231422787630) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 48933166948361) (lf 82468741251094) (lf 48933166948361) (lf 48933166948361)) (lf 15906726061) (lf 774711505823563816)) (node (node (lf 1368227) (lf 9371900864724097204300) (lf 1368227) (lf 1368227)) (node (lf 8929188018558074372242) (lf 891803990382542886) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13798700558169410289718) (lf 1144052852273938499)) (node (node (lf 15906218149) (lf 1098953083654373384) (lf 15906218149) (lf 15906218149)) (node (lf 8389369933) (lf 1062957271447437380) (lf 8389369933) (lf 8389369933)) (lf 3473693) (lf 138548935098396))))))
set_option maxRecDepth 524288 in
private def p21457 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ec06c80df14f228c46ba8b53005e0aac32486450cfe1b0c35385e500fe015c574824b077e06c41ab8593040a2da42d684e70a310aae017829101be28c415582ad065a0e146968aa89aeb12541858d6e9ae705fc5b384bb0526016c6b981ad035e08f41258ae91aea01fc0018b630752049c2fa86a50ca20b4425780d916d2083453c4d75840a17ac31a86a901b229e41068b6909ce12bc28b4d2d808a03646968a789ae7016c14980d901be29e4518809316c6137c2708d6f16a600bc03f85e50d86191415582ad065a0e145548d7182a601140584d6f812605fc14c8049058a0b1c012833f06760ddc1f6842d02c2342c21981a70b2535b65a98d5b890e35745b34d4f9a9e2daa2d4c54b053205fc69c83270a360fb429f83930b51353e2a58455089e17ac2f486350cfe195430d82d11a9e0e8c1d48d5b167535ae361868b08c935a60bf81ae9acf12f41858d65892a138a6b1c1d3169135865b4835714f1340625a8d009abf152c2d3856a9abb14dc5b74d5b8b2a092c5744d598bd219fc30d805902ee2dbc29a8b69096234fa6abc3bf15d135560bb81a3096214d45b4458198e6181a2bec58108b215f22d4c5a90ad5354e0bb84b70345354610381a09a9f0a4c0bb84b703460b4411e83a30b2935362f586350caa33fa692c29309660e9c168402d805a1872670c241045e33846924d4b895609046928cf31a89352636085e300fd351e33f861a9a8b11f42694d438d52145a6a0c02b02822aa269fc209034134f6239856a9a77036453c8d05041a343419d835904c610a40b942cd852619441664d378272274c1db83bd1a6e2d9418482d5126d33be14d830d19dd34de49e829b0616334449b832107a20fb420389428793089c2b843c7878e0f9c1e44cd5883a09f466946af86e60f12295cb63053601b404484cb05be0e8c0bf81b3099a34dc1eb866d0cde19ac36186a50d821abc34b85f1199e2da41ab852b14f205145548cd515d201740748127048a2db469c8b6b08fe08bc2af845909a534e62a5849f08f134de044808505360e04163849f16d60e1c69ac145155134ce1c282ac9a6334a4695cd2b024d34be697830916c531a614c8c689a5f1ac42f884a71a5e15fc22984d30d3219fc2f48057024e000c03f4d2f87562d8a696c1531a0900b631a869b09a100a601680291461048e14982d1024634ae68c86509a5312cc1d782d09a4f131c03682de890705d42414d2582ee3472691c177048607140d18cf309a934860bb81c31a3f068467bccf700fd347625580610345346e0bb80e90482068c09386191a331a942fa4d17885a0b541e04c8980f2322268ac13508620f12689c4330a4616da2b9c32106b515be2b984690add025e1b08359012e0342688c4a3032d343e1c883ec9a1b024c05741858a9615b2089c54b093e15b2083c2990946065c0838113004a029c164403382ea00cc0fd81849a0f152c6834d0b812603422cbc0930165164e2c9846f0b2d34260bf84c903611afe14c8405080e0b22311c6bf0c45341e26085b50b21341604980b09a071b0c3574d018486068a67fc4b719fb0a4c1674cfb809a0e7267cc17f098a11e267bc63f0bc533d6214835a9373038c07289b899e718fc348465d99d21972678c6c10bc50e2e1c586cb0cc71afc3314cef80860b1a363c4790a9e0fb2309c1750c2606222edc6c70bb633b6341844099d70a441554ce98d821932673c175030933962a683ec890708ac2418035030d338e24082fd09a5338612d86150d82189266fc1350862058a05bc4370b7502d605a8011016d337620682b106891596217858b0b7115862b2856108f1336e27c85a299b31a14343863c99af05242208387029d174602682c28b9f00342e885ce99ab050c0f54cd3888616c4641c6d10d01002600480011905334624a82c0999f129426a4ccd871e0e4c1f64ccb887205ca2eac4bf035d1736312862b0b9a175435886970afe114c2694cc9881a0d22663c60f0c4d316e62d87ed198b028c3d44cc38d4a18aa660c29902fa013c0124cbf86e60fb265ec2c5058e32ee20683ec99731b0c2f64cb78d821a7a65ac26102e532ce251804f058932161c2800700023212658c66d0c1f1b0c3074c8587ae321433686c3014217b407f4c8387ae320c1564caf8d2e32b6352866e995708bc4904ca9880e327e19083448c0b327c3024ca78a26084a2f0c6050bc232963408442994713240d74ca182fe06c264fc6d30d013276082810f0049326e0678212993310341cd4c979902110a64ac433192714bc2dd4c9182fe132c0d84c8f8d4a17ba646c54b0ad5322e36186449913132c0d746658da61992643cc730d05320663186828f1f320441b816d0f1d32060b48c808c27192433f8612990b002400082a907ae320e32286c30cd932060b287de98ff191436186928c43188435f86ca98fb119c2c84c7b8bba1b3263cc4c10b2131de19283ec98d716646354c6d98da0a3263ac63918e71b242fe4c71853a0a7c1f64c6f8292100c0a74c6d98c618e2635c4030b4131a624f82c68c7f1b0430a45df8bbe18fa633c0ed004931961b9839c98c71b243634c618da6181262fc6d70c131a1c30446d18da61b4262ec6d10da618da2eec5dd0c01316e04f80a1118531660a483f7029d111e0a5841f04f6056a222c32306850f7622383dd0889) (ReplayFast.packedGroup 6 0xb1c1ca8cbe8b53274c2f28351096515365b18b650bca274c00482ff16a60b8425e829b05be10b42a683c507da0e4c69b454d892a0f8c1b9854d0ad60b1c66880490a120d22029cb650bca00245b182ff16a6125417084bd053601e416f842d076a16a4029835f07ca0c841628cfb19a1014e2f28b6500120bfc5a9849505c201e40298d668b5312540bf85a91a7213b427e83ed072633422fcc4ad0bf1191e29a85370c8d1a76361869c86c30c841f6435d86ba0fa41b046a38d6e1a8a2f2cb5b00122d8c5a486b316760bcc4e985e5037a12dc03283a919ef346c69a4cbd8a2e187431a86a88d672d8c0048b6505e60b944e9845116a518be369862f04bd17e6273857f0d661af436186350d1617e4232800b024d179e2fa86a50bcd014e06f8d6f14610026004805300e629e403680d913a5014e0298008990b03a41c280370201191e5b484e716cd17560bb81bf1aa1070e214844c80a72d6c0e1806b00d2014c59d84b716922ba41498646891708bc1c481008387274c5ad8053091601d459d81411692070c554802b19fd122e4e98b4916b6014c5748b63075217542458b3a8bab0a4c2ea448b8916274a2fec3af048a34c22eac1c3096e17f41d0448b80e212ca1d0c2411aa500265b2800913a6122c0a184bd05360c3c16f83a315d22d8c2ea8b4901160e84021803f007a2d4c5548a310522321467b45d595d22d8c25e829b061e0b7c042814503ba2cec0308b49048606cc21683a3061e0a6c55485d51a3e346c2498b6d089e116c25883b501fe2da45a9834f1979347e0d981dd1676018425a8d1a9a032d8c5a98aa9070a2d245b5823b073e32aa1d0c23d04820e8267bcd5b01fd17565548b490baa2daa322c17f191117b630e8b690c6a12c41048d428bab08ec2f643a1967605fc2ea439f873e0f8c1d04453870a00dc1eb866d0ce21b0c33f86450d760ab4229857e98cf17e431a867289172d94004848b13a5192614c82c68bfb351c168448b96b617f423d848b0c920c446b646499692138c25f86491675122e24585e48bfb17f42f249a187d60fa41e04649837a21ca2fecb4916b60a4c03185fd167612dc323c24116c60ea416886530cfe186c0de8d528bfb2d6c2458063052605fc25f8451035e2d4c11e85fd16c5122e0318b49052606cc0ee8b3b02ee12dc120848b034517f61d480ff1a6917b6117891a8bcb050c57445018926138a245c61d0c6a195416883a916c5114625f81dd0622359207fc037070a03a415681270c8601ee36085f080132d945a481d3047e002403d80ff00b2015459d8a7902fe024c1aa83511a5235b2155c2d5027d03fe004807b01fe2ba4155844f08a201fc2f586350d52036453c815f1a160d5c102851716d103fe004807b16c60aac229844f00ae01fc2f285eb0bd21b0c31a867f0c8a17b435e861b08aa2cec07f8b6d0756115e122857e88ab115c22782a98482068a07fc0d914f201ec15584bd0536002423d845502fe35d45a9848709162d9c5b5854b08f217f4554838501d20aa407f8101065a053411380b50a0215b22fec0d914f201140a98d2d0a063432091c3eb0781039e14c80491b0101ee6b18b4900122d6c06c8a7901be28c45b1809300b611ec229844f00f6191c5b684bb1af22cec0bf85fd035a06bc271824b062a2ba40aa829900920ea469d802502ae039c091464780b634941d386530c9a19fc36086bb0bc615fc03f82451af917f625f8b6300b611ec2708d6f16a600bc2458d4f00fd17be190835e8a3305dc68042ab9aee00a2121c2430482355c5b6423f81be28c20b0c0e9024d00266b189a10a322db40b08b5b053633dc02c805700aa037c59d8ae914f228c40bf809316922d8c0af8d0b041a0d441aa85bd1a522d4c15586490c8a191c33f86c30d4a18b433685ef00122aa40228c668013001c0008385001203fc1ed814d08720fdc0b98151051217f412e86c9047e15ec3038159108933de28c8b6d1ae62cec68f802919ee12d40bb81a304862d2268fc4b302c22d6c6bb851916da35cc59d84b502ee360c574815f1a16081468f4d839aee12d40bb824719ee068a6b9c16116b6037c5188d731aef12f414d8027005e00ac5a98aa9092a0c2c16282c7067e0cec16f83911af535ce259816116b6037c518817f01260d441aa8d2916a601fc2f286c31aee2d8a694c29b092a012418582c5058e0cfc012837707d912ce06c8a7882c3016c28c8b6d02c22cec6948ae91a8212ca694c293048e34a46a98d479a8e194a259c51916da016c6b984b282c314645b6817f00b60b2c06c80df14f228c404984b30c9a1b042f18d83004e00bc0158b5315520a646968153004a0cfc19d80ef07da058469d8d0a9b07016c03f44b3896633f26c0c341058935d66ba8d669aff037c518802f00562d4c5548d5d868234b228ccd5d0a31353619f833b07d914666a68b5b053612ec06c80df14f228c428c802f00562d4c554830b1a5a0b7c19f833b06aa35661da83ec8a33146459d80591ab201fa6a6c519167601645b18d4d169201646bf4d7b885a0fb26bccd7b1af135fe03f8d7b800635ec6becd4115d135ee02c82410752049c166c5f50d4a0b326bcc05919ff33fc6b9cd490c9914665b384bb02fe35cc5ad8b630a3206bc6b3824b16a62ba4017805700fe17943618d778c8a0aaa28ccb6302fe)) (q (ReplayFast.packedGroup 6 0x187431a86730d36338c2698b5308f60c34677838107ae09761d183ab1a4e2db2100c145005101565a48055035e132c014806d05360b7c1d1800903aa2ba4439820116da129c12285cd126e09740d38453843a23c2100c00916c600a40ea8873035e132c036829b05be0e8c2668201192214ac5a9852716d2333c34b85410a7a1a943378518840321cc0d388f1043a08644a78263117101565a481af16c600a4044830d16a603fc5b4817f035e00a45a98291191208f40048b6315d201545b684a70756114c69a40ff8012075401484a5040234d202ac00916c62ba40d7817f191208f45a9848116de0a4401481451552340407f854b074601522a2c5270a8114661eb8381070600bc5b540e78936039a260c60104be1a1c31944b38c6a187202bc1c500ad06be0148145035d0b1e1928348855b0c841a44055898201520d7caa900122d6c2548b4916c606bc59d81c50a3212ca0d7cb5b00122d245b182f1155212a4149802902fe01ac28c8ae901d20ea415682d116da193432884c90d821a9433585f507ae05841c08387070a08f45b58b53035e127c14c804301120b1a28cc143005112ce57483a91a35080601b8ce318fe08021cac1c519c10b3e67984d2849705fc1258ca2855b0a4c2fe42a998ce049a145c43504870c841ac420185221204699415599ca0fb4078837e81db0e54687407f85220ab202dc1770345015e0bb84ab055101562da858e805f12646af402b895233f2014c9d316c600a41d1805516b6002418481d7099a268c5a481eb00562ba41df8b6d00ae191459d80590486146430e8635005d015e5a4802b02722ba2017c4a70b9a19cc34d86bd07ae0f6466783f10a9900ae1d1805516b6002418481d700ae00ac59d81770956090c6a581a316ce18546bf8d488057015c1d1805516b6002418481d702fe322411e802b1552016c03f85e5005e2d4a02dc23d00ae00241d1830903ae268c2f585e90bc618d433f86c10ce61a6c35e862d0be20f5c1ec8ccf04ba04a41f8828b083e15346698b6d0b162212015c0570056179c0b0405580120c2414984a900b61514168402b805601fa014c2cf053600244e98b63061213345a481eb0c320c6c0aa804d00522ba403b80ed0402016402a8b3b14f205fc26581ad06ab031c012420181da01dc004820116da129c1aa8d2316750d56026829b02fe132c0d68025018e12ca100c00903ae17b459d82011a8201fa100c00903ae17ac2f486350cfe1a6c30d8ccf0baa3582014c0090612075c02b8355167605fc6448079040208f45b6802919e234ba1aac0090612075c6a58b6701be35745184201898e00240eb817f00f206b401485eb0c6a1a6c667845e8053013414d800903ae01fc06c802914f2024c1aa802501de15fa0aac009099a2d8c4e98b4903d60b3c18481d71552051c03b868b00b2015459d8a7902fe322426581ad0bda083411e820516da2da42538ccf0d221a5c36086a50d3e18ac28b825d04b6139c5b78289044e08bc06f8b6716d628c42d3820102aa09d2345c077005600240eb807f0bd617a431a867f0d36186c6678b6909860d5c53c85d5167605fc29381ac8c332d8c4e98009099a07ac167829b0612075c438868b15d201dc0a082df1552132c0158b3b00b21862345c29b07562db426382df00e612ca323c1771a7d186614d800903ae01fc2f585e90c6a19fc34d861b199e18645b484c305bd1866004807900e62cec2ea8a788bdb05fc1258c888bab12ac2ea42cf96b6274c02d800905ea12a41498545059d1796026829902fe036406f8a79146201c40498d2d004a0cfc19d80ef1af515fe06f8a311a9a34b22bec52f0b79151600482f50952075c329864d0cfe1b0434c85e300fe35fc6a28b6688bf149c5b443bb877635621e4c35507d906c614d8077077e0b7a0cfc51708ca1a84361868a80bf018468d4053881a0e72004c5e516ca12f400482e100a6117c271405383622db45a48053167617945b284bd00120b8414d857d00da0b7c12183a3096a0f245b585470afe1ae4352861902ee06cc0d1819f00be08246b041b187922d942be81b10bd9117e2be83c916ca06c624a81b087932d240298b3b0bca2d9425e800905c20a6c2be806d05be090c1d181770926138c0d9864716da12d41e4805f14f20d5c5b48209033e187431a86a90d7a145c22f857e879317945b284bd00120b8414d857d00da0b7c5a480531676090c216849309c606cc3238b6d0a3218543608625074612d430e86350d7a15fc2a28143078a0dcc1e4825a8c8f2d9424985ed96de014c59d85e516ca12f400482e1053615f403682df077e2ba403084e303662d241218d550a6a191c2f6457d80a6274c5b285e500122d8c17f8b5303c2359a2a6c57d19aa097211fc41d19a5014e2f2800905c22d9425e805308a2077427184930363051468040538bca2d9425e800905c20a6c03c82df02fe274c5b182ff16a61254029851b069e149c67c81b106f208f42c2854d0aa1014e4e9800916c60bfc5a98b4900a62d942f284bd02fe01e411e81b113a612cc5b285e500120b8425e829b00f20b7c216817f06a2031c694823e8b530e540a3405396d22d942f289d300122d8c17f8b531ace06cc24a807905c212f414d82df085a0e8c0298b6d095a16a42a68b6b0a8e15fc35886c10c4a096c1178aa9009a) (q (ReplayFast.packedGroup 6 0xd8e3688c61050e32440ae851301720d8a670c09f02a1336e20e841f106d335e233846d0a2214f266ac4a1032d334e0d3825099a317046494c9f8b16327a667c10b073532fe0d3821099670dec0794ca7807e022a651c3e307891b2e322835c8cc7198c3654c9f8272093a648c287084a16c204cc3290131323e05c8ca68bb30ffc2ec42338aba08ca331c6630719322628384ff08f1321613e85ae98ff15742d04c678a5e084a1a4c3e906912dbe24d864896db0e745b5c3eb069108ce11985a096d3127c1604b678da216c25b2c37701e52d8e1b983c2887b1b342e9843c96b70a1c2d7862198be0572119c62104652d4e2bd85ae8bff0cdc2bf85fe96a30e741cc804d0c292d2e08b8b498aea093a59fc1a7041d18c6187863094f329e41168a308ae315c4136856a8d2301c4348468d80e21a320c1c22b03051a7e251869e967b128c0278192967701241614ae98946013c16446b18d32135234fc04f0c91061e34f818683b7076c35849d3892a274a1e4c3510791191e258864682a7054c6864a79845a29e2554c48f19d529e6246818686470c8c2774a31998e096a34fc69f0201274e18582c0934700dc115818690e30184120805a8da712840ca46c987c20f12361c11118c91b0609780f28d7b077c02086b08d730dcc6bd46b7881a0ab2359c3a905d60b42358c4970327065413481928d5b128c0ca46ab8946064a354c037052203a42f88c848d4b10b42f7469f991e18421a6c0430622022a1a3c34707ca0d3234dc50d0a791a4e64f832107c20d62348c20d0d1f1314650468d841a17f2345c44109a21a0a343c4c903591a1636a85b08cff0f9c1f5835e8cfb082c28b467b86420d0a33cccad0ca119de20485aa8ceb17940e1405780c2015a338c5190bf519be202839a80ab120402a465f8a4e14fa084c10901e5196e21a81628cb3010c32bc4950581194e3288d1902c119361af83210c83025405844cd83ba1332300c601169a070459a44d787360fac1a244d589ae113c26a463589360ab2319cb4b16e2071459e463180da179a315c43702c5187e19280988c3b0ca41af461989860b3a30ac49b0581182e1f383eb06b5180e19480248c0307540de8b3e8bfb13140d645f78bee2d741718b548bef0bdc1758b508bcb0f842f245f5885215ca2f8cc8f001917b62738cbc8bd71a8c28b45e989960b3a2f3c4bd059d17961f2835a8bc70fdc66b415598e2055202cc0591a41041e0be810688ab018422a43a180ca0e822ecc59919b5053e0a4814e82b3052c0ac415d829605722d2c5990b4906260ba8188830705d40c1418782ea061a0a8c14902a10abe14882ae82b7052c0ad41a582ee06920cec17703390b4614982d0834305dc0d045b38b3616ca2d7c59b0b5d16862cc85a085a70a4c16945a38b32168a2d8c59b0b61175e320860a8bab190430144e58d0e13922e9c6870d09117e31a845e894b19fc25245d18cfe19c22e6c67f0ca5172e33f85f68aff1aac32d44d18d92134212fc6c904bd00ee364803a8a931b4c2a445198da6146218fc6b7063d15f635b865e83df1b0c0f744838d82120a2a4c6ad0a91119634784648a9b1a3423243df8cfa0f7a295c67907bd146633a83de89cb19ec1ef44d18cee0f7a18fc657063d129632c831e84bf18c412f41ef8c3e07ba01dc5d9007500362e9800c8907172c006445f8bae00321ebc17d1a2100ce24480328727073c241437f8532174216fc29919a106b60bf81ac832f05f40cb419582fa06520c9c17d032506ae0bf81aa85870a6416142c985320b22167c29b05bd0b1614f837e85830a64162425d85320b02125c07504950806219857c8363131c0d841af80f232420d1c299196503fe1b983c0805304ac01240098052050c0044055895605dc16781a280132d8c1008ae900aa017453c806316b60974265802900d606bc1ab8b6905360b7c2168b49001212940ea802901fe2d4c1c98b6b08fe134434b86a50c56096c1178d3481ff002417e80fe840300245a48ae900aa018c5ad825d099600a4035829b035e0b7c1228b6d16c60ed402e8a7906ae2da4252842d03aa001c000845f04020bf45548b5307260f5c5b584d1070e08bc3498cb90201117e574805500c62d6c12e802900d606bc02e8a79047a3244067811d107106be574805500c62d6c02e8a7906ae2da4574805500c62d6c014830d16a62d8c17080ff169101565b180291a6a00a40d7805505c20974265806b05360b7c216800905fa2d4c1c98b6b08be010c5a483a315d2058411785f70cfe18b427281b304b50e4e021829b093e33bc1628393071e0d82272c029099b01ac045445f8052117c69a44a78a4e14f222fc1af04ba00a40358009047a324425384a508bd129e07a84a715d206bc02a82e104ba132c014806b05360b7c216800905fa2d4c5a4824516da0ed41eb823d0c8a324410281b3008605fc26886910d821a7c22f85130a2e0d7c27283e5064234e41ce82c287af00a4021829b08f60f5c1b082c4894f097401481af047a132c035829b00aa0b8416f8b4915d209145b683b51922002417e8b53008605fc06380f300490f5e014800908f611fc677839316d509760148ae9167601840d7800909562d2402a81c505c22d8c67b829b04ba00a202acb6315d206bc14d802900122d2402a8b3b02ee12ac0e282411a3a) (ReplayFast.packedGroup 6 0x38ee05c8b5a9c73152c2c84e37882614241564e0b882614241908e0a9c6b16fc6a24e33834e1adc30486d71922144c10846b79a5202e459f445f81361ada07bc0f701f6117a718c497032938be6308d288b0316046944e2d892e080a715c4f1068d38a621686ae9c4f12541cf4d93897e364a712c3fd01fa053a119c40301fa08ca711c277051937261438dc89aff09fc6bf4e2188ce15b2100c2010a5e084270fcc73029d1ab602786ac9c3b31cc6318c6f045e31aa70dc4930ad937de2018df71a8538663008e19039a072c4f34e198392180205bc5bf016d0a062bd899481a728fc4f180d314f9091614082450bf5385e212828702b534a61438d2892cf09b44b34aa985c22aa270ac5270bdd37ee24b84930475377616a8d99885a3772365c0cf1bf50856365821499330ac464c44f989f234fa4b3c9671b31384e0bf82109c230334109496782da259a310cc91050e10943104e0789b614f26fec6d11bfa09fc6308d290172084a6e7c0cf1aaa384403a820e92cf09840b98dcf0fb209a46e788af12ce35e42ea86cf1c0e17646e68954808f0114023823a9c23084c10784c51ad1354e6c484371aa5383e6398ce09c1b0dec1f64dd1884a0a1c63086d11ba10f2e2ba83ca9b4304346d046b789e21ada705c2ad068638260248d0c9c0f240c10c8269119d06c621b8523064236240d883589c0b10341a14e03886a17ba6d7cdaf1af137de2ea8df69c0312642498538937f170c2dd40e181c226fa6c8c5fb050a31846c84c7598ea0a326ffcd0b001e341269ac3c700d634d20ebc1d303ae06fc5c24dfd8a2632426fdc527042914fe286853e9bf332246d184789b33373c4b24c5f850e109462f8c90840314bc10084c91b31379e04d8de69a83100c6a04df78d9e16926fac6d116a537ce0a181e09be3369c32d4def8a6a0d726f6c2d51bd710b41ac4d9b885a366a6f4c067011600440684031870e00c2301c423050e2d4c0908c5e826310d46d3816306be04c43014de78bba350a6f2c06b0d0d378e0358d6889a70b842694d0983d6078c0358d088d1f01ac3474de187fe0ccc2d14ddf815a10541564ddd8c160f0a5b6c40d16d916f629185bc9937149c64d454f8a26153a6edc1411aa9376616b83149b37366c1e14dd78a5213ba6eac2d5062936860c7823a805310dc6d0862b18e200a22ddc5230b75374e21985ee8a9f02e42f745258a4a153a62fcc5f02b537466ac8b4b02b5373621a85271b99373e1348dac9b9b033c2f74dcb828618ac0b940b78a4a02da6dfc27d1b7d37266488c8f1a51371e09a8d549b8b36ac0b94dc3866a2eca1a4c3e1069137062978c9a9b2310946c84dbf8d8a1b3c6dec2451b0936ee09880289b73019c04545bb886616ea095c12b16c9369e0658da69b6f08744814d538bde0c840658d5286ab0a0c0ae40cd819a0d526dac4031b5e053a6d2c0c91b4936ce0c8810d047536c605f82831b0136be63d8c6a8a9f10cc19084150a9e0d626d6c221119d36ae0998d549b1710346c54d8789c2361a6d4c2b1068d369e06280249b4b030c0124da3864e13ba6d0c4370262058a6cfc4370282058a6bec40d056235f41cc4d9d9b3a17ea69fc4031a7e35e26cecc6102b921a610f88689b370fac1ac4d998422364c109454f8b7a0fb4263854f076a16526cbc049063536560238d0c9b2701c46b44d91817e05726c7c0490591363603581aa9b170ac41a14d89886e16f26c3c1a7011207a2636c27718d936162ef828c9b0731ac07a8553073d3606211815c9adf13846b74d7f8242108c0ad4d7d87d60d0a6bcc40319c135de099824e9aeb0ac41cf4d738a36147c23c4d6f8112062c0f54d6d885a0d7a6b1c2d5078d148628e852108f108fe2cd823e8d67076459e405585fa0152083c04d020d18d61908634830700d40c1459d80c61aca2a4c59d0a9107be0bc81ee863f0a5418f44a5852a12926acc4251ab12d4e1408b529ac310a42f74d5f8852352a6aec40705592aa601c8aa898ff0fec63f4d55886a3552355c04f0d55196618886588bd301e42f443d7809e0f5a6adc28718c21b442128d5902b615d408b83c4814b10040524d59850e16ba5a9c42116a5355e1fe8ce0848b109463086d102b609142d74d39880234e26aac0cf02c5354e1ac83ed1aa3131c1da82ce9a9f107422046358c6a0d126a6c41b07ee110209ec13d0cb5352e203844c82030d7c1f2844c8063023c01881009a9302e40ae4d478882320e64185ae9a8b148c05b4d43880605426a0c1511a7f175436785a29a6f34dc1af4d3b8bc2057269cc0a102a134de685807306b10cf619c833d07d934d62648d689a67103419086b880ab071402a4d3190b208744354d2f80de04fa696c1430789325e01c848f19cd268e24789a2891b325c2d14187891a08c40c34d29884a05722f8c4030b4504062f881009a4f12dc1694d25861e138a691c52704212d6e2128b5a8473012c11c447388e61442236c46d0a21348620f8ce2997b32f40d04d1f84f60a3268ec30d06160792052c0a502a1346e27e850508f118ee14f829b0785188e311863a99ab10742cd814907ee134211cc23919a9344614c829d0685343e20d841d12c534061fb8ce099ff0fdc6708cfb990e110267cc3f719c233de643844299e7136416c831299e30fac1f483c499c70574302c6050881)))) (q (q (ReplayFast.packedGroup 6 0x1d723b2c35b0eaa0a64715435b8c760d6c34186fb98e6318c6a183350be10d6e23a840306b51a4e63c874e8bff02842ff463b88ea1d9420187750d26350c639868306b7110c20c841f08360a6c14e86fb0eda0d6c0af863a8d270a6c23a829917f6026c0508755068e14cc349476585321df45fd447588ea1d1a3a8c75f1b2e1d4223ac76508e9294e13e828c8ecb005c0a680231a2202c43aa829901423b1452984490ec911d623a87748e4b259c392476585321d94529477d88921d962258c7088eb0a6423a868318e6318c6c18d430be2026c27883470ea911d623a877d0eca365c1b487548efb3afc3b64475853a11d43be85231bd9360e6398c631bc2350a23ac5ad08e931e66398c631b0631ba23ac29b053a11d414f8d171bda3aac09c8c789d8b0cc41978d40871331cc6318c6f071231aa75ec299053e101475e8ec5073534462038d109d8b154c07a8db49d7b0a6414f8ebc9a230a7414c8d11068a13c46fbc09b1a810e0e1c183851b69365e14e8299053e10341cc8e05068a154c278809b1bed340e14d8299060a0bcc5f04ce7807a365a5b4c39b16d20e7265bc1f70392339a35accb70a2d17ae2f586b48d970a6c3654cbb847a31e2519c1f7146519b6035804103b2022a313c49f18c9131625c84c503c9123620f848c8c4b0c8465d4613891e184a2afc55f1a0619b222ac24104b61894313863f08a9189e31386251a0618fc762472384821c8a765c04d1d8f010c0a34bed97da3b1c60382e3186d3b1e16582eb1d8d2fb65f68c2505ee3b1a549ca6901aa2a4a764cbbf05ca2eca763cbfb05ca306a762c55f08b221c2761c1f7192d3b060048bd104622af275fc3cd1a99212620e884919093af620283989d770fac1f283989d73109c5b14eb787ce1132641c41d19053ad620683988c27184c15741ad80d606b2632c40518c938ae3418c7318c6350c2f8809b1c55198e63f855d0cc53a7e74f835c999f1044667412b820a04aa759c0c701310d8e2128362891b0fd42464109856e04240124b67839a06d45cd48e1883a2d9c220427984fa09e413b88e09d6327b417c8a0498eb31d40a846c182061b02757c49f059139a605f8e6886ab02fc1aa4ead81b2035406e89b09d5710b41e149a781ca038c4d34ea98032003c0574ea7887232d2752c41f0bf631cc63086831d47057406e84429d4301241604e9f9ada0b3a6c7c3411b1d3a7612583c09043208474e80e5138d3a764108a8c9d37119c1674e9987d60f941ce484990921b5a641cc8308852d9e5b386809d2f086445a4e95883a3212749c21d0442224a65ac26b19691f861b4836b0fc104261bb810886030c045f7488d8bc234a23d8c3f307e2254a360c37b0d811e8e10e888c8f3b1ec43d1821d0f391ec611082190f613a4609c824c94c707dc0fa8a629d1f39dc29e4d3d893234f42884e8d93f6037c52f4e8b892a1922744c3f507e22572743c57b12c139b63ef80a112b1396e67f881a9b3f0fdc1f983f10fd1351e4d580e313c5279e4cc83cd132127761f08e6c8c5710746a341d783ae18ac0e081d513ad18ae0eb89dd037a279a2cac413068511ce2348472805309ac21985231cb600a42e1843906be0d741f583e502e636246cf85950c5539e60be8e7880a3063c028446d88ce11b2742cc731cf53a0e1c783c89d030fd41fb83f30fdd39fe008800f01a139f610188468b2b131c1df8133073a158c2ca494b86d2252a3fbc3f507ee0fc43fb4dc39b862f3a73dc957116202943ed4e7982fe078217acc0f185a0bd44fd412382460d6273bc49b04b903be07780f1028d363e24d8d8e906320d4418880a9cc304340284dcf84423982302ce411ae2051a23bc06d0082022a014c5230866396c21c826b0b7e17bc20b85c3005205ca0c8c41f0c0a056a014c43306be0ca41ae8d891b3e18ac2638133077e165423b854b005208ec0c88da11b9e211a73ac0411b71204e0af8146862f022418b480f901e204a72ece5d12c139ce1da83c89ce304d41e14e5b8b8609ac72d8cca9cdf09a405a4e5b84d2033c72d485387ea1682424c5d30885208606c80dd13f5204e40982191041211e4238853043621226efc50d1bbd39b61f28358901320fc1e6883c900b202410e822310092026410821b1011222610e8888901f088410e880e9a77107c13d8d3a9cd7256c1e8894e906309544184e698506348272dce5b043a08844484e67842e206a732c4b100bd212610c884891130dac1b488ec90a7214c10f88889cc70fd41f983f112f93986111884e9cbf08844274e5d879a256a671c41f04f6338a423c221043a088c4234e5b8b863966458821911cd392e6398c631a8617c404d8e4a893b12740cb4e5787ae065c24e83429a5f34bc00f801b01a11b1e63886c69cab095c4b24e5385b60f1a728c3ab02b5388e0248596928b0de41f646cb898e1b1a0d3c1a70d95188e13f82871289092611282771c46188c1244e4f8a2632fa0c6c18d0405393624f85708a5f14bc65f4e4b89e2080a724c1171c51391e1298e229c7f259471f89429377391c07180e513750a0614089429c8f29a406f8a029b93007c00980b0825331843688dc8824b035469440078252001c0924e4585aa0c62721ce2518f631fa32dc1330cb51b6636a86d91b0b38746c24e41807a02c271fc253124d38f613b827d1289) (q (ReplayFast.packedGroup 6 0x352a14fc0f518c90a3e20e85b084ff1024132c5c50385005600a82210e2d005600a873682ff05fc691417d8b82344a010c0d106b900561338717051e099413f801502fa07e42354015802a0084057427f84fe39e4388817f0dfe0864691870084ff0994130829f002a00840578145028605c40b48a110e221b0c36e870f0e061c1c37786f11a8609fc20f80dd1b390a7e132826102fa0a7c071800903ea05c40b4848c853f005401080af02fe05f4044829f02e2050c0a286f10ee20dac3a146f182fe05f40048a39147e289c3918a1c891b1c6c38a848d0de11c8e11587229453109c202844c942305fc12649cf845628c41c94711843e05fc10d8d230e211b0e37f809f0db914b62c3852c8acf159c36149a79d5a269c4e280df1421268e00c800f016121c621682d50ae51df620080a118e91de62cc83fb09a1049636a86d718e6182409281508eeb0f3c3b6c36b07b91d966cc835d022e144c62f475f892632323aec41b0e9d1d562c3858308f11d4620f83548bb710741f885db18fd16de16a8eaa8a5b10bc2db45298a5a14a423c465d810e020c012460b8c16345a015c2ed06da1974015474f87e21102084c42502111d1e2fd86c51a8617c404d84f11ab904261438c610da234a42d880b90a26358207fc42701fd005e00b81088e77005c6fc4725802e36ea386c0171c2104c600b81308e13005c6b94705802e37c2066c01701991bee00b8da68def005c6d246e9802e3222290c0170a411ad600b8c9c8d63005c68d4561802e158223cc01708f1009600b80248913010c036830d059e33bc69982c082a70fd420e8488808b01140a9466386e20fec331468780860b0a0d5c687049e06aa34ec5d10d61017e255805e822715bc089839a8d2712fc0ee8de28c8f12ec2c7463b88ce163a309c27b07ee3a940a8460186e60e6214cc5231aa5008e011829914be0cbc526429986660cd45f74023985e29b41988bfe802f008c00b87468047008c14c82230e19008e011873a8bdb0fdc27dcd4f19b2294a105cce304162382266c41d02990c5e7078682839b18040e481cd036a2e1214dc12919490a6614d829909c20c5a011c26702da008a244c5db0b4511c659a81bf139d11ae0fb8a34874307e40a8435b805216ea14fcdf3049909661d78b28846710c473842098d06318c63f414d86d2110a011c6e900461de203ec225046500ce0e681b51741007621383c2802f0a7c03e83a105d600cc12c82990a6a2fd4257807d07420bac019825905320a6c17082091d92053400e8017011613340d98143028a2e2c5858ac706b6017a1d0c29900660a6c1708209053e01f412c8bb1029a007400b853517ce022c26681b3028605145c48b09158a0d6c732403380fa0b84238846b05360b9417e82f70066138c608435b80fa0f3c3ba429f85360a645f6425985360a6412c8be506062f8212cc2f105d62fc203ec20905360a642f681b304b20d6c0ee83a1171a2fb41ad85350a6e0a7c03e8bfe88eb1024213844c8743096417183a1185e0a641ad829b09110e8612c82090bda0a641ad81dd05c62e6427d81df08ea06cc761860d0c7e0e842fbc143163513ee5da82e3179501f627384af00f9120653783af1451096614d829917c608242f68259172a077427d425985362f0424085ed04120a6c5ae819905322f8c0d981e304b208846128c970a6a050c3068c1f162618fc258887084b3050c0a28b13159609044d1822b198e0962240c29b05322f8c2f6820903be30742558481178206cc0a18b13005a015a2f6c2e108e211ac271829906b60a6414d8be309f7307417c8c0e891314dc5f6447585360a642fb8008871307d4536435b86b62fbc1738c2c86b70bb41718bfc853f30c41718c00841311d4104429d8072184a104c29b053208244f689f705c627ea104c29b05321c1414d829917de0ba4607402386b6008c0a6c29b053a0a6414f8bed089611241f6407d80ca082465e402380fa0e24011835b00660dac3ba403388ea0a6c14c8bed17c20bf460881df03ba2efc0048b930072123c0198c15041212c429b8c1309ce32dc35a860c80670a6c14c8be105fa304429a8bec80470d6c23a829b05322fb40d982eb05ca0bc45f881df03ba00245c58065004614d45fa4023829a0a64011853717e5008e32386170c1e1a7400b8299004612240fb84e7006613ec525832d016111d631d829b05321c221c4c35b07120dac2f683891d8a11d43a843898bda1dd414c83dd0d0631cc63183890df6350c2f8809b09e20d1c34945ed85322fbc14d829917c601f41ad82ed05de06cc14d829917da27b45fe81dd171a019425b85350a6e30045ff82090bda191a03ec35b05c2007400b808b06b60a6c14c807d0dee1c2638489e905d627aa384c2f705ca27d237bc9fb05361bdc17189f68def0a644f6407d86b60a6c14c86f700fa1a0c31d83dd0e0b0bec1778be28c770bfc681407d86b60a646398c630c76350c2f8809b09e20d1c03e87048def0d6c03e87088c770d6c14c8d830df6340c5f744198bfe34e21c1c17902f6097a1adc35b08320e0c3af84759c861c921c1cd11083218ec23a814d002e008c05886f70eaa0e0c3a780a1089629a23aac44b186d1bde2148c7088333af43ba835b8c7611d4201835b0eaa1d941ee84430706106420f841b1b2e0a6c14f86f71ce2) (ReplayFast.packedGroup 6 0x40616a85b10b5e144c2ba81008bff0b7475545958b2a05940b686f9083e16641fa814b09ae181c14a82970a321a0439c85eb883e0fd42f2c27b1d4516d63b583cd0ec516ae16b86b08b2b09cc3bb438b87f60e2a2bfc62506ee1bea295c311183910660368e9b19dd00163b98171000a1ce2148c291052a1062231cc6f080619c2230c1690df90a7e6318c7318de0a7c635445b884e1aba215c6b5004a0af41cd442382121d1a02cc321080e14242e28e370b2a16ac0248c68800b001402c87530ed611ac3bd8429085605bc21186e682b30eac6ac4059800a109c39e815900b210ae3a9877707ff17146a54159800a1d4c235877a80b31664002816b07460a5c14a8149080601640ac86f880b3100c0a48599052e116c23082950dea0874212812509a232442f5805882b3109428c8746800b056421580050b821134205846284cb0b04300415982b217942028264866f1714226415982d600141488297052a05bc0ac859907fe16d42ff86db0dc2052c212836709a214ac303857f066d17fe1ff8599052e0a5431945b58b6a1d2a0acc74902b21baa1c5c291052e31fc2ae838a8bcb05ac00285e50cd21d040ac85fe8cd305bc33443379a52035419b466987f2166c0028297052a1b9c319c1490c66109428c85fb1a7118ce0ac86f28bff05bc371446388c61b9a2f2c0050e9605bc2dac1590dd9118e3a2815986ce056222bc2b1158a154c6be8ebb09e237dc66e44238806108a002c00502d61be2211c27d044205242cc8297052a108428c85fb0c6e1b14637828d0b4208bc38c82690e510ff616a82328767154c2d184f11af9056614882951a7210042ff400584fe0012080c9a11bd90016002877702b20ecc1fe85c1085609ec2cc814b052e0a5421184d10c0e057405c85230201108e1f7844c87fb00143bb83b302de056413d859902960a5c14a83fd0dda100c28c84d10bf6181c0a880d502b90ff600287770766056413d859902960b8421c8297052a2d3c26883fd0daa181c7288c8487fb16640a58297052a134435d8058876710943bd81590b823254149c21d0e4105660ac83fb0b32052c14b829502e218cc1d9873f08560a4c1fe85190bf634e46a5872e87fb108c39982d50386148c4ee429382e218cc14983b387f616640a58297052a109428c85fb0d8a31bc1c38c6a82b319a40ac870d02e20a4e2e0873e82b310945a5405984f6118c22d86d50c0e18e46ac815b08ae347a002c3b300b21dbc2138005080a0dcc148829305aa2d8c5f1815907d9001602c86df052601641d9876f0ece0b5460789a504f60ff40b786eb0b6a10943bf85c1084e055c002844c8b6b052c14b829507be175c2ea815d01ae054202cc73d07660a441498059080a10a43b582d516c62f8c35c8159826e04bc15b8329004901661d9805902b100166af800482b305c439c405985220a4c3a68e430ed60b545f18c2500b2179405c81591ac6366c2da877a8c1709045ca4159852609ec08b814302b227dc3038c7301be350a2f2c2d50c1621c46cc835d15d204e40a085b51a0e08ec395405982960a5c14a84250eca1de405c86071a5100161f283e305c20a44002845b05260b546f68be30bca0f0c09c81430d220c644fb8bc1172a125402c82c9040a39fa3a6c75b05aa0a4c3a6844b18491d360a581c30e9a10942e087688e9b100c2cc8297052a0f7c28c85d50e8e34e43a64b87864a1ad25a5c59902960a5c14a81710c66100c1ef85190baa1d1c69c872e8cd305c4398466781720b543b243b388460a5c14986690e5a2e1c33383b316960ec25a7cb4f0eed2e1e3bb85990296135c5a7c4030e7b05bc373466988460a5c1498121076619a42eb8d7e8dbf05c439e43fd87fa05bc375463382de05c436f45bd886616f2019c0330c65058e37b8162966b28c4583cc871a7113361ff84cc89af0a5414b84d0814f0ac4206810b199e21b426b837706ea1ac4053865d1bb12b162068db518d603d43668de709ad29b603985e6946b249c4c6855d133528c61f984cc94230eac1d38afc93af10a412146bb87b2174435d49cd95fa2c1c1d38b008b7305bc6824015802a16e232ec0150cb914a600a85288eab00543aa4017802a005a381c0150e051b1e00a86c68d9700543654725802a1c92098c01502611c2600a87088e0b005438240cd802a033237dc0150df51bde00a86f68dd300543744521802a148235ac0150d691ac600a86b08ac300542b04479802a11e2012c015004921b66c583eb193107260de81c913991c5e1c380350e2d21460148d448ee306dc5d7474397be2e1c0dd8b4e8e77148c6e9443d87ea10f463f43cb822e0f2a025c6ab00960e7a39bc6451d3913ae2a084eb0a8512860f4804103c5064e02084a103250176074805d09051c8e24b84bd1a491c7e23382c08e3734cc2f4471781d2061a38ac3750c491c4624984910b551c3e67d8e248e1b10140e14601880a18020c2c49303090c8e28183228493094c12447079c261c32381c7090e7516e621787550b711c061b985b682ff0fd41fb879902da21b4137822110a1005600a826302fe1cdc10e871e8dff02846a04471880231d20e5c471036a072c4eb45bf8b7e16ea305c2d50c151bc61e78d4c853f154c14f46ef99461132235c42b08d51b762e08d448d8710ac668448d84a631b42d0446b8b82))) (q (ReplayFast.packedGroup 6 0x9e6397891b082e1cf40d8ce4312e904c600382710ade326c1378523193e0a6466f81b1051636241f182db0b060afc098827909fe39ac39f836b186509e63fb873304f21cc463985d50d061b3c1ee872d06d61bf213cc2790fea1d042ae848d0f991d0610e87b88e671ccc2ea86cf0e5a0f4437ec6fd12e91cce20b873198b203d4079400784e2001a21dc3dd0d0631cc7128417843a1eda13cc21d0f5d055e7128800800f09bc21c8173082e35142b7826f000e13fc3998c430e820da43a540078e8a326c20b8d4504de09e416a82e102ae0e8c61281350466001c59642798e8e0da421d874b0e6209f413c474b930a247c72187ec84f31cc413c87e912fa1b64080474785aa0b840ab83a3183604d41198b21000f0f1c6cd83791976001a3a2c4170ade1d1427f8e6b18a11d1664d826f0e8e22243a24749843a24123a3c72f08a5105e21c826f02e609bc21c84170b92337c2918d891ce604d46cd474587ba1a0c6398c630e5a1bf44948e250ffd1bf610e8c7f11b109e648e8923099a1efa124c3690b29066e740819b083a321436b85d31112110a0cdc27904921bf40cd877d043a095c42d419b91f224ec0cd887884931eec3e2879b0fa2066e0cd82488e83254c4ae84cd0fad1cfe4a687d3121e390c4a8473d843a23ba399c95f12321ccc3ef47398436219a399ce4312dd158672082028a9f34a42a78c908a07010c30a4323881e0c9c19485610d6a0e72166c43904de05ca15fc50301560d5c1a38323057e11e2003c00700c60b3203ec25300f91cc64af821d11fd06fe4f181bf1701025e16a80968e5f0f44396c21d11f514ee379883c8a5b148c689852d0b061ba438184df0a751cae27080891c8913fe48a896b0aba256a00ac4ff0a0e1d5400a85331b111ca613e86811b7a1a22333c66716b51b261f186c88a1f13bc23c45038a1e140c23c472181ba035453446d386f20f12356c6ad0da60e6238cc36b12951c4e36b81008dfb087446d45eb8d8a1b3463085d30bd51be61f983f112f516de2db86ed826e1bb237ace2f0d891bce2ae882a8ddb04bc0124097812e04dc6cd46eb8212099c2fc46e782d217e207dc0e9024e03ec00646e394be035454646db9c1219ea00dc01b059d18766d48d8b10da3aa45c34613864611e22fcc9610c2609c408445e19d660092006cd19001904264cb85f902e217e42f086db12c2088c30e87fb10fe20fc3618527197e1b8c08487468dc726644c080a1048a250236fc403024a356236dc16f0bf118760b585f9932a18742fc89bf02d220fc4cc87fb0d47107c1fa82871d4a350c07180d5111918760b685f98bf218740b9463781c6110a30ec26f12c2184e11088cc8bf3326c2f0c961043a2402266cd39190e13322ebc75118c21a0420f83f30299173e15e839e8b87170c4924529886e1c5429445c38aba262a2dfc5c31925119625284648b770fd42218c810bb116d61b58cf88b2b107c2f0875082132664084883e8a9b13dc14bc5170d4613d202ec2970c910016002805c81ef001407b4031800a00c2006c0050019120e00284828a3300142fc44f5800a1532232c00508c913960028d6a89af00142e744718a1a197a230cd5d16de32a2200c3fb0aba16921efc0e3142d0ece2e085ba871719fc1bb80cc8167339c05985970c390d961d985a0833f001414383f5088608fc34086830da2318c6ac85a10b46151c256848509ea067a1adc61301aa038c69d429780260b1214ac52104250a4e31b829198c20a366a4873a848b10041438471048a0542002c36507be1ce40028dc705250016002828d0ed6106c2da86df06ca38d43bb846105221d4a146c6df06ca165400283f702920a5c14a828d0ed6106c34585991c6a1dda146c59507be1ce41b286df000a0fdc71a835b193e1ddc394872d0716094c13b8763051a31d469986390c7a1d4c63185d31bc20f72231c6e90a790ff61b983fc88c316542cc800507ee052414b82950a32118c2fd86c501ea350c63585a30136154c2788b6c86cb0d9437c43df937e0d9436d84608523165400283f706d20a421b2c6e3000a107c2ca83f702920a5c14a83650b7e16641ef84e509ae1754366868318d6178c2eb89bf0e610d961b285990b7d0d962ca8149052a0a5c00283f7083e139436686e706ca154c63585be8dcf16540a48005083e0fdc14a829707be175407a814e86cb0d942ca8149052a0a5c00283f7083e139436684f10be216fe2df877686cb165400283f7083e0a5414b814907be17540a8809b073e3a6426b86830886139436686e30b7e332437385f10eae0d943a484330a4614f418583588dcf165400283f7083e0a5414b814907be17540a884d70d06110c2df83330eae175c39782631af21c4a2ebc59502920a5414b800507ee107c26b868307be175c2f546e38b7e001420f86db0b2a0fdc0a48297052a1dfc2cc846307be139426b80f50baa1b34341815118d6168c221809b1bc2154c2f184f10eb22db43b446e1893e097236fc6db0ef516fe36d85bf0ef51b6e002841d0b2a0fdc14b829519aa1a0c22186db0baa038c0a846db8b2a00141fb8149052e0a542cd841d07bd118e2ca8149052e0a5423146bb864233722a8c3790aa114a615d82bd0a5215fc2f7469185aa0c846f545958b2a0012338c3ab17d516562ca86e68cd302e4319ccf11ad9) (q (ReplayFast.packedGroup 6 0x5a46e380cf07ba117c10a43dd8bf2029442d84f510ce0f7218fc93f16a6264a166c5f90836216c3fb82cd088105fe0bf831f088521b64ac8b53125d02962fc841b10b6367c22086810d060c7c3688c7306d202943f68b531a022282433c68318e61a0436880a516a6088c49a40a5844602944ac485b8bf239741e688518442231a27ac4f51cbe39723e2ca6101be27f227ac3dd063f1a0c639884f1a0208843c94091829611043408c610d060a1c470862b1a52385c1c184e7095a15dc1d684f50d16024418f47bf8c8a34d23d8c4c9078d1ebe1908d8a857f10b419082be8687103475a8ebb06860dd435847ad9c3e1a0a2f1c26b016915a61778c1c8a9f0f8c5b542cd859a1a0a262cb1b075e303a22fc5690ac614821b0cc05075e2c32166cc6318e616843b4420b898a0f0a0cdc43306c100a6130802882af0c8421682431a6e0b6c35882ac805300a42fc40c192de1f7c27c88b4805300a410e872a805300a4060826b12ae09a40ab87db09f222c20abc2cd12d50306014872b01821ec41248956818314fc3d6403198e6318c6a1845f0be100a62fc87af0e56066c136802904d634cc3a58283083e052c3fb820b0a9e057422380b9018221c40ab85e30b3619a46c8838318c6053c0a880e90062085c2d088d08bc726441e8897684171fdc141820b042e234a014c26d085a0a0c20f80290e76148c68980b904860ed43a5815d1a660f2420a854f883e181c6308c7318c61a0410b88d110a61ea42f188c683371cac3d78d3304da0a0c0cd842d083e3a242a784411cd621c434880b90a26057430486d7192225b22a7c68118c21b442a7896c833709b439d819b017234cc7448e6b1a411ebe29f872b0e96399c41a47ad800e203a395c3a111b110fe1e8843e87430984395853f10460e8447347a1827a1eda1d0c3a1044222443a583cf11e2088c6b788588743107c1fa84410d0631cc631875704d61edc13483a111211cae13689048a7f1cac29f816911cd1e6e2378e208e5705a4395853f12291286050809f113112760f184a109391dfe341874c8e572144395477792c20f3c4a7472b8a7e05a44b68777050a1cac003874b0f360fdc3158c831cba0f3c1b4826d129e255c22b896a8e570a143bb872b0efe1e6e2ba8d770b7d1dfe20e85af0daa31cc68088b08e571ddc09a88470efe1cac4ad8d330e021c62395c3810f361cac735479b883a33fc458477f883a33e4458477b879a33fa3bbc1690eed1de61e687f48eef05943ed46858576090a21fc36b087d0aee28f83210e2a1c2435882bb1c0914fe10e88d904da214410e8905051210e42e489070a7e05943db453f84fa10741448221099a224447a82231a6214fc0c585131c961a123b9c2210f4d1dc61fb83f30fd91dbe46383d111711dae01e8d0c8ed3234468087fe8ecb1eb45a987a088570f344bf41c7881a10aa0dcc1b913aa2de40e38b4083a30ff43b241b9837206ec0e889de83732eac0dc8a0a87fb1da41fe87588ed30bdc181830513dd1d9e4fe82f505e227d23b2ceb113f506ae0d5824c8ec71c0c3848e06820b04145b246b786360f5c0f5462f98c21ada0bdc289124e3954440410382060434012417982f205ec317435f94da0d7a3aec40507391d6e73b82df0a851d665f88c2d05fe27f222dc11708b51d5e1fa85a28ea7149c38345bf9d0e24d218bc31707b916ee1b485ba814b02943ef44c18a4e0852217c42f0b7d05260a484c119c117664df8800879724242ec889286c70b543688c61085a0d8c70b8d5907d60f2a245c0370915173e08785ce8a570c34295474d879a1d720c9c1d903251d2e00386ea88330c3420c472383be1c8a3a3c1cf139d061e01a81868e8b073c53c4743817219fc6ad46698daa181c6ac8c911c2e34a42ba8513022e19a2052c0a511691d0674b88ea89df0cac277473f9b4611e239ec04305911cce56d81c51569017e0e2805e8e6304dc2ff44c5898a0f1a397c33505391c8626f847887bf1c841ef8a92800f098c003472d86e6044c68b440f881e1ae237ec4911c591bee2348c7c8b0727f406c8a8e898b0de42c8439b89c20c6201fc043007e0e6a21dc06900da2d8a09dc13b196507960f284c51941044e089839c837f06fc0e9843a8acf010c757448d8e8612340e281cf168515865b38008891b1dc45bd443b837a276a20bc9db038227f21fec30905fa27aa1adc65d10250b362078566857f38340664279898e12ec18c423385aa366a03bc373078201dc357400784d2001a0cdc5230d21055e3f183d10fe904f61fb835a82630af40558346825724b44c98e251005005649581571321001e137843902e6001c1fe826f087205cc0958015000e34cc137827112ae25b44b584cd0fb504ae1388015000e0dcc216826f0872172409a8d1516c60b6c16e812b027a161406283570e061ba435a85391c02389a095c42d026a2d8c16e82db06e634542ba8d331936066c71c812b19be031437d86b5010a0e7c02489ba802b148c6c485870b061c0c1378cdf018a032c0038d33002a04c435a88131cea1582098c4df0a79001e16680070a1a0c84216813105aa1a4428d851f026a08cc1e383e30d8e0acc1a1413184e215bc64d826f087204c42e4827909fe0afc39f427984f20a2c396841712ea0dac21d44178bb6390c40042bf86d6310a145c21d11b1) (ReplayFast.packedGroup 6 0x1ec428c88d3088218240bf87130edd10fe20f8323043a391c11188c71122213c45283f1087e361c45c4519883e1ec42f24447844202dc340868318c21b44631881b083e09ec223815d017a1b3c3d885470b421d5c24288d30cc61ca474a8519051d1b3e13985aa8d6f17e4331cc611afe22946e888d28a8f1a043c088d48a33151c28c465b81121ada104c2090e99192e2e7839d0a4e0e2a2eac2bb071634da2d5c0b7199504b661c8bf1066a2982082c12d020913e63e78c7f0f9510c61b4874e881f1b54303868302b211021e5c9871ba224e207bc0f70c950d6e05b8834864b3184368815982b2385a191c02911390a1601487c0838f03f448841638f1602de0b48165016e38d40148274826b10341ce839f06ee0af40b140c1881a0fb419281c6816f05a41ad80c1050a02dc2fc8431026a05941b983c30d5e131c2ff870106460f2c1b583690e32088445b43cb9d0215d420e844310923a1434140c182d20a142fc8dc7018222d410e889281830d6c05b82850bf20dcc218813507861abc26385ff0646371c0b2840f1a02175436784f9018208741e544f984422562207c2190f750c8e1b98323081d0d6e14280b71a661b9a142c165016e00a42d584f906b6196c1b4836b0f4a226445b866302d20a12331c4f50196228232dc36911890d6e27c85ab06b634041b482210bf605a4368886d1b560864471435b82d216ac27c8663016e00a41b487e10f7a1f5427a87c9019704cc32d8105018a032c35a835a8cc70da43f844f98cc613e42d5841b0eca2cd4461476587ee23143a7cb070885198e3d484f9883633e40b484f88b5702dc331874f0eca0dac0b4877b0b56142430e88b88ef7115c4548dcd043a222a2d5c5ab11751dce46a845711791d960b4874f07ee106c22186810da2198c4698b5311622294424821d026615d4111889119a6213a3a7c7a90cc705a405b866306d61d3c110894f0c3a115c284896a8e9f0dac05b82210fa616ae21a83210e2a0aec1ac85ab0c39198e20d8cf909f308843ed428989ea1f32142cb351155085e58f8c350752306205bc165016e085c0b4895a842f02dc42841ed9b5624f205bc0b702d207b46e38e5883db0a140f682170a7e390c10e8e3512090a160b4879d042f371c05bc0b7042e1b9c20d874d0d0631cc712877a842f02dc0b487da816f00a414485f908360f343a6868318e602dc7128cff113902de144879d051217e43a6868318c607b410b8c7f044202dc3d54217805208843cf41ed89f2198c0f681690e9e085c20e8765115a23946808cf9050a17ec1b586d10202253210bc21712bd1d3e6e381ed8cc613e43a7877302d214fc1fb895f11ca22b4687859b050a07b468081490bf6089436889310b5e04cc5a447738e9e198c27c816912be2cd46e689528e9f13e414485f90e9e1d96110821d111d085e465821711fd1d3e27c80290e9e088444d84f51b56228a3a7c2211195198e27c866302d21f5a331c77309f313e43318765083a204c71285fb18e61b44341874d0e9e219c373816910f2040414288e690f305a473548679b8e1b9a409c7651026371c29f4813883a1dee0b480290bf21dec44b47658eca05a43a047659b8e00a43b28c730d061d34373466389f20a24331853f1c4a17ec63986d10c721a0c723874d0bf204d47498e950aea093c110821d110d198e27c8dab0512198c014874d0d021a0c3688c731c4a1d945a9822111291d967128d57113d13e627c81690f3913e60b484f90cc7371c2fc44f982d21d3434086d11b561d9411087df16a61f1a27acb5318ba391a1d0c2530f990d261e68662852b01241a442618af61f32025c377033500a6113804b0a7e098414a826d04c213d4113804b005214fc409878b108613e441d841b10f10a560b6880e84c3219c113804b005221fc130826d09ea106c1d183a11012087414a4867844e012c014887f04c209b41d084f50746204c44682170fb61ddc27c8866911b085c4b54813844e012c130881290ff0984136822700960e8444683f50432087445948138742202610e88b089eb089c025853f09ea203c113804b0a7e202443f84f589ea229c113804b00520e8c1d08813119a2232409c21d1d1113d611388a7051213d440987f6914f236c4538227009614fc40748db844e012c29f88a7101221fa453c267044e012c01483a30742229c466c21d1cb9229e113804b0742086444683f104ce089c02583a1043a22b2446c227009639a41d044f580960e84014880902da0e8c27a8e689013089c025802908360e8c29f888d1012396a446c22700960e8401483f704320e8c0bf8e68911300c4341487f82da1e2a43cccff10e30f3c42184571071219e22b895690b70f3c3f1481382da3a223d8c3f507e223223c0c7291ba2229a27ac7790ff5117e05e851887bb39ac1b1896c82ff05fc46642cd843e1e0214ac16d0eee029c4b585bb12ad08562ee8d3882ff0f3446340cf99fe1ffa064cd330211030e0b68834814b19146b484bf0631014632287b11ad1012e21c8cb502ca012c02881690872033c6e540518096319c06180c90206204a025c1651b56012c6aa8dcd016a3acc3928da11bb6050c028849f0aa6371c067826d02d20b342b18294809709b46e68e81016a05a46aa8dc71bb63acc2fc87250836085411d804b014a05fc4338442842b))))) (q (q (q (ReplayFast.packedGroup 6 0x377c0534389826617e420d87710fb610c44ab43638fb6256c0538e250e960d26639877e84ef1f1c69c892e809709dc71a804a84ef012c1398276853309bc0534277937e332a099c007014d012e053826f02660d244df80a7000e17e420d83f504ee012c14c87ed06d2110c34485df1c8e1f34297835584461e5a14cc3f5086204f46e0883a809704cc1a489bf014e001c2fc82090532012c3fa429984ee04cc1a489bf014e001c2fc8209027a0a646e0883c8533029c025813284ef04cc1a489bf014e001c2fc820908360fd44ad87db0862255c025c04b0a1a319c09880cc82670d540b28299069226fc05380070bf2106c1fa8133043a1edc21888f482670d5414c8349137e029c00385f9041208743db88fb06b609dc46f81330b790d6e10488fb05361dd428687af11e10d56053826f053208743d08822853326fc05388e7053209bc3ed434b92ae175c41a4299937e0d2405380070bf208244ad841b07ea10c44ab840d06aa20d42868298826710dc38a83210a52103409981050e0a02ac1a585890dd10d561fa8e6908ae1dda1a4c0a706920d5410e8dc112090d561a48843027a09bc3ff4349937e25aa14cc7af05310c8e3a580a684c309843fd417f82fe25b2130c26110010c5e3d787e6859b1a0c344829b18e6177c7128e47127d0a6e3418d850d110a461298862851b10741fb829a850b0dec2db417f874616fa0aece930e81056621a857e80971034025415783e2055a067c0a90c3d0326021830d18d20e3c24f86250581025e2168096814f055c05380b702da0324067817f02b2107c218815c82b326fc0ac417f82ae032446141598f06205c59a881e819f0fdc1f987a48193033c14680c9014e26fc142841f051a05fc0ae83f7019e055c0ac86bb01361dcc0a885fb18e60c946764159883e0fdc45e88bb1112110401886d50c0e0562142c28d02fe057406780b702ae207422b881482ff033c0bf828d019105fe0ae80a7019e055c378868304ce00c4468415d82ae029c0b687a882af029c0ae841f050a055c6808cf906d217ec630875111ea26fc4c38dfd0795055e0ae828507ee033c0ab80a702da00a4133861d0a0a115c14880f502fe053c2fd89bf1a660424192899e852335d464c83750ad90a160ae80a7050a0a440b6841f0b761fb2148c0a702da0a442d685d88523033c0ab828507ea0d9436286d118c2029c0b6861d09e2167c0ae880102a60564064415782ba107c06780a702ae0a446808cf919fe17ec1b4828d12e226fc4bb832501910a460ae841f0b6a055e053816d0fc60a141fa815d014e05b41b586e502ae1762142c0a702da0a343ff419b94c600220aec0a7137e0574014819b09c2196a0cdc0cf02ba0a34053816d016e066c1668845166a115c41d415d814e05b405b815d137e029a0aec78b10720574422419b843e20320aec36b083a33e2067c0a7019e05744df88cb03360574067828d016e206435188c8833705b43d3415d819e029c146816d02b9058e1b48cf682bb00a444e88d11c861ea2067c0a702da033c05380b7107a099c4df841f0fea340467f85fb18e6264419286690211033e053816d019e0a340ae80a703360a1463f86c50d9a1774680816306c61762142c15d051a033c05380b710861da42fd89bf06c6267a0cdc3f1014e02dc014819b050a1f0467085fb137e0d8c49542858f0a1bcc6d7419b805224a2067c0a702da0a3408480cf0412106c1e68cff0509033e084841b079a033a0aec0a702da029c014815d07a2099c0cd415d80520a340cd828d07e20dac18b8163083e0a1421e815c851b099c053424987e203f40bf42438f1e176c3c641b1836207e451941b187122dca0cfcb8d17fa015c586419b923606c43f1407180e202920bfc41f0f5a11020aec41f0fee1ffc387898e829b20ac41e883f0f16210c07e8348814f0534458815d083e029c2dd85ab029a09cc4b5415d829a0d6a053c14d014e255a0abc41f0b2a067a0a6c0a70442230c21f841f04420fcc0bf8157029a0fcc13d841f0d021a2463085df02ba347c05c88a504ae09244278b3f112105fe110832282af0fcc20f8e470c7a174c0a6410b879a25ea053c10b0b56105405b81570b56029c0bf8290814f042c2d58415016e029c0abc19b0a46327c1bc852502ad029e3408665021605fc2d584150bf2106c219819b0e76148c121836f059601cc2de85751aa20ec40538e5c821705fc458828d1a660a3401480b70b5605fc66d86cf021620d4744844107ba13fc4b586c510a50a3601480b70b5605fc36782910217336c19686810d063184368810b0b3620d40a583551a52385c6ac8c91017202ec28984ad05260a34053894f0e6a25ac1b5819e851b3a2426883ad05190a4e2748517094a1a9a085c68318c61a046308cdb082a20dc48c896f06aa0fd463f85a111d6257c2a9810b0c950a462fc874d12b6029c4a787770ed90a3635285f882ff16ac110817f051a10fc20f8291014e09cc149429184f6107c148443f844202dc40d429185221a02146c5ab02fe088405b828d1036107c36780a7052722e41b5844307ea2342146c17f044202dc340881b1a661ada0bfc2210b5602dc0bf828d1036107c13d8293087d0a363408c61088e107c13d828c888f1a0c63180291022206463f8273103905fe11080b7088e206c20f827b0d9e) (ReplayFast.packedGroup 6 0x2092053c4cd0646001c0188205104e0a3405d836b1226115c4874091899a001c0188911027a326c4144053800e0a640188181122e0ec464d882c8053005401880070052246409e8c9b105d005614c87c1000f02dc0298007030210e401485c9002a00c40538323079e02442388323053200c41c484f5166a04f449c8dab107502460148977133e115c14c802902ae267a029c015012200a414c80310646216c40082891b0e0d52003c01500a600c401480a70646001c1e68e5d13ce04f427a81ed1079014e14c87790645005600a81810196029c13183230216353434086d101862d4c1fb868318e6053c07a8c63014e0a6401884390236387463585ed0aa60e7c13b82bd02e6014c1f38377019d046e191810b1a9a1a0436880c316a6251a061c0a704c6042c1fb83231a9a1a0c639814f01ea1a242ef8c630836029c14c80310872046c63585531a72030c02985cf07ce0ddc0b980cf819e04d2061c2990052030c723893a823700a44b78e471291042e191841b00620a6408d812b02160fd422086810da204a45a981690f0d042e053832302d2042a095c11b0646106c14c812b07ea110434086d116a61f32095c7dd09ea1f3a08dc32308360a6401487d110060fd422086810d1231842ef8d7f1c8e1e3a065c0b70195042e01882990f1a04a43408a310eea1fbc11487e481230a643ed4015853200a40c087f70122005420e84410d021a0c34486d118e6177c08583231c4a2d4c18f80a71c3a294c131893082170a640c087f7002a1074220868318c61a04368809109f22d4c1914091853206043fb8015083a11043418c730256389401880b7012209f427d88e10536095c2898cbf10f90246053829903021fdc00a841d08821a0c639812b06463894631859b0062046c196895d02a631ac24280911b56042a095c01503020a643fb8031064604ac13e84fb11c2095c2898cbf026104ae14c87f7083a1104340812b0fae37440b4878882570a6401485db0fba37440b48242802b060414c802902560c8c6a6868318e60052095c29900521fe440182090645046e14c80310266367c0c081090836110434086830da231cc631811b16a604ac13e84fb11c2095c289814b197e0b3427c414b8262052c14d887c82630a643ca82090f3104ae0c082991b3e04cc084841b08821a0c63980a704c604cc084811b053205640a582090fb9046e14c8029025608240a640cb853200c421c8dc4816f098c053404b864235ea01dc4e7052d00c6191811b0836012c0188435030200ec05b813102c600c429f81ef166a238c47b827d09ea0a6c46e8775019623b201dc04b007600c421a8163005224243dd80a707ea10c409888f880970c8c0188169007605e4053803102c614fc138804b166a052c47288fd11e609f41ad41ef8076058c3db417982c600c429f802911fe052c3dd41638236087401d80a7006210d41c48131007600c41b1853e82b3254c59a87d68263143415d813102b2380a0abc0290b3e04cc084841b07ea261c2188800829b00a42cf81330212106c1fa897f08621fe20a5c3491c49046e0b48030818700a43ef8e6d12b20fdc0b1815080770594018c03b1046030c01d80a70e96046c0a6814b0f160fd42cf841b10e200c20a5c0a702961d2a0a6c0a7000e167c05382690299052e20d814a821709a4085414b87ea20ec218878a823700ec05382711085042e41382091065030e01d821d018500c60188cec80770a6408d803b014e1d2c0a5872b02160a1c48283f503de05e46318a310eea23d41b280310f65052e053874b0532046c01d841f02960a0c3a885d7017e181c63086090d021b5c3ba823f0b362d6c2d885790aee145412483f51cd20e94268831d02ae097c2868d8b10b5055e6318c731a8631ac2f8838302ad097e2eb86a30fd9092605389850a1a1ebc4ba423f8ea2318434087750c0e175c0538029047e09242868031062d09262eb8029130d08fe014898912f208a628687ae83df107c20741798b36107c0a586810d061b44192817918c616c42d781530b4215e42bb84e70ab60a5a0c8c21d12ad046e139811b04ce1edc09e88e68237029c01d874b0a16099c3a88c610d021dd410e834b0f5e253a085c029120d00ee01d810b014e07bc3a5410b830200ec3fb8e690216175c3fb8e690ea2181c639811b0c121b5c20f82830b62145405f8b5b095a166c631814b014e1d2c2bb83a509a2263c3bc87611a8631ac2f88157813a1214232411b80521fe468088cb000e279a085c3cd064500ee0c083ad02660424114810b02ae05b43958e6304520a1c01d88f30e3a239447e83690bd61d5c429823f190613dc2798557095a0a5a01dc72b050e166c20f814b01760dc41e682090d1634840c8862b11c223a4274811b0af215dc01d410b82660424143810a8453398c01482290e56242410488fe845300a42eb842b1cd107be39587b7049223ea0c0c271014d042e2eb80bf02161be469040bb850e166c20f814b07e20f341b8862b1a422384345857901760a4a025c72b0f7208243da403b817602f4518868307e60a1c2cd814b09f60e0c06a80d90cfa1a8426b84e503de0a9c0c0825f045200ea014c04b04d200a2025c04b0796370429f43cb80960f2c14c882b027a1f021e5c04b137e2452067c6f7019e1c921d8c13d0f8509261e68248875b)) (q (ReplayFast.packedGroup 6 0x3c41eb80310176128c265848901de128c02784cb091202b44d38079004a0314251804f0996122409880ad00f203c41eb832d167a0b840d981db046a089c1148147076e04fc11e825b0c52330c2be8697030213543e240f1809e128c05681db099612244d383570d3502b602784cb00f2128c0aa8093004a065c19f80ad1b2a0f241be83570c2502b60278155032e0cec19f834100f2024c01284cb094602b408380f101e60d5c1be850e832f165c1378d0482ab128c02781970946132c2448155046a051a0cbc1fd032d055659e804f0946132c244813110420b840d981db051603640728a8f028229d414c8381070e2ba46c78a91067e0cec26a8697195a09dc1d1815485330c44547428b967a013c25184cb091204c441082e10366076c145858302820a6417a82c907020c4634e827285eb0b841588341067e0cec26a8697195a09cc13b8387074627fc0aac15506a614f2145cb3d009e128c26584890262208417081b303b603744e484d50d2a1a5c2be8cad04e60e04574832d030108a61458d4681e303c41e440e1918608844ab40a39362028c0b78c5a814702dc05140db894208a2069c0d301b6038450642a384421e8a14cc9cb01ba26f214ac295109608844324295843e088c455412982520c6c08542938666370a147c409006107e64a286b083eb07d451781f714b507d60fa81f916bd0a3652380e317a50a2e07280df147d036e06d80d7135509f618c82f50215099e15e8a3d065e28fa12fc2a3021507b621383fe82f30a7c156828f1ac1042e13e894f03da1f8c12f89770216099c41c8179051622e4138842312e90a2e13e8221129d09f60b8810a84cf05ac085425f84be26fc4a7425f82161b0c229425784ba192414a8d4a848b0f8c75b423f884e1bba114c3230f7903f607e84a084130c8c3f4809f117d07be19a8333158d05e60f687e312e205e449b84530142042c361824512ed07b60b7810a82f3042c0bc83b312ed05e610e88f11c66088c43941678582189c161402d80ae07140164165881a11e43588ccd088905667128c7b080104ae2e28474807705e401d829909fe05642ae812b0ffe088c44187491c4a31cc31c85fb0d86267c3178e47128d05664c7816502b2170a0b2c98f053205940b38991016e1fd40b5842301e9059e14c846b02cb25ec0b282990d8623ec05b87f51a7217ec6308db10dba03d20b2c97b132210844c7803b02f202dc27f87f504fa13d436c821d0efa16c449e88fb04ae144c65f836482b30a640ac829902f204ac3fa898f02ca25ec2358423132105960bc84ff04f60e8c09587f50076263c2ad85570532028469c85fb18c21b44111836502ca264436f84251a52385c6a0824508be16c20b2c5c1192a14b447d8219118d00ee0bc803b053205940b387c0807703d401d812b0f8105e60b8829882cb0a6401d815982d603d201dc4ff125224842ac855507f61c9c14c821d11b20564361890d125636fc09286df192217c4256803a82b313fc494829902d603d414586c3125638cc11181ec823711a42714053827216143578158800f014c0038271014e087c10482670235001e029800702f237340b28509082609c421a80c3064238dc33d8e0b0ae617bc754804904da18640d78e571a3905e60bc8052800f014c003817984ce0242003c053016e05e409981691c6a0a4c003877d051905e60298169018617e405b8e3504be08fc0f781791a7237d42fd40a38646028c1144307818605ca17ac2f506220c1c18b89f686cb07b4441436388d218ea0f6c87b0aba217205dc407064202ea08dc22103e2046a051c0a3013e07b21adc4bd19ad0d2616f8e8e84cb0d24132434b84d209c43cd43498c0201346324331880a1ae2192c4db0e410c8e0508cc4818705ac061431f923e094c49c40c382d200546e380c2863b0dfc76382c2862f0c441768a0486230bd4183830305d627e2183c307060a15a217ac76705ea0c241798c10860328445e442cd874e0ea459842bd976e2f3c1988a428577012432b42a78b7e05fc4b1429f880e1b6c6ae428f9d5218642fa41a7880e19ea048c09102e5001e0038031051d001e00a80310122001c0b981a701850a6e18880430c9105ee0fd872e800f001c0bd4281800e0a0214cc007146900ae003802a852f001c3114293800e38f2147c0071c7d0a3600389828513001c1e94283800e0f5213bc00707b109ce00383da84bf001c4994249800e250a121c007131908fe00389548453001c4604209800e21320f7c0070fb107b600387ea83a3001c3f9418d800e22020c0c00706d905e6003896882b70a1c212829f0daa181c6ac815b0aea116a0b1c20b0a3e366a0acc56f0aa1055e283818c82a7024c720414f8b821592076c32901d905361bf804d08c1052e03682ce827b001c4ce4135800e2102099c0070ff904c60d1871b0d3d04ae0b78090825307441fe81290eb20bec5fe4129860e0c0208dc00710d222ba085c00712e503d629d8842819f087400a40cb800e240a061c0071b6d02de0b780b6817710a41f640b782da0242053c007119d0246003826f1b5a0052029c007133500c600389668053001c493401592ca001e0188c9b1d4e02dc00a80310052014c0488c9b07ee0c8c20d80070062029c13e813d0446201c05d86d50dae31cc2e9863702a102ee5a9828f1c9e) (q (ReplayFast.packedGroup 6 0x4e7048d0d008a3aa418a80130556051a091c0a3080e0174286867b094e149c18589d681470374003816f0146048c09f8153026613040b4413f80ba028c09180cf01c629040a181451442286409f8169031a20f42938121046617e209fc385070e28f42b38a44826729fc0a28a73070a0e1c53d85671501048e003816f019e01740808229023737244d18d05012601243028dd5027d028e003816f019e037441880a30446046c36180c08237255c3ed896d0b0234e2051c0cf1062028c02e41098982030204ac0cf012a20c203ac14300ea0292080c4c10052030207ec3410211030669882230436239a051c00702de025643581010f2d017602e8029000e033c04a80a301fa0a64060806d097a0d3465482950dfa046c38140c18d26052406040fd8146025402e8007005205bc0918d6700da18c423b84bd194e32a427181330926124437e8dfb03360c0c3d48a6515ae03f41044123812a028c34980cf024605266918de88247001c060cdef0ce9028e04a805d0052001c0608e8d0292028c4fa81d113d6125427184b9097628041d385f9084e048a051cd67097a138c65486fd0145052606f810b04d6292c6b38a548183039407189b303fa04c44d78d671359025602e8007012a03044d3827d06ae150429e85c50b8213c40a4816d01ca26cc08389b482db297c4d8818114c10526003802902de033c07180df082e08a4065c8311106218c3cb886b110a36fc2f840c1812a017406780cb00da022c0218135029203040718a830dc60a6c54741499bd20d5c10840d9853221da065c05d0292032c6dc804301b1052606e80d514be04f652a825b14c1036604a805d019e04d40658de90a4e036209ac0dd01aa024206cc2111bd20d7204ac05d0052001c322827d1bc601ac6c684c901161b0c021814300a217e40788259014e075407181f3036a306202ec007019e02540b7805d01b237fc68280490252364c691405d812a0364003840700ba012433d8d5f021314dc094405d812a036400380cf00ba01cc6af89d70a6a09f202ec40701b2024c6858025057e02ec1be8377021229b4167812908ce0172084c52713ad036601e8db8812b001c0b78095007a022c4d1806d0be9032e06580d9151e07f454540d9820e096c54340cb951a2a241068a94812b001c014816f019e032c06e80d9104204244d18095025227ac26081d1100a27d405f85e7097a04cc0b4825f11c6088c42a41338a02180204ac9a300922cec0588301012a0cc2084c0d901ba10a42fa8e150bde357c32288050a6a02fc20b88588197032c0728a8d021609ac0c08a83150e359c54740cb938e27140fe8131020e270c4e08d67139103065078a1305362852053c0a7149a076c52b40a784b60a6c52440919496298414d8a5e805305c400340159c760262003c09104c6029c048816d026602440608015000e167c065816d026a35e42fd8c61005210bc0848d7f049100a62fd8c6118e6024413180cf052e00a409e81491c2e15d47248280802b030409a80cb002a38cc297813c8293109436a86070b66323c6944135819e04d2060c21905fa0242014c0c10b3200c409980a7048600a409a824902b20a5c1128148807700ec07a430386060c1443582711cbd0c161818223043e09c44584091819e0242181c365044613fa180c42905fe186432642ff885215cc3208cf4836b06d412d81d1181906d662481db180905a60da821d0446215a067c16b1936032c0b480ce83e7218c2bd8884829307cc0a4418d90c2088c4984015831a088c10f801505fb098c05342fb896619ca154c2a904ed0be6122801c85ef12a4172c2770cf20b3212cc9cd04b22f041d78bda84b30ea418040f384b203ca13dc2991075088609889e4820309ec10e82230442216442786c304e2221444184250806108c092810110ee17e469c86030bf63744431425985ca096462742f58aa631941b242f38086059a178ca5514be0ea451342ef94ba0eac51242ed80860ba416142eb85d60bb45fb81d118650bb60fe819718050bae6108be90262305a174c40516d10b9e6058131188d07d60cd81b103fa07d2172c3a9074e2cca171c36117c506d639c88e4806700cc2b0810702622e3c0da8b5685c30b84267428985c20a2213bc2e104ed01fe170807e85a30b8467542cd85c20b42152c2e119f9042e17f810a85370bf4085429986ce042a145c2fb02150a1617c810a84e70a94085426f860a042a135c2f30215096e178810a846b0bbc085420d85da042a0fec2eb021507be174810a83b70b9c08541d185ca042a0cbc2e302150606184810a820f0c0c08540f1820e03c2016c4ab0059007e00f828482e7125414d415f809a0b0432483910c49025e061809682ab2b540f78a1c82630bdc08540c187f6100c0e8407786e601dc357812f0181041e1668b23075e3122079cc2b18422c641e383ab0dd503c658a8c1d075630a2077c37d0a4103161db83bd067902b602784a30996122405689a7018a0b24077826f01e603c42d483c881e703bc02780c509460b242658489015a269c1ba847906ae07fc6d140f182be0f24202826302e503be06284a3009e0b24265848902622cf40568229134e0b840d981db07ae00c435f80ef041a3a0c088838b073903be1358227070206bc11e8c5b04b618b466185d10d2e09cc26a8a6a818b) (ReplayFast.packedGroup 6 0x5c1c986ad16ed0416003804301760b0207ac007028a2b8c0a18b2b17b6010c04482c10c920e0407a8c4f071e02ea07ac1b301d2061c1ca8b7703b22e9a077c99f0af6251a06eccaf09a502ce16a8312816332a400340a78396074c0e44093864210b40fc40878bce003c32b407588120cda00ec37b0039014e42e88830f2e390c43d4047802a04e429a8232807f137429b853509de1b1a00ac087001e04e4003803f008e02140a28043008200f4654801500ea1714029823b04d206ac69e84a680a7011c0438085002a00f4020800702e210b409c805300aa080c29986e905b6366a03ac015010e011c003803d008202140b885370406015200ac087008e001c01e8041010a00fc0b8842d0272113411f8409002a163403a84e30922024c6918e7c8127197c0d64075809615140d6404b8ade04842468364808f021c0038171085a04e40238d5f089a3b2c03a4047807e001c21681390896024c00e80470252012c1f68e77069e14f2023c007085a04e404983c50b0a007416d844b010e00fc0b885350a6e17146d1875f00960f2423c83250692125c0538303008e3982053c0ef1041024e09c81050125025604a80ef01ca281a049c08702723b2c0944087800e04e40588245010e0b746cd8d990a6a02ca043c0870272024c00380b106f600941228379007e02dc136810101ea03741348c690ad6093c11b8499076a069c05a80a7023503d609c80f504f9024e00380b106f60094122803f085a04e40458147012604a4082c5351b3603d61da824e8127053418e8093049a358470a85fc810f001c05882450b8a02c41bd8025000e09141bc83eb02e2021c29a8d6d0e0e040429b80931c6239f2043c03f01620f8c1f5837b004a001c12280c3027203d423080a90126395c2fa83b5007635840b8856f020a2dbc043811f03ee015466988091121047e5bc8009020e2dd2082c533034d03d601f80b1058604a40458007029e001c094803f0ade0de40b880b7018604e408283b51b36366417585130a4e1c2405c815301ea055c310815c820b15bc669803b02460a640c888f4816302c4003842d02720f142c2801d016e041408f412398762fdc14d8c32823f357c08f412198ae31440838c42823f0b6c2a0854306ae1ba405a83de820b001c0b88d5f085a113401f82c300ea051409d81390bfe022c1f283c50b0a162c2ba801d05b6030c19284df0ea6146c3818d6d017205745ad880e80eb01d409440b1800e10b409c83c50b0a007416d85ff007e05c405b844b00960eec1618327065211e401280b10d8204ec0a28129092e124c24883250dfa046c18180ee807f001c09c810506e617fc01f802506520cc201fc007080a04e41b9810f007e051a077c0ef0129046e0d880231185043613781fd026227a2084c5c5000d040e1c38caa820314d429b84ef064903f65e18173176103be137813113e1029e05a8c5b014e02440fe8a5881bb051411d866d1d21032e2b78c20818f32bc17040c1880e0b1a057cbb31796042c4f14095812a2fda01cc039055d028e0328d26812f025c5f789eb04d62f8204bc097021607bc607409793ea07444fd409593fe042c6194087987e314c0838c4c80f30af4149826680eb01d416f803080eb10142088306806300c46038c3705162822018c03117f609bc4f940318262042c501401580620f8c09c83e1078a101c043814702e215d41e18c9f0d8205ac03a8e91021a01e4081875304d202d4407801502b9021e018844b051e101409c83e307c20f14203814504d23a44336823b0ebe34f42a14075881600c2039c76b01f901c627384e480df2f2c0718a4080bb109c63087431a5101566e78055043e21aa02acdcf1161014610b84c507560e9c5884013818208040808055000e01742c9842700de014406382d5003e09e46ea80711c72082c09786ed0282004c0df822919820adc11d8009060621741158ad6803f021c00f865c80e3164c16a842704f2375410580490dd901be2c9806700de01cc13c820a80a3092c0284055820201c4063800702fa017402a816f019e050c03a8013037e025c2fc81f30196025408d409788521bb416a8d171baa26841ac837905721482038c055000e033c02e81011a5e025c68b8245028614d4722405580aa01c40844055800e01746b185f902fa028c05780cf01960a3441880dd01c628ac1d4811f02422974322830d0c6228ec528805514e1037658f83a9023e048460c8645061a18c45cf8bf900aa30f2065c9b91402037c53340af80ba358c2fc80af01ba028c61a40af80ba358c2fc80a3152e30d403880e314dd028e0f9822302fd01c603880958126001c0b780cf00ba02540578d5f080e143433d80a30d36129c1ab80d10167019c13e40a38a6a359c4eb4095800e357c0b780ab19ce14dc14f4071800e01740b780cf02a6046a009c007020201c4009805d012a028c18a82b70b71028e04984051ae209fc21482d706ae0d44051839f0eba0ad471183750e05028e67280a308c602ca051c4dd1c361c0c2f1409585623764094834309ba10a4190871502c901c611480e501c6040402e8071135206f4003816f0129004e08080e301ca017405180130452001c20380cf02de01c415689a909e206f42358e370195004e0098006808b033405d80ef13ad004e02e8101019e05bc00981230181)))) (q (q (ReplayFast.packedGroup 6 0x35406180b7005e034c00a80bd01c200bc044829917e62e2c23e8bb3005a050c58540bd865a02d40f88e41011a37240448299010a06cc139825f053620f454680bd017e03845cc81770956068430b860f09ae325c004818b022a2b4407485f681c3149c34740d5816e00bc044832d0d0e0a6406680d3010a06cc096823717e22a3c6e48e41016a09cc12f808d018620f406a8b9b0cda39bc0048ec3022a05d43068ad30286001458e40d5817e02f4616808917e2074460881f1002a06cc05b83a302ee03540048c970c1a18fc241819d0342046425a8b1d077e30f206ac17717e202140c58bcd022a2b4c0a18b1d0d52090407d87ca81a70cb41ab815300de04b2066c02f0a7903160e88c1080ef04d4541406f80ea096c14d8be080bb0174025802f00de072c16f8e8b023e0124156406f84d200bc02384bd00ba138c05b86c1002a01bc03b818f05ba009419480cd028e08e406980c50775034e0e18551020103360a783b707da031608f803081270d5c4d3407783c206bc0d481a7016a39842f0406f808e12f402e84e302561b04025814f0e4602140408025065205140a1823b0ebe15ac3648ce480bb011c00a81b10df6005426f86451bf6137c0a081c30a6a09a41088846808f01746fd802f029e011c09f812103a60f941e08dd70ea9011e095805d008e1b04025814f0126031425d875f0b22082c2718379028604dc6d0826900ee009404b806f05320382062c14f078226840e985351bd5024e09586c1005e053c26c820b028604dc18a8077078226840e983790a6a143a03bc14f07721d7c11d8ae900de330202ec047029e050410d83c70976013e09f820a808f04e4023821a809700bc0c6812b027e012c29a804f00ba05f403b8563012603fc10f84bb027238e2049c495097a1cfa03bc05d009604ac027814906e6053c08980ff1a5a01dc4e983c90092269a02ec04b0256013c0a0810f043e34cc4e9404f829e00cc0bf814102220614357404b809600cc0a281288097024c24f804b02860392025c093093e0e5c1b9804b0292053c0a38137025e0efc02e8cc1009e01dc10c83ed05b20cac23c8563015a065202ec3730096024c24f802f00ba158c16d87090e7d01761b98093072e051c0a78139009607ac39b8e19077e063409f812b0292033c05b8077019a01241e480d31062217402e8291018903361cb814902560dcc3968218818b21bc0ad8792812705f40bf8373029e1cc407686b480df020c63b404b9d56050c13e40419a8217c406a86f4805f03140a280e70066050c095802909e202dc0a78163005e14dc298812102de070c10d83e507de1d7c0368723061e3a7c11d801502a6010411d804b00ba01bc27f85a50d9a255c10a87da80df0e840ac81da80bb251c129896a809701bc76080e3026228f2020c9290b461b342ee891f1a721f02017c0c5028a039c01980b3005d00ce1b98208805f00540b180c502860514095814f005e05bc0e184eb0a82149c34785230df638e428881ff1a1208ec025402f818a050c095814f006600bc24c86d30ad500ce08f8163018a050c0a78015027e082c049806d0a66039c0a2812b019e00a405b812300ba0eec2c8832908e632cc0128db3010a01046f1803303d90176091812b029e0f14319837906f6054c01d86e90476316c0208091019a09ec0ae805d0bf639ec14c82a282c703140a181631ca5048e09182e7020e0a14601416588ee00cc11d805282c7039c6798015018a050c0a784c70b0e058a073c0c5028600a40a780430936059407282c916de33bc19c8089078e07e42c6801281cb087c71484c709110316072822101ce08fc13e80c502920dcc1e489a6818b39dc5b780c51d9508fe0a78537031a05bc3ad422181ca053c72285370a620c2c4ee8120815b07a405681ea815f02bc11f828b044108fe4f0826f1769039609485371baa00c206fc0e514ca037c4ff40e581ca038c4db41db8fea25ec37f898e8057076c11f81fd005508fe5d981d1177d08de6228c09026230e20edcbc11796065c5da407580ea2fbc5f1820d17f901d603a8c0f03b630b203ac197050a3072003c075000d007600e80068183030400341a7834e001a114c677000d08961798006843f3ae4003421b85f2001a10cc2e9000d085e1768006841319bc00342018602001a0f9c2ff000d017602e8006808b011400341ef84fe001a0f6c2f5000d05e60bc800683b307b400341d58eba001a0e9c245000d072e12b800682cf059c003412b8256001a0e4c265000d070e11f8006817702ec00341bd853e001a0adc15b000d06d6211800683630ecc003405980b2001a0d6c9d7000d06ae2fa8006832311ac003418d9452001a0c3c70d000d03fe07f80068303070c003417f8c02001a0becc65000d05c66b0800682df352c003416b9abe001a0b4cd5d000d059635f8006829f109c003414d8852001a0a4c405000d04fe2e080068267171c0034121889a001a08fc44b000d0416224800681eb10240034083880e001a015c1311761005e0a2814300862f6c5958ae301ea00ac324808b002e01ac6278395174d00ae0a18b2b17b6010c1868c351846018c25481d5054a00ac2e6832d0d320b2400b8c4f08fe134a00bc00701ea0514571814316562f6c02186bf071e0414041830d1846018c2548429054a333432783290c1e) (q (ReplayFast.packedGroup 6 0x6425b806500260e8c172805480af1944656827680ab0024002801f0086051402740198012001400f8043028a0064027c225006736e40d540198032004c0048143000a007c10f8173028a0e8c0178033162a2c5c25581c508fa037413b4033843e05cc1d18061048200cc566803781d20aa2019c05705f609da00cc01302860014004801f078e087c02182a1028a0e8c55d8afd01fa12ac00c802f178a11f40138bc7093e04ac6464027870e031c14440198d3e31a45a38bc703761c5a009c0050012007c0a18145002600645e0401f808601b4186808a8033010c0a783a30032022c21d806d02e631a45898acb183a0e546104019861a14ac589805f1595004e004814307460b2c03284b7043e05cc0098b011646071400c82cd005e1734592869908fa134a00ccb23041a2c6a009c00902860b2c10f8173096e01940a283a300260b4c12081990ca2195468c84b3024e016c0748732802700240a182cb043e05cc25b806507462f5400982cd005e17345eb869908fa0704269401382e62f541068bca8013050c0028009046600540148012801300bc0048005028602dc0a78019003e069c291851f002a39041058477001500660a18005003200bc01385350165009e10d830f0a85000e00281430f7e0054001868d1bb9002e101811a800705140a180050f7e005411e80270012000c56f8b27006e03a41d1802f1862312c243832f05a2190c03d812700c6307c187853c8007050c00287bf002a0b540a180050f7e051409d80150cba08f40138009006602dc01483a3078e3aac2ba858506de002c0018bc1157e018c257803f81d200e669582cc801701541348271060615bc5944003811a000c031805504d209c418180ca800708f401c8acb095e0b3432786511916183c68c81270016000c075803f1556123c554807f065a0fe40278ae1071a15c433084990a9201c456e404f9556154c116823b031207c405a80db143d00fe35e8312807300dc07481270be6346465c84d70ca2122c22e8175059a2d740c98c20804f00240028143028a0e8c5da8b0d159203a401c803f0f7e00540278be3004e018c6008127095e346432882cc804f00fc002868d004d013e0a18005007e1efc16a8014807f050c0028009176a00e40a28ac9161a03a406783a3171a018409385cb1a32186c328819f007e009c391830f1bd22d5410281b7033900fe1d180a317c500e6586823d04821efc5c6402780122a140028027007a00e403682d5011500e60a18d98804f002452680d717dd0026002803f00da013c045803d001200e451e802714f6035c5d94027807e001402780090072050c57d80150c8a2df41d180cf028a2ae40138247177639cc08f8bbc804f018423b8b4502ea03a4036808b007a28f401381610be6172c26b861b011e29ec6f48357040a01dc5dc4039801200fc0368005009e022c01e8027002a191423b8145028602dc06783a300de00e459b8ae7145a05dc03080e90482049c2f985cb09ae186c0478a771bd20d5c1028b5900ef12c40d240398052033c05b814502860014019804f002a00fc23b864500da022c01e800900de009c115883100720e1c03b879710ba218c07c80790482288c04f8269109d01e60ba8af3146e047404e809f090618340c14077839e06dc5c78b91097a1402037ca9f154a2abc50d81b704821e4405080b110bd00e64ad887b04aa24f2004c039009e04c401f806d000a022c01e80150c8a11dc0a28033028602dc058802f001201bc5508ab302aa09040db885e80df04c41c2822b00de28e40bd8b9c80df06dc43a88610f2a02841208a268073013c098803f00da0014045803d002a191423b81450066050c05b80b1005e00245c08a3f00f22af457f8bcf02ea123c030838503f61fa401c829d013a03da027c2d5007f013c0598143003a013c32e8eab07d60f8c1e3814f097600fc090404f82863aac1f18015005a06041e384bb029e013a016c02d020e01ba016c02d03fa04c45f2402d818a2fc200cc0110032022a002c005011200540408085028a02dc014814f03b20644011802f005a192434f8c690df608ec696837b0a9e00940548274805b00bc0d38005828a022404281670066005405b8029000a00b403b805d00fa39bc048407d84d2316a03bc03300ee2f2c568831f12a6071c3ea40778066255c18f8bb3157a0e144bd402d828a022404281670066001400a80b7005204ac01689570262041c03b89390fda25ec4c2807d123d01de02e8269016a316c527402d811204ac0a2808502ce00cc002802f002a02040a180b7019e00a401686c100ba09a40128075016a14f41ab8098805b15bc01d812317b22b8459481df03ba2dd45d2822b0482242a011c02900950016044832d0d0e02140d9802f016e0a6401681df03ba00240ba807704e6097c01181f10406325c6e48e4102a639bc3068611011a083c08a8cad017a29f455e8143000a2bfa05ec0bd151a2e64568822b040e235a05ec3a30505008e04480b7005e06cc042832d0d0e0a6401681df00ee097c00483a3016a008c0cd8c970c2232b41414077865a2ecc03b8a4b04060c8a03bcbf3001207dc0ba8dc91c82054c737808d1506045456380350306050c3068005161500b60448299065a1a1c01780b7019a034c06a802d00460a6c03b402d8112033419686870532) (ReplayFast.packedGroup 6 0x4600d80110031007e12c80f1041a041c0e28b948033006c00c827c8037003c00a80010bd2359c00f801b032238dc06781d7016e22143cb8883036a202a00dc01f1ace00042f481a31c320362007c001016e0054012800f0bd2359c00f816d0042068c00d40219ace005400f816d000217a405b8083055a14340df884f013e1e5a007c025000217e40078021003300646b24021800217e4012800f04fa00460218032801f033c000800f04fa010c0a181450582014410b8363027e074a007c6571aca004400784bf097208440104025800217e405b8015004a00b4009814300a200be25d805f09c5009601280278c6229b44d34025816217a4094809108ee006e2b08797014221da00ac01b007a02dc00a802703e600940a9402780020054013802d0dd6033c00d803d18d2192459d869f08d2119c0c8858f02860514079823b00b200ea013c01b007a00540178e8b004e006c01e8001016e268c0a98200805f006c01e80b7005e268c72086590116051410481d306ea0402017c015004b0534342402380b6191a00dc001002a006c13e80230a6a015a011c01502d6006e00982bb04f9005600080b7002a006c0418ea90c3205e40b5807302e1005600080b7002a006e4d182cf0bce119c750812902a600f41004015819e000428680ab034e0c840a6801b0baa1892000c14f008e008c026808302de04cc000804b002a00bc024833b01523a2c706827d05ba0092017c04d005e05a200ac023008e01340a7816f0266012c0008083005e02dc00a82ad0d3e053c0b781331c1201247548e8b1c2a17bc0f28846809b02dc0118047009a000c02e868705be2cec13e80930a790176099804a809b061c0d88023008e1b8473b822904ba119c161800f16760b7c34381a3002a013462d826902ae033c6b4803b0372014a026c047002a008c12e86fb1cee2cec16f8687018614e40e1816d0a26045c14c827b18be261a011c12b0186008c0238029000204a402e856f00760252023c14f00c2011c0b785350d21011e0008dd500c21374014804b09c20004095830b05922ba4023800f00920134765856f0272029405381ed01bd01860008e4480bf06c41b1405b86ea152c0ea4057864205341af81ac80ab03d40848710803705a405d80490c9211a4233801b058900de01b8a5e809f013c5c5810b13b5013e098826f13b1011652f8a4d032e295a01fca5503a2292a01cc0030a8100261718009074e0ea458740098ce22c22001c0030a6e00e2001c02f001200bc00185a7093214dc082811f025239dc30a838f199a003c1e4834f059e0d2c01f40098006169c03682cf08da09a43cd40038a6e000c233849b025201b400482ce807f11b428884ed1d3d000e29981090a6e047c01f806d0a06048c001804508ee033c0048145059e0e7c1ad818b0075000e01f8503000617a2022c11f0a6e14cc01f85030212047c022867f073202dc0a281e302c9011610880cf03c637a201fc1291cee18545a881c90022003c33f85e90422033c0684039805a140c13e403794ae083453540358a6e14c44ee8180805b00b403a40278026033c01e8083035619ec0338d0b0922011200ec083068e0d1429b83e90241004e04b810d012e004c4f6819713ed006625c81ac8027025c11a828b17c500163058b12800305140a180050012007c10f8eab003a0de400980190002015432e802f004e00dc5ae8b950a562b2c3df8035047a1d147268c20806f00140048143003e087c02a801d0cba00bc01380010032004c755837902e605141d180370f7e08f4726823b00722a9c0818b60807300e45668c270456016a01cc747039e00fc5674037972e2ac459c8393196209da013c6ab15d202a406040018012001400f8043028a013c1d1814502860024002801f043e05cc0098019000200dc01383c7005e086c01c8ba315ea2e8423e806309520b342e6869905c100e601c8b9b15ee015c2278459095e2ea46838bab04ee08bc1c3855e80af015c2ce4039895209dc33585d119d21a64166806315f211f41704037956a2a6c55b806305ee096a013c001001b050c12640018032050c0028009003e3aac1bc83c70aea087c0b9801d0086051406783a30d6601ac3df808b004a08f42c5808d1c9a08ec01c800d095209dc3358ce9059a000403180370e8e2bbc23f8026806f2a643a28aa2801b0e8c0068ae5155a08b44158667125500360068aed00c600da006c22b001a2cbc02dc387124100e601c8b2315b62dc4006c06301d2003201cc03915562b840e7803f845a217201cc4a900722bac59480350e8900e6031803e8033004c0048143000a007c10f8173028a0e8c00c805b17062afc5808bc117aa1efc0748063095208f401c405b82860014004801f003a006432e808d0026087c0b982a1028a0e8c02d80fd170a2b0458186b30f7e03a40318b4d047a00360b08175006a003202dc143000a002400f80131d560de410f814500b62dfc55d86b3168e393411d8bc7070e08c4490405b82860014004801f003200bc00e865d00263aac1f583e3078e087c0a283a30952016c3df823d00be159c39e847b00c22f445828ac30b3a018c329406189520bdc03180271539017e6f284c9029e0acc363851d09dd016e1d18af100c60bda00cc0130012050c002801f043e05cc00a87bf17062dfc12d8b848027))) (q (ReplayFast.packedGroup 4 0x2eb45ee8c5508aa2cc2005c10718822f4c58f8b9f072a2b62004c0171891001e00a800701060ab40d6853302d5001e002800904fa010c0038003016e0054160815718b5002600a80050012068c0b4853702d500260048007016e005401a81f50406269c19181bd118500260038005000217e432c81730322050c0a2802301c60142003c00500060054004800b03be1144003400b806e04f40fe810714b10026004800b14aa09ac4d8400b84de07f44d7400994be295c11a89b2800f001400180010bf200540f081e30cb205cc0c88143028a0bc401180070902295a003c1fd05dd00160018001002a0014016801303be001c022803f03fa04c45244007802a00b400e80b718b600d41014005829a02c400380270252052c237846709860d6c01c876280070054000800f002200142f48009001618c425e8003015e138c027826f0262125c0db89d0801717a40948477039900260088015016203640074003816218c425e803109c6000c24b800a800b00440098145019e00b400284bf09c6124c02a8dfb073e00ec17540058022004c0a18015005a0074015800f000217e400c8251001204c40cb8299000a24e200cc011005a00040174011801e00042fc801b0022036400c827d00860b04045806900d6017c00f4019834619646b284bf014d) (q (ReplayFast.packedGroup 3 0x42fd8c611b62360447380b90a4e084a001c1ef0006002400540038006001c11180cf1016088c44280030002088c007800d1105003e05b8354801b088c10e84030dbe010422b81250af215dc43b8c910e1613cc2a6400b816e373c111826900a5000600086ea8013000c003c4e1011204a4056800301120e6a002c50d02d1000e01480010006001400385e90012068c04381e700861c7c0a5400980060014003814d000217a40d985f9016e005404181911c6e033c1568635064205ac27884fd0a1a14dc0f4849d02be1b2c20c80c9044e0e04006800904c20a9c0778d3f0be2206c4698dbf114900260a180090016) (ReplayFast.packedGroup 1 0x6c400180cf005202dc41a896d0fb60a1c0f7896b080600046bc8d3902a222c44ab809b0009000601480cf106a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21457 : (runProg 6 (evenMask 217) (s21457,get4 s21457 0) p21457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h80 h92 h94 h103 h104 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s21457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5191 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u94 Z1141 94),(R Z6861 u104 104),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u45 Z2338 45),(R Z7750 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3456⟩,⟨⟨(R u76 Z175 76),(R (R Z5409 u60 60) u124 124),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u29 Z1566 29),(R Z7125 u92 92),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2525 49),Z3758⟩,⟨⟨(R Z483 u12 12),(R (R Z5574 u60 60) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1834,(R (R Z7346 u92 92) u108 108),Z1834,Z1834⟩,Z2769,Z4258⟩,⟨⟨Z903,(R (R Z5804 u60 60) u124 124),Z903,Z903⟩,⟨Z2136,(R (R Z7580 u92 92) u104 104),Z2136,Z2136⟩,(R Z3024 u60 60),Z5057⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5224,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z6921 u92 92),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u45 Z2394 45),(R Z7779 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3566⟩,⟨⟨(R u8 Z262 8),Z5445,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1712,(R Z7180 u104 104),Z1712,Z1712⟩,(R u113 Z2557 113),Z3820⟩,⟨⟨Z531,(R (R Z5635 u60 60) u124 124),Z531,Z531⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7376 u64 64) u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u120 Z2820 120),(R (R Z4411 u60 60) u124 124)⟩,⟨⟨Z959,(R Z6369 u104 104),Z959,Z959⟩,⟨(R Z2188 u108 108),(R Z7612 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3181 u30 30) u64 64),Z5090⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5304 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1368,(R (R Z6985 u92 92) u108 108),Z1368,Z1368⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7815 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3620⟩,⟨⟨Z317,Z5476,Z317,Z317⟩,⟨Z1759,(R Z7242 u92 92),Z1759,Z1759⟩,(R u113 Z2612 113),Z3866⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5695 u60 60) u124 124),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1969,Z7498,Z1969,Z1969⟩,(R u120 (R (R Z2891 u88 88) u104 104) 120),Z4563⟩,⟨⟨(R u24 Z996 24),Z6738,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z2236 u108 108),(R (R Z7698 u92 92) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u120 Z3298 120),(R (R Z5124 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5356,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u94 (R u93 Z1527 93) 94),(R Z7010 u104 104),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,(R u49 Z2500 49),Z3707⟩,⟨⟨(R u8 Z366 8),Z5531,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1818,(R Z7275 u108 108),Z1818,Z1818⟩,(R u120 Z2673 120),Z4151⟩,⟨⟨(R u80 Z759 80),(R (R Z5740 u60 60) u124 124),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R u103 Z2028 103) u104 104),Z7536,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2978,(R (R Z4661 u60 60) u124 124)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z6829 u92 92),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z2313 109),(R Z7733 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3341,Z5148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5197,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1155 24),(R (R Z6868 u64 64) u108 108),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2358 109),Z7754,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3465⟩,⟨⟨(R u76 Z187 76),Z5420,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1606,(R Z7138 u108 108),Z1606,Z1606⟩,(R u49 Z2529 49),Z3764⟩,⟨⟨Z495,Z5586,Z495,Z495⟩,⟨Z1838,Z7353,Z1838,Z1838⟩,(R u120 Z2774 120),Z4296⟩,⟨⟨Z908,Z5816,Z908,Z908⟩,⟨Z2156,Z7588,Z2156,Z2156⟩,Z3043,Z5066⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5238,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1310,(R Z6925 u108 108),Z1310,Z1310⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7785,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3583⟩,⟨⟨Z283,Z5454,Z283,Z283⟩,⟨Z1734,(R Z7207 u104 104),Z1734,Z1734⟩,(R u49 Z2578 49),Z3825⟩,⟨⟨(R Z537 u12 12),(R (R Z5650 u60 60) u124 124),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7380 u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2827 103),(R (R Z4459 u60 60) u124 124)⟩,⟨⟨Z968,Z6718,Z968,Z968⟩,⟨Z2198,Z7619,Z2198,Z2198⟩,Z3196,(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5316,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1382,Z6992,Z1382,Z1382⟩,⟨(R u80 Z2471 80),(R Z7821 u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3639⟩,⟨⟨Z343,Z5492,Z343,Z343⟩,⟨Z1763,(R Z7250 u108 108),Z1763,Z1763⟩,(R u113 Z2616 113),Z3875⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5707,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1974 u104 104),(R (R Z7514 u92 92) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2916,Z4583⟩,⟨⟨(R u24 Z1000 24),Z6742,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z2240 u108 108),(R Z7703 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3313 u124 124),Z5129⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5368,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 (R u93 Z1531 93) 94),(R (R Z7015 u64 64) u104 104),(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,(R u113 Z2508 113),Z3724⟩,⟨⟨(R u1 Z408 1),Z5540,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1822,(R Z7312 u104 104),Z1822,Z1822⟩,(R u49 Z2693 49),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5746,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u8 Z2045 8),(R Z7542 u104 104),(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2992,Z4671⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z6839,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z2319 109),Z7738,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3357,Z5158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5209,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R Z6893 u104 104),(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,⟨(R u109 Z2362 109),(R Z7770 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3493⟩,⟨⟨(R u1 Z207 1),(R (R Z5428 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7149 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2549 113),Z3793⟩,⟨⟨(R u76 Z501 76),Z5599,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1860,(R Z7362 u104 104),Z1860,Z1860⟩,Z2785,Z4314⟩,⟨⟨Z926,(R (R Z5851 u60 60) u124 124),Z926,Z926⟩,⟨Z2171,Z7594,Z2171,Z2171⟩,(R Z3047 u124 124),Z5076⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5255 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1327,(R Z6951 u104 104),Z1327,Z1327⟩,⟨(R u109 Z2421 109),(R (R Z7799 u104 104) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3591⟩,⟨⟨(R Z295 u72 72),(R (R Z5461 u60 60) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1749,Z7218,Z1749,Z1749⟩,(R u49 Z2588 49),Z3850⟩,⟨⟨(R u76 Z543 76),Z5656,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1937,Z7386,Z1937,Z1937⟩,(R u120 Z2867 120),Z4527⟩,⟨⟨Z988,(R Z6723 u104 104),Z988,Z988⟩,⟨Z2210,(R Z7688 u92 92),Z2210,Z2210⟩,(R Z3235 u64 64),Z5104⟩⟩,⟨⟨⟨Z87,Z5325,Z87,Z87⟩,⟨(R (R Z1410 u89 89) u92 92),Z6999,(R (R Z1410 u89 89) u92 92),(R (R Z1410 u89 89) u92 92)⟩,⟨(R u49 Z2491 49),(R (R Z7831 u64 64) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3647⟩,⟨⟨(R Z347 u72 72),(R (R Z5506 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1789,(R (R Z7265 u104 104) u108 108),Z1789,Z1789⟩,(R (R Z2650 u56 56) u60 60),Z3880⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5715,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u103 Z2016 103),Z7522,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z2942 u89 89) u125 125),Z4604⟩,⟨⟨Z1005,Z6796,Z1005,Z1005⟩,⟨Z2253,(R (R Z7709 u92 92) u104 104),Z2253,Z2253⟩,Z3320,Z5137⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5376,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z7025,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,(R u113 Z2513 113),Z3730⟩,⟨⟨(R u65 Z447 65),(R (R Z5548 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1826,(R Z7321 u92 92),Z1826,Z1826⟩,Z2734,Z4194⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5758 u60 60) u124 124),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u45 Z2084 45),(R Z7546 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2996 u124 124),(R (R Z4698 u60 60) u124 124)⟩,⟨⟨Z1095,Z6845,Z1095,Z1095⟩,⟨(R u45 Z2330 45),(R Z7742 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3422,Z5164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5215,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z6906 u92 92),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2382,(R Z7774 u104 104),Z2382,Z2382⟩,Z3503⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z5434,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7174,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2553 113),Z3799⟩,⟨⟨Z524,Z5607,Z524,Z524⟩,⟨(R (R Z1869 u104 104) u108 108),Z7367,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R (R Z2811 u39 39) u56 56),(R (R Z4359 u60 60) u124 124)⟩,⟨⟨Z936,(R (R Z5861 u60 60) u124 124),Z936,Z936⟩,⟨(R Z2183 u108 108),(R (R Z7605 u104 104) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u45 (R u29 Z3115 29) 45),Z5086⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5274 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1353,(R Z6963 u104 104),Z1353,Z1353⟩,⟨Z2435,(R Z7803 u104 104),Z2435,Z2435⟩,Z3615⟩,⟨⟨Z300,(R (R Z5470 u60 60) u124 124),Z300,Z300⟩,⟨Z1754,(R Z7238 u92 92),Z1754,Z1754⟩,(R u113 Z2602 113),Z3855⟩,⟨⟨(R u76 Z548 76),(R (R Z5677 u60 60) u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1956,Z7492,Z1956,Z1956⟩,(R u120 (R Z2887 u104 104) 120),(R (R Z4543 u60 60) u124 124)⟩,⟨⟨Z992,Z6729,Z992,Z992⟩,⟨Z2231,(R Z7693 u92 92),Z2231,Z2231⟩,(R (R Z3260 u95 95) u125 125),Z5113⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5337 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1434 u12 12),Z7003,(R Z1434 u12 12),(R Z1434 u12 12)⟩,(R u49 Z2496 49),Z3668⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z5518 u60 60) u124 124),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1799,(R Z7270 u104 104),Z1799,Z1799⟩,(R u120 Z2660 120),Z3886⟩,⟨⟨(R Z745 u16 16),Z5724,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R u103 Z2024 103) u104 104),Z7527,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2963,Z4619⟩,⟨⟨Z1018,Z6808,Z1018,Z1018⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z7715 u92 92) u108 108),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3330,Z5143⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5389,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1555 29),(R Z7087 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2521 113),Z3738⟩,⟨⟨Z466,Z5558,Z466,Z466⟩,⟨Z1830,Z7327,Z1830,Z1830⟩,Z2754,(R (R Z4243 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5788,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z2121 109),Z7554,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3016,(R (R Z4724 u60 60) u124 124)⟩,⟨⟨(R u24 Z1111 24),Z6850,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z2334 45),(R Z7746 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3430,Z5177⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5192,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z6862 u64 64) u104 104),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u45 Z2339 45),(R Z7751 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3458⟩,⟨⟨(R u76 Z176 76),(R (R Z5415 u60 60) u124 124),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u29 Z1567 29),(R Z7129 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2526 49),Z3759⟩,⟨⟨(R u76 Z488 76),(R (R Z5578 u60 60) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1835,(R Z7347 u92 92),Z1835,Z1835⟩,Z2770,Z4266⟩,⟨⟨Z904,(R (R Z5808 u60 60) u124 124),Z904,Z904⟩,⟨Z2150,(R (R Z7581 u92 92) u108 108),Z2150,Z2150⟩,Z3037,Z5058⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5232 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z6922,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u45 Z2395 45),(R Z7780 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3575⟩,⟨⟨(R u8 Z263 8),Z5447,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1723,Z7185,Z1723,Z1723⟩,(R u113 Z2558 113),Z3821⟩,⟨⟨(R Z534 u12 12),Z5636,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u109 Z1905 109),(R Z7377 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 (R u103 Z2821 103) 120),Z4422⟩,⟨⟨Z960,(R Z6371 u104 104),Z960,Z960⟩,⟨Z2189,(R Z7613 u108 108),Z2189,Z2189⟩,(R (R Z3182 u30 30) u64 64),Z5091⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5310 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1369,(R Z6987 u92 92),Z1369,Z1369⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7816 u64 64) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3632⟩,⟨⟨Z340,(R (R Z5478 u60 60) u124 124),Z340,Z340⟩,⟨Z1760,(R Z7245 u92 92),Z1760,Z1760⟩,(R u113 Z2613 113),Z3868⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5699 u60 60) u124 124),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1971 u104 104),(R Z7500 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R Z4578 u60 60) u124 124)⟩,⟨⟨Z997,Z6739,Z997,Z997⟩,⟨(R Z2237 u108 108),(R Z7699 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u120 Z3299 120),Z5125⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5360 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u94 (R u93 Z1528 93) 94),(R Z7011 u104 104),(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,(R u49 Z2502 49),Z3710⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5533,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1819,(R Z7276 u108 108),Z1819,Z1819⟩,(R Z2678 u124 124),Z4163⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z5742,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R u103 Z2029 103),(R (R Z7539 u104 104) u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2982,(R (R Z4663 u60 60) u124 124)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z6831 u92 92) u104 104),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z2314 109),(R Z7734 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3351,(R (R Z5154 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5205 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1158 24),Z6871,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2359 109),Z7756,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3467⟩,⟨⟨(R Z190 u72 72),Z5421,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1611 24),Z7139,(R u24 Z1611 24),(R u24 Z1611 24)⟩,(R u49 Z2530 49),Z3767⟩,⟨⟨(R u76 Z498 76),Z5589,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1847,(R Z7354 u104 104),Z1847,Z1847⟩,(R u120 Z2775 120),(R (R Z4301 u60 60) u124 124)⟩,⟨⟨Z920,(R (R Z5840 u60 60) u124 124),Z920,Z920⟩,⟨Z2157,(R Z7589 u104 104),Z2157,Z2157⟩,Z3044,(R (R Z5070 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5244 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1321,Z6930,Z1321,Z1321⟩,⟨(R u109 Z2411 109),Z7794,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3585⟩,⟨⟨Z292,Z5455,Z292,Z292⟩,⟨Z1735,(R Z7208 u108 108),Z1735,Z1735⟩,(R u49 Z2579 49),Z3830⟩,⟨⟨(R u76 Z539 76),(R (R Z5651 u60 60) u124 124),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u109 Z1917 109),(R Z7381 u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u103 Z2829 103),Z4467⟩,⟨⟨Z983,(R Z6720 u92 92),Z983,Z983⟩,⟨Z2199,Z7620,Z2199,Z2199⟩,(R Z3205 u125 125),Z5100⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5318,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1406,(R Z6993 u104 104),Z1406,Z1406⟩,⟨(R u80 Z2477 80),(R Z7823 u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3641⟩,⟨⟨(R u103 Z344 103),Z5493,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1765,(R Z7258 u108 108),Z1765,Z1765⟩,(R u113 Z2617 113),Z3876⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5708,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1975,(R (R Z7515 u92 92) u108 108),Z1975,Z1975⟩,(R u113 Z2921 113),Z4587⟩,⟨⟨(R u24 Z1001 24),(R Z6756 u104 104),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2241,(R (R (R Z7705 u92 92) u104 104) u108 108),Z2241,Z2241⟩,Z3317,Z5131⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5370 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 (R u93 Z1532 93) 94),(R Z7016 u108 108),(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,(R u113 Z2509 113),Z3725⟩,⟨⟨(R u1 Z420 1),Z5541,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1823,(R Z7313 u108 108),Z1823,Z1823⟩,(R u113 Z2708 113),Z4183⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5750 u60 60) u124 124),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u8 Z2048 8),(R Z7543 u104 104),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R Z2993 u124 124),(R (R Z4683 u60 60) u124 124)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z6840 u104 104),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z2322 109),Z7739,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3359,Z5160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5211,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R Z6894 u108 108),(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,⟨(R u109 Z2363 109),(R Z7771 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3495⟩,⟨⟨(R u65 Z221 65),Z5430,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7151 u64 64) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2550 113),Z3794⟩,⟨⟨Z504,Z5601,Z504,Z504⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7363 u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2787,Z4335⟩,⟨⟨Z932,Z5852,Z932,Z932⟩,⟨Z2179,(R Z7597 u104 104),Z2179,Z2179⟩,(R Z3048 u124 124),Z5077⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5261,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1330 u30 30),(R Z6952 u108 108),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7800 u104 104) u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3595⟩,⟨⟨(R Z296 u72 72),Z5462,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1750,(R Z7219 u104 104),Z1750,Z1750⟩,(R u49 Z2589 49),Z3852⟩,⟨⟨(R u76 Z544 76),Z5658,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1940,Z7395,Z1940,Z1940⟩,(R u120 Z2868 120),Z4531⟩,⟨⟨Z989,(R Z6724 u108 108),Z989,Z989⟩,⟨Z2211,(R (R Z7689 u92 92) u104 104),Z2211,Z2211⟩,Z3237,Z5105⟩⟩,⟨⟨⟨Z88,Z5329,Z88,Z88⟩,⟨Z1414,(R Z7000 u64 64),Z1414,Z1414⟩,⟨(R u49 Z2492 49),Z7834,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3649⟩,⟨⟨(R u8 Z354 8),(R (R Z5507 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1791 u39 39),(R Z7266 u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z2652 u60 60),Z3881⟩,⟨⟨(R u80 Z708 80),Z5718,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u103 Z2020 103),(R Z7523 u104 104),(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2946,(R (R Z4611 u60 60) u124 124)⟩,⟨⟨(R u24 Z1006 24),(R Z6798 u104 104),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z2264 u12 12),(R (R Z7710 u92 92) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3323,Z5138⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5379 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 (R u93 Z1536 93) 94),(R Z7042 u92 92),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,(R u113 Z2515 113),Z3732⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5552,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1827,Z7322,Z1827,Z1827⟩,Z2742,Z4215⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z5780 u60 60) u124 124),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u109 Z2110 109),(R Z7547 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2998 u124 124),(R (R Z4699 u60 60) u124 124)⟩,⟨⟨(R u24 Z1099 24),(R Z6847 u64 64),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u45 Z2331 45),(R Z7743 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3424,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5219 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z6907,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u45 Z2383 45),(R (R Z7775 u64 64) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3505⟩,⟨⟨Z247,Z5436,Z247,Z247⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7175,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2554 113),Z3800⟩,⟨⟨Z525,(R (R Z5614 u60 60) u124 124),Z525,Z525⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7370 u104 104) u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u120 (R u103 Z2816 103) 120),Z4362⟩,⟨⟨Z941,(R (R Z5866 u60 60) u124 124),Z941,Z941⟩,⟨(R Z2184 u108 108),(R Z7606 u104 104),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u45 (R u29 Z3121 29) 45),Z5087⟩⟩,⟨⟨⟨Z61,(R (R Z5282 u60 60) u124 124),Z61,Z61⟩,⟨(R (R Z1357 u89 89) u92 92),Z6969,(R (R Z1357 u89 89) u92 92),(R (R Z1357 u89 89) u92 92)⟩,⟨Z2440,(R Z7805 u104 104),Z2440,Z2440⟩,Z3616⟩,⟨⟨(R u8 Z302 8),Z5471,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1755,(R Z7239 u92 92),Z1755,Z1755⟩,(R u113 Z2603 113),Z3856⟩,⟨⟨Z554,Z5679,Z554,Z554⟩,⟨Z1957,(R Z7493 u104 104),Z1957,Z1957⟩,(R u120 (R Z2888 u88 88) 120),(R (R Z4544 u60 60) u124 124)⟩,⟨⟨Z993,(R Z6730 u64 64),Z993,Z993⟩,⟨Z2232,(R Z7695 u92 92),Z2232,Z2232⟩,(R (R Z3261 u95 95) u125 125),Z5114⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5339,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1437 u12 12) u60 60),Z7004,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,(R u49 Z2497 49),Z3675⟩,⟨⟨(R u8 Z360 8),Z5520,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u103 Z1808 103),(R Z7272 u108 108),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u120 Z2661 120),Z4123⟩,⟨⟨(R Z747 u16 16),(R (R Z5735 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z7531 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2964,Z4651⟩,⟨⟨Z1019,(R Z6810 u104 104),Z1019,Z1019⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z7716 u92 92) u108 108),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3331,(R (R Z5145 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5400 u60 60) u124 124),Z141,Z141⟩,⟨(R u29 Z1556 29),(R Z7118 u92 92),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2522,Z3739⟩,⟨⟨Z476,(R (R Z5569 u60 60) u124 124),Z476,Z476⟩,⟨Z1831,(R Z7343 u92 92),Z1831,Z1831⟩,(R Z2757 u56 56),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5799 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z2122 109),(R Z7556 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3018,(R (R Z4727 u60 60) u124 124)⟩,⟨⟨Z1114,(R (R Z6856 u104 104) u108 108),Z1114,Z1114⟩,⟨(R u45 Z2335 45),(R (R Z7747 u64 64) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3451,(R (R Z5180 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5194,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1148,(R Z6863 u108 108),Z1148,Z1148⟩,⟨(R u109 Z2356 109),(R Z7752 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩,⟨⟨(R u76 Z181 76),(R (R Z5416 u60 60) u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u29 Z1568 29),(R Z7130 u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2527 49),Z3762⟩,⟨⟨(R u76 Z489 76),(R (R Z5584 u60 60) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1836,(R Z7350 u92 92),Z1836,Z1836⟩,(R u120 Z2772 120),Z4280⟩,⟨⟨Z906,(R (R Z5814 u60 60) u124 124),Z906,Z906⟩,⟨Z2151,(R Z7582 u92 92),Z2151,Z2151⟩,Z3041,Z5060⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5235,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1255 29),Z6923,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2398 45),(R (R Z7781 u64 64) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3581⟩,⟨⟨Z267,(R (R Z5451 u60 60) u124 124),Z267,Z267⟩,⟨Z1725,Z7205,Z1725,Z1725⟩,(R u49 Z2576 49),Z3823⟩,⟨⟨(R Z535 u12 12),(R (R Z5640 u60 60) u124 124),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u109 Z1906 109),(R Z7378 u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2822 120),Z4452⟩,⟨⟨Z962,(R Z6575 u108 108),Z962,Z962⟩,⟨Z2192,(R Z7615 u108 108),Z2192,Z2192⟩,(R Z3183 u30 30),Z5093⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5311 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1370,(R Z6989 u92 92),Z1370,Z1370⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7818 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3633⟩,⟨⟨(R u103 Z341 103),Z5480,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1761,Z7248,Z1761,Z1761⟩,(R u113 Z2614 113),Z3873⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5701,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1972 u104 104),(R Z7512 u92 92),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2893,(R (R Z4579 u60 60) u124 124)⟩,⟨⟨Z998,(R Z6740 u104 104),Z998,Z998⟩,⟨(R Z2238 u108 108),(R Z7700 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u120 Z3304 120),Z5126⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5364,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 (R u93 Z1529 93) 94),(R Z7013 u104 104),(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,(R u49 Z2505 49),Z3716⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5535,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1820,Z7280,Z1820,Z1820⟩,Z2681,(R (R Z4177 u60 60) u124 124)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z5744 u60 60) u124 124),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z2041,(R Z7540 u104 104),Z2041,Z2041⟩,Z2989,(R (R Z4664 u60 60) u124 124)⟩,⟨⟨(R Z1038 u88 88),(R (R Z6832 u92 92) u108 108),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2315 109),Z7735,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3352,Z5155⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5206,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1193,(R Z6890 u92 92),Z1193,Z1193⟩,⟨(R u109 Z2360 109),Z7757,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3488⟩,⟨⟨Z194,Z5422,Z194,Z194⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R Z7145 u104 104) u108 108),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u49 Z2531 49),Z3769⟩,⟨⟨(R u76 Z499 76),(R (R Z5595 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1848,(R Z7355 u108 108),Z1848,Z1848⟩,(R u120 Z2776 120),(R (R Z4304 u60 60) u124 124)⟩,⟨⟨Z922,(R (R Z5844 u60 60) u124 124),Z922,Z922⟩,⟨Z2159,(R Z7590 u108 108),Z2159,Z2159⟩,Z3045,Z5071⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5245,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1322,Z6949,Z1322,Z1322⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7797 u104 104) u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3586⟩,⟨⟨Z293,Z5457,Z293,Z293⟩,⟨Z1736,Z7209,Z1736,Z1736⟩,(R u49 Z2586 49),Z3833⟩,⟨⟨(R u76 Z541 76),Z5652,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1924,(R (R Z7382 u64 64) u108 108),Z1924,Z1924⟩,(R u103 Z2830 103),(R (R Z4503 u60 60) u124 124)⟩,⟨⟨Z985,Z6721,Z985,Z985⟩,⟨Z2205,Z7621,Z2205,Z2205⟩,Z3211,Z5101⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5322,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1407 u89 89) u92 92) u95 95),(R Z6994 u108 108),(R (R (R Z1407 u89 89) u92 92) u95 95),(R (R (R Z1407 u89 89) u92 92) u95 95)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7824 u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3642⟩,⟨⟨(R u103 Z345 103),(R (R Z5496 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1787 u39 39),Z7259,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2628,Z3878⟩,⟨⟨Z671,Z5710,Z671,Z671⟩,⟨(R Z1976 u104 104),(R Z7516 u92 92),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u113 Z2927 113),Z4595⟩,⟨⟨(R u24 Z1002 24),Z6793,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2243,(R (R Z7706 u92 92) u104 104),Z2243,Z2243⟩,Z3318,(R (R Z5135 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5371,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 (R u93 Z1533 93) 94),(R Z7017 u108 108),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,(R u113 Z2511 113),Z3726⟩,⟨⟨(R u65 Z434 65),Z5542,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1824,Z7314,Z1824,Z1824⟩,(R u113 Z2713 113),Z4187⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z5751 u60 60) u124 124),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z7544 u104 104),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R Z2994 u124 124),(R (R Z4684 u60 60) u124 124)⟩,⟨⟨(R u29 Z1044 29),(R Z6841 u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z7740 u64 64),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3413,(R (R Z5162 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5212,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1199 u88 88) u95 95),Z6895,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u109 Z2364 109),(R Z7772 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3498⟩,⟨⟨(R u65 Z227 65),Z5431,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7152 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2551 113),Z3795⟩,⟨⟨Z510,(R (R Z5605 u60 60) u124 124),Z510,Z510⟩,⟨(R (R Z1866 u104 104) u108 108),Z7364,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2802,Z4350⟩,⟨⟨Z933,(R (R Z5854 u60 60) u124 124),Z933,Z933⟩,⟨Z2180,(R Z7598 u108 108),Z2180,Z2180⟩,(R Z3049 u124 124),Z5081⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5265 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 Z1350 94),(R Z6958 u64 64),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7801 u104 104) u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3613⟩,⟨⟨(R Z297 u72 72),Z5463,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1752,(R Z7220 u108 108),Z1752,Z1752⟩,(R u49 Z2590 49),Z3853⟩,⟨⟨(R u76 Z545 76),(R (R Z5660 u60 60) u124 124),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1943,(R Z7490 u92 92),Z1943,Z1943⟩,(R u120 Z2871 120),(R (R Z4541 u60 60) u124 124)⟩,⟨⟨(R u24 Z990 24),Z6725,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2229,(R (R Z7690 u92 92) u108 108),Z2229,Z2229⟩,Z3242,Z5108⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5331,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1418,(R Z7001 u104 104),Z1418,Z1418⟩,⟨(R u49 Z2493 49),Z7840,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3651⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z5508,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u103 Z1796 103),(R Z7267 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R Z2653 u56 56) u60 60),Z3882⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z5720,(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,⟨(R u103 Z2021 103),(R Z7524 u108 108),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2952,(R (R Z4612 u60 60) u124 124)⟩,⟨⟨(R u24 Z1007 24),Z6803,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z7712 u92 92) u108 108),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,Z3324,Z5139⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5383,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1552 94),(R Z7045 u104 104),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u113 Z2518 113),Z3733⟩,⟨⟨Z459,(R (R Z5556 u60 60) u124 124),Z459,Z459⟩,⟨Z1828,(R Z7325 u108 108),Z1828,Z1828⟩,Z2743,Z4219⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5786 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z2115 109),(R Z7549 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2999,(R (R Z4700 u60 60) u124 124)⟩,⟨⟨(R u24 Z1107 24),(R Z6848 u104 104),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z2332 45),(R Z7744 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3427,(R (R Z5175 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5220,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z6909 u104 104),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u45 Z2385 45),(R Z7776 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3506⟩,⟨⟨(R u8 Z249 8),(R (R Z5440 u60 60) u124 124),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7177 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2555 113),Z3811⟩,⟨⟨Z529,Z5618,Z529,Z529⟩,⟨Z1871,(R Z7371 u104 104),Z1871,Z1871⟩,(R u120 Z2817 120),Z4393⟩,⟨⟨Z957,(R (R Z5867 u60 60) u124 124),Z957,Z957⟩,⟨(R Z2185 u108 108),(R Z7607 u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u45 (R u29 Z3124 29) 45),Z5088⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5295 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1360,(R Z6982 u92 92),Z1360,Z1360⟩,⟨(R Z2456 u64 64),(R Z7806 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3618⟩,⟨⟨(R u8 Z305 8),Z5472,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1756,(R (R Z7240 u92 92) u104 104),Z1756,Z1756⟩,(R u113 Z2604 113),Z3857⟩,⟨⟨Z557,(R (R Z5690 u60 60) u124 124),Z557,Z557⟩,⟨Z1967,(R Z7494 u108 108),Z1967,Z1967⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120),Z4547⟩,⟨⟨(R u24 Z994 24),Z6731,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2233,(R (R Z7696 u64 64) u92 92),Z2233,Z2233⟩,(R (R Z3263 u95 95) u125 125),Z5118⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5349 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1438 u12 12) u60 60),Z7007,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,(R u49 Z2498 49),Z3689⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5523,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u103 Z1809 103),(R Z7273 u108 108),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u120 Z2666 120),Z4126⟩,⟨⟨(R Z748 u16 16),Z5736,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z7532 u108 108),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2965,Z4652⟩,⟨⟨Z1025,Z6812,Z1025,Z1025⟩,⟨(R u45 Z2297 45),(R Z7721 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3337,Z5146⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5401,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u29 Z1557 29),(R (R Z7120 u92 92) u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2523 49),Z3741⟩,⟨⟨Z478,Z5570,Z478,Z478⟩,⟨Z1832,(R Z7344 u92 92),Z1832,Z1832⟩,(R u120 Z2763 120),Z4251⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5800,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z2128 109),(R Z7578 u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z3022 u60 60),(R (R Z4728 u60 60) u124 124)⟩,⟨⟨(R u94 Z1138 94),(R Z6857 u104 104),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u45 Z2336 45),(R Z7748 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3452,(R (R Z5184 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5195,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1154 24),(R Z6866 u108 108),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2357 109),(R (R Z7753 u64 64) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3462⟩,⟨⟨(R u76 Z182 76),Z5419,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1569 29),(R Z7137 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2528 49),Z3763⟩,⟨⟨Z491,(R (R Z5585 u60 60) u124 124),Z491,Z491⟩,⟨Z1837,(R Z7351 u92 92),Z1837,Z1837⟩,(R u120 Z2773 120),Z4294⟩,⟨⟨Z907,(R (R Z5815 u60 60) u124 124),Z907,Z907⟩,⟨Z2152,(R (R Z7587 u64 64) u92 92),Z2152,Z2152⟩,Z3042,Z5061⟩⟩,⟨⟨⟨Z35,Z5236,Z35,Z35⟩,⟨Z1307,(R Z6924 u104 104),Z1307,Z1307⟩,⟨(R u109 Z2409 109),Z7784,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3582⟩,⟨⟨Z282,Z5452,Z282,Z282⟩,⟨Z1731,Z7206,Z1731,Z1731⟩,(R u49 Z2577 49),Z3824⟩,⟨⟨(R Z536 u12 12),(R (R Z5644 u60 60) u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7379 u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u120 (R u103 Z2823 103) 120),(R (R Z4457 u60 60) u124 124)⟩,⟨⟨Z967,Z6713,Z967,Z967⟩,⟨Z2197,(R Z7616 u108 108),Z2197,Z2197⟩,Z3195,Z5095⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5313,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1380,(R Z6990 u92 92),Z1380,Z1380⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7820 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3637⟩,⟨⟨(R u103 Z342 103),(R (R Z5491 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1762,(R Z7249 u104 104),Z1762,Z1762⟩,(R u113 Z2615 113),Z3874⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z5705 u60 60) u124 124),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1973 u104 104),(R Z7513 u92 92),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u49 Z2895 49),(R (R Z4580 u60 60) u124 124)⟩,⟨⟨Z999,(R Z6741 u108 108),Z999,Z999⟩,⟨(R Z2239 u108 108),(R Z7702 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u120 Z3310 120),Z5127⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5366,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 (R u93 Z1530 93) 94),(R Z7014 u104 104),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,(R u113 Z2506 113),Z3718⟩,⟨⟨Z406,(R (R Z5539 u60 60) u124 124),Z406,Z406⟩,⟨Z1821,Z7310,Z1821,Z1821⟩,(R u49 Z2682 49),(R (R Z4179 u60 60) u124 124)⟩,⟨⟨(R u80 Z807 80),Z5745,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u8 Z2043 8),(R Z7541 u104 104),(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2991,Z4667⟩,⟨⟨(R Z1039 u92 92),(R Z6833 u92 92),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z2318 109),Z7737,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3355,Z5156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5208,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),Z6891,(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,⟨(R u109 Z2361 109),(R (R Z7769 u104 104) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3489⟩,⟨⟨(R u1 Z195 1),Z5424,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 (R u80 Z1648 80) 94),(R Z7146 u104 104),(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,(R u49 Z2532 49),Z3773⟩,⟨⟨(R u76 Z500 76),Z5598,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1854,Z7360,Z1854,Z1854⟩,Z2779,Z4306⟩,⟨⟨Z923,(R (R Z5850 u60 60) u124 124),Z923,Z923⟩,⟨Z2170,Z7591,Z2170,Z2170⟩,(R Z3046 u124 124),Z5072⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5246,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1323,Z6950,Z1323,Z1323⟩,⟨(R u109 Z2420 109),(R (R Z7798 u104 104) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3589⟩,⟨⟨(R Z294 u72 72),Z5459,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1737,Z7217,Z1737,Z1737⟩,(R u49 Z2587 49),Z3843⟩,⟨⟨(R u76 Z542 76),Z5654,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1936,Z7385,Z1936,Z1936⟩,(R u103 Z2833 103),Z4519⟩,⟨⟨Z986,Z6722,Z986,Z986⟩,⟨Z2209,(R Z7622 u64 64),Z2209,Z2209⟩,(R Z3234 u64 64),Z5102⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5324 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1409 u89 89) u92 92) u95 95),Z6995,(R (R (R Z1409 u89 89) u92 92) u95 95),(R (R (R Z1409 u89 89) u92 92) u95 95)⟩,⟨(R u49 Z2490 49),(R Z7830 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3644⟩,⟨⟨(R u103 Z346 103),(R (R Z5500 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1788 u39 39),Z7262,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z2649 u56 56) u60 60),Z3879⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5714 u60 60) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u103 Z2015 103),(R (R Z7521 u64 64) u92 92),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u113 Z2933 113),Z4596⟩,⟨⟨Z1004,(R Z6795 u92 92),Z1004,Z1004⟩,⟨Z2247,(R (R Z7707 u92 92) u104 104),Z2247,Z2247⟩,Z3319,Z5136⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5372,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u94 (R u93 Z1534 93) 94),(R Z7020 u108 108),(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,(R u113 Z2512 113),Z3729⟩,⟨⟨(R u65 Z441 65),Z5544,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1825,Z7317,Z1825,Z1825⟩,(R (R Z2731 u85 85) u125 125),Z4190⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5752,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z2083,(R (R Z7545 u64 64) u104 104),Z2083,Z2083⟩,(R Z2995 u124 124),Z4687⟩,⟨⟨Z1065,Z6842,Z1065,Z1065⟩,⟨Z2329,(R (R Z7741 u104 104) u108 108),Z2329,Z2329⟩,Z3417,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5213,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1203 24),(R Z6900 u64 64),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2381,(R Z7773 u104 104),Z2381,Z2381⟩,Z3500⟩,⟨⟨(R u65 Z233 65),Z5432,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7156 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2552 113),Z3797⟩,⟨⟨Z512,Z5606,Z512,Z512⟩,⟨(R Z1867 u104 104),Z7365,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R Z2810 u39 39) u56 56),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨Z934,(R (R Z5860 u60 60) u124 124),Z934,Z934⟩,⟨Z2182,Z7599,Z2182,Z2182⟩,(R Z3050 u124 124),(R (R Z5085 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5267,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 Z1351 94),Z6961,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u109 Z2424 109),(R (R (R Z7802 u64 64) u104 104) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3614⟩,⟨⟨(R Z299 u72 72),Z5464,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1753,Z7221,Z1753,Z1753⟩,(R u49 Z2591 49),Z3854⟩,⟨⟨(R u76 Z547 76),(R (R Z5669 u60 60) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1946,Z7491,Z1946,Z1946⟩,(R u120 Z2877 120),(R (R Z4542 u60 60) u124 124)⟩,⟨⟨Z991,Z6728,Z991,Z991⟩,⟨Z2230,(R Z7692 u92 92),Z2230,Z2230⟩,(R Z3258 u125 125),(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5333,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1424,(R Z7002 u108 108),Z1424,Z1424⟩,⟨(R u49 Z2494 49),(R Z7841 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3665⟩,⟨⟨(R u8 Z357 8),Z5514,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u103 Z1797 103),(R Z7269 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R (R Z2654 u56 56) u60 60),Z3885⟩,⟨⟨Z724,(R (R Z5722 u60 60) u124 124),Z724,Z724⟩,⟨(R u103 Z2022 103),Z7525,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2953,Z4615⟩,⟨⟨(R u24 Z1008 24),(R Z6807 u92 92),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z7713 u92 92) u108 108),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3327,Z5141⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5387 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1554 29),Z7085,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2519 113),Z3735⟩,⟨⟨Z465,Z5557,Z465,Z465⟩,⟨Z1829,Z7326,Z1829,Z1829⟩,Z2751,Z4228⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5787 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z2116 109),(R Z7550 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3011,(R (R Z4723 u60 60) u124 124)⟩,⟨⟨(R u24 Z1108 24),(R Z6849 u108 108),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z2333 45),(R Z7745 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3428,Z5176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5221,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z6910 u108 108),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u45 Z2386 45),(R Z7778 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3519⟩,⟨⟨(R u8 Z261 8),Z5442,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7178,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2556 113),Z3818⟩,⟨⟨Z530,(R (R Z5622 u60 60) u124 124),Z530,Z530⟩,⟨(R Z1894 u39 39),(R Z7375 u104 104),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u120 (R u103 Z2819 103) 120),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨Z958,(R (R Z5872 u60 60) u124 124),Z958,Z958⟩,⟨(R Z2186 u108 108),(R Z7610 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3158,Z5089⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5300 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1367,(R (R Z6984 u92 92) u104 104),Z1367,Z1367⟩,⟨(R Z2457 u16 16),(R Z7809 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3619⟩,⟨⟨(R u8 Z308 8),Z5474,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1757,(R (R Z7241 u92 92) u108 108),Z1757,Z1757⟩,(R u113 Z2605 113),Z3861⟩,⟨⟨Z564,Z5691,Z564,Z564⟩,⟨Z1968,Z7495,Z1968,Z1968⟩,(R u120 (R (R Z2890 u88 88) u104 104) 120),Z4551⟩,⟨⟨(R u24 Z995 24),(R Z6737 u92 92),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2235,(R (R Z7697 u92 92) u104 104),Z2235,Z2235⟩,(R u120 Z3292 120),Z5120⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5354,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u29 Z1483 29) u30 30),(R (R Z7009 u104 104) u108 108),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,(R u49 Z2499 49),Z3691⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z5529 u60 60) u124 124),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1815,(R Z7274 u108 108),Z1815,Z1815⟩,(R u120 Z2667 120),Z4147⟩,⟨⟨(R u80 Z755 80),Z5737,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R u103 Z2027 103) u104 104),Z7534,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R Z2970 u60 60),Z4656⟩,⟨⟨Z1031,Z6815,Z1031,Z1031⟩,⟨(R u45 Z2312 45),(R (R Z7722 u64 64) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3339,Z5147⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5405 u60 60) u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1565 29),(R (R Z7121 u92 92) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2524 49),Z3756⟩,⟨⟨(R Z481 u12 12),Z5571,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1833,(R (R Z7345 u92 92) u104 104),Z1833,Z1833⟩,(R u120 Z2764 120),Z4254⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5801,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2133,(R Z7579 u92 92),Z2133,Z2133⟩,(R Z3023 u60 60),Z4731⟩,⟨⟨(R u94 Z1139 94),(R Z6860 u104 104),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u45 Z2337 45),(R Z7749 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3455,(R (R Z5190 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21457 ok21457)
