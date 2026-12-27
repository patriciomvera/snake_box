import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s39780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7852597337) (lf 57349) (lf 57349)) (node (lf 31337759301653) (lf 954852741669879836) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802505339063) (lf 7895981166252251250712) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254295) (lf 7822338331533634011208) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 40133852274697) (lf 3178773) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351843) (lf 963865983540813870) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 7895990175650529263644) (lf 4094074909) (lf 4094074909)) (node (lf 680011) (lf 972885279906660420) (lf 680011) (lf 680011))) (node (node (lf 7527046286980976582794) (lf 3547567) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745468587) (lf 1008918477656555596) (lf 11745468587) (lf 11745468587)) (node (lf 7822338331541218279556) (lf 7896071241543333707806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 118756785979406) (lf 1892547) (lf 1892547))) (node (node (lf 46732801187861) (lf 864780748316999696) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 7084333429808762830864) (lf 12953460909) (lf 12953460909)) (node (lf 990904631520952460) (lf 7822284274044454305838) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315693613) (lf 118759604551736) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1335435) (lf 17248788669) (lf 1335435) (lf 1335435)) (node (lf 101715094462601) (lf 819744752982736926) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813337) (lf 7084369463003828371480) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 1008923970718318670) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 10268778629) (lf 3359007) (lf 10268778629) (lf 10268778629)) (node (lf 99517413499013) (lf 1008905279020490804) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 7896071240443822080028) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 140751984877656) (lf 6510321741) (lf 6510321741))) (node (node (lf 81605370723237347941498886) (lf 3408215) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11068532865973856010252) (lf 1008922871206674499) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1035945575395639430) (lf 6715398563727063498796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 129752305074196) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108525670533) (lf 1008885487811190800) (lf 117108525670533) (lf 117108525670533)) (node (lf 16308953267) (lf 819734302253563920) (lf 16308953267) (lf 16308953267)) (node (lf 5302198289) (lf 7379517383576880857140) (lf 5302198289) (lf 5302198289)) (node (lf 16040911023) (lf 134153707094086) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10000343173) (lf 140753998954686) (lf 10000343173) (lf 10000343173)) (node (lf 1286299) (lf 1008895937332641822) (lf 1286299) (lf 1286299)) (node (lf 12953526453) (lf 8265060162915189489688) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348761) (lf 11141341222) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 7453250302387237781643) (lf 3326247) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15503515783) (lf 900827140743299136) (lf 15503515783) (lf 15503515783)) (node (lf 1441187619047702584) (lf 6641602572536254922782) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338127) (lf 135249057988616) (lf 6510338127) (lf 6510338127))) (node (node (lf 1140973581) (lf 3342691) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488437388) (lf 7895891089861657165840) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973286921) (lf 8264961094718503436332) (lf 5973286921) (lf 5973286921)) (node (lf 7986798631) (lf 17181098006) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447000599) (lf 878307490654584856) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740181) (lf 8265060158517142978576) (lf 101716973740181) (lf 101716973740181)) (node (lf 7718232147) (lf 8265096207105371308084) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 17181818990) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 10551816850382935736334) (lf 954857684640227372) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564861) (lf 7895918118056491204636) (lf 1564861) (lf 1564861)) (node (lf 123709622493385) (lf 15838961772) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 95118293049483) (lf 3359031) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416589961) (lf 918844280247222339) (lf 12416589961) (lf 12416589961)) (node (lf 1630403) (lf 7084360459103108497438) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942040) (lf 101164465455116) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 96218744414351) (lf 6715326490739862650896) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 7896161321232462676012) (lf 1663051) (lf 1663051)) (node (lf 860233) (lf 118758396592166) (lf 860233) (lf 860233))) (node (node (lf 118207768879239) (lf 774708756574732316) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424645268) (lf 8264843990133075312664) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 8265096208204882935862) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 7969885260326791331908) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 548883) (lf 1693418338862825560) (lf 548883) (lf 548883)) (node (lf 48932092846103) (lf 1008892084880695324) (lf 48932092846103) (lf 48932092846103)) (node (lf 135801968418983) (lf 7379481339386699038744) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 1008916274136858696) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 9740205143286557491204) (lf 3326231) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1351717) (lf 1008913530592428078) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 7822230220953321111580) (lf 12953559197) (lf 12953559197)) (node (lf 1810643) (lf 140750642249755) (lf 1810643) (lf 1810643))) (node (node (lf 43431850270727) (lf 3342661) (lf 43431850270727) (lf 43431850270727)) (node (lf 15772016811) (lf 116553870327875) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 8265042151815214858270) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 134149948997646) (lf 1925283) (lf 1925283))) (node (node (lf 99516071190675) (lf 900827137522073616) (lf 99516071190675) (lf 99516071190675)) (node (lf 864788446912544912) (lf 7895990169053459496976) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1062970472097415308) (lf 8265042160611307880494) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906726061) (lf 134152767569976) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 7158066364012550996100) (lf 140753864720572) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 119307280490633) (lf 878307491057238046) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825655833) (lf 8264961083723387158552) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 738665113934135304) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110511187435657) (lf 3490079) (lf 110511187435657) (lf 110511187435657)) (node (lf 1368103) (lf 864791188510081078) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 8265042150715703230492) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 7305541231908302716936) (lf 6241755165) (lf 6241755165))) (node (node (lf 96216999387271) (lf 3359067) (lf 96216999387271) (lf 96216999387271)) (node (lf 95119232770189) (lf 1008923977362178134) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 8264925065921484406828) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 828759098391986196) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822122132367603810436) (lf 734173610880778264) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638579237) (lf 7527136352371890192400) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510190665) (lf 7527136372163099492404) (lf 6510190665) (lf 6510190665)) (node (lf 909417) (lf 129756868477016) (lf 909417) (lf 909417)))) (node (node (node (lf 13221601413) (lf 2105537) (lf 13221601413) (lf 13221601413)) (node (lf 1286173) (lf 810742494416699427) (lf 1286173) (lf 1286173)) (node (lf 864792845495992472) (lf 7896161310237346398232) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288981) (lf 1441915) (lf 6510288981) (lf 6510288981))) (node (node (lf 24740957888523) (lf 3457325) (lf 24740957888523) (lf 24740957888523)) (node (lf 8486322024707295297670) (lf 105558351306816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197695665) (lf 774706002561171486) (lf 141300197695665) (lf 141300197695665)) (node (lf 6375989279) (lf 828759097586679816) (lf 6375989279) (lf 6375989279))) (node (node (lf 97316511015053) (lf 3482023) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142112669538808283150) (lf 6420169578360718196752) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147973) (lf 7896071249239915102252) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 140749300744214) (lf 15638257863) (lf 15638257863))) (node (node (lf 30238650327047) (lf 83568118751256) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702322573461) (lf 7896161305839299887120) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 7822284278442500816950) (lf 16309215443) (lf 16309215443)) (node (lf 7852433461) (lf 828759099465728036) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 9597689991) (lf 9597689991)) (node (lf 86441664369572064459407374) (lf 1008900880973979692) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 6715389547731715719196) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638600) (lf 16375832692) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 95117487743109) (lf 3522871) (lf 95117487743109) (lf 95117487743109)) (node (lf 828759099600830600) (lf 109964249645128) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926090784102505085681668) (lf 7822230222052832739358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589668568) (lf 127552744914956) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 29138736029715) (lf 734172510832263184) (lf 29138736029715) (lf 29138736029715)) (node (lf 131403384938639) (lf 7822131135164449013776) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772246155) (lf 810743595673223214) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 12349472824) (lf 1925227) (lf 1925227))) (node (node (lf 118209782145171) (lf 810737553593761820) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508503) (lf 6715326495137909162008) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771141) (lf 8265042170506912530496) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880279) (lf 1153040265150922822) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 1204357) (lf 1693417238545760312) (lf 1204357) (lf 1204357)) (node (lf 48932092846089) (lf 774708756708950046) (lf 48932092846089) (lf 48932092846089)) (node (lf 7010591510958326464662) (lf 7895990173451506008088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 954875276826361932) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 9731907719) (lf 3490073) (lf 9731907719) (lf 9731907719)) (node (lf 10773348923200854310916) (lf 878307492533633076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1548469) (lf 819740899323330588) (lf 1548469) (lf 1548469)) (node (lf 1827019) (lf 1071965571220619334) (lf 1827019) (lf 1827019))) (node (node (lf 25840603750411) (lf 3539277) (lf 25840603750411) (lf 25840603750411)) (node (lf 24741897609229) (lf 117660831105102) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217785703672605851654) (lf 8265060166213724373022) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 140749300678670) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117110136283283) (lf 107212048023568) (lf 117110136283283) (lf 117110136283283)) (node (lf 7717953587) (lf 7379508356586416799760) (lf 7717953587) (lf 7717953587)) (node (lf 43435743043599) (lf 8265060175009817395246) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307497500845) (lf 118760409858116) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 2483101701) (lf 17249001695) (lf 2483101701) (lf 2483101701)) (node (lf 972861642219094152) (lf 918841536971112478) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362543129) (lf 7896071238244798824472) (lf 4362543129) (lf 4362543129)) (node (lf 9076770979996205891734) (lf 10403020812) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1006739467) (lf 3227941) (lf 1006739467) (lf 1006739467)) (node (lf 10847144912193109418018) (lf 107214598160438) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819292319) (lf 8265060165114212745244) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 7305586267904576503816) (lf 14832804045) (lf 14832804045))) (node (node (lf 6420178585566483398790) (lf 3318163) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915728511117) (lf 6420151563962208682000) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166964745) (lf 810742496161595436) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 91269531746326) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230220957885309060) (lf 783715955561054232) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638464533) (lf 8265006115321614434320) (lf 31339638464533) (lf 31339638464533)) (node (lf 630801) (lf 8265042163909842763828) (lf 630801) (lf 630801)) (node (lf 111830139851395719213236274) (lf 17181638744) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 7231862348606289805445) (lf 3195139) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10478164998020038606860) (lf 878301994438541356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499739) (lf 6420178592157042720796) (lf 499739) (lf 499739)) (node (lf 6510288969) (lf 13154607172) (lf 6510288969) (lf 6510288969))) (node (node (lf 42334217707533) (lf 3457327) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879637129) (lf 963875879145439267) (lf 11879637129) (lf 11879637129)) (node (lf 1153027620231151792) (lf 6715398556030482104350) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1827031) (lf 8560172030501967134728) (lf 1827031) (lf 1827031))) (node (node (lf 792713258540826760) (lf 3277175) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11142328850567594819598) (lf 7526974222785304559632) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668906181) (lf 8265042159511796252716) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 101166076067876) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546404981246148614) (lf 963877532842246168) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 6346382606463792283672) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 8265042165009354391606) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 1071957878195994680) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11208351879) (lf 3358987) (lf 11208351879) (lf 11208351879)) (node (lf 999886538786652302) (lf 819750800632234030) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466523) (lf 7895981168451274506268) (lf 1466523) (lf 1466523)) (node (lf 778333) (lf 2097179) (lf 778333) (lf 778333))) (node (node (lf 112711552868493) (lf 3473723) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044936280432230536) (lf 1008916280780783688) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 117111747322053) (lf 7527091324072197799966) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 17181016076) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 15944596496389) (lf 878288798419763216) (lf 15944596496389) (lf 15944596496389)) (node (lf 8781505959783715651726) (lf 6715389541134645952528) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7315497029) (lf 7527091332868290822190) (lf 7315497029) (lf 7315497029)) (node (lf 15906726091) (lf 15570698344) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782145159) (lf 864780749122306076) (lf 118209782145159) (lf 118209782145159)) (node (lf 93694038668630720082395158) (lf 7822131139562495524888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 8265060184905422045248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577650871)))) (node (node (node (node (lf 1204359) (lf 17248985309) (lf 1204359) (lf 1204359)) (node (lf 10330573028832560988168) (lf 878297595452440606) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653869361651826838) (lf 7527082313574408159256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881943) (lf 8265096220299510841420) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 13490004103) (lf 3440925) (lf 13490004103) (lf 13490004103)) (node (lf 11611185285) (lf 954862082686738484) (lf 11611185285) (lf 11611185285)) (node (lf 1564735) (lf 7379562406379015110684) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1044953869060997208) (lf 1663131) (lf 1663131))) (node (node (lf 43432789794823) (lf 3424597) (lf 43432789794823) (lf 43432789794823)) (node (lf 11068316684945203691532) (lf 123158389325902) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127008023044231) (lf 7896161313535881281566) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 101165002326036) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516071190661) (lf 963859940119330832) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 7896017190651223769104) (lf 12282405043) (lf 12282405043)) (node (lf 647245) (lf 7896161322331974303790) (lf 647245) (lf 647245)) (node (lf 7449960495) (lf 17181474884) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 2483200005) (lf 17248805055) (lf 2483200005) (lf 2483200005)) (node (lf 972878684850651272) (lf 954849988058832926) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107974297) (lf 8265042148516679974936) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348821) (lf 9530466318) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 13624254603) (lf 3162407) (lf 13624254603) (lf 13624254603)) (node (lf 11745419399) (lf 1008906383028650038) (lf 11745419399) (lf 11745419399)) (node (lf 1564831) (lf 7896161312436369653788) (lf 1564831) (lf 1564831)) (node (lf 14832738461) (lf 101164197019656) (lf 14832738461) (lf 14832738461))) (node (node (lf 783713206245908614) (lf 3490145) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8707709976289488486564) (lf 7379382255796850196496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 4899512329) (lf 7084369473998944649260) (lf 4899512329) (lf 4899512329)) (node (lf 7047274535) (lf 118757322850326) (lf 7047274535) (lf 7047274535))) (node (node (lf 47830433718291) (lf 819738699561877528) (lf 47830433718291) (lf 47830433718291)) (node (lf 93091568025198314593337380) (lf 8265042144118633463824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 8265060178308352278580) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 134156257230956) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2617319431) (lf 3293443) (lf 2617319431) (lf 2617319431)) (node (lf 990895282651873428) (lf 900814488306475052) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516123) (lf 7379409283991684235292) (lf 516123) (lf 516123)) (node (lf 119311441764505) (lf 14496784472) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 81000834017446539126980612) (lf 3391797) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 1008911876090232867) (lf 11879620745) (lf 11879620745)) (node (lf 581699) (lf 7822203200455068467230) (lf 581699) (lf 581699)) (node (lf 6510321753) (lf 7969669056758351577100) (lf 6510321753) (lf 6510321753))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 105015240155303) (lf 8264843985735028801552) (lf 105015240155303) (lf 105015240155303)) (node (lf 1044945627757707400) (lf 8265060173910305767468) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266164902) (lf 11812519974) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87421443301511) (lf 1008913529116033048) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424759972) (lf 7526974227183351070744) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974708232082422267924) (lf 8265060179407863906358) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134705544077493) (lf 1044953872617767000) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13356032135) (lf 3244303) (lf 13356032135) (lf 13356032135)) (node (lf 303139) (lf 900815587817930787) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 7379481341585722294300) (lf 4362575925) (lf 4362575925)) (node (lf 761883) (lf 101166882185272) (lf 761883) (lf 761883))) (node (node (lf 112711552966797) (lf 3440961) (lf 112711552966797) (lf 112711552966797)) (node (lf 3020251147) (lf 954875276826345539) (lf 3020251147) (lf 3020251147)) (node (lf 125907571875973) (lf 7379562407478526738462) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876163) (lf 91268994875406) (lf 1876163) (lf 1876163))) (node (node (lf 46730922074117) (lf 810737552788455440) (lf 46730922074117) (lf 46730922074117)) (node (lf 97318524526737) (lf 7822194185559232315408) (lf 97318524526737) (lf 97318524526737)) (node (lf 130305886871693) (lf 8264961095818015064110) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 16510222454) (lf 15772246187) (lf 15772246187))) (node (node (lf 7896026202252887867526) (lf 918841536836894748) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407757334) (lf 6641602569237720039448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 7896161332227578953792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986913337))))) (node (node (node (node (node (lf 548869) (lf 7852597305) (lf 548869) (lf 548869)) (node (lf 48929945346069) (lf 954870333855924252) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669479) (lf 8264916047727113371672) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 7896125307828606435400) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 9739988966106397196292) (lf 3277077) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368227) (lf 1008901980485435427) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 8264925057125391384604) (lf 4094009373) (lf 4094009373)) (node (lf 1007699) (lf 1044942873944719428) (lf 1007699) (lf 1007699))) (node (node (lf 7527046286980976582788) (lf 3178821) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11611234443) (lf 1008918473160097859) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 8265006123018195828766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 127552879132686) (lf 1892515) (lf 1892515))) (node (node (lf 46732801122309) (lf 864770297789153296) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879686289) (lf 7527055287578597376016) (lf 11879686289) (lf 11879686289)) (node (lf 1062962225558880396) (lf 7896071250339426730030) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315497005) (lf 127555697705016) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1597579) (lf 16443613373) (lf 1597579) (lf 1597579)) (node (lf 119307280507017) (lf 878301993499017246) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655861) (lf 7527091320773662916632) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 8265105231896812109908) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 110511187370117) (lf 3408159) (lf 110511187370117) (lf 110511187370117)) (node (lf 125906229502117) (lf 1008913530995081268) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 8265006121918684200988) (lf 4228309023) (lf 4228309023)) (node (lf 6510321693) (lf 1062977063663534184) (lf 6510321693) (lf 6510321693))) (node (node (lf 87420906365067) (lf 3424599) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390292645) (lf 1008922877850550356) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 7084333445201925619756) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 135249863294996) (lf 15906709733) (lf 15906709733))) (node (node (lf 117110136348821) (lf 1008913528579162128) (lf 117110136348821) (lf 117110136348821)) (node (lf 16308920467) (lf 7822239221555506102288) (lf 16308920467) (lf 16308920467)) (node (lf 794703) (lf 7527091336166825705524) (lf 794703) (lf 794703)) (node (lf 131407344877742) (lf 135253218738246) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 13221568645) (lf 140753462083774) (lf 13221568645) (lf 13221568645)) (node (lf 1302683) (lf 1008893184392585246) (lf 1302683) (lf 1302683)) (node (lf 106115288703129) (lf 954846689524039704) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973401673) (lf 11141079078) (lf 5973401673) (lf 5973401673))) (node (node (lf 1155085) (lf 3375405) (lf 1155085) (lf 1155085)) (node (lf 100617059360903) (lf 918839882200645667) (lf 100617059360903) (lf 100617059360903)) (node (lf 175926223028284) (lf 6715389548831227346974) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338079) (lf 17180983304) (lf 6510338079) (lf 6510338079))) (node (node (lf 1140973577) (lf 3244397) (lf 1140973577) (lf 1140973577)) (node (lf 1433647) (lf 8264825971336519286800) (lf 1433647) (lf 1433647)) (node (lf 7047028745) (lf 7527136367765052981292) (lf 7047028745) (lf 7047028745)) (node (lf 6912794663) (lf 7305658333195195957270) (lf 6912794663) (lf 6912794663))) (node (node (lf 30238650327059) (lf 900803493190197272) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702591025331) (lf 954842291477528592) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430150867) (lf 8265105214304626065460) (lf 14430150867) (lf 14430150867)) (node (lf 7852679253) (lf 135256305746036) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 2617434119) (lf 2617434119)) (node (lf 10551960965571011592206) (lf 963864889196724268) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548467) (lf 8264852999531353325596) (lf 1548467) (lf 1548467)) (node (lf 123709622493337) (lf 15838699628) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 112710479093899) (lf 3408183) (lf 112710479093899) (lf 112710479093899)) (node (lf 15637881009) (lf 918844288233209928) (lf 15637881009) (lf 15637881009)) (node (lf 1663171) (lf 7379508364282998194206) (lf 1663171) (lf 1663171)) (node (lf 123709958095064) (lf 107761535320076) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384971431) (lf 7084261372214724771856) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302231115) (lf 8265096202707324796972) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 130853024677926) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782161559) (lf 878296495806578716) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 6346391613663047041048) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 8265105215404137693238) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986798647) (lf 8560181070686570725444) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1693418338862825528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31337759285257) (lf 1008895937198424092) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968418967) (lf 7527055291976643887128) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511405016791359471638) (lf 7896161336625625464904) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 9740205143287027277830) (lf 3375385) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 29140078338053) (lf 819754092724666420) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581245) (lf 8264952078723155656732) (lf 1581245) (lf 1581245)) (node (lf 1810635) (lf 140750642700356) (lf 1810635) (lf 1810635))) (node (node (lf 25840603766799) (lf 3162439) (lf 25840603766799) (lf 25840603766799)) (node (lf 15771984011) (lf 116561319460942) (lf 15771984011) (lf 15771984011)) (node (lf 47834058006599) (lf 918821190637289502) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 135249460641806) (lf 1990851) (lf 1990851))) (node (node (lf 117108257235091) (lf 918823943845543952) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 8264925050528321617936) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 918829986730311726) (lf 7449731143) (lf 7449731143)) (node (lf 130307900154029) (lf 135252279214136) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1089541) (lf 140753327849660) (lf 1089541) (lf 1089541)) (node (lf 119309428007061) (lf 900827138461597726) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953542169) (lf 7527136356769936703512) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061571270) (lf 96766150270984) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 13490069641) (lf 3522847) (lf 13490069641) (lf 13490069641)) (node (lf 30239724199943) (lf 878307492667850806) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575583) (lf 918820091125661724) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 78074452492296) (lf 15101305037) (lf 15101305037))) (node (node (lf 96217938927759) (lf 3391835) (lf 96217938927759) (lf 96217938927759)) (node (lf 130303739125925) (lf 5756068777307456864272) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973286983) (lf 7084360466799689891884) (lf 5973286983) (lf 5973286983)) (node (lf 16443613413) (lf 1153040261795479572) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957885309074) (lf 711652308504789016) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339638579221) (lf 864770298527350800) (lf 31339638579221) (lf 31339638579221)) (node (lf 630857) (lf 864790089736650804) (lf 630857) (lf 630857)) (node (lf 893033) (lf 130856380121176) (lf 893033) (lf 893033)))) (node (node (node (lf 11074183301) (lf 17248821441) (lf 11074183301) (lf 11074183301)) (node (lf 10478020865789331144716) (lf 810742501865848876) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516157) (lf 8265096191712208519192) (lf 516157) (lf 516157)) (node (lf 53332287332377) (lf 12348489755) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 15944059559941) (lf 3506477) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879637157) (lf 107215269249088) (lf 11879637157) (lf 11879637157)) (node (lf 869299194305118384) (lf 7822194193255813709854) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321431) (lf 972874285662797832) (lf 15101321431) (lf 15101321431))) (node (node (lf 97316511015049) (lf 3391859) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142328850567594852390) (lf 6641530507245635469328) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 110514274869385) (lf 8265006130714777223212) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 7231952421693516349462) (lf 15638257831) (lf 15638257831))) (node (node (lf 47832447049751) (lf 107212584894488) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973625493) (lf 8265096187314162008080) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 7896071254737473241142) (lf 14430134419) (lf 14430134419)) (node (lf 13724904574675183108148) (lf 972878686393663544) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 10134560903) (lf 10134560903)) (node (lf 105014031999119) (lf 1008913530458210348) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564843) (lf 7527046286976412385308) (lf 1564843) (lf 1564843)) (node (lf 1008925627905638552) (lf 16375570548) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 112709673787525) (lf 3178809) (lf 112709673787525) (lf 112709673787525)) (node (lf 1044936280432230564) (lf 954873085252239432) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 97926681079912863791333380) (lf 7896017198347805163550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589652184) (lf 129751768203276) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 46730922074131) (lf 878287698908119056) (lf 46730922074131) (lf 46730922074131)) (node (lf 7010555477762724118670) (lf 7895918111459421437968) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1053954476615417994) (lf 8264952088618760306734) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 13154779204) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985488007) (lf 878300893853155356) (lf 100615985488007) (lf 100615985488007)) (node (lf 30239992635415) (lf 7084261376612771282968) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307415701) (lf 918839882334961728) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880247) (lf 9076843028238220197958) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1335429) (lf 1007731) (lf 1335429) (lf 1335429)) (node (lf 10330428896601853558792) (lf 878296495940796446) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361651925158) (lf 8264925054926368129048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 963882476215320652) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 110510650499207) (lf 3522841) (lf 110510650499207) (lf 110510650499207)) (node (lf 10773348927598900822020) (lf 900827139937992756) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12684992669) (lf 7822239228152575868956) (lf 12684992669) (lf 12684992669)) (node (lf 1826971) (lf 1098987168984891462) (lf 1826971) (lf 1826971))) (node (node (lf 43432789794827) (lf 3359055) (lf 43432789794827) (lf 43432789794827)) (node (lf 59926403964965) (lf 123151745400867) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217821732469624815622) (lf 954849988058923038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1153022669206519822) (lf 1876069) (lf 1876069))) (node (node (lf 86321931657349) (lf 954852740864573456) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691405331) (lf 7527082309176361648144) (lf 3691405331) (lf 3691405331)) (node (lf 61028197523471) (lf 954858784151945262) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906480301) (lf 127556503011396) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 4630585349) (lf 17249001663) (lf 4630585349) (lf 4630585349)) (node (lf 972878684850667668) (lf 89620801503262) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11511056563710617616408) (lf 8265006119719660945432) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9076798002144061472918) (lf 9396248588) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 80396297311661228071944203) (lf 3260709) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 10847144907794593103878) (lf 954863182198366262) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1564855) (lf 954848888547295260) (lf 1564855) (lf 1564855)) (node (lf 1810645) (lf 90169080578056) (lf 1810645) (lf 1810645))) (node (node (lf 711647915559436422) (lf 3375457) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130304007577741) (lf 6641512492847125954576) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 7822230229749414133804) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 11812388886) (lf 16443547813) (lf 16443547813))) (node (node (lf 1237015) (lf 810737553325326360) (lf 1237015) (lf 1237015)) (node (lf 64325255864357) (lf 7527172381168909221904) (lf 64325255864357) (lf 64325255864357)) (node (lf 794697) (lf 918833285265195060) (lf 794697) (lf 794697)) (node (lf 16577896691) (lf 134155988795496) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 121506572181645) (lf 864785690750451747) (lf 121506572181645) (lf 121506572181645)) (node (lf 1007677) (lf 6641539521041959993372) (lf 1007677) (lf 1007677)) (node (lf 6510288921) (lf 13154345028) (lf 6510288921) (lf 6510288921))) (node (node (lf 24740957888517) (lf 3506479) (lf 24740957888517) (lf 24740957888517)) (node (lf 15637815463) (lf 963875884313002048) (lf 15637815463) (lf 15637815463)) (node (lf 1153027620231119024) (lf 7084333437505344225310) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14967038111) (lf 8560262102494514708488) (lf 14967038111) (lf 14967038111))) (node (node (lf 96766755192972) (lf 3342711) (lf 96766755192972) (lf 96766755192972)) (node (lf 97318524510375) (lf 702640711941718032) (lf 97318524510375) (lf 97318524510375)) (node (lf 119310502109321) (lf 918828887218683948) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 118758262374436) (lf 16577781959) (lf 16577781959))) (node (node (lf 87421443301523) (lf 1008889885857439768) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702859460757) (lf 6420169582758764707864) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632900) (lf 918834384776822838) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 1098979475960266808) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13355835527) (lf 3178765) (lf 13355835527) (lf 13355835527)) (node (lf 999903581552459926) (lf 878301994572759086) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1400987) (lf 8264916049926136627228) (lf 1400987) (lf 1400987)) (node (lf 761939) (lf 2097307) (lf 761939) (lf 761939))) (node (node (lf 95118293049477) (lf 3350935) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936280432214152) (lf 112155421147171) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 112713432342661) (lf 819741998834958366) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 81373390077966) (lf 1892581) (lf 1892581))) (node (node (lf 29139004497941) (lf 774708755769425936) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 7084324422609508073488) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5167947789) (lf 819750794927980590) (lf 5167947789) (lf 5167947789)) (node (lf 15906726059) (lf 15839133804) (lf 15906726059) (lf 15906726059))) (node (node (lf 6715326495144419672198) (lf 864776894858919964) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407855654) (lf 7895918115857467949080) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 954868679756595264) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1112522164304265398)))) (node (node (node (node (lf 1335431) (lf 17248985277) (lf 1335431) (lf 1335431)) (node (lf 10330573028832560971784) (lf 810737553727979550) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653868811560468630) (lf 810731501045317656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 8265105227498765598796) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 84122371432581) (lf 3473693) (lf 84122371432581) (lf 84122371432581)) (node (lf 15369347237) (lf 963869282075697204) (lf 15369347237) (lf 15369347237)) (node (lf 4362592311) (lf 7527136358968959959068) (lf 4362592311) (lf 4362592311)) (node (lf 999920077649821850) (lf 1071975466825269336) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 43433863536647) (lf 3490133) (lf 43433863536647) (lf 43433863536647)) (node (lf 11068532865973856059428) (lf 963886874261880899) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 963880284776317062) (lf 8265096195010743402526) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 107762072190996) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108257235077) (lf 963849490866397200) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170899) (lf 8264952072126085890064) (lf 12148170899) (lf 12148170899)) (node (lf 5302231057) (lf 8265096203806836424750) (lf 5302231057) (lf 5302231057)) (node (lf 7449927727) (lf 118760544075846) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 4630683653) (lf 16577847487) (lf 4630683653) (lf 4630683653)) (node (lf 237595) (lf 963857187447791646) (lf 237595) (lf 237595)) (node (lf 12953526455) (lf 918817892102406168) (lf 12953526455) (lf 12953526455)) (node (lf 5973401685) (lf 10403102742) (lf 5973401685) (lf 5973401685))) (node (node (lf 11476787339) (lf 3211559) (lf 11476787339) (lf 11476787339)) (node (lf 15503581351) (lf 1008906378532118582) (lf 15503581351) (lf 15503581351)) (node (lf 1581121) (lf 8265096193911231774748) (lf 1581121) (lf 1581121)) (node (lf 1810589) (lf 118756383326216) (lf 1810589) (lf 1810589))) (node (node (lf 783713206178758790) (lf 3514795) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707655931444491223180) (lf 7526956208386795044880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933166948361) (lf 7527091331768779194412) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 127553416003606) (lf 7449927751) (lf 7449927751))) (node (node (lf 30238650343447) (lf 878301993096364056) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593337364) (lf 918813494055895056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 954862082686828596) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 135255768875116) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4764803079) (lf 3326211) (lf 4764803079) (lf 4764803079)) (node (lf 990895282651873420) (lf 900827139401121836) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1007679) (lf 7526983236581629083676) (lf 1007679) (lf 1007679)) (node (lf 123709622509769) (lf 14496522328) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 86321394720907) (lf 3424565) (lf 86321394720907) (lf 86321394720907)) (node (lf 15637815461) (lf 1008911880586788928) (lf 15637815461) (lf 15637815461)) (node (lf 614467) (lf 7895990176750040891422) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 90169349013516) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 97318524477583) (lf 6346391609265000529936) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262138234951729288) (lf 954857684640317484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 101166210285606) (lf 1908841) (lf 1908841))) (node (node (lf 100615985504407) (lf 734173611149213724) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759956) (lf 702645109988229144) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 954863182198456374) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1103514964915290292) (lf 1108004267401068632) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 7305658333200028598407) (lf 3408145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 319523) (lf 900827139535339566) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 7527055294175667142684) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 101166881923128) (lf 778323) (lf 778323))) (node (node (lf 6346382602072256233604) (lf 3473729) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7181017131) (lf 954875284275494988) (lf 7181017131) (lf 7181017131)) (node (lf 125908377247941) (lf 7527136360068471586846) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 11812323342) (lf 1876131) (lf 1876131))) (node (node (lf 46732801155093) (lf 819744752043212816) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460911) (lf 7895981161854204739600) (lf 12953460911) (lf 12953460911)) (node (lf 130306960629957) (lf 7379562416274619760686) (lf 130306960629957) (lf 130306960629957)) (node (lf 1071986469458493610) (lf 2097328) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7896026205551489900678) (lf 89620667285532) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957911) (lf 6715389545532692463640) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834291348) (lf 8265096213702441074752) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986815065))))) (node (node (node (node (node (lf 286727) (lf 7852466233) (lf 286727) (lf 286727)) (node (lf 31337759301641) (lf 963859940924637212) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669463) (lf 6715398552731947221016) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 954873077803106376) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 79791760533807327459983364) (lf 3162391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400995) (lf 1008901984982138926) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 7527082315773431414812) (lf 12953559221) (lf 12953559221)) (node (lf 104576584825608356753915930) (lf 1098986069473263684) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1171471) (lf 3195205) (lf 1171471) (lf 1171471)) (node (lf 15772000427) (lf 1008918479804039244) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 900806792127774750) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 129751902421006) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840614172431630340) (lf 878307490117713936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751766673) (lf 783705505234534416) (lf 106114751766673) (lf 106114751766673)) (node (lf 1062970472097464460) (lf 8265006131814288850990) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13429720636300764741676) (lf 129754720993336) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1335443) (lf 140753864851676) (lf 1335443) (lf 1335443)) (node (lf 119309428007063) (lf 864780749256523806) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558553) (lf 819738700300075032) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164759) (lf 10402988040) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 13490004101) (lf 3440927) (lf 13490004101) (lf 13490004101)) (node (lf 125905692565637) (lf 864791188308672547) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228243487) (lf 900805692616146972) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 1071986461941547116) (lf 6241820749) (lf 6241820749))) (node (node (lf 96216999387275) (lf 3490135) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318390292621) (lf 1008923970718318627) (lf 97318390292621) (lf 97318390292621)) (node (lf 4899528773) (lf 7822203208151649861676) (lf 4899528773) (lf 4899528773)) (node (lf 16443580645) (lf 17181081620) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136283269) (lf 734172511369134104) (lf 117110136283269) (lf 117110136283269)) (node (lf 8929043885775664726162) (lf 7896026197850478526480) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510206993) (lf 819754093462863924) (lf 6510206993) (lf 6510206993)) (node (lf 7449976937) (lf 17181491270) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 10000375941) (lf 135255903944894) (lf 10000375941) (lf 10000375941)) (node (lf 1269907) (lf 1008913529518686238) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 963853888912998424) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 1441819) (lf 5973401625) (lf 5973401625))) (node (node (lf 15944059559947) (lf 3391789) (lf 15944059559947) (lf 15944059559947)) (node (lf 127005875364007) (lf 918839882200670272) (lf 127005875364007) (lf 127005875364007)) (node (lf 175926223028280) (lf 7084324430306089467934) (lf 175926223028280) (lf 175926223028280)) (node (lf 6376054863) (lf 8560027915313891016712) (lf 6376054863) (lf 6376054863))) (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (node (lf 25841409253391) (lf 5829873768000938803216) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745161) (lf 864785691690139692) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 972874286602321942) (lf 16040927463) (lf 16040927463))) (node (node (lf 47830836371475) (lf 900827138058944536) (lf 47830836371475) (lf 47830836371475)) (node (lf 99517816152213) (lf 963849490866487312) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309199059) (lf 7527136373262611120182) (lf 16309199059) (lf 16309199059)) (node (lf 7852679221) (lf 17181868148) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 4764917767) (lf 4764917767)) (node (lf 10551960982613777399830) (lf 1008900880973791267) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 6420241642551826022428) (lf 1548459) (lf 1548459)) (node (lf 119311307448473) (lf 15973179502) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 112711552835723) (lf 3424567) (lf 112711552835723) (lf 112711552835723)) (node (lf 15637815433) (lf 109956397858851) (lf 15637815433) (lf 15637815433)) (node (lf 1728707) (lf 7527082316872943042590) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942040) (lf 108861046964236) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1220629) (lf 734170311808974864) (lf 1220629) (lf 1220629)) (node (lf 131403384971407) (lf 7526983229984559317008) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772262603) (lf 8265105209906579554348) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 135251071254566) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615985488019) (lf 783715955829489692) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772698647) (lf 6420178589958019465240) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007239381) (lf 7527172407557188288576) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986667575) (lf 9002902928456405270596) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1106053) (lf 1693418338862694456) (lf 1106053) (lf 1106053)) (node (lf 48929945329673) (lf 1008892084880957468) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505322663) (lf 783709903281045528) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215052822) (lf 8265096218100487585864) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 9740205143287027277828) (lf 3408153) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 55528894341157) (lf 864790095440904244) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 7084369465202851627036) (lf 12685058221) (lf 12685058221)) (node (lf 1810587) (lf 972886379418288198) (lf 1810587) (lf 1810587))) (node (node (lf 43432789811215) (lf 3211591) (lf 43432789811215) (lf 43432789811215)) (node (lf 8633859947400709554314) (lf 117653516173347) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 56630687948871) (lf 7822338308443889827870) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990819) (lf 17181032462) (lf 1990819) (lf 1990819))) (node (node (lf 99516339626131) (lf 918813493921603600) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 6715425569931664982032) (lf 3691421747) (lf 3691421747)) (node (lf 5302181903) (lf 7822338317239982850094) (lf 5302181903) (lf 5302181903)) (node (lf 15906676941) (lf 17181376568) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 872488965) (lf 134156258083004) (lf 872488965) (lf 872488965)) (node (lf 119309428007049) (lf 918823944785068062) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543157) (lf 864774696573861912) (lf 4362543157) (lf 4362543157)) (node (lf 8191327264458147414166) (lf 96766151057416) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 13490135177) (lf 3178789) (lf 13490135177) (lf 13490135177)) (node (lf 56628540203047) (lf 100066497511478) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581247) (lf 7822338307344378200092) (lf 1581247) (lf 1581247)) (node (lf 1843421) (lf 82472499068936) (lf 1843421) (lf 1843421))) (node (node (lf 96217938911371) (lf 3440987) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739125901) (lf 5829855753602429288464) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047028807) (lf 7379508371979579588652) (lf 7047028807) (lf 7047028807)) (node (lf 15906676933) (lf 8781713109969049321492) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230218758660702340) (lf 774708756306296856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 29140480991253) (lf 7822284257551779889168) (lf 29140480991253) (lf 29140480991253)) (node (lf 794701) (lf 8265006135112823734324) (lf 794701) (lf 794701)) (node (lf 202317522370664) (lf 134154915053656) (lf 202317522370664) (lf 202317522370664)))) (node (node (node (lf 13221666949) (lf 17248821441) (lf 13221666949) (lf 13221666949)) (node (lf 10478164980977407000588) (lf 878300894926897196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499763) (lf 8265105198911463276568) (lf 499763) (lf 499763)) (node (lf 5973385289) (lf 12349300792) (lf 5973385289) (lf 5973385289))) (node (node (lf 24740957921293) (lf 3359023) (lf 24740957921293) (lf 24740957921293)) (node (lf 15637733541) (lf 954868685058244672) (lf 15637733541) (lf 15637733541)) (node (lf 9445602264933595545776) (lf 7895981169550786134046) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843423) (lf 7305739390291907379208) (lf 1843423) (lf 1843423))) (node (node (lf 792713258540826760) (lf 3277173) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11142328842320922066958) (lf 6715317483540607893520) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107668906183) (lf 900814488709169196) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 1153040261929697302) (lf 16577847527) (lf 16577847527))) (node (node (lf 47832446984199) (lf 954846689523949592) (lf 47832446984199) (lf 47832446984199)) (node (lf 134702591025317) (lf 8265105194513416765456) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 8265006136212335362102) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662549) (lf 1044936280431722552) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13355786375) (lf 3260681) (lf 13355786375) (lf 13355786375)) (node (lf 122606218043535) (lf 810743601377476654) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564827) (lf 774704903049543708) (lf 1564827) (lf 1564827)) (node (lf 1008925627905540248) (lf 16509747227) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 95118293082253) (lf 3359035) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044931881714614408) (lf 963880277192015939) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 97926681115941660810297348) (lf 8264952079822667284510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 134149814779916) (lf 843877) (lf 843877))) (node (node (lf 29139004465171) (lf 734173610343907344) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 8264852992934283558928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 7084369475098456277038) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 13288996934) (lf 7315742763) (lf 7315742763))) (node (node (lf 118208171532423) (lf 819744752848519196) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424633258023) (lf 7526983234382605828120) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771093) (lf 7822338327135587500096) (lf 134704738771093) (lf 134704738771093)) (lf 16577781975)))) (node (node (node (node (lf 1597573) (lf 1007723) (lf 1597573) (lf 1597573)) (node (lf 10330573011789929414664) (lf 783715955963707422) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925142) (lf 6715425574329711493144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 1008918473160114252) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 10268778631) (lf 3375389) (lf 10268778631) (lf 10268778631)) (node (lf 88255274414894044026257412) (lf 98966985883700) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548461) (lf 7896026204447548293148) (lf 1548461) (lf 1548461)) (node (lf 1728715) (lf 1107994368239648838) (lf 1728715) (lf 1728715))) (node (node (lf 43433863536651) (lf 3375445) (lf 43433863536651) (lf 43433863536651)) (node (lf 59926403964941) (lf 123156241842254) (lf 59926403964941) (lf 59926403964941)) (node (lf 127008023060679) (lf 963857187447881758) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 90169885884436) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339658901) (lf 954842291477438480) (lf 99516339658901) (lf 99516339658901)) (node (lf 7717969971) (lf 810727102998806544) (lf 7717969971) (lf 7717969971)) (node (lf 100949364644899552838074382) (lf 963865983540903982) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1067481769849749676) (lf 134153572876356) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1409392645) (lf 17248936159) (lf 1409392645) (lf 1409392645)) (node (lf 7969822186296669536392) (lf 86866653634590) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719541) (lf 900803493592891416) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 96766419492876) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 9597722763) (lf 3309861) (lf 9597722763) (lf 9597722763)) (node (lf 10847144912192639614982) (lf 963870381587324982) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819226783) (lf 963856087936253980) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 91268592222216) (lf 14832803997) (lf 14832803997))) (node (node (lf 783705509597364358) (lf 3408225) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 130304812884133) (lf 6715299469142098378768) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973286981) (lf 7896017206044386557996) (lf 5973286981) (lf 5973286981)) (node (lf 15369543845) (lf 101165136543766) (lf 15369543845) (lf 15369543845))) (node (node (lf 17044108140563) (lf 810731500307120152) (lf 17044108140563) (lf 17044108140563)) (node (lf 64324987297813) (lf 900799095546380304) (lf 64324987297813) (lf 64324987297813)) (node (lf 598033) (lf 7822338320538517733428) (lf 598033) (lf 598033)) (node (lf 16443662547) (lf 135255500439656) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1006706695) (lf 3227907) (lf 1006706695) (lf 1006706695)) (node (lf 846763051944411276) (lf 864785697394393132) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516147) (lf 6715326497336932417564) (lf 516147) (lf 516147)) (node (lf 5973286937) (lf 13288824902) (lf 5973286937) (lf 5973286937))) (node (node (lf 42334217805837) (lf 3309875) (lf 42334217805837) (lf 42334217805837)) (node (lf 15637880999) (lf 963875879145463872) (lf 15637880999) (lf 15637880999)) (node (lf 1153027620096901296) (lf 7527055295275178770462) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1826975) (lf 81373255860236) (lf 1826975) (lf 1826975))) (node (node (lf 96766755192968) (lf 3375481) (lf 96766755192968) (lf 96766755192968)) (node (lf 97318524510351) (lf 7822122127965194256400) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044953874296258756) (lf 7822338316140471222316) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577781927) (lf 135250937036836) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615582834835) (lf 1008895936929988632) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322458773) (lf 6715317487938654404632) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 7822338321638029361206) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547829) (lf 1107986675215024184) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11208417415) (lf 3162383) (lf 11208417415) (lf 11208417415)) (node (lf 999903581552459918) (lf 864786790262095907) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 855787295240175770) (lf 6715398554930970476572) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761931) (lf 2097275) (lf 761931) (lf 761931))) (node (node (lf 112710479093893) (lf 3375425) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 112155421147203) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 7896026205547059920926) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 82472901722126) (lf 1925349) (lf 1925349))) (node (node (lf 46731190542357) (lf 878296495001272336) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 7527046280379342618640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939107644646129676) (lf 7822239238048180518958) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943819) (lf 15973351534) (lf 16040943819) (lf 16040943819))) (node (node (lf 7895918115861830975622) (lf 900809546141335580) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 8264852997332330070040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 963875879145553984) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986913385)))) (node (node (node (node (lf 1597575) (lf 17248919773) (lf 1597575) (lf 1597575)) (node (lf 84122774184073) (lf 810734798842003486) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 7896017195049270280216) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 963886874261880910) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 9731907717) (lf 3490077) (lf 9731907717) (lf 9731907717)) (node (lf 12148056197) (lf 1008905279020367907) (lf 12148056197) (lf 12148056197)) (node (lf 4362592303) (lf 864776895597117468) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 1098997064589541464) (lf 1810525) (lf 1810525))) (node (node (lf 43433863667727) (lf 3539285) (lf 43433863667727) (lf 43433863667727)) (node (lf 11068532857727317475340) (lf 1008922871206674467) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1035937878814244998) (lf 8265105202209998159902) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 118757188632596) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136316053) (lf 963877532305375248) (lf 117110136316053) (lf 117110136316053)) (node (lf 16308936883) (lf 7084369458605781860368) (lf 16308936883) (lf 16308936883)) (node (lf 6510207049) (lf 8265105211006091182126) (lf 6510207049) (lf 6510207049)) (node (lf 7449731119) (lf 127556637229126) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 4630814725) (lf 140753999085790) (lf 4630814725) (lf 4630814725)) (node (lf 253979) (lf 963877533244899358) (lf 253979) (lf 253979)) (node (lf 106115288719513) (lf 7822338305145354944536) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106603545) (lf 10067337238) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 13624270987) (lf 3260711) (lf 13624270987) (lf 13624270987)) (node (lf 12282290311) (lf 1008913531129298998) (lf 12282290311) (lf 12282290311)) (node (lf 1441187619047702584) (lf 8265105201110486532124) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826911) (lf 129751499767816) (lf 1826911) (lf 1826911))) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486540) (lf 684626313432203280) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 819749695416352812) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 134150485868566) (lf 7449927719) (lf 7449927719))) (node (node (lf 47830836387863) (lf 864780748853870616) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593222676) (lf 7822338300747308433424) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7718215763) (lf 963869282075787316) (lf 7718215763) (lf 7718215763)) (node (lf 16309182643) (lf 17181802604) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 1543626759) (lf 1543626759)) (node (lf 8117414155484147122316) (lf 94568939372588) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 417835) (lf 711654508266242076) (lf 417835) (lf 417835)) (node (lf 123709622509721) (lf 15570526312) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 95117487743115) (lf 3506485) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416491657) (lf 1008911876090257472) (lf 12416491657) (lf 12416491657)) (node (lf 680003) (lf 8264925058224903012382) (lf 680003) (lf 680003)) (node (lf 141302345490649) (lf 91268860657676) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 131403519221927) (lf 6420178585559972954128) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044953874296258696) (lf 963864884029276204) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 860263) (lf 107763280150566) (lf 860263) (lf 860263))) (node (node (lf 118208171548823) (lf 711654507528044572) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 7822122132363240767512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400518164) (lf 963870381587415094) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 1108013063494090856) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1122313) (lf 3457297) (lf 1122313) (lf 1122313)) (node (lf 352291) (lf 95668451000366) (lf 352291) (lf 352291)) (node (lf 4362575901) (lf 783712102304301084) (lf 4362575901) (lf 4362575901)) (node (lf 1007711) (lf 17181311131) (lf 1007711) (lf 1007711))) (node (node (lf 7526974222789667537028) (lf 3506497) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468875) (lf 963882476215304259) (lf 3154468875) (lf 3154468875)) (node (lf 117111747289221) (lf 864777995108745246) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 101164599672846) (lf 1925351) (lf 1925351))) (node (node (lf 29139004465157) (lf 819734301515366416) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879702673) (lf 8264916043329066860560) (lf 11879702673) (lf 11879702673)) (node (lf 130305886822541) (lf 7527136368864564609070) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 107764488110136) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 85767142006812) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 7084324427007554584600) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 8265105220901695832128) (lf 1761367) (lf 1761367)) (lf 7986815033))))) (node (node (node (node (node (lf 548871) (lf 7047159865) (lf 548871) (lf 548871)) (node (lf 48929945346057) (lf 963856087936163868) (lf 48929945346057) (lf 48929945346057)) (node (lf 100617327796375) (lf 7084333434206809341976) (lf 100617327796375) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 963880277192065096) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 9740205138888510980100) (lf 3277079) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466531) (lf 1008901980485607470) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 810733700068573212) (lf 12953559213) (lf 12953559213)) (node (lf 1827037) (lf 1107993268728021060) (lf 1827037) (lf 1827037))) (node (node (lf 43431850270731) (lf 3293509) (lf 43431850270731) (lf 43431850270731)) (node (lf 11745452171) (lf 116553870327843) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 7822320294045380313118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 130851414065166) (lf 1925315) (lf 1925315))) (node (node (lf 86321931657363) (lf 900809545336029200) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460881) (lf 7822203192758487072784) (lf 12953460881) (lf 12953460881)) (node (lf 8707854107422429315212) (lf 7896107279136445759534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 130854232637496) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 1597587) (lf 140753864851644) (lf 1597587) (lf 1597587)) (node (lf 101715094446217) (lf 864777994370547742) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543159) (lf 7822239225953552613400) (lf 4362543159) (lf 4362543159)) (node (lf 135804653068487) (lf 9127813128) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 10268844169) (lf 3473695) (lf 10268844169) (lf 10268844169)) (node (lf 8412526040113556504708) (lf 864791194952532022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 7896107269240841109532) (lf 12953575607) (lf 12953575607)) (node (lf 6241820701) (lf 76974940848136) (lf 6241820701) (lf 6241820701))) (node (node (lf 87420906365063) (lf 3539287) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304007577771) (lf 1008923970718318659) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259987013) (lf 7895990184446622285868) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 8781388850795878055956) (lf 15638241477) (lf 15638241477))) (node (node (lf 6641530511650192507012) (lf 878287699444989976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 8264961079325340647440) (lf 1482805) (lf 1482805)) (node (lf 647185) (lf 8264961099116549947444) (lf 647185) (lf 647185)) (node (lf 909421) (lf 127557845188696) (lf 909421) (lf 909421)))) (node (node (node (lf 11074117765) (lf 2105569) (lf 11074117765) (lf 11074117765)) (node (lf 1269899) (lf 783720904101576748) (lf 1269899) (lf 1269899)) (node (lf 12953526425) (lf 1008889885857792024) (lf 12953526425) (lf 12953526425)) (node (lf 53332287332425) (lf 1441947) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 24740152582155) (lf 3440941) (lf 24740152582155) (lf 24740152582155)) (node (lf 127005875298439) (lf 105564055650368) (lf 127005875298439) (lf 127005875298439)) (node (lf 175926223011896) (lf 7527046288075924013086) (lf 175926223011896) (lf 175926223011896)) (node (lf 6376054815) (lf 7305658325498614562824) (lf 6376054815) (lf 6376054815))) (node (node (lf 1224988445433233416) (lf 3457393) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 61026049777679) (lf 6346382602065745772560) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125765) (lf 7822284272944942678060) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 1062946279149895702) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832446984211) (lf 89620398850072) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702322573477) (lf 1008885487811280912) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916691) (lf 864791189248278582) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 17181884534) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 10551960982613777399822) (lf 1008900885470511148) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548443) (lf 6641602571436743295004) (lf 1548443) (lf 1548443)) (node (lf 123709622395033) (lf 15972917358) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 86321394720901) (lf 3506487) (lf 86321394720901) (lf 86321394720901)) (node (lf 15637880969) (lf 109956397858883) (lf 15637880969) (lf 15637880969)) (node (lf 1613893) (lf 810734799580200990) (lf 1613893) (lf 1613893)) (node (lf 140752589668572) (lf 118756651761676) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 15944596496403) (lf 878285499884830736) (lf 15944596496403) (lf 15944596496403)) (node (lf 131404458746023) (lf 711647911196475408) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 7527082325669036064814) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 17181229094) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118208171532435) (lf 878297595318222876) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508519) (lf 6641539518842936737816) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510599237781) (lf 900825483825446976) (lf 121510599237781) (lf 121510599237781)) (node (lf 13798700558169410289718) (lf 8560262135479863541828) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1138821) (lf 1693418338057388088) (lf 1138821) (lf 1138821)) (node (lf 48932092846101) (lf 1008913529384468508) (lf 48932092846101) (lf 48932092846101)) (node (lf 135801968320663) (lf 7822203197156533583896) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 8265105225299742343240) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 84122371432583) (lf 3424537) (lf 84122371432583) (lf 84122371432583)) (node (lf 10773348927599370608674) (lf 864790088998453300) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12685058205) (lf 7527091322972686172188) (lf 12685058205) (lf 12685058205)) (node (lf 1827027) (lf 1044943973456347206) (lf 1827027) (lf 1827027))) (node (node (lf 43433863553039) (lf 3342663) (lf 43433863553039) (lf 43433863553039)) (node (lf 1417261) (lf 117653516173379) (lf 1417261) (lf 1417261)) (node (lf 47834057990151) (lf 7896125284738862252062) (lf 47834057990151) (lf 47834057990151)) (node (lf 1597603) (lf 972874286065451022) (lf 1597603) (lf 1597603))) (node (node (lf 117108525670547) (lf 79170072240144) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187603) (lf 7084360451406527102992) (lf 3557187603) (lf 3557187603)) (node (lf 7449731087) (lf 7896125293534955274286) (lf 7449731087) (lf 7449731087)) (node (lf 15906676909) (lf 108864805060676) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1409359877) (lf 17249001711) (lf 1409359877) (lf 1409359877)) (node (lf 828746454143238280) (lf 918821190502998046) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639449) (lf 7822284261949826400280) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 1071931486360158216) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 7379382255801213173892) (lf 3195173) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10846928735012479320070) (lf 100060793167926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819292335) (lf 7896125283639350624284) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 6124994647185017716744) (lf 15101304989) (lf 15101304989))) (node (node (lf 96217938911367) (lf 3539291) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318390243469) (lf 6346364587667236257808) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899528713) (lf 7527082324569524437036) (lf 4899528713) (lf 4899528713)) (node (lf 15906676901) (lf 90170020102166) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230220957683957892) (lf 878296495538143256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64324987412517) (lf 7896071233846752313360) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510190609) (lf 900818886755680308) (lf 6510190609) (lf 6510190609)) (node (lf 7986913395) (lf 135254426697816) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13221798021) (lf 3162371) (lf 13221798021) (lf 13221798021)) (node (lf 10478164998020038606868) (lf 819749701120606252) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499755) (lf 6346391615862070296604) (lf 499755) (lf 499755)) (node (lf 5973385241) (lf 12349038648) (lf 5973385241) (lf 5973385241))) (node (node (lf 42333143965709) (lf 3408175) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416589991) (lf 954868679756505152) (lf 12416589991) (lf 12416589991)) (node (lf 1153027620231151800) (lf 8264916051025648255006) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321375) (lf 7969876220142187741192) (lf 15101321375) (lf 15101321375))) (node (node (lf 79724123619464) (lf 3252619) (lf 79724123619464) (lf 79724123619464)) (node (lf 11142328850567594852366) (lf 7084252365015470014480) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119310502125705) (lf 7822320301741961707564) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 11812503588) (lf 16040911047) (lf 16040911047))) (node (node (lf 84022336846697872777953286) (lf 963853888912908312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702591025301) (lf 5829873772398985314328) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 900819986267308086) (lf 1744981) (lf 1744981)) (node (lf 16443662517) (lf 1062950678941237304) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 10134610055) (lf 3293449) (lf 10134610055) (lf 10134610055)) (node (lf 855771350710796430) (lf 819750793317302307) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466539) (lf 7822194192156302082076) (lf 1466539) (lf 1466539)) (node (lf 1008925627771322520) (lf 16509788278) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 112710479126669) (lf 3391803) (lf 112710479126669) (lf 112710479126669)) (node (lf 1044936279761125512) (lf 1008916274136809539) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 97926681115943859833552900) (lf 7084369466302363254814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843843) (lf 135249326424076) (lf 843843) (lf 843843))) (node (node (lf 46731190509587) (lf 711647910458277904) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781442908838841073806) (lf 6641602564839673528336) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551710733) (lf 7379517380278345973806) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 14496956504) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782210711) (lf 878301993364799516) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 711652309242986520) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 7896125303430559924288) (lf 134704470204565) (lf 134704470204565)) (lf 16577781943)))) (node (node (node (node (lf 1138823) (lf 17248985325) (lf 1138823) (lf 1138823)) (node (lf 10330573028832560988180) (lf 783713201077731358) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076626847213796245654) (lf 7084360455804573614104) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 7896161338824648720460) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 110511187370119) (lf 3391773) (lf 110511187370119) (lf 110511187370119)) (node (lf 12148121765) (lf 98961281540148) (lf 12148121765) (lf 12148121765)) (node (lf 1548445) (lf 8264961085922410414108) (lf 1548445) (lf 1548445)) (node (lf 1728667) (lf 140750776918086) (lf 1728667) (lf 1728667))) (node (node (lf 25840603750407) (lf 3391829) (lf 25840603750407) (lf 25840603750407)) (node (lf 59926403915789) (lf 123151745400899) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 1008893184392675358) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 11812372500) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525703317) (lf 963849490866135056) (lf 117108525703317) (lf 117108525703317)) (node (lf 92487031301390908245950482) (lf 7822230214356251344912) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510207053) (lf 1008901980485697582) (lf 6510207053) (lf 6510207053)) (node (lf 1957999) (lf 135253084520516) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2483134469) (lf 17248936127) (lf 2483134469) (lf 2483134469)) (node (lf 972878684850667656) (lf 107212987547678) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416639157) (lf 7896107267041817853976) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 10403037198) (lf 1777753) (lf 1777753))) (node (node (lf 11476770955) (lf 3326245) (lf 11476770955) (lf 11476770955)) (node (lf 12282355879) (lf 1008906378532012067) (lf 12282355879) (lf 12282355879)) (node (lf 1564847) (lf 1008892084881047580) (lf 1564847) (lf 1564847)) (node (lf 1810637) (lf 11812274184) (lf 1810637) (lf 1810637))) (node (node (lf 783713206245908618) (lf 3440993) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 6936768500368374268044) (lf 7084234350616960499728) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047028805) (lf 8264952087519248678956) (lf 7047028805) (lf 7047028805)) (node (lf 7047274567) (lf 107762206408726) (lf 7047274567) (lf 7047274567))) (node (node (lf 30238247673875) (lf 878300893584719896) (lf 30238247673875) (lf 30238247673875)) (node (lf 93089501971846011145191444) (lf 7896107262643771342864) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 794641) (lf 7896125296833490157620) (lf 794641) (lf 794641)) (node (lf 16443662515) (lf 17181769832) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1543577607) (lf 3260675) (lf 1543577607) (lf 1543577607)) (node (lf 990878240020267148) (lf 900814494413422636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516139) (lf 7084261378811794538524) (lf 516139) (lf 516139)) (node (lf 119311441764553) (lf 13288562758) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 81000833945388945089052676) (lf 3375413) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 963877535526600768) (lf 12416589989) (lf 12416589989)) (node (lf 565315) (lf 783713201815928862) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 7231790286609372577804) (lf 1843297) (lf 1843297))) (node (node (lf 96766755176584) (lf 3424633) (lf 96766755176584) (lf 96766755176584)) (node (lf 131403519221931) (lf 7895909104260166680592) (lf 131403519221931) (lf 131403519221931)) (node (lf 972888033719779464) (lf 7896125292435443646508) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15503777959) (lf 17181212708) (lf 15503777959) (lf 15503777959))) (node (node (lf 118207768879251) (lf 1008889885857701912) (lf 118207768879251) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 7084252369413516525592) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 7896125297933001785398) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443416757) (lf 140749837828152) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13355901063) (lf 3211535) (lf 13355901063) (lf 13355901063)) (node (lf 8191210140077751713934) (lf 864786796906020910) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 7084333436405832597532) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 1071946879522947108) (lf 1007709) (lf 1007709))) (node (node (lf 112711552835717) (lf 3408193) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154485291) (lf 112163272900684) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 8264961087021922041886) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 90169483231246) (lf 1990885) (lf 1990885))) (node (node (lf 29138736029701) (lf 783715955024183312) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879702701) (lf 774698305979777040) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871749) (lf 7896026214343152943150) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 16376004724) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026205551489900690) (lf 900827138327379996) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104703966975552176150) (lf 6420241640352802766872) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 1008911876090347584) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986913369)))) (node (node (node (node (lf 1204363) (lf 17248919741) (lf 1204363) (lf 1204363)) (node (lf 101715094462613) (lf 878300893987373086) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558581) (lf 8264952076524132401176) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 1008922871206674510) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 110510650499205) (lf 3522845) (lf 110510650499205) (lf 110510650499205)) (node (lf 15369412773) (lf 1008905283517022260) (lf 15369412773) (lf 15369412773)) (node (lf 4362592287) (lf 7822284264148849655836) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 1108004263844298840) (lf 6510321749) (lf 6510321749))) (node (node (lf 81605370651179753903570950) (lf 3359063) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11068532865973856059404) (lf 1008922875703066708) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8486466154191170060422) (lf 6641611587432091074604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 127553281785876) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516339626117) (lf 1008895936393117712) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 7527091316375616405520) (lf 12282388627) (lf 12282388627)) (node (lf 647241) (lf 7084369478396991160372) (lf 647241) (lf 647241)) (node (lf 16040943791) (lf 130855172161606) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 9463472261) (lf 140753999085758) (lf 9463472261) (lf 9463472261)) (node (lf 221195) (lf 1008893184392323102) (lf 221195) (lf 221195)) (node (lf 12416639129) (lf 7896125281440327368728) (lf 12416639129) (lf 12416639129)) (node (lf 6510288983) (lf 11006861348) (lf 6510288983) (lf 6510288983))) (node (node (lf 13624500363) (lf 3309863) (lf 13624500363) (lf 13624500363)) (node (lf 15503646887) (lf 900825483422752832) (lf 15503646887) (lf 15503646887)) (node (lf 1441187619047702584) (lf 6420241643651337650206) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 134149546344456) (lf 6510338135) (lf 6510338135))) (node (node (lf 9346855575561) (lf 3309923) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709974640019669132) (lf 7822104113566684741648) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047159881) (lf 7896026213243641315372) (lf 7047159881) (lf 7047159881)) (node (lf 7986798663) (lf 135249997512726) (lf 7986798663) (lf 7986798663))) (node (node (lf 47830433718279) (lf 864774695835664408) (lf 47830433718279) (lf 47830433718279)) (node (lf 101716973740197) (lf 7896125277042280857616) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933395) (lf 1008905279020580916) (lf 5704933395) (lf 5704933395)) (node (lf 1108019665060905138) (lf 135255903092846) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 1302559) (lf 107213927071788) (lf 1302559) (lf 1302559)) (node (lf 94905178124558540946620442) (lf 7822131141761518780444) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441666201) (lf 15570264168) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 112709673787531) (lf 3522869) (lf 112709673787531) (lf 112709673787531)) (node (lf 15637880997) (lf 1008913531800387648) (lf 15637880997) (lf 15637880997)) (node (lf 1614019) (lf 6715425577628246376478) (lf 1614019) (lf 1614019)) (node (lf 141302345474265) (lf 11812306956) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 131403519221903) (lf 6641539514444890226704) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044953874296242312) (lf 1008900880974069804) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 860261) (lf 108862791794726) (lf 860261) (lf 860261))) (node (node (lf 100615582834823) (lf 878288799225069596) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857884217955877012) (lf 7895909108658213191704) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771155) (lf 1008906378532208694) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986896951) (lf 7969876246530466807864) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13745036271623) (lf 3490065) (lf 13745036271623) (lf 13745036271623)) (node (lf 417827) (lf 107214061289518) (lf 417827) (lf 417827)) (node (lf 4094074925) (lf 7822203199355556839452) (lf 4094074925) (lf 4094074925)) (node (lf 778267) (lf 891820486613844036) (lf 778267) (lf 778267))) (node (node (lf 7527046280383705464964) (lf 3522881) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7181033515) (lf 1008918473160097827) (lf 7181033515) (lf 7181033515)) (node (lf 8412670172896167502018) (lf 7822284265248361283614) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 108861181181966) (lf 1990887) (lf 1990887))) (node (node (lf 46731190509573) (lf 878301992559493136) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751783057) (lf 6715398548333900709904) (lf 106114751783057) (lf 106114751783057)) (node (lf 1062970472097464516) (lf 864786791201767470) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315742765) (lf 108863999754296) (lf 7315742765) (lf 7315742765))) (node (node (lf 13745439023113) (lf 107212853329948) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 774702704026288152) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 918844280381472840) (lf 48934106488855) (lf 48934106488855)) (lf 7986683961))))))
set_option maxRecDepth 524288 in
private def p39780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0c09d514989721b541394331801a007439885e90a090c96198832508e9451e199857d01fd451630c86150d3518ce40f84748c6318c43478632a12b01e484a51438cb245062e1862ea0331ecc398871080871cc42f48042929f137c80c486f81121066498886e882f105c234841890f3253c43c513f8c3a147a89ec011001a07ca89dc00d03e944e613d82b3226f43cc04448bd84f6056410083e5056a074445e9135928a221a899c0730a390f8614e81a507bb0f8423183dca2630774369862e83f707ec78c820d1f0107ee10582111e3907de0fd801903ed44be7e28f57076a3c92896c49f0d86431a895c15b034d409600f80e3204944a62308847108523264a488c8a24f0bdc1a751258e6a0a9a891c0b501f544860f2815f07be1122200c40107fa11d288fc4af082144760ad81f4a237169c2db85b11c2944660688cb0852309e401b83170521445e0ad81aca22b068c1ed5113816a04c2888c0b501fd058612181610d35443e36981f885931d54164510d826a0c0c05a833ea2170e0424384ad09a11bae1c084d08dd31bac34386e891cb2564472425b8482096a884c0b501f9441e2e287be9fab02d409947fd8ffa3f52882c285060600a2878c05b21e1440e1f382b4a203006c38850ff8e86144626c8510a1fb21ac04350fb89b2019c28942958e3e0a543e588b3129b25144a650f9873211d287bc6a70ba543d614187510e2143ce45c8868915f22bc4afc95f10d543c626c8511010e242e485895d10d143be09b807a92331d6c176455392b22462021c4df0aa6010c28250ed8e221ee434d50eb8aa21d9a874c9350db5255e24e84c090bf217c4ab44eb89ae13aa76bc037007a3b5a873c95d1215439613c8290a1c701ac05750e196822cd40e58b2ca1bf1d143b350dd888e069a86dc4d70e2e14dc27547b58f6a1a6a86cc7d71051435e0ad81a8a1ab12e413950d383ba1b4c13b41038daa12e442141018202003c081501b8962406a863d0c70db5434635884f10b01433e36887f11081433611e84a303760992865c23d094a047413350c98fa61f3438850c78986431649c893b11f909ce1218272a18712b4366884b10821d3424586ad10561dbc0d850c18d9a212c85fc4ad108542f63048fdd9246229226ac6b7105506c6414882b0f661cac38841ab835600440d844d389aa11842694fdb809a1402429c86b10a3002c42988509fb31dd42b5452180ee1482447c959111d148627086290ea614827eacfd91f9a1ffc7ee47fd9faa3f2c3fe8fda9fab201c3fd8fd4a17712dc42250b98e320a4285bc4b3107d42d62f6866aa167186c28f50b1874211d2857c6b10b0942b61cc8412a15701340d650a98b861a6a853c549213d429639a804f0a05241e4988906a147257c45750a18f661fca84fc749213522de0ae847490bb217445b40c1848e030284ec35906a611d228dc4e10a35426e270851ca12b138484a508b8d861b246af48a1a116228284cc72f0f29425e16487510eaa211284ac7570a39424e0af81f2a123056c0f9508f86020ddc1b8508d89260962845c963126542260d0818f0051421e0c5819b0051421614c8336a1070c041b842598d6a0962840c6b10be541fe2708520a0fb111c1c084caa0f713843ab8520a0db0904836507985061d5c164506b8b8617e24a1c24120d5244e4b189129107251444148df929e250a432c86511bd41de4af8904a0eb24cc48fc963123d41ce43f8934918b25844625071a0de183a492c93b1249248e42f8922a0df249449d88e6a0c30904830506d8d7241ae244825a800b001c00280010e4213ac1499069920e24c445a50678d6e161a7fec6b91ff9419646d89591131418635d9060a0c7090c1238132a0c3125c12d505f86f6416282ec30106d9416e3a387668f230c043c8829b06712016402880110063e02402cf83100a3e9a7d9cf891f5a201c7d9494788ea0a241c583b890c321844a35059888e132a800c4432001415e20d846f06e9415607a825aa0a70a141438474a0a30c0419e504f892a1e4c416504d80de04ca825c49b203d225e47b887f92c2225a431c86310fd41262248f68a08f0a5c246833684eb04bc13a416182c209ca822c3bb208723dc46cc96111b1410627184e50d3540fe1c683baa07b18ec2dd85d6a0771f9431d86c5207316ec304503781ee0a8419f5035873240ba819c10d201140c608686c9201140be180848d08e940b60b28216a05710144225029891e0654263486790ce247c3045027891a0a5c19f502584b6095c24781ac9adf127424d8d6ea0471f94466c4bf11ea219c46688e120430d3c22e83f4a03f0e341fa501d887e08da80dc24303b609ca80cc7310a09405e45688b992ba22e209cc11d0f3a3c1a09bc137002e04e280ac8f5097d23fe43288fe91a32524468501392c62332808c15b0051403e1218274a01b170c2fa500b853a0bba804c23d093e130c133900791ea40164b188a0915324ec45450038882400624284ca9fff123419c4ffd848203e4249825a9ff7127423e823b0986033447e8251113b218c44e4ff98e0a1bd424b86bb098e096441681950fb50966120819704b13fde38286fd048609cc0ee81db0fe5131e1208258898b131c22584c49feb08ec351847d049d3fce11e86c3093e09927f8c0ad04713fbe212849b09893fb63bd84730d35) (ReplayFast.packedGroup 6 0x94e02281af0482094c34d501180de4042900c743056545f63ed839922f947fe0ae83a4a3f71c64018886b10d2428c45c892f0526254423f82f723f500060a28000a3f71ce402c895123f60ad28fec8cf069d47ee1c684a123a70d3c468845ea32b01cc8c251718ba246524a0c6ff22e122162c690f0839f21a444288b910d609ec8e983e502b21bbc1578941039d41be8378608a3f322bc14951838e42460a8fbc6d3201d47d623a91f38f6e0e928f8c9210c0947be01790f08e6b1cd402785069fb302e47ec51ed861a11d28f5c777061947a60198088a3cf1c1437a87da881f00b402a840e916722cc149494f809a253a8f2c079214d47861d991e0a13f01dc84f51e38e4213aa8f0c71f05252576390895ca3bf1cec01681450b1643c28eec5650ef5476e1cc8414a3b301bc88648b391660612879c73d00b2050c1a3808721e60aca06cc87301b1438e11190e2a3af129c80151d580760ec414951d380c60f9415a51d18aa623ba8e7c6870c5d47362469050a39703c42c1500d833a4032484c1d702c52176484885d052547268518423052522ce44188b2a38f065424791c58d72131a8adc35f22b5460e01e84ed0526173c8c151c390d621a485188b90526439415982b508fe0eb417b84a110ae458e47183f48b1301648bd45838b061a2c2c445e78e86019c45c916305650d060ad8341223917862f385e0839f056410081cea383227c12851bf865a46f63b991aaa377129c26651b99192117a8dbc6db10e224d28dac6530c7e31128d9c39907ad46c61d09106a35f0c2438851ad8bde141a8d5c0b7061946a63a29154a1b715c486d51a7896611d28d2c87f1fe9468e232825aa3430fec0fc516b80c645aa8cfc74f20fd4676329863f1681466e25c91998daa403a8cbc19102c5465638e84ec90ab215409051938b32436a89cc489098d4486255826ea1870e6c0b150b9972a10b45d548798d72095a42ac87910a9425e35890578be6415634a8580a0971b54138494f8bde253a80cc4b104dd3ece2b380c0986f12bc82b496388de106a4b0c859117d25762b984ea92b318fc3298c368e6f1cdc28849518e720aca4a5c72d0a05252606d8028928b1b3c807451f8e92147a4a0c11110a124fe0ad91209277016489c429584f20a5249cc283212d20164028fb29263137c80c492f84f242e2496d0c32181093e11d824e84c308f41304267847a099a495c6b920a90a3e13c828e852709e4149425184760942125c23b0495093611d824c89d3135c27444ef89ae13ba480c41f209509a611e826884cb08f41324263847a098a157c27b055d144e26c8512856709ec15942b184f60ac213ac4b504e91e461bb879091d3240447448ab920222aa44fc901113d224e4808892923724ec49c48f39276246a448c93b1121216e479885a90b324c442c487d929221f246dc95911b51ec64b087b090e32584438485792c2215a46ac96311a902ce4b180b291c3258c4704929928a2542427c95d109d1ec64a587b08de3250437848f1927e1bc2342c92f0d0923be496868491ab24a4342487192561a1222fc8f108bd215e477845e872f23541cb40b390e202ca005c8570015215642a800a909f213c005485990b2002a42dc85b001546463a180670b1a14428b7c24122dd45460339150a2671384899512585024492148c71b052143fe03390fea2531b348944ed780723b5a869c24321a53f662718fd8a1971b248654fdb89be3f6a0b1c24502c50c36142830c8ad7138c2b542558482095212bc24104ad0976120825c854f0a04153450189be1402283c4df0a0d147e270851e874b0a1c1d245cd89ca1732138c24304e109de121827684df090c137450389be140a27fc4df09fd45d63a99174881b0a1420650cf8966433a83cc07920f1429626f90a4a09f1adc827518f88de11ac209518d83a600a21a0c12300510cee19d84650681462e0b28232a313152c84d5187834e007c07d51858e9e426a8b0c72d22c140d62579034a3070e9c0d648c191e623024a9c74d0ede1c42444c9531111409635c9024a30324d448bc961122d45fe44b84bca0f701e483d44ed89ae13b215ac27b056945ae13d873922d510363b9840ca2fb124423a440f827e021a164c0750506103c164517b805e0834044517981721a6a8bbc07320fd45763d9873122b9189e48280888c43189c310513f80ee44fa2f0c5e10d3545d627080770c52147a45ec06311791476270806d0a3921d64ae8874a2d308948b4514d8e4e17ac8a648ed92c623b422f4887910e251443650eb8e4e43aa8acc74922b145ce07c81a8811b1c8c04651718e0a1e8a2fdc4ad200517de2fb86890bf5141626f8504a2df1ad412b516d8d2a1a44315488592ba22128b5c3e50569458626f804922c145a630f840503ed459e1e785ed0fb545963dd8474a27f1d24270854d227d458e1a18134a2c315f428151598e4e4562310c6210d35457e30f81f8a16713843a3854d216510361aa832701760c32204c409081a11d24a9c8f312a545762f783cf0fb5456e05a81490269440e13d80590e82440a046c76f0f29022e25b84748003022c000808ca2b315243b3515789ae00cc27651558ede1e8a8a6c4df2299454e43f88a292bf0c2423a490592be24128a6c04d2299454613d87430569453e25c86d5108145362a88504a297)) (q (ReplayFast.packedGroup 6 0x4b3a9cbc1bb1fe54e5635f86a30db54e4e21884c4a17b42f4132539188d611841c18338a71f123c12c538d8d8e06f4132538b870a13429c4c63920713b1e2578ec68ac7158c3528684a70f076c2588410a70b11bc2318297067148961b68371016a48929c1c6b904b515ee3c984d48aef033c12843f98aee15ec34d43f787f211541fb538182ba47ca4a8c05912a1460e83b90a3230546b602691aca6ff00f439084eca6fb01ac0ad821d03f14dee32a86530c8a383a9bcce31027e38da9bbc3b505254dd616b83daa6bf01bc09d4e619c8e3984022935ea0d31c8483453738e4200f48b85069807a41a28b8d171076a21729b8c03d0e424392880c01d220111b63b7846ca0d313ac83490e490df4754105886f11691cee2c5873a88db119c346846ca3ab1c848ea536fa6de2ccc0ba8b4aa6df06040bd8b2aa6db405c497536b82f60a4a9a6c72b0f2911b69a6869308da11c434b87bf102e21029b4c71709d54d9e3f88634a6bf0904123935ea6cb1d441ae9154a6c71d448aa5361a0c60dd29afc33301f54d763a687a2835f17bc0d748b38e3e0ed445945118a5214429adc245048e0a0c03c8028a6b30d7c09b5137a26e25429abd0cb26ab401c2605353919223ea9a8c46d0d26210a9a7c1751b25477e29791dea69b20bc0d845ff840e17fc29845278a4e39429a5d06909d54d2648284e8a68f1d1c422473b8e7643c296bc04b25ad4d164358082a687013489541af87aa06ba9a0c76f21e94cfe26f84e10ab54cf637e8794a6770a8419b53398422022299bc29900a1221e44381d080030004148533580ae07fc04145279caa149c72e4001916a1064000533389d64cc64828086a65f1b0c450532d88fa4cae24f84c0a65302ac1765327837a098a86cc6b309224362992c2b9057641fa991c0d504a14c8615b843f05e14c7e0ce931d888a08d298dc72d0e5617c298cc49b07e24c5e260931591ca23e2989c7750d354c46142828306d54c3e35a80bd0d354c36351921ea617418402292b8a613079c0f68028a60f18c431a85c30cdd4c162e186570be54b5e1ea92d6a6070c1c1b853018f9e1f5438852ff89621b4c0f78272a5fb1bfc37987daa5f7157c2ab874920fd4be635192e4a5ef12c40ed826ea5eb1b4c0ee8270a5e71b4c0ee8272a5e312c40f5826ea5df1a8c97290730db54bb6398894f0a0a4bae07a825ca5d31a54348862e9143099c190c8a10db50c76190844f06394b9e32c92c8a5cb120c0668250a5c719443218c4ca5c30af420b52df86fa055296ec49710514b6e2dd863d0bad4a2635d9288a5731aec95c5285885a4a1296cc47b25154b5e39982a6a5ab1aec81452d385720ba2968c43f057a0ba21b9c6d110810dbe1b9846b06dd4b3e0cb916ea543123c95052cd856e105a956c7f12559368621684271b414b2e3ee8840a593065c2f952c7856e463c1b652c583c208da915c42d24554b0e25b8842a58311ec25f52bf8d5e40a295ec0ef20c14aee35686cd108e1b9a95cc497098d1b8e1b882cf06e91b2e086924e8cbb1b2c32e86e2a53f1ab494f52b7891612b442484d0a527122494952b58912417e254905e976b168c5da52b3891620aa958c4850886133a957c2f7023a0d3a956c1e308294aae2d18ca4a55312b4953c849099d4a9642488289fa73f3c40b8fd2a547030c18c52a1832a0952800c4a920014a7e426882a8f731ee42e6529589124a5294ec7bb23fd4a6e24284ce91a70d3c454c8a911a54a66399872f105941b6077906ca52f0dec2685295895a21241c384d0a52721242568447099d4a46245928f90924842800c37f20014a3632485d6a5170bdc18f5289892e20aa943c49704b14a163e488c788f649d447b84bf08ae115418f83bb11b6231a93ac8c511b249d2941c45507754a060b285d4a4ff111411c527d8366029c117527b8b7618ec30452798e561f6c93bc7050f2949d618f845d077549ce3ee841aa4e306cc304526f90b223c2936c43b0995492635684950d9a211c259882b1082210c3c49248a4cb03a4932526b86020de425b8370a4d30e64933c29707ad499606e8028a4c70e0c14b82e8a4c30e641ed525f8d22161292ec72d0a09496e3f28900a4b30eec92bc8651239495615e8410a4a706cc118525185520fca927c4a30d8e072c3f2826907ea493647288a4a49712dc1b552498e9a06c2374c8470dd1491e1238474a48b171c0b143bd923a21941de5243913e2472920c79d069d48fe47f895aa47b10fc6e8523b8d920474134507d890e12b483e5239895a121c42484d1246f418435d8333105548d614b92312467205c19c5231852e0f62917c5c30c5948b60769060a4571f24406522981da0952913c19d07b548960388028a44703c419e522189164842905c4b52415487e0b9824e8ef30cf405f87790ad5487633d85d2a4370f7c2378338a433170c2f8521781860cea425c84b09a148560d184c6a42712b4267521186fe483e25484d08bbf177c34d520d83820fd2905c12b12894826223838709a514763a9851ca40f15ac34d520581da096a4a5c04d12953d0e0d987dd08293b1e15b836a9d631abc12d4eaf80ee146a485c4a7087a133a032c90b1d62019c0328eae9d63242c76380631d61242e02b805900b63d0a298c0590a621d0c044890b0a25480e10e911c96632cf4598811d1659) (q (ReplayFast.packedGroup 6 0x8c07e53b981860942920d2412771535e21394ad9a824e746f053b9888a4ee2a2fc6b70d6653029dcc13d071252b4a0c847d098623dc43f88c528be521435b93b8a8bf506423e84c311ee21fc47a823b29ae109c6a0939d25ca0bdc6f0867728bd535e09e94d587123da29dcc4911a5203349ce824b1b3605943eb882d07ba1df49dc545fa8be23b2a69c7d727d5517e1c593a0a483111492094d328be325aa69d241091a506423e857b1f1a5346213946b290d490692094cca8170c3c2b687931f0a1c6c3ccc28f28161e1217fc2ff0f320d3aa67c5b1196153362d38cb6a4831234a0c847d098623d447b887f0aee490414b9455290a521c68884270216402472794310ce20bd4128824f0186059419f881707b95156a0c847d098623dc43f88f5091a413c3c987d728aa0cfc06182510ce21a9c6cd8d1b298b042c804545585ea11bc1eb8165049e19dc3538d9b1bc2531468d5241a83211f426188f710fe23d480982972236123482787930fae490419f80c304a21a9ca2a524189720bd423783d702ca466412781050d4e387c9208d9aa9970adc9c354c98d4e3feaa63c19907ad53160859430a98712f4960847d18e5530623e94110aee4e746ac5489827a5222a5fc7dd27cd52f61128272a977127c9f754b9a88e4662a5bc30708e952d60f085170c6152ce47d84bca8cb333c8459464a9630a241ee54af850e50d2a56cc97084e3da292fc68724bd52761828474a86308f48029013286223b28c6c1d9231950bea4e8c8281f303e4a1754ab98c6042c64154a98f3a32daa53c4b9020a4662a52c1d32489528e0d99142a94304dc77d549fa00e0992a4ecc63292232f2a4dc4a504cd5266122839b205d511e0979446a92f0a840cc83dca92b1fc420a5493821a37daa48c10b094a4f52a47c07102695236464889aa917130c21388f5200a51caa44c137280a3bf2a43cc970aee3762a42cc830aee3642a41c427192d520680780b52801499e1cc819524cd51fe36a901aa8fb403c05d9400a8f7404c44a5479831a067c0145477804e07d2a3acc6327de32daa39ccf71bbe1b2467b942704cd51c636490cca8df10c42138c28a8db11bc1b6546b912e130a9f9c6b127e551a680384c2a8cf127c2189355271944562479114a8cb333c9e48d5ea8c7401c1335461893a127c66e545f884e3e32a2ec4311825516e2b39400a8b324e40389198a8af33743ce8d16a8ab169c70f54538382085a8b9c04522e5514623a83050f45513e2138cf6a89b0ae404c82eea89731340e58bf4a89311bc23283d8a88f04b401454458df61be42378465060e0f6c1ec804b28870624014544184e605840fc543f9852378c0de8cf6a87b0e743df4a6b94ce29ac388543ba3c600f442e5439842e50de44888fca86b0e6c0145433891a40bc829839d0e21234e86584a511a550c61a483eb04c150be35c825ca85b1f041ef53e18fde4f82a15c5650ace0c32a14c4b70fde1fac8d7d053235e11d2a13cddf021a33daa12c49f093633da815c6d5205609caa0cc49d28314f2624f93c8a847096c26380452221508644b84c4a83f450c6fe541d85ea0cfaa0dcedf02823beaa0cc49b1af1505e0a28edea10712dc8415415873a11d2a09c7fb1e01504665d85771c31503e37b86f30fe550369dd83dea817237c45851d984e64764807540988ea414c1828710a80f04dca0343bf891a0efaa03cefb280b50146cb810d19b95016085810f1a2d500e9aa90cca80309cc807806f02694ffe0248506a7fb007c0fc5017a02e0a4a9fdc1451d854fe64498926a7ef169c6fb53f583660fd29f9c4f10afd4fc605d830ca7df04349f6c6c904cd4fae27886650bed0efe19c83bf08e94fa63cb93e78daa12e442253e5834609729f1c7a10e214f863f58710a7471ad49d153df8b8a17c29eec30523b94f6e47f84c0a7b3101413953d78526405c15a52c98cca4b229eac6c704cd4f4e24f8266a7a31e746df53cf892603e419e53cd821606ec13053cb8f3e47729e4c10d04cd4f1e25884748ac722ac2b15215891e48529e2c1cb27871b1c13253c186ee41429dfc79706954ef61cc895ca77711bc19f53b985120c729d7c48f098d073e14b82f280c7018c0e75389a75a4eba8b8c71f22e14c3e120930ea673016499c528d8d3e4a32812c00f20494bb639892eca6ef12ac9c553358d7e4e22993c71f26ed144602d8510a55b12cc95652e38caa4b8a968c09525a14b9e2e192e6a46f1b1c9935231805e4cd290fc495246d4686240921e92bb123491845898a8a162201bc03712b9451e0af91a092b301248a347b18ca225621cbc27f072d08fe40987b0816708fc05953ab86ee4eaa9dbc4832645478e01e91e2a403019c90052a989164aa2901c06b240548162499204a42b1ad490a53b589562512495c241125509d61218274a767122412c538187924e028d6c73123594d6e270935aa53f122c94f52dd8d764b72892c04f22494ec61208497105a1e343c3869b0b921c424a9c4ad217e254c42053af8daa040c8a7901b0e9a1fca9d6c4ab25e54eae25b87a105764172991c6a926454ea635484c1112e4c8a9d3c6a30902194c36d907326194e9612d930b01fd4e8e263825b016a42229d0c491033a1f5c1ed539f856e447a976c4ff0d724bb29cec6a725c915de3548576a73703b4950539981de) (ReplayFast.packedGroup 6 0x53a2a9cd511091a0a5ca9295310af604f4a968c330fae37ec32783a71ea23e147c0940b0cd61dac3688f87106e4764a445537a79a318ca9ac4b92a4d54c6a979531299d54ce3d28f86aa631f5ca96847d2a3e21fc47b84c509861274a2e552faa2254a2a96d511064e54449fb552b8fca16ec85ec6c7217954a62d88df0aa4f1b548ec552586020ddc19c552388fa093c2bb86711882433468855219866548465155078946541aa8cc6a72a31547e23e951f0d4e5042a90c1751bf5547e23e9411049e15dc0ba8c40aa3b1aec83083331059546e353847d2a3305d4127551788de0f1c19c5515a29e040c36a874d1f05544e1b58023268154462468381088254442654fcf9fa23f3c7e6c7a51f9954462208381091a11a4235923509a50f3624683bf06721a341e6882caa1f005401381a8aa1b12ac267550b891a1f543c78826aa0f22548029506aa13043c6fb5507a7de37daa82c3990821540e139806f201d54067ac8efb068e3dd2a7fc06b03e553f62e6869aa9f73ea47d587a51f4d0f161e28474a9f30e6c23a54f791c22252a7ac797108553ce03581f8a9e310a461954ef8702400aa76c4ab200553ae0b283dea9d30afc20954e783d64952a72c4311ed14d8625b9360a9c70e2c1ef50398c7a40e2a70c1ef0829537e0dd83f4a9bb06cc13953e58d6a4f92a6cc761011153460dd8f32a90f0594a4354598daa12e4a2c54c1898a130c23e8be1084a325a810c6d50206453c139900f0f2e1f740d98105204152e63f88844a95b23d4262548f88fa11ec63954878186092aa3dcc9708fa521aa2fcd79192e376423e857729a2225c4ab5445833a0f729ddc48d27760f5aa18d0631c6d50be3d090baa6c31e843cf9432a5b31df418f4327a5aa0c9a920c72f07bd44de26284c3084e11ec6a04e718ec220423ccd2c10edb4d4c96c4593a00a042c2b7d4310cfa099a193c76d064e15bc21c8399092212bc7398f7b20a611d41ab835506124e7c85b92c31f823c3429087ef0d0e3e940d88593163115be3b6843907320c9c24892ad0ade0d843cc8c73197a318c23d849f0d8e130c47a900504ca06cc9cf47998eda10e4193856f027a0e6421c84af056e4e7c20981df106220bc3cc847326c11e663f7847d073210e42488361095e414c23a83090f3221fc47b84c3093e2914a14930128891e6623e8491226e517c92083da86c312bc12181db270e11d41b0904a8adf0e64180849106ee48d2193c76d064e04f41c487991ef50c9e3b684910f3215ec21c8399274212cc956947b141e282c65d8cbd196216ec3528e7308ea0c14a47942f18c639c47bd8e7511461b1c192832710e23bc42b78fbca91f10e41cc9387229e1d54980895ca8f710e41cc92ad09221e649d094b908fa12cc24884390732090c9c38103229e1b54829847505521d543cb877705ea3e0c14b895d0d3a0f5c98081651512093c24e947b06951e6621c8399255a52b4a47879918e632f463194ab08f61b1c8044799a95a523ca30843907324e8423e84c311ea23dc802887f0f325302a47c4b308720e64248813d0486076c9c38475209602eca4754ad88720e6495684b327421244a5694612972318ca558c83197650bc65e86c7201218ec2dd88a7114a113c468892306920aa4209841124e31f7493854b9a8c211f426188f511ee401443f829707ae059412786a71b36346ca488e22a95b12cc24884390732090c0ed93870daa414c23a84150eaa0c144ae948b9032490682093009f0741040d8476d888a1db2725c0cd1dbd1e6623e913728ca4e742da85a71c3e534c704476da48253643cc924129b23e343b68799a90612447c18e4b27421e64723847d096e414c23a82f5291623dc261849b284a2af46a094ad019a226c464831905120f5c0c4819929711e6623e94dd04861e62a6ec47d096e11d41aa948b11ee130c8cc9424a9af0a741eb548b90fe535a7c1c47d1f06109ca434f8388fa226c43f88c911ee130c22b849b1bb235043c180cf063d392e23e86b71c961e1c3c68f830f3151d614e83dc9f070e6c1ce847108de0a1c36a90410e221e8415d93e729c61d1c050900a9c971adc23894dd0f335094a45476d898a23d447b88c529be325c639849b08f6392c7b48c73027a393424884b70eda11d417a830706ae1e643be881706360a241ec47998f320f5c0cc80fb1f0a3d4418b8ee09c9731cc09e810119620344770476d87360e742378a0f200a124425b8e4d20a607f435b876d102e1e1c3c68f830e220f7415d819929c651d23b6c6b70ada392c3b654dfa9be3da2a6ec39b08de124441693cb078e5372a6fc4c511ee21fc23e913711ea1244a7094df102e0f6aa6fc4c511ee21fc23e913711ea07f4a7088171f060f7289bc165033a537a7c1c343078a0b6416582db1e323d6c75c8f8300b200bc3b09136a9c712dc36a90410e22511c3d08374a9c3517c23e85770476124425b8e4d105a1f5ca56849b0eda11d41ab879907ae0594a6fc24f04961a9c0668d628f330b6c7c28f870f4a3e0a3b6c491105a0e9c1c583c71c9e3e147a888ed0eda1c6c1898798a9bb124425b90530daa410498087a105764f9c1ba8747288e028417754d9a4825364246857b2235536e3c4878f0e21525e3e09496a9b30c04246813d06ee4eac8239235270a0a1c1ce87930f12205c3c78711292e)))) (q (q (ReplayFast.packedGroup 6 0xa2a9dc46f06e1532e1cc94caa9af128c9f74f75808a011c1ee4f7188de0c1c07d82e7808a535a059c0cb027a54ec1c4953f1dbe02cc0a28eb68167032ca9f9061016604f4a9d83891dbe446435b849105ce3dc4aa088291eee1fd47bc882f0f523dd2aa0c13d2a76032c1c480b305ce3dc47bd88170f563dca9a5c0310d6e15b44168f770afa1c7c7b5853926960a4a854c6b1215154fe065813d2a760e2409e95210daa12e4a40553d801a04d2a9dc4410165446688c8c73019e356214ac29525b947ae05d91eaaa733b7c2648ef0aa6f193c711476d8eda54b248cc289123154d635d8241251254543b78102a37b1adc26a87872a2944660669118816704f405991bd0daa12e4a409060aa63304c3228d9ca92b12e40f79494a41b1f94906552f8b8617e42fa865722c1501e2e5869aa37b032c09e91bd0712501aa96c47b098546f642491bcaa4f0aa420851158fae44529dfc2a9277d548e4529513911e085a580cb01160a00a2909d42b0b0946f6059848f04821aec94491bd0972040c829876f2a2946f609e921301960e2405992dd2512123c1209061237a544c19392b91ed20f248d3946eaa4304f4a03551f87ae1ccc1ed55138196352c6c282f71a06042c4698df6a9cf12c420954e58962539a9e3c399278d51ee17b88d2a8bf085ca2ec1652571484e059848f24254ef63fa83f4a11f0f6423a828905ea0c6a56cd42b08e9117e8de84748167032c09e80b325522b62059c4910166032c09e823b277a51741c4947b0906033417b94e5211e0e2ca89882d0efa0c7c46588c9113a4b9433b945f093a117aa89c2f7019a120c11d813d0d3a1adc7fd81011c6a517aa3dd3bd28f551769de80cb027a3614193838928ba3da29dec849277954462d38d5ea77b032ca8884910166436441388290efa1adc9de85b11ab154464248491016620a435b85b11b214ef624180cd05ee4ef4a87d48d063d54264698cb6a8eb0664a3a526f99ba4fbc6cb42ab855a0aac93754f580de07caa72c483112a230c12594e50631423e24183d907b60a240b2908f049553960b294b0a9931b4c13b545f87160e6447684a11b9902ce065813d255202cc56ccca3064e2f8421894d481674aa43e080cb027a1f5c1c4947b29c202cc7b4945d2992517a059c483074e2b6456e8d85186637ec17b9519112a542405954e1864e4fdaa3dc13d01960e246a5832729ca300aa2fc4311895444e8899455801a448a340c39929c115c62b891e28b7f1fcc9f340b3819a120c3538175273a193c44d889910fa23242a98147063e0c642eb803100fe1e0414986810b7e22b4059884ea7eb1b4c0f7827691a71e7446953cd894a40148098267069e1af4a7a53bd89064e74a0853478b4e365a8ecc7e50b7618ec0e58608a2e70e64956485390a60222884c2a905d1423ea4683189e37333c0668c628197032c827911a9e2b06cc10b40cb81960a5424682971e2a549440b87890196090481a87d50f9e544478d832728de3e3278dcadf15b64eac3884f1581963ff406582952a5e3c5478d5069a43e3dea813c43113b13c56a9680cb0d76090424684b320a63c544ec904108621b54a444f218daa410278dd52f2a5a51bc0658241257241847b483c9064a12e4a444f1587321234a7484b3293924fe3a29346852b0f3c95c40cb81963c5482794ce8197409c3c4878f1e2a413c09e80cb06ee391c14a86b3127e12dc9d5902f28660f0427284df0bf124fe2468301052e0ddc19b895d07c211a41ce910901fa544c847429581960ddc2468301052e0cdc78d8f15209e54b4a8f887f11ee0a543d7c41d09890a5614b895d07ba0e6c83440cb9e3611f478a904f027a5444a968297091a3c8435980cb083a10dc262941911ea23dca2f900510fe15dca428c41279a344412184b90daa403ca818273127e07e42e1869b017a5002065cf210b9e3c6c23e8f15209e54b414b830f074e25741ee838b08d20e640b29419098623d447b900511c221fca3d85770496548c62080cb084a3e247a882950daa1ebc9fa82729e433c6c23e8f15209e54b479050279e2a413c81394cea0d301140d450279e2a413c246882d0d660a5ca92952d1e3611f4790d51f10fe23dc26284c3083a4ef4a0c4f1b9e2a413ca974f159e2a205c78d8f1f86ee3dea78dcf150f2654c278ac13d2a5a0a5c24695251e2a3c6c20e84372832131447a90051e3e2f846419537192d3c7e24682972a5a1f5ca928f1b086e3c54a0c841d098a23d480288f710fe11f478f813d1e4254646cd8de1279a549c68d4f21891a0a5ca9687d72a4a3c6c21b8f152832107426288f5200a23dc43f847d1e3e04f46148c1318961a9c12880c3204e0bd42c9952717e93c7e23584b9067e030c12886a71b36312c6f093cd1a353c6e78a848d052e5494a98857b027a54b41d38f1f28de5064a608f1b1ea23e1447a8be11906325ca0590050ed64f347c38c63106e20d48ec4f1f8fae0a5c246839909660f5c8b9950f29d2009400981a89e37123414b95252a6204f478a953528a93c5624682972a4a54c42b687d72a2254b41878c331bf654843279539079e3c8478a8f1d0cde148c8348f1b0aa21eac78f5539aa2254b46198adb15be123414b95252a621f5ca9c84291b9a0e6425983d729d245ce182949d067e09148b954e989660e643ea930127c2) (q (ReplayFast.packedGroup 6 0x21fc4628857049655161d68318aa730adc61b5509856e3b1c1b7846f2a89258603389612401541e7b88cbca987530c76354e998c6320ca5582f72a1151b613181b3259a4e7c417946ca9c3432c6af54cb8946238480283f104c20aa4082836aa98711bc9cf54c1aa262262a5bc2f7093a0d2442b82a907164e1aa3bc42d0981461e0229186a8e70e7c9cf546586be0e228f5c5c70b8a0e921b2c36523d54f169e28f16a877191410b5427912a226c47688c908ba0ea418c53c5808a448a9a5c103229e3fdc9ae52518fba4942448c89111b94c5e0b6817d10b549361cf8474a48f03dc0728029210e0e7c0ea9244a3af115c18c435386a6463a1a8d3ef1b7d0d361a884570699443e4ad869521a1419698b8900a02f12043538181049d3dd624d84c09ee3128c9e24f1b90fe093a72ec89911b60eda193c1cb0d8e0fd49268264836f12f482183b8819741941dd40b38042004c07e4005800a10dc0658491036e1aec0598005095e0e641208475060e257c82992d5273e0adc8eb8413064e39741ec829f1e3539762578399056e104c7ba939e864f4ae40c6930b25aa1aec24892dd25ae0c9c56f90271f190c9e0d880290e8e01ac17741b7800a10dc0598005095e0e642488327273e0adc2098f71036e3dd41ed83d9053e0a7416d90d70d663c6c7268e691006397278dc8311e353dd61cc84910f9e1f5440b881910621fc43f7882f1e36090c34b82450d3207d47f691009e374104a1441b7816600148eb8327027a032c2488399095e3c6c88d86b709aa20a43c38f751c9a38c40db902708622754a744f758922446c35b882909aa1e1c7b880b3000a0e649cf8327095e414c23a835529d2466c867801d28ed3dc606580b3000a475c2578399056e104c193813d09223c6c7238f691dbe06dc7ba83d9053e3dc27bac39909221f547b8d02728510c9e09e80cb016612440028399095e3c6c82f939f298e0c9c0ef81d515be2b6c0db80291c6252da78dc2e7248d001624880b3000a090c25a90531e361aec95c930b031a1b54ab0919a852b124414a84ce9e3702cc1a183a71e363dc47ba946f202e443c06694cca2e345147b7510f819654427bad4e11ee3001424880b3109254e278dc0b3000a12d4248824320a6032c09e81012aba1adc7b88f7528de1b548cd827504e6448c0088047008a07e478d9171105a0f7c3c68787073a1c449f1910ea2e312d4248824320a61f3c3ea83c327c646bc887c7ed27cd3c6e8cd9123008e00fc24884b50486414c08091bd2aba3da478d835506b60d7c40b91dd05de4f9c3a393009eeb53847b8c13d019604040598005096a12441219053109246f278dc4b504863dc47ba847501f6448c1cd8017201e443c13740058196001483083a701660d0cab4955528de405c78d81b7093e530c47a900527de45c40659464a2e3033465b50179dc23b7c16b82cf05c60b8476d8edd1dd2555c7534e618062405c4a841b79a9603346514005892202cc06580c3000a090435d92b9096e06dc1e783c1105a11d43be82f52ada509489b88f511ee401446294cb28c906de730856d036e02ccaaa80052ad251bc25b80cb25721aec12080c309220e9c7b49171105a3e243be857d2ab255b47be8523284a44dc38e88f511ee4014462946528760c728b8c4910792205c23a8f8506ae1e9c7c34e6181665554002956928de12dc98592b904821244065813d01fe4444183847507823bf4a1380cb2aaa55a4a3780052572063409e955f03e602cc25b824109224c2c07f830708ea0f0479a91111dfa39842d88d109cc304340dd8c46836f5554002956928de0a547c640699a0630cc0dd8dcc800b030caaa9569092202cc065813d0202557435b946f2a0e20b43be878d0f0e15f425b956b000a0b5c171956d291e5094a6088f511ee401443f88c5036e414ca329553063e0bd4a0a847527c60f04371952f0bee01a433641b788e239841ef4005aaaa030c09e80cb02021adc2489507105a15f43be956928de15b41d38f771ed6135cab6948f284a530447a88f711f24014462888f28e65194aac831d063e148c13c934b007a478c8b8800505f255341098903036e213aab6d55527ed55ae25b955d1ee239347ba941520a6448c9f1871105760dd2a83c0cb2ad21f5ca839425298223d447b900510fe554ca325507aaaa340c65195071b9955a6ab394e0aa0f032c6a587d71bf6541c9ce556788864aa2ab2c47b06354dd69ba83dea7c71e7c9f154cb88f60c7a7eac44529953d260dd8f4880d33f5403980690ab1558e1ed804b07b15586820944686db0dc41b680711fa9557e00b800d01fd554e2d39553196e1a9c70f555d8046005407d52479ee2491c07d54c7853a531aaadc4910fae1acc4165455a8aa3f52aa9d2e5299954e68cd84b52aa6134288cc13d02024464a9c55598b4e16d4704555386be040aa37d46f2aa555562209554a3af0dec8eb555792a21c640189016a9e353c432a864f1c1953c6625864d187151bea3794f0aaab02cc25b848506f6132aaa9d46f1b99554618380e31f65553ea6b93c51c4155362d38c468e0b07040dd8d1c8dfb1c1437e87f2aa97195c2e1895b89e24202474c8e912b555263aa87f2aa8b20bcaa25547850a0a0c1b6531182664c42aa2c3630825550e2e186570d6213c42f855418ec232a2a9fc1eb03ca) (ReplayFast.packedGroup 6 0x1274a988c1302e650e4262543b84e606cc97f8481027a12f447b88f910fe23644478577299a3104a1d8e1aa99b1e4c82787c1128f540c121947d128e4432a1dc173287552e68f98ea3803e006409a40c584760c3c06180c5067e216417a88b511da0a444978ea2864b090c82981d903a647cc23a832506060c8c8829087014213f402854b7a91a4fdaa50d04b209e1e4c2bd84b90486414c3e99493082e0af4165910ca92720bc9ee93e0a8234f9ca088416a83f042c1308267292206cc35e941ea91b041c424910aa37b1e448de46eb890e1baaa2bc42107e951563c49514a8a7166c6df48dd8c8a514a44ec4810476235c46e88ed113a19dc8d04e5d890205cc72e91a0a8230aa43cb834ca7eb1fc48a147bd8f7a172c1d24069994630cc03481731e6a4f369e68f18a2134fd48848daca7eb10b42118dcca79b44f4895539d821a36fa98cc3a1082549b61c683b8a4a70ddc15b84af20b9491e1c6841f263146f618082bb06d21c443c591dc87470e8c23a51998e16009c1d25187882e105415e846f248e0cf289bc29b0fb54166253926ca063120480b9410836f0e3420f81b69e4b21fc80b496182f632ea43dc42b22fe4682429c28105060baa065c18101950a6614c80f7067500fe01f80fc8f3312ac82c43ab873e1052083c1072a210abe424886284eb18dc78a4107a99a033424191bd020e09d49fb9425226e23d447b900510fe4b94125867102ca515ca46955302e60eac15791fd2a9e099432c925287572fd4a6b8c4684eb041c06691bd0f320014818827527ea10b4066887b03fa120c1a184c511ea23dc489887f25ca092c33a86710cee05b40be945709360e341d5827d05f225848258105028e556429194930fba4f9c3cb8f2510a6016402b93189e4b13642ca8b1692c30e3426288f511c20d0c0d981dd03b2240498c87dd27ce1e8483f88cb23360d7c7b648cb89b2258213ac6d5096a001409e844928de4f34139919b04ea3b841af912327ce004401f80490a4207e430f85572ab10abe056955882131d844054107800a4fd43cc91bd1e4a0adc8cc9031273a10fc2578483020e127c26188f511ee401443f88cb25ca0bd4338826704ca04140d98375105e4b32083d1bd027a0f8c06684830f320d0c51f8a43230e13147708f5b11ee21fca2a8d1704963bf4084810702da05f442888bb055d4e7600293f5019a120ca1384c511ee21fc972824b0ce205cc5fa9009021a311a8ebc1bd042d46663cc90310b4e466243dc48310f621f443f88c511f6092c26184c50762475a8ccc2b7019a120c0028dbf16322c5421684c511ee21fc9ce824b1c3e05940b98c4703b610fc9c3904b073e511c05091992ab140c68de93f69e4b46f43cc8f25194652846318005191611fc8188cb6a9434d1c7bd4f259e4a3deaa49c0cd0906126c96088f710fe092c01788f511c20e34465890102da0fcc13e82f900ae0224435886910a222e437782b2a79b1124a378f689e4b3c9406691bd027a4f349fb9457291a107c7788f8d28aa0b8478681431d85523600293f4a8af169c6ef4f259ef6001479293f58b4e36fa792d1bd027a4f343cc82b7019a0d0c0028ef11ece3c947c694551e1a10b49fa5427885a10bc61953f5a926340a9ecc10d246d461e2168d029e4b0b8416b82e3087e3b0c7ab8fb7230e00c402c89511e4a22fc0b9841929b14f363cc934782060d7c8cd51bd909246f294bc1731e2d46f63cc84a909164a5a722d0532379218e25492968f3354443cc800510c639146c28cdd1ad6127c6cb93ef200a4d1a1d5c0cd04760eaa722c8630f3239129a3c8f5222710b49604e45827a0e2472294ab2941392625994b89c8b04f47248e4505ee00140668edf22263bec0858ced1a0651841d5d54d11ee4b04a1383aa9187129c21d84cc90c71e64a7480cd0906122c3cc800510c633b46b5810b05ee212425693cd2aaa230c945486390c64d1a3e3c7c50f8e1bc29e2c1810f920eea431c7991092218c25291fd8b4e345a431d40505ee232c43188a30f2e515c85f86bd04cd1e663cc9510a233405c6b1486385ee232c8fe4799a232001409e838909721b543cc8c8b1906328c17b849d085a4b047b488f52336404c4708105069e1e5c9f387dd10c610fc64b94dd120138d631d922a90c74f642244799a23204f41c48005019a218c6d68d6b093a0bdc71a841d23361e64960810511ea404c3d3834e9c6b00146b58dad1ed210c460f8e352213109c6d34e35893a120c11d81db2096041488492e50cee130c47a88f7202652da431d347019a446409e838910c6466c71a849d0942373421f8c331dbe05cc9e24e35883a0bdc24188cb11ee12f49fb48cb819a21fcaa6867725c9218e17b80cd0906446409e83891c6a12742508dcd1ed210bc61981db20960414884939d049637ec0b283b10632232c43181470b6a01f46f491998cca08d2884c2f7019a120c44a889b202621f4464814706320c7c3d3807d051244241a64e3585ee033411d84b9027a3da41d58e3523310eae066848304764b941258677075538d617b8895284e404c71a810522460d24023803f221146e625893f487570ec41d591b90631509e23f9426a54f05cc0c08c4aa233122c42482430956414c8de9119254d4c8e945948d26454a9e255848b254d55563be878309aa36e2aa6c4830476))) (q (ReplayFast.packedGroup 6 0x125482945e3a332164e24a8474807f041c24a803e864702f485741b7885a1312034c41f20c900fe0349521291a00fc2f18106818b1cc43ed403f807e01a4a90403fa96e52340838005018a0c9423e803f290a10b4a10403f807e53720a3c42d098623e442f81b71232202a01fc42d08fa127426188f710fe15dc582903111f2217c46c88f5202612e409e943903b610fc8259411020a50ec01f40c58972090ca5b847d00d252340838005027a0c8c6b5849d018a413c26188f5202621f48cd40c5800a35ac24e8aa3048612e482986d508fa04f42bd8793098623d447b901310fe051c0ed843f018a50446e094930d4e0a6c90b8250864752dc191948d020e001409e89468647090c25c9053296e01a4a4681070b260c8c544842d098a50e447b81db10fe03143afd0171b350c8e12184b920a61b5423e849d098623d48098793209e1adc3e090412872076c21f9411105e524c21687250645164e2bd81068197120406543239fa63f347e840c5887e413c3c9857b0fa6524c8c3406980d20c8ca55800519165234651847918c640243648cb680d30014034832500d21d7ca468323090254a40628577290a3444085900906a31b2470a40c5a8c2120443f88f7097a107c2d88dd880d31d7ca468323020e0014884806928c211f425f88f5200a03141a88cec818b041ca4683230ebe01a423e9461000a442425f88f710fe23d4802904f0f821e4c80b80c51bc2346c6cd81b70b26042c14482f504ce0cfc33893b8818b0c8ca02948d06461d7c083904f0af601a423e9461000a442425f88f5200a49bc47b887f11f2217c3e08793018a099c13086bd0ce206cc128824f018605947799143254e1b1c6ce52a7a00a52446f181b70b2645ee144941c9de71f74417880d101618dc77982e10461031623e8005291a041c88484bf11f2217c47b88d911ea238482787c10d6e1e4c5208a4519ee0e340db83bb0512059406292a70fca347436885c30cb2450c2f981e103ae45ea953cf8b1202203417081b30c6e08c2062c107209e1f0423e81b7051229145218a3f148215ec25f88f910be23d447087dd226e24044058d1d039a1d6c062526f800a4424224948880d30014884904f0f8236146d68d031b9a042c240838d249e37f4034926f1bf6032e0659016a4df1b442528adb15be00146d6904f0f821adc3c9857b0b86196489b941f2286228c0f081d711b20eec1dc8165051217cc8bdc4fd220a00a4072833ea26f413c3c9882f0fda4f7486440699b5a442422480688ebf0c8ca4680050ebe33b46b58dad021611f400290090d9236fa3afd48d064612043af952928c2130c24088f511ee401443f8577290a40c4688810b292209841338e1b03661af433887f122864684620475fa91a1d7c21693f68ebf0c8c3af843f29111d7e083857b06461d7ca3084c511ea401493781070af60c8c3af84c511ee21fc80b8481226e346c953810b201219c41275137820e15ec191875f098a23e442f904f0f821e4c25983e3027a0c3c3e9813722f644dca028efd1e160b8416782e305ae3aac77c8f031dee0164018874126da0ad28bdd0531482042c71b51378fba1fc4417880d101618dc971875b1de60b84a49933f15e1434e010801b02613bcea998f848ebf523409e8107000a361456f8adb1a0630cc08581730ebe06ac09b8ef28ebf413c3c9813d0fa6524c09b94891e163bcc17185ed28263c0a191c107291a0c8c2f1cca3000a322c23c8c83093a10b425e88f711b204f42f194ce807f12e4121905329d2076c82586b328aa00fc41645e3994611e421686d5097253348cd4323820e5234002813d29b2178c1918325a8a636e2191cda71b5a11f46b5849d0972090c3c9904f0f82130c88488f511ee23e4809887f10be0c8c1928dc10d4e094406190e51b86434c082875f08ea0cfc3db9136a1cb1f9431d880c864b413c6b58aa30972090c192904b10fb0414a5c84750ebf0bd49e8834e864736b423e8d6b093a130c47a90132212413c25c82430892466c08282ff2972502c23a83231ea1178e0028dad08fa35ac24e8aa30972090c82986d5027a130c47a88f7202621fc2bb8db90af61e4c0a381db087e412ca5094111b82524c353829b04a2030c19f846f0606539409a4147a09e1e4c6d6847d0486307ca4095191b82516c2f140c5890212f447c885f11f621f447b88d911ea0e3418787c1102e0eec0db880d101605b40be87610ebe03148728147116a10648bd54d9a96e041ca4694d929b9178e35b869b0bc6419aa6ec005027a446c4a3c4b90daa466ca0c84810f26413c3e084c3221223dc46c8946a9b3120409e943903b610fca6c8a89085a131447b887f202e5214a508d9aa9b3076c8258105087e120425c824320a604f424e94d929ba15dc8188b05085a1acc25e88f511ee23e480988d910be50eca2a9411007e20b4a74c7890f1e4f8201fc7c1102e1f4c1dc83bb0512059401f5411a0960414a08403f8fba20bc9f0880d060a1dec31b833f017a00fc11a54558972090c82994551055537624e946aa9b312740ed904b020a10fc24086d50972090c82786b70f82410426194a111ea23dc47c901310fe236442f9017085a50ec1dd8165282210fc3ee87f1101a388c31b8643046a02b4706543b88ba0e2ca938348a8731b5425c9427233609cc97f81b32876) (q (ReplayFast.packedGroup 6 0x17c25d9c5b30b6e2ecaadec48b104d56ee0dd84a32a9956e624682972819212e245884aa44f0e6421c9226ab6f12d436a919b04e6074ca2355b5883e12faad9c6a32b63168c5a951dd8f0e4772ad7c78d0fa620b2ad6c47928ed569e42490ceaa8f1afc31f86da91a70474469551d8902093aa69c4952a39476636391d8a94b0674a6952c98d6a4b22812c241204909a62518268a80b10fca025475888a51d29e5c18b29494ec618493caa64f00e49935377890e4dda986c4812619470e01c91c2a4eb1aec9d85225aa8e489291ac47f24e91bfe2469234868301bc1a0446d8dfe11b2769c47d2b4d0e8e12283a29d9f3b3c29b8ed2ab57120c1285527aa4e3fcaad4c64918bd569e8bf82509213062448455a58a8e19a2a7ac10b29e9568e24f938ca937042ca4d55a18a8e19b2281c5f50be61f64024850287ab1aec95c83d52b354ffe2be93feab3f1a5434585f4ab3b120c127559b892220b2accc46908c20f62acbc7c12ac5565600f801101fd564e1ce9106ab231aec416558f817611d29f2c48f27c95636328958ca32f171c8cb558d8ca62ce22f2c39d0bc94f1e12193c6a753120c9d4558ba8f2131aac4c47d04a1561e350869f1bd924262e58908a14b1a8434f8bbc9fb7429427f8fdb0e620f72a11c6bb28455616392872907b1560e803952c91e723cc47e55818d461a8434f8cacaaff18fc3248d18aa2f1234a8b4afb8d421a7c57d557d89224c04416457f8d6e15faabdc1b32a9955e6abc8b5aaabf0a04aaf5579968a4edc5b25577853a0142abaccc5276e315a075c0eb005155ce1cc9571896610428cbc39b232d24261cd8908aadf07dc0b143218d860c84131556d893e130a3e8c7d907b117963e891068bbf17942ef556ba7ce12e48ba8272aad3241499c5409891a5022ab0c9170ba5510e0229442aabf0a0c1745557894a35f27a8cf51062e3e1290dc48d2435555639684fea7ff1cb49ff555389661fac98c554f83320142a98c6532a615536361832104c954f624f9462aa6b4f8442255318c7e192462451a78732469aa0bd4171d6d54a631f86491bf1549e80294acaa43077432f862ca86b414ca1a8474a70703bc9c1551589360fcaa6fc65329bd54469aa8266a9eb129499754e9884e330a716c73d117938ae7168e2b11d953963248d0ca9bf192461748a18d86127c45054dd8ca6203aa6dc6bf0c094ff600b93fca9b31c2c38087f2a99f1ad490254cda2a63dc2130c4a5047a0982134c6c7039609a2a65d3b72973225ca9654b78e161be43ed4e458972391296fc0a725bd4c8e06a878326454e2e256938a87e305cc0de8645094a0fc2a46c4a527194e2e243938aa87f1acc8648828a83f193c10b888b111a238443f83f5089a5462065c7c90195485e32281bd07e3548c9c64261a00a23844768261068a0fc27e9c1df0586105a463c19704b900fe01f8f7a8e5709643ed47058e0a50fa22fc4a31fa50ff63d190be807f001401f92dd25121cac24b948d0482117c1fe88c7096e0ddc829883f10821dbc1ab87a10d7a11d43db93e314d6291456f8b19154611fc81948c7a42e00fa1fec45f007e4b74944872b0efa1f0424b813d0f661f6c90f8389283e096420e84b7092e090422492b920c21fbc1fe81650186257c8d78a6b15be231c551541f807e125c22f92dd25121cac3d987db04b2507a22fc03f25ba4a2424b84ad099e0dec1c08497048210ec95c90612702117aa55c4ad2535507e002941ea5cf1ad4973486f806621baa50c6b504b5524e21d84410749516e2058474a897516ca7a47058e0a512aa46c03f291312e4120849720a654d2a13c0f30327064c12a541f9fa23e32205c40b283d3f46a138fd11b5901a624d8068a90b003ca9e5473801e0034099545b803e006409850eda08243b2a29c02102650bae17582e9015a1d9a722c2431c8950ee22392a8a8731b44961541f82be504aa0ec445053a028417454138f760e92a08c415036609a2193c4a3064d4a9e95c8187254e4bdaa05c23b047a318a971c6b903264b8aa02c1d528e54a6e220929a81f3124c07c53d18376532a849c075212525860b98960a7731b4c8a05083818641827e8c4bb2105051e23c8fd1028d0be623c83ba818f0be4063831ea6db06cc480533f8e721cf43d65311883e377a971c0f504ad4b6e23c847b1a6d4a9e9859446a4df3ff488d5217827a1e428dec333071146666b5841f1af1461e1c591d2a0cb1a44a2d503182f64b6a7e9c8a511ca21f278fc2f708fe215a43ec38d0842537a3c8d21f0711178e95c930b035915ee253843b099d0ebe4628857075e0c6a083c4950af503f62159421234100fe01f81071e3e03f409e8377096e178c24a813d096e0c041b690510f26446a2f1c835128e12541bb84b70602391c23a911b0d6e41043c840fd807e041c25b8301291a0014121887d2062178c0029031096e0c04121813d092a03f47e98474a06312dc36a82732a060c04121800524a6076c97f849508ea451c81890652107509c2188c1ea0cb0ddc7b4503195be3f4e3c8911a9fa30aa47e640fd84860c0425b849508ea4eac1bb93e7210641743dd812d237a0e9400880fd29b641423c8c495209e1e443db93e287ef3dd498a83f69f9b0e3424d8f75262a0fca78fc03f1e3e041a779c41f26a9251e010801b262124660e58f3290fb) (ReplayFast.packedGroup 6 0x4f263d193678256466a921d5a3200e4caa86ec47d2ba51346383802309a211d41c2830ca07b19cc85e49918b4616dc4c84a038d461a7c50150278b6e16cc4c44bb38b5a2eca7eac5231fa93fae218847902f61f2494184c09fab19bc7284f21a18a1302594c6d109c213940f193669647406c7f54b1984863c82582c6c10d8628da580c2410d72410256fc435099d2a8e0b9821693f31a8c35089f893a3194c31f89d095131a9c507c7c92079268e80b8577a486175a1fec0ef0b0100ee01d8a0f07fa2b7c424803f251215dc4d143fd8076283c1fe87070e021be4385847908f62a24af945778e0e1be4836922d0f290ff61fe803b141e15dc83687070df248b43ca89d990924a222bbcadf0aee27645514abd81de4f924ecc03b141e581c35d902913b21b4459494672bf915de1fe803b141e1c1c38086f90e1615dc544d22d14d529163be85868aef2b7c21684c511ea0ff401d8a0f0e0e1be418796070aee4a2495e87948aef1af48028adf0daa20d436888311632291459495ff093e09941339617151206cc082953915790ff6af983fd2c2606dc56f43fd934623d480283fd2c262b7a1fec03b141e581c35e86d5148a4f2458c403b80761c1c38086f909c61c2c26f83fd15be11f48138b012be6268c21684c511ee21fc127824b0aee1a7406180cd160a161c3c98a6a96030ff456f847d00761c1c38086f9004e007400a870b00463f5447b8b2310fe29ac12790670d522c027ead5cd098a130c55e842d093a127c5518a891faa2912591c3fd15be11f401d84e309be23dc43f824f04964edc34e8b22a04f0ff456f847d0076138c26f9027098a23dc43f824f04961a743548b238186160458243fd8e021c1cb0d841d2c322a24b018aa30902092401d90dd1646111c21d89d9157a0e3425083bb11ae23849068b2910921b441fe50dd804e005486e4b2389be13943e087c90a522c8ab0dc84909a600fcb0d44d39092134ab0dc3871345586642484a92c32122c268561986fe00fc4d15603ac060e1c2fd5603874e57caa2ec84921b100ee0b2803b28ba283cb01961913b1158e364823d0b76158cad1561982e62bc4551560d8882134aa76c38729d9582e35c80ef04b946ee21a91baa2bf009c00e840522bd3fae380870b1f431fcc7cac4b925e5395624883da95e3137c27287d70a531acc2fc403b9caa3fac56f960d02ca14a4053822f03663e54578865f165200ec2138abd03b6291424f86c704ca401447a92b9141e174623e84c2807758347f58adf1caa14a40b280a7045e3e545788665164604f426f8f7d1d7200ec2e88f89296e39342708f7f0e1e1c1c3808f8d29161cec41a8f869f2b029c27084df0a465864216842715462af41cc81e3274219a2294d60b2c1a14a421f961a8a5308b45788f950cb210fc2944f95874e1be43858f949cab583437c870b1caa08b4b0583a7087e586c57885290cb23e5659187db0f923e52294cabd0e02138438584df16521fcc3f28ec11f2e14a47d14f9589c2137c75f8f951f41586e55e83a70e021be4385865f0cca2ca43f98b230fb61f943e48fc29cab57cc7f58adf2c1a0594270842d1efe4ae450781811646199432c8af11caa2ca27cac5291f29586675c8f7d0a523dfab0bc38d084658563f28326ac27268cb08c849007d3fae245945d141e1be4380960d2ace2a8c0c08b230cca1964578876710921c2c3808761165213844858abd0fe62c643f2850b1fd5419e27184df0f2603c4833560f89725002b06c1652c122c8cb068aa303024ae4507560d888a5832a90c6d32a4158367288af102ca3fc2b05c4451545582626f84e50d6617cab03c2410d764102b02c399086a129c2085603964605d44ec55f58eb6156aaf5c1b31fe5578635684e309ca5782295c2410a55578612195e0a3ef12ac8fb55e18d9e1a6aa84c4b32a113e76368869a9cab142c58c46df896a403a36ec5a313fd14ae35795ea8a4b138429586dd0a4a395236ed60509c6139472886dd0dbe1a6a728c4e12c065782295c4e109be3e647c78e510a5657d47c84f9389c2137c7ce8f8f0a5a3e4a7cec5250a6e3e72b02c4e109be3e642928fa4ac07148cb00c7010df21d9aaffd005219657f636a8a44abf70e0c14b833aabf3007426f80ab25f557de056855aabeb1b7c36e90408aa722642a985d4abe357c436d55f39346001455155f18d821afc58855ef8b4616b457b55ed8b462ba2af5c6cd20814cf63608ae889d7150c38b803309d62414af346f38de64cf2af4c13f0105579e02a81430a86021aaf2c0570062081404452278fae489aaf1c48927455786af08fa70a5a3e6a6ffc5ad0b4637faaf0c53f0a563e72aefc03d09d957763a9893080c301842c68736a6fb0f8c2fe937c919709ec46555dba12a106a8f4c057040a47a2888c03321b514f638b853d22ad189e0a49110835f189c8ab404f809e06ba28dc0770c3a151c28d55d9805a051404351e98a7a47a2757c61d1d5d1d163a2875105d9575e3589055a0aa17e2aeac49f08f20e3425e826111e9574e0ba94c12a31574624e84c32b9f113c1a7547b823a51eaa9ac4af2a6957362138f74ab971b3c2558272ab9306ec86684212a455146246902f28a1571e0778582ab8b00c404350fb8e8643ea905d20b0f45570ea358ff4a9431224a5055c18d2a1a2c2f855bf8d62))))) (q (q (q (ReplayFast.packedGroup 6 0x277a2d4c4d1003a008c00a952d142616a44ef84930986131423c841d084e287c9338a228b5300742688023257600ec2708a3d0d7e199c2c7401da57600ec4c892bb00761b0c011849f0cce00742c7c6a3004d1396351849f0d86009e23e90c6803b00742728667257600ec011961b13c6009c450906713f1009e00e84d1146e04149358b2313cd007600a87070df2007495e96070d0e009a272d2bb00761b0c333801509be139447e891b0db61a8c2c786dd25924e642d444e189c2008c21386de89c3199c95d803b0da2005427086590e02196c36186db127a23fc51b8023114204145948ab10b4a0474b0d897f14e649ac52846df8da2005427086590e02196c33392bb00761b0c36d893d11fe1314011465b802a138432f92bb007613442d98a2a89c31b4400a84d109c21394728862d0366196c38086df2bfe28aa36fc667257600ec36f80228e034aec01d8afb1602280a32dc65b2c111b7e24f954c8cb7139427086d10c5a199c00a84d10046067410f865b1f0210b450f4667802a18dcaff95ec8cb74aec01d802309ca1384368862d03663fcc45288e50c561f7400a8b290cce581c32d4667a57600ec01184e509c21b4431681b31fe6401447a80151652127c728847d098257fc6d0465b804627ac48089ee8c3305947fa458fa57600ec57d92bd140514ae47f852788fa5732268c9750029009e9029029092e1e54464402389a22b2c01380230b4600ea011c0230029149609592f6804f134456092bb0b6600ea011c6670dd1007694380158a4e00ec29585250a4e00ec3748637002a134400e80230b1e198432d95e10266009a292c5270076005426889850a4a25aa2c7c5a70b6a2ba2294c7dd2669149e36b801516150ffe8d2893485bf0c041bc837083f711e421584c080cb1b4c36f4015802a4aec01d40158e02005437c87670dae01947288fd50cda394427084df0a4e1b44294406589a20054560933d138a194c218806513ee1a8c23e93a70db62a4c49a887f1fea54640b28af115d5019638386f90e16418424b92b9245a1aec0778ae30f2a3e147d491671059009e2c789cb13fd005605592bb00ca0ffc16f8a37106200547268f87208220743d38f84802b134401d88312c0e007430c870f1382194c2148aab0fe22b5c00a86b315e22c64820911d145206f471d4015804e005433581a903f63aea387c03b0c32124441896070e1e1c1c3808431134e109c35189bb0fe20e644e895f1126a21fc7fa816515e20f6c3358e592915186630c84d1086210bc548461989a2270421689b687ff4aec26f84e10aae18dc01d8a372bde4f9c1fe9067160a1b747cf80c314bd019686e8065146e12e49f386d512cd0b7e291813d146e138426f8fc11f323e948a58ec280cb437451b8027003a01948b481f303ea0ffc30c884480cb138426f806505aa1562032c4e109be01942ac8523027a28dc27084df05c60b7c0aa91471eba3ad47af8f63229700cc39d51479e9e3adc27095c510d222e47b6801d0046452c90050dd89c2137c2ab4971820a5402268c84909a24e2c4b850c1a97a543282fc6d514b525c64b88b0a9463129c5185027886a42b27c9cf651f7e0d1c7854f07890e417a591c9df023a27fa53fc435255129ee0b2824e94b7212485f4a4d89065462518c43523b526be8a3847492eb28dc9f386d516452326a5b882c913718fc977483f895a20fa268c4d111362324054838702aa0074011848b20be1e6409d48c991361344518955d091228dc25688492bfe536441f489b92e200ec44d88c90b6e25d2464c89b146241b44f189af09a225c401d8a370d6e122c2568b1910922c144218829274e1b44afc8a4d0cd642d4578458f946e163c2c5858d1e0d226e51889710076226c1fe8990913728c47cf955d0186137c271857f0efa122c4b8803b0b461b74351848304a2226c464928b251e29fa268ca3112e200ec7cf8f9314b6409c06189710076138c26f906d13ee1a8c2418251113615fc46490c10efa4a2c53d837f1c8e134432989c4a183030c4b8803b20da27dc351848304a221fc49a897100764cf436d4f93ac023e4a7cfc4e309be1604b0c85829dff194c36d4ae394b61e0c5714a318e0e1be43ca8a3710924acc34390be933b16b451849899462277c9db8a1292e328dc860458f946e138477f858f1f3d259e8af82728a4b11f4374852513125784333865b12e2259ca33899c95ef04ac8dc45a9a1ba2bdc2d48ae8a1bb165c2ce8ae2962312148dd46df82561b7a51bd2bb007657bcaf992bb146e2c2c01d863709c6137c58886b70b02030c0788b0514bf1a8c36d893510fe094424185a314bd2c4695d93c91617264401d4a37a57600ec4c892bb007628dc36e83fd89c6137c1fe4a37a57657bc01d49cb96222c2c4e58a37159610c40de90dca4132124904561b893e54b2b0cc7070df21adc3ca44cd86f61332a6cc65f12165362b09c0c302a1524ea498474a7931c1c38093c8ac07127426145e19092041a2efc16501860932294c4e309be13942f085df0a514c8e2419322899b122c42484ccabff138426f9210aabb138c26f955d2bfb1adc2c043fd8d720ff2265c489099557ce374803b09c2137caf995ed8dd200ec72895ecabe7155c0558990a42302b42ab44d1804e1c2c256884909164844958890b074a13422e8c49f0ba1) (q (ReplayFast.packedGroup 6 0x433c0998e371421281609e83a9099a174425780cd0186006c0129061140a291c77e919b087e07d44ed9205037a3bd2523c01b004204cc83193471423207c82945d1895e006c14080211ea21744099835f2055174677b83171e091686a9e84c4899b169c52e43a98e061bec3868287050210741d485a10ba212bc2668a55085a292c24889df07b2205c73945d18752107414182870ba2284412192ff09624e1c20989ad086229549328703050a1c342428aaa8ba30ea4523810b027a097c8698e370ba22954253848b20a5174609e84bb13e916861d4841d05060a1c9249387142207f4061828124ce298c36385a10a4602b417484b3082206cc52b837b14aa127c21682651496401495088f50ba2278252bca11027a0a0452390d302163c1477b80011d5516861d48a570b422972933c287255949261d489ad083a030c0098025050e0a0492484a7085e292c242929b07ae0f6440c825b2ab606a2932c42f149549264d6843114a93c267b98ebd862e3d3a1d4c3a91d7a3c24066813d00364924a1890529e1303347848285050e11d4924c491092e122c4f49205085627c2784c24304823afe4ed810d13f53af6061813d094e12c425790d30712506a4fac3891df50ea620e828321060ea4ab980cd05060a1c9c389db027a0a040d981e3140a1b1c4fa83d7033a0874500955f1d7e04fc13188a512463af420987dd24f53afe71290531d7b129c759c4af071127d6066848513e2127cac182648753420c066828113d20ea405689f51d6608740f18223140a190c7a983b11e393ace20e8283050e55c21d4c41d05060a1cab89083019a27a47598283083a11fc143938713b606cc0f18a050d8e492418b831107523c2475f8ebd102e3b0a784c9db027a04fc13188a313b608f49328e391c6e3c2478288570932208c82952658036514a924c13d00360a0401092489d670a041d981451d654926759813f02663bda43cc283050e1ae443c825b043a11842085225894e12248295205934a03344d651c9871a515a85bc9d1216d46ee3f6883ca01b1f5c80651778e9245da5dac5b3176946be15b90aca34b16dc2d18b3ca31b168c2d68c3aa3130dc44dd836a90972d9c2cb8b64899f12ac36795032b964ed4121848b253e213442584cf081a26ba80fc1cb08461f94251901ea2d318eca955167a6aa09928afc39908720f6a067c6a9019e3b4a8a5c793279d451e24e94ca86130c248ee513b86fa3dea89bc1bd0c82553288ec4b5025609ba882c6d52c1d43d680390ca895312a41bd9002a1bb190436d50c995e22102862d00f2a062712844c6bf1595175e3e485d6a10f172c0f3862ea0cf1fb43f48710a08319049ca5011a18a1b6a7ead4f30022438a7cfc0cd2a1e4be226fc4970d76068497542df86020b7c1bc836b20a2137c19b4f638bea4d0c2f84f5f843650dc2604f5da00a3fca41ec6d110793ac624f8e51aa4609922bbc577049d37fe36686ad10822bc44214da188fa10c44d1d17f2a310cd6353818113450cae195833508e9347e3a387bb0e212ca6051809700512c8e019853900b24cca58cc0b5008a0052585d00f160b118412d4b018fae54bcaad4afba8424b924a2c6ad0d9e125c2638eb12616251413980b500292bc63a6882b0ede06c2331c6630dd12bae0b9842b2842092a482c03920ee428c9b595de8e0f1c8438389052bbd2ba63b7874f0e212b8e02a802d2bd12b5e78581431d812b2e34f86da958312e40b046e78b761afc30346ab8d561b9a558c1d503be03aa555d1a70fe52a4e02493ff0a0e1cc44164a918ee202e42b54015802a4042539c0152bc5297e00a953494a30054adb4a3d802a562a51bc015281128ae00a957c94530054a574a23802a50d250fc015287d286600a944294270054a3c4a03802a44da4ffc0152a7d27e600a918c93ef005495349ef802a4f8a4f5c015288d279e00a936093c70054a1949df802a46ba4e8c01527c1272e00a9428938b00549d149c1802a48924ddc015268126de00a927492a700544a9446d802a11b24d3c0152611267600a9086932300549804989802a42224c2c01524c925fe00a9248868300541a04975802a44124b5c01521e9259e00a90c8925b005449641b1802a06c2388c0150e2100a600a80288ae314e42b8420580ae081404149498e7201640188949056a259c214808892cf1c648e4886a9293016438c8031117622fc8518419052610bc04446278666189a464c05923f61c02442c8d1296501b603691888e1f050c442470b9a3e34c408e8cc08e0f00c402b80888083056c10e8041230500de01b89052bb11c0602c95c48df33c7c47b46df893e11f435186dda8d60942333c42b2485196e18084af0b53391c23a44e388de11941eb40eb802a037c07544e1802a039c4a440c5a7fe031441644df802a1cbc9a044d180664d2404343fd802244ea01dc7b32631008e2d98dfe803b0054aa993e2802b137c27184d1257600ec00e83fd126a24f443f88ff0b52112c00a89df0d46094406180232bfa2622011c01d09a20ff449e88ff0b52008c24d8a23093a286451b9252802b134400e802307fa24f447f85a90936288c24e8a190896115c49a88c5002a0904b038687098a10742168a1f0732065424783d7206a097414492a314250ff627084d1003a28f433392bb00764e544c8899d07fa) (ReplayFast.packedGroup 6 0xd14423899f2b6610b407e84c512ca23f47ca891b2a8e26621a2d19b020651947bd40b39c8225a423e823b050a0a1c140896d093e130c47b834501663d5c7788e751ce611d424a849112e625e418883171f7a0ebc4118fc4868b39044b4847d12da127c26188fd123623dc43f8847133e1b0cad990c72b86298c2d682510c6e19440b289931316030c8878986826339041d989690e56260423e823b0506126425b84b9096625dc869897b098623d41a2884702610d1624c8f671cea3c341a2834711da3f041f6883b1f8d1cae24584ad109239cc82943b3934a12b4720872b135a269425b90d30f2204c641b813107651cae72089ad12da418424b89a5003600944238a2d096e12cc772872b237a25ec0f98f4912c93bb620f838d05f11e463c88f7a9467168c5194eeb88fa127c36184c30282518a720c5b71c81399652090cb1629390695d85a7162938de7208e37068e3992774c47d2b853b9694480b29dc711eca624ee1879e1122395c6fb0e1a4afc3954edf8d9a210a4d9c431085a26ca76ec47d15d53b6e3b089069c732a9c2508a769573112478c413189321184141801b004212dc41984b302623b7c76d8edd15b62a1455c899f1f26042c21380051c723be454f83ef2ba93b762db8edc9db70a141408ffd0f263b6c19f4edf92da16dc5204edd8b5a262a76dc0c300360084098822d1db611f426188f511ee401443f82510ce21a8c5208a852936267a76dcac70b462b6a116c9e513b604e44fd4221844208b43174ed788fa1aa41274ed5883a104a75fc5bb06693af63ee8eb3886e46ba725c0ab0ecd27b6009802101f627b44bd8e4b149d3a9e7848eeb1d7a3b7a510c49b093a28844828a709cd31b0c8664e318c8a1f9440649f5848627d2712c1cb22d1268e23e89a295571b0436d4a638c922b2a52ec6c30d46130476988f501864014133810502a1288624f849b1441295e32284cc9497193cae9490585060a1425a8904948f11e423d8a4a945b211c96e4a11819a092a502c64b15952806406923f098927d625c9052935b12e44d249478c3e19b212bc6bb04ad241e260923f101d16a62568285050e122c2d4490582560daa43dc2830036009414381f529ce07e2402d3670f46040a32dc0a72abd14ee24d849d14e113b63e083ba899b1b1c0de8eb08167004c01080fb020e02ca1e9cfaf0c063ce21d9c389050654044bb43a9890221ea099c6a3153d02be1bb865a81030a1c140808107a61f04057849107b102be05785a7152902be26683d30f8202041d4813d002600941408021074e02bc056813301f603fc35c83b30a76269423084ed035a13c490c453b8506004c01282870cae06b427684610826187c20843b3827a004c0108281075202041e9813301f6133405780ad003600941d981f5096226921d9c13d01020f4c1408283050e104488f84b1120904ce76d83b31dc102be2668081027a0a0c009801b050e0084057938702660204143828307a6133409e8013003602bc9c3894721c614ec25787c1050a0dac17288048a770a0409e90d30a7628b44838a14928f02041418287099a04f4009801b015e4e1c1e98281223e2416869853b120a042c483c10d14f92416140808107a604f41418287223e434c29d8a11142914ee77e83b31ded13360408283050e55c4140828301020bbc1e983a900360f8c2668edb1dba3b84753871f076600c414988ad116a22e420c915122063b9477790b322ea3b9c2919338899b04f4040828105060ba4009802101f6090424b84cd12090f4e25983d289db004c01080fb238a03fa1e9c94701020ea409e86fb0506004c142870d050e0a0401083e3082610444d280fb1db63b747188ee122fa173c1e985ed0bd23b547718ed70e42475445688b51172241c8a884ed1dca148c8ba43d3875204f40098021128e269407d8e31050a1c3437d8081050e0a0c208847522fa3b8476e82811db63b9c1e98ed50762083c29d8239100e3ba41728ede8a771f5c4d943d38b9e0f4c2f7912b1dc6087401e87211d4e14ecab49156934b09041428287092e11d24a3cf77027a004c01083a91dda03ec2668e69092e24167599052810304f4009802107c60ea421b843f010203ec120849710f122fe80884c490f312cc8294081a0c20a0c76e82811db61bec00980250e1a069c76a80390ba221e41da80811dda26943ed81811dbe0b8c1708ee91d4e1ce402c82b5117622fc83b84190a7a162477185e91dcd21e61418edd05023b6c76f82e305c23ba475387190e7201649eb408185063b741408edb051a0ed40b9817b1dda280476f82e305c23ba4753873900b2083404082b51dce22ec2f489051dc5174652589ad02e62782265c4a70995133612092248753174426680cd0752030c09e84b3128e414c43c89e5091229dc502919b142a127c96088f5200a4fbc53e48798752174426680cd01a204f4502919b10f210ec4fa8a2d821628460878a3293eb04f44fa4879a33612cc061828300360094143841308223bf43f8813f021607d475c89db10f228b2502c01b004204d24a3c13d0486434c7238e4d26f20b8471245d1895e133406680c3027a004c01282810ba2391c784894720a61b5480d90610922207c41181a7225e27a22e8c4cd019a030c2e881052336418475f45d1895e13341d4813d003600842e88a0525fe))) (q (ReplayFast.packedGroup 6 0xcbc43488b912a20d0c43590a3009e01f4018892f028a3de418787ab1f8e3eec264857d029e0e22031c291001a46b47e188011f5e17ac2a387351f46018c7aa432f8522148c03e832f1eaa1c040a28ad6865f1624027c2910a4600347c589491ef23d5402785051dde0cbc96b90b2809f003443488b922d6200c79f8fc302b646b496b8ffd009d141602c85232bb110663d48fbf0f564d947dd42b38f523efa148c00d129e3f0c148800d009a17ac92e88c8852320047d740638e7200c449d400d801a3e2c0318fb510063f0c7e38817119100e67578f3e801b3de40318fb511663de428f8f230b123d5439e88bd1d82016401c800f001a012477782911f864c9c45688b5117210641598701081e0d0c09e81351e150a4601c80491dde16247aa873d117a3b0402c95d910d6428c1488fbb0423205c7e340398b123d540318fb50e7a22f476080591e4600e41088e6d1cde25647778b391f861cc42f485050a8e3e8c8ef870f1bfe576259cc0591e464c9c45a84192bb125662c48f5500c63ed439e88bd1d8201647bc8f2312b23f0c99388ad116a22e420c82b30e020d0c09e8fc7099246f4464495980c63ed4791803904221cc42f485050a8e3e8c49dc1450e1e3c2a45ec2e11ef11cf67bc873d05c23b0239ec0630a863ed22c4c2d71ef108467bc873d1f161bb40318fb51ef21cf47c588b31f5e08447608f23005e39b47378719117a3d9402c8589238621ac43481b3214622e41188293056a0e9c1f1844909923f1a45ecf790e7a0b3c7c548b38e72147a39ec06320223ed2376c2d71ea9147e1678f648763052c0308f0a84233ebc7bc8063201a3ed2106c13504d6563a0ffd0271f8d020e1b4936280c73de428f8f2303fe08347858143005e015417182db05a63e2c7aa8f6504220ec4041886b00c6428c79f8293227e1bb47d1870f8a5e1c3a106c20d0a3f0b94760420d9f5e07fc7858f2300fa0154017820d05c60b6c7c582391eaa0ec456b8541010a147c4358fa3214615241498b390e36421c0a7451f80aa021443490e723220b4c7b241ff8a3e01c47b281ff0e75147e28f873b9eaa1c9e16d8f788a3f3c8c28f8f650bcf0b4c7bc451f9ef20b9476085e71f46152428f91950bfa3efc39e82e31f16429c45e854120423cfa2f3c0390661162e1718f8a86633de41728ec10b1614bc09e81490e021cec777886b1f7e428c1af91a905223eea0ffcf7905ca3b040188727001a01bc0398f3f1f4617fc7d78551229a0cc42828f231f86173c0ff81591165162e7bc81451f6a0b9476082e31f16162c291852f0a823e8c7d7851f232a453430e85fd1f7e3c8c7168f3e8b1705147da8f7905ca3b041718f8b042200c402c808910d621a485188b921ce47847e1858b1e46253c2a48fa30bce480487f80b512b1162e0a28fb51ef20b8c7c582e51d8200c402c8211011221a4873886b21460ec414986ed0e3624ec7dd834322b23e8c87f858b20c5429e7bc82e51d8200c402c8211011221a487385fd21f6429c7d142118422082c7d7914d1e4525661a1858b1dde3efc00091a91f7505167bc81451dde02d40a4895911931eac7dd4145820a39b473780431d82150c0a287a91191010e7bc82e11f16201c7d780432167200c7e15087a2c23eea831d1a91f7d40ae14987c9204f205c7e140418e86019c02088bb121a0ad49be90faa04318747d75011900e3eba806c2e1100e3e2a7e6c03710de3bbc7e2cb191e453f06348868f21a2521c4ad4fbd8d6a09042e1869b257241844c48a911f2617b44b385190c553e4e24b9590960b09c41378687160906be01981ae8023004400681f89ecf05641f4820103a13d5e986907320810b7e257830106d60b0c24a82df130a091492642df892a12bc1808e4721620b7a7a8c42d12e53bd63688ef49e9311f447a88f7200a21fc7f98203049d3c86257846f07424622523c479148d1b9e31c86e695831b545604f058cb24032580c6b3160138962518e248ccf11e43334a8983022a2277ac1e327e9347e1438d1e9de71b4c8434945934a2512778c4a7204d14b6248922680c314b40304ee58d6e56ba548c57915211e2e3c593dc828f109c0a34e73894240821d7c47f075d0aae13d82aa9c97540ca204dff80b247ea501ca03020d291e20f8fcc8edb12743b64a3d891e28f2034c47900d128b623c924693c310a490648dd885223724d6c6d52ad521f6251887c933f1254a2a4999888a531a236c70d08d9264e36890bb0612419a4c5c6d120ce21024c3c6d112f7122c25689799092432452d4977832e03e24b9cf210db525964238dfe90a712543c99222900b0a141438804907739044c04823850a0a1c24a8e47100b07cc23a47918d564b54523472b8d92459a355c47b08fa27821f3c6ad0e121bec42386cd10561aac3ca41f3897207cc7bd82830036008425b883702763bec4b883e683e71cac51280b31c82006c012879109662a9c4028445137a07cca684805954e0a0c7ac82811e9e2b1c38186fb151a1124b0b81fd014e2b4c1768eb70ece00c432f8f6f0a623db48ac8f6b0b321c845914791868e02ca1f3c2831eb212dc2598833108e28545388f79150a0f9c1f7952687671aa476943478e061bec4298e4b2abd0d163848703100904c624f8ef31ee102ce72083b30e5626044b48131016627d424a849112f2) (q (ReplayFast.packedGroup 6 0x3dec723882300260094140820d034e3c5c2e882111e123b4c0d781328423006c40f8804841b006c723820b892220120d7c47d098223dc43f8ed304961a8c0b989d4810302cc41d801b1046391c1a381f320a61244040844881674aec10581fd003602cc4f88adb144a083420e843f088a2a9c546838d2c2e032c5698acd0cb23904411898114aa029c140801b05060bb47a78f591d6e3dbc146828b00b219440d785311ed645647b6420d8036196c41d40b3841604ec00d87030df60a0c14082eb0036107422280b313b6282c4f48e410d8611e44b484c1014e23d48028267020a0552059c41d0166290423e801b05060a1426088f5200a399458a8a850d92099c082924a8167107405986a31da6030c00d80a702ad082e00d87030df60a0c14082eb087e111405986d50972006c48287090e061c341a387a308923e84422413b8276006c105820d093628844f6420d803616a41068aa70946088c512420d8a7638e2105c20b0103006c2d48081130227c40098025068e10fc21b89bd151a069c94b420b803602040098025093e082c4ed896d068e10fc21b89a9034e4a5c50d420b893a006c009802513ea1b5480d822313ca26c424881a7252e29b209dc01b104504e632990c68043123c9c1401b81660e1c1058ac70166006c51283450b46211c56d401b85b2097c1058ac70e121c0c00d80210f4629dc09d8138841702cc384870305660834108829105ca0b6410585a3138d082e108829105ca28cc108829105ca1b0c197820b0482125c43c822d066343348038fee845b293c556947b14e1082e00d80210276082c35584c3045a1a8c7a4912c865f0e0c05942e581662c5452082d9150a51ec1c18a6685b30df4059429181661c24381829105670df43d14291a25202cc1c183e68423083405987090e0627d41488211241644a2148c9f50922125c2d189c713f62a54143c6a301f908464fa8491041a004c0128497034e12e414282870486164c23b80b30e121c0c37d870d1416275458a8a6b153e2bac0b9936713ea1c2438182810f460844081879d103e3cb418b8f2684474d9c059420da57602cc3848703003600841068223250e0e0c1be80a70f221e8c105813b045a130c47a88f7200a21fc1088e650d460aca111c20d01660a44916822285234aec05983830f2202cc3848703003600841be80a70f46082c09d822d098623dc43f829105670944061814e85231a8c3538b1e84471c2437d870d25aa4af43ed87951f25084654285a314f9083605987090e061c348a493671f2a076c3d185be826311e4098420b893a127c50a4207891a469a0ffc4b71dbd051647c86372a25023625a859280cf0a6ca9240638d6e20b2030c2a11451010e40987e68083056402e884e807301740588854806f00dc7da80431f2e14dc0218f97006e3ed40208ec100ce3e2c01c886b20ee44440318fba807300dc02180410072157c2ac8f971d8200cc7da95e71e1601cc04680591eca1d5c030408d806e00e402180410ab2157c76080671f163e5c7da91e91e7e187401995e71e160224aec81fd04163bbc43d8fc480cf0104760803700863de40a28f9700663ed43d487ab1f7e3eec7e3808d10d641dc29e80670dd9023601b8039008601042ac8f791f2e3b0401980872bb22b5c777807322b5018602b907f0c3a3cfa020cf79006e3ed446482d91eaa07fc7df82d11eca023401b8fb500863e5c01c82111f8620049b98faf1e46153c7d1806100823c2c0a5914926b107fe01b87a91f69019e85180431f2e00dc7da8717205500e601b8fb500863e5c01c8ec10066019c83b93690ada14f485187170ae61ea486d8f791dde3efc7dd8fc706661dbc40b87951f861cbc3e482931ea9051602c851e80cf21ac01b8fb50eba019c7d182b300863e5c01c8ec1006600dc7da91952bce3c2a033c90d10d6010c7cb80391d8200cc02d85110b4e021a01cc0391ef1018e40181fe807300e41688f64807300e47aa82d91ef100e601b8fb51ef2018c7d1806711760b848068f8b1f5e45ac01c406780863e5c01e80371f6a1c5c033408d80863e5c01e80371f6a1c5c4868067a0ee428c9b4937f125e0a4c2b685cf061e1e0c1d387c91f7649e47e140639ef2010c7cb803d006e3ed438b82e11f16018c486890f21462304149842322a1018e7bc80371f6a0ec487d85fd006e3ed403387371ef2010c7cb900d1f5e0b847c5803d00c622ec83b919280c700dc7da915122d60f8c79f82231fa900de03180371f160b8c7bc4037806e1cea027c06f041a512a01bc5e71eca01640218f97009e21bc791814510d641dc8519371061e010c7cb91e30ada179c7b28f7900b200cc01b85711dde3eec022808d0c4e3efc8798f0a828b179c7b2805900863e5c027886f1e461074019807d2672579404480871f5e3cfc0fe815b227e3e8c56b8fcd002621ec8c185fd121a43ea027c0430a723e5a021c0431f6a013c031cec105ca3de2021c04f00863b02027c0631eaa013c3938fb480c700340278fb5229a3ebc0318fa30a92427c79f8207001a013c7da80631f4647947b28f7900b215244a78fc3006245347d78541011221ac85191e10b15018e0318f65009e179c7da4063806200340278fb5229a3ebc2ff87431e7e1c3c785806f0661013e0278f6508323de2027c04f00c616247aa406380c6) (ReplayFast.packedGroup 6 0x26044bf8905145d24ee95d894316421a94581473591de2c12376c0711276250c3638735245a08f426b8a612572264c0b28e530dd9250e34f86a115f11cd6038893b0d8e1cd449986da8e6b1b1c11e84dd09b623544a184d709b2394c72b8e5b1c661cd42a38e3f2aaa0c5c731494389ae13640738e531cae396c2a3850092771b1c11e92bb09ae137426d8b2116064ae44c986a502ca175448a8e5311a901c695e807091df049c09180288ff3137426c89528bd71b1458b4071803201c42f546ed89ae137426d869f127501c69d992b902ca1bb426b84dd09b201c434f85d5122a247ca6d87e50b6e25f43a1c43d25511bb695d9611134117ae00c92bb0bd62b7495d89a10dda290c830930b01c6141488246eda5761b1c0028aa1085a26942d045eb8bd616dc4c145eb80324a1c2f545ef85d645222f5c0710a6f1afc26b84dd0d3e298c4c4801b126a1fe4ab040198032272495d85a313ad116622884b10d6a09bc80781e50d221384376899c88a3049c97840198e8606f400c898513b9006e26e84db0db6006c499845308a2235200cc743038206f40d985370d7e23bc00c85ef128617ac4c284590d4228bc95e89a69287452451c45eba42a06cc50e8a8b0bd640622f7c1b32292289a2f5c49725720a0c03985ea8a3f135c26e84db1d163a248db445988f210ac00d425b8f26413c2f791ca8037137426d897308b2116c8db4019891206f40d98019098e1ad44c58a38803306cc0de801b003241b44c28045930e28ba00dc4890342011451c825b0956006a00cc1b3037a12ec0e08019224225bc2d789a88033006428f8071932a169458440198366006403980710bd606b4b028ab28bd7135c26c8f8f0bd63e6a3a1c5370eae1d0c4a184d909ba1afc3038923126e1b6c35089ac9363168c56449ad92fe26a65178a2720da269e2db896e928714dc26c84dd0d7e181c493893191fe4e4a490c6b30ba121e636a85e68e87136426e86bf0c0e249c44988ab047a24c4132845b10f21a7435087430eaf168c4fe474384c61d0c3ab913902ca085c20e92a88e870434564913902ca050c10a453791de4aec5068b210a6e290c49886c7037a1d0c56e8921124e22ac4a189a104c626960868b1692871ad489c81651286030c24492bb242a2a84a678a6910924aa496e882b083a1f043be92348a6f1b5425c84970a6d2676105916e9327125c35d8a9304ae01348d685070e5a3e4a4c8c0051341262e255801b2271261e95d8a43120b165c51a48ef91de4aec26e84d9120a28344c389dc9313137426c94db20ea42224c3c6bf159624cc48f8607130b06cc8a4490589ae137435d849713021afc34f8905122e43a24c0d2bb148625fe8a49061257216248cd497982f625e2477d2bb09ba136c11e89310d8e06f43a18927124622ac132845b11de1a7c3528a0d15ba2c0c424906d007e2682387c4dd09b21c3a4bdc56501011b96356884d0dc921e626e84d910f124b626b84d91259176647985d892f31f242ec496da33646544d64969842200a427e85f292cf03c44b2c7932bf525663eb904e92a7072c7b88fdd0c0d254631687532265252624e849f142d1c3e38791f0927747442ea49318d8e1d0c7ee95a2925b394c72b91591cbd243e25b853a920b4a0426348c989ee4c12460c1ef0fe24ee245ec2e305c2157a19ac7c90669154e26b84dd0d4e05d42a9951a916711344f0487b873210e495648798e1e248430342df86f20b7a437c8ff2c35217657e92bd140d215611e84dd09b61a14455826490771b1cad18645114a248c3a14823904616642d3898c90472bd42d8898e900b02a41184791815208d23abcac513064af44f9474389ba13640de86068e7b1b4c91745dd890a43e22ecc5d90ce61772036c75300d91cee25b846308ca106c39cc82f06e91cde15982768e4f194c6164329865203fa390c28928591c5e1cc8e548e234684a7b91c88e1f136c26e88708e1b12bc963470988f205cc381d17f04951bee21384290846305a376c4e12346030236ec18709c101861bb8ec6807b12341cd806103e60cda012c03d00490c5622b83150db91aae24b94228bcf12b424586b70bcd196e249825a8c4f12dc1bc905c8bff48b495e86f32511004e0098fbc85bf004c16f45e7802625e22e8c01312f516fe00989868b53004c4c5458b8026264a2c4c013163115f600990b68ae7004c594457180262ac22a7c01315d1152600990668a7b004c578453b8026259229bc0132189138600984e081d7004c075401d80260072298c0132bb9005600980148a3f004c53945118026297a282c01314a110660098a3c87cf004c51543b1802643b21a3c013143d0d160098a188683004c50943338026280a197c01313fd0bae00989f885cb004c4fb42d9802627ba159c01313d50a4600989d0850b004c7c1428380262712140c013136d08b600989528447004c4d3421180262672106c0131321082e009898883e7004c4c241b1802625fa0d7c0130681069e00989308277004c4b34133802624b2059c0130361020600987108053004c0144025a6fe1c8442e401b8d0e09ca009c013003607cc4d24013803616a405980810036391c00980250266414c24881a71ef612444f4801b0502206c7a78f17076a3dda099c01b03e50206040813b01664aec00d8e470266082c4d941338036)))) (q (q (ReplayFast.packedGroup 6 0x1b4452d8add131a232459087f115761fb42ed85490936004c95d852711ee21fc80b8aa107ce1e343c7864c8bb7126c95d80130a4e23dc43f9017154212442ed87c1105a1e243c3864d94d24ea458145db80261a9c95d84d709ba23dc43f89172a36176c2e989d702ca18dc3268aef015a4c72464d2bb0fe22aec368892115ba126c4c686b30b861fb40099149148618844da882f08ce12549898a69027615249d488250f1a2c0a310d2bb0da21f743f88abb12422b744c686211342004c23e932b11ea401424d86b3162e1b2486590cd04ce2a1c4eb8105096e3c149358aa114d2291c9d482a916060dd42c584651dc91886009847d265623d480292bb29ae2c5a2b4c13b2a8513d69f385c30daa412c4db862e83471e7425292ae818b004c26b84dd0302176a026c173085e40fa009d2bb009a004c0d18b210c762c9c50686bb0b7e2b7432789d7138e2a8423c87c91f2a290c24f898d0c6e135c26e9061257205940c380c5098223dc46c89171dda0be42ed8abb071624ec25981e3083603d403c8630818b4aec026801303462c8432789d7141a4ae40c3930b20c218ec59386bb138e125c3268aef0482135c26c87e9018a3e3c28b8621017200a20d1d2bb009a283400981a3164e19144f541a3a57601345069287009a4aec3688a0d04821ad42e1869b002618dc4648a4303461fc49748b1703661b2427a8add093e26348b384790dda2a8227ad2bb009a283435a85be83474aec0268a0d0d6a16fc02692bb141a4ae495d804d13ae23245218abb085206ec009865515de1b4450682410d6a170c34d863709ae13640d1844909ea082c28b8f7e89eb1b4400b8569212245047a584f50a91232602692bb0026275c32a8aef0da2283412086b50b861a6c4f688c9001e02f44c049ed8da243524f5d28713ad271e95d804d141a004c31b89c71321097624980ed04b902860509405012a00a213bc6d3044609da4f4d0cb162d1d5e8218eec809b01343ab49e58b8613c44ad85570336062c28b802901d6159c86849dd9242262a4d5c4792b99013600989ab0b4619245844019892e0134976801904ad270e0f089c293b7025c4e1d06101eb038c07a8028936b20bc29e47258e4a1c8c7c949ad89e257042c049ab80264a1c4d548c98d6a07b4111820b119126ae32992150d6a090431b89b525724184328863f1386273c2e186d10b7e26b434d89bf135602e44e284790d86127c10591670a2e06cc917496f8ca625ba4eac9ab0c8228ea4e8c649147127363248ace931718fc4e6426f8d7e262a12cc259259e118c23080e701b609ba4e6c6491635271e0ca8909254213840f0808f046126b636985c3031e06844c0930f044600a428b873c93031b4c2e186b5048209c45859179044525be32489cc929f124c914404d809a253c92e8f929293165c58746ed8b861ad44d687d72ab6068c9f291610bf117665818599162d00669ff8f9280271bb400c92bb00262c9c2ec898090bb0e2c21f92ac8bb34aec35d85bf15ba127c4c684d710ba19c44a4816512de2c8449d85d9154206544eb8eb1037606cc34e8aba8bb311e43e485d9098125be0b2898d0da24aec0d181971542275cae48eb1157606cc4e34949a5761aec2df8add131a1b4412b894912762c044e884791541252695d80ef1342169c58b485da5761aec2df8add093e263436884d709ba21744a48aa108f2130447c888f12de274459087c90ba5274624f84c111f2217c95d85c313a21f0440688110fba1d8457786570c5e06cc395c72b162d274612b86bb2a5e3e4a4b7c6d12576135c26e816512de17544eb8b21042e06cc0dd8abb138f1fc48a0865712a72bbc2cf8b1692934aec26b84dd129205940d1895292934aec00289a1092e095cb058b0116062524590498da5761074213842d08622aec550917313ad252695d84d709ba136c2e985d50f821f240b28f931542095c3be8005018626842ba80ed122221bc534485d847a4aec26e84db122a247447f932b08a62632009c9490d3e004c2d18b088d3b1b4472484b30fe2125c12091a70732476c20d83cf0ea20d8c827942b0501004e4a486a10026168c57a401390ba170c37689490d3a125c1208ee50da21a6c2b385650a92004a4e2c42d086226d24dec6d10b8612e411193e704ee4ee44dbc6350cae46524a4c85d0dda1aec2df8949136126ce3608ac8935b1aec2e187d70346263e32b85f492932174376898f1292006c36086c312fe28d24a4c41d084e10c44d689b90fe212cc3408eb323b626ac4a4957a935b4b54376498f90ba263c00d86c10d8628d44bf86ec931f137426d8427085a10c454589b50da2406c50e823d0d86263c8db485d80322c3c2d2899b0b5a21724d4c429093625ca038c07122911a0625c87f10d01269e57a8b092a862b9a4c6c98d11a9269626e84db047a1b0c8db498f88a644b24c6c6c9162d262e3608b0e9313172c0f3818d2185261e0b2960a92fb2be458d8acf12871b442f346ed93fa4aec2d18a0c80e3453c30f86291fd1006695d80190eae283200cd2bb00e200644a189a125762c0c95d86ec92df4aec26b84dd02ca065c4a9c5d51641250e038801912de250c4a9496f80e200642d78953931a165c4c749438b4a2bd2376c59b162d006600c92870dd924160ea81df09c109be9e588ef05d609ba376c0710dda) (q (ReplayFast.packedGroup 6 0x2c9c26e84d92292403c80d81b313ae191441089270bd6181a410c01308fa4aec47f88930982085c24e8173150e2a8409589908c1f4aec35980830f82174456e85d90c1e2c5a305c7e509ba136432281c10c1508b695d86b301061f042e88add0bb203145938013093e08b42ba8aba845b4aec0628b270d66020c3e085d115ba20ec4eb822d0a5a2a82116d2bb045a2c5a400c73b1dc908b695d86b301061f042e88add0bb2004c240822d036612cc24f80c5164e1b1c26088f511ee401443f90cb27de099c54389a1020a0b7c53493b716061c8c15b873b105a3b943c38291186e1dbe20d872d87420b62391c6b310522094231878d0f0e0a442be910705b108b695d80c5164e127c11645d189164a92041d2bb0d660314593801309ba136458b86c501062b7424585d110921b5486c8a4315421c8c55d890b13ae06f43228173085e181c9fc82168e47137426c87e5039641c480f4083a5762c5c2ec80831576183e24d92bb018a2c9c3f280130aea290c391860f11e91c8e009862588fa3dd2307d2bb018a2c9c36284dd09b2247c4c2860e81074aec2ec801308fa03145938b170d8a18944eb80830c862bbca3f8a43093e459c995860111ea23e4802885f27de432c40589a1150e1d6c054837d2641020e95d8b170bb218944eb80c5164e1b1404190050c42290c24f90cb04ce4fbc543810513420b7c534849f002611f495d932b275223e4581885f0b3e2044577875b0c9b199405484f10abd020e95d8b170bb2020c31289d7002611f426b88f512aa255c2cf8811150e2bbc3ad8665087e0adc0568fdf05de0bc41bb91248c4b4aec0628b271076191452194ad0c431b1426e84d909b6244c48f86070366412c30281050fba176e9f48594810712cc95d85d9002611f40628b27162e1b14aad852d0732275c41d86451486020c493891f11fe25544ab880d1d7a2a1a041c4b309ba136430286070fba06cc9f3841b0106412a2ecd2bb085a109c2188aa1157614b44eb457588fa072c116c6c722cd051625987eb1089031695d80130da208b42ba884915ba263423e80c527ce42ec5218a8712ae23d480289e8818b4aec00981450f8217643e987d5018917660a285d90f82188400992bb0aea212456e847d131a08b436882d901022a1c3a78b17093a255c47a88f7200a245c8658a430bb62c842e1862b0cae19322edc0132576135c26e86a71346174c4eb863703ba18c22ecc7c12576004c3e687cf018b2c8455086a7018a247444f9016828b1e5c00992bb0aea212456e847d131a08b40a286250bb6172439587bf15420e8455d89c7164217647ba4625a5761c8c52181450aea20dc4248add131a1cb45438b170ede018c3128b03093616c455d8af713411dbe95d878d12751cb6009847d257612744ab862511ee1df43c7878d118a29a458180d52515176e95d8723148605142ba88370f2e004c4248add08fa263416c8a87093a255c2ec85da8e4705143cb8013257615d44248add08fa2634116849f265623d447b900510fe176459086a7202e3b4c55080c30e561c8c53493a91606018c3c682d90e591c8e95d800513421c8c396c9e9150d1cae2e4943c8e470de48288e470f1e279a2ecc8fb10c21acc416877d25761eb43b08aef2a8617620a2d2bb0aea212456e898d0026124424a8aa114d20514521849f2c364ea447b8b0310fe405c590954312a519362cf8aee828b4aec2488aa10aea20844248add131a08b400982490c9a2c842e184f5036607bc0ee8abb13ae3d8c24d81fb02e60512326d2bb0aea212456e84911542118c00986a7138e03f455d89d7087e5252310c575106e004c95d884915ba11f44c686d10ede1e7c58b8a87093a255c47a88f7200a245c8658a4304861884312882109224c4c55085c316421a9c3e480c48c4b004c95d882d0d66176a310d2bb002615d44248add162e1e7c543847d131a255c47a90052196290c121849d106e1b4440c93130b86176e59089a325e6275a2bad2bb045a1b4442084ad15ba453c52184b7150e2c5c4c686c9023a1682142c84326a21184142869b0ee220aa116d2bb0fe22aec3ee8575036608b455086d1138e2c844908add1202239447c8527002508b62ba861f0c4a1b4495d8491045a176c59086b32ab626d498d86210a92290c3b882430d3508b695d84910fd21fb4368801308fa120c56e8a690b7e12b4424868d2a1608b451b88272a2e00fc1c289a08bb7004c35392bb092215d4314861f0fe22aec3f687230a9208342ed882700c621245818add131a126c7698f752752030c47b8a6910fe29ec32647238aea06cc95d87f115761b44009872314b62b744c6849b0e56290c0ee89a313ad1cae24d92bb0e551c8e95d882f0ede13542ec45db89ae136439687231fca3f844008fe28aeb4aec3f88abb0fda004c26b84db11922c8435385db105e26042a489c715421244a85820d136a29a441386b709061df458180d50aea470448849c780261a9c240838d0f92108c0c0925901892606417801325762c8455d8981154226de1c684230195260695d8b170ede124426a893b8b322c0a2edc0132576232459086a70fe22aec3688a5b15ba11f44c6849b0bb61a2c35b8b030a4e3b4c9d488f7018629a443f9017049e2a840b2864d060a1e243bd464d892a1fb42a4820d0f1e0a8ca0645dba576) (ReplayFast.packedGroup 6 0x27740019149255221241128fb0800f16cc04140038026020c351823b09ba136c00180070c0a248435e91b6800f000c00388490006004c04186a304764aec26e84d909b646dc28f8ea11d2e151c33740078d7a179c00080450d7a179c04186c10d7e212426c8af500e22522001c5370d66000404189210b7e1b544ea40018026020c3518001134a396c11680030002004c04186a3134a114c36186db126a21fc127816509ae13644968e531cae17a430d8e6b0fea0032000c22d0006170c359863700021b44004931b000e20a43e68043107a46ec14240438a7a153c31540078da2001a004c6d10b861acc412882b0fa6001e23084670b524c4c42140018012127c1168003000e18dc04186c300261a8c11d84dd09b6194c32880011146401443888f50982201c496400181061b0c00986a3045a1b4424f80030b861acc11d84dd09b63fcc0d99141245e1f7441787f1008610b4a3b8ed311ee23e443f885f049e05942fa85f30f82205c298880b1fda1594036918d104608d452e87a910e20b5c73b8e2f00023a92021c5c30d66004c04186a30086149c47b887f049e05942fa87d70b462a5a021c6b315163c144dc4009845a000c35980830b7e26c2003c083002611f4240865310921acc4df8f05151d000e00980830d46000c021800708a611f400440438006004c04186a308b6127c004c0091349001e0018007001208b404186c300261a8c26c804322ce215471e8e570c521ffc01b40438006001c004863701061b0c00986a30476135c26e84d909b606cc0218085083a14dc119823702ca093c44a88d51ca601b472b40858c6e020c36180130d4608ec26e84d909b63b4c26088f511ee401446a887f04ce395c127875302ca05044b785eb0462023c054909a8087000c003800901061b0c00986a30476137426d80370ffe130447a88f711aa21fc12784d71ca600dc0d98003000e002411685fd01061b0c00986a302ca010c72784c111ea40141338ed30186050431b92e9010625bc2f582310da2026c11080a924ba140434485848013020c42489cc800f08b404186c300261a8c95d84d709b2269436d932f2a9a24d443f8251049e396c7298e570c2e186c2a386110cde17f473780431c9e136472b8009000e07f41108e27027e02140e883ef212a390a042d13510da48c2021c0070dde0fa47b388890085000e04180130d46000c73a89a4800713647d284d71f32020c36180130d4608ec73a84db09ba1a14455863704be13fc2a580850006112c23e848110aa099c10181b3020a3b0c0a185370bd608dc0aa922108860e14385453792de020a001c01301061a8c36184db09ba08ec73a8685113e0944061824f09fe152c29188ab045a17f400193fb0bd5000e09e800284072734041408589fe152c29180830d86004c351823b1cea136c26e8685113e22ac11685fd09064b94ad5824f018617ac001c14f01061b0c00480070006041413382631d86128c1018887010913fe00980830d461b0c26d84dd047639d4342889f11fe08b427f853709064edcab685fd0106183c323897c8c1f2afc4a18ae089ff125408384ff2aaa1cc44134537810629843238a58845b020c36180130d46135c26e860f1316269436d8453126a24f443f891711fe093c0b2883b119214dc1168ad51636006cae685d3083a2ad43e087168a6f004c04186a3134a114c36186db126a21fc127816508b655340d9893d11fe245c499891f09ba13643fc94db0fba14dc5678ab3003651dc259841d23b62a6229bc01301061a8c26b84dd0a6e17642e98aa9151e1f04248915e9193020c361860f00261a8c4c589a51092224e041898b00261a8c95d84d90a3e3a5cad28ea09077004c04186a31075183e00980830d46183c41dc821134a4aec26b84d91cb6394cad08e569043020c329863f139d183e04186c300261a8c307882115aa11f424f883b09823b4c00d88f7018618dc328887f15da093c0b2910f0b5a2bf241dc427085a2ad42968a9a9043183c04186c300261a8c31f87f9134a116c2298821218e2aa2410c60f01061b0c31f80130d46269422d84532a8e24f447f893510fe093c0b2954d03664cbc296882128ee20ec4c1810d159120ee21f80830f2216cc55f47918cca1e42410c45308b6004c04186a3218e2a3a387c0a702a1183e04180130d46183c31f86051349183e04186c300261a8c11d84dd09b62124587860b133639d49108685150222ac865460b8b4a020a302c6b309ae21242e88e8b0bd23a822f5c0830c9226522eac6b3027620922a9d07f0a4201ce039904a845b2c6c2ec8a9a818b020c009864b0aa5020e95d808316420314593863b257608b456e8849095a004c0418b210d4e031459384d709ba1764550800513424ac44eb81750baa245448e891f113e182c5268abb14d20e14588422d80264aec0418b210d4e031459384d709ba11f41168a43093e18ec41d8e2513ae2aec25985d9154212441cc84390bd6225448a824f0ba605943e0915e8bd71b1c26e84d9200a247c1328f430c09176600984dd066908b695d80831642004c0628b270c76154c4eb847d0d4e08ec26b84dd09b22c5c3628621112a245480b824f0ba62a840b287c10922457c55d87e5229200dc38785211cad020e04192bb0d661f042e88add0bb208b4521860f15761b5425c92bb018a))) (q (ReplayFast.packedGroup 6 0x1682308d00508f210ac80a4085810a0daa137c26f1bdd183ea98801a8c1719246b0460588f6431a2f5c4c5086230022f4c69f0d42385a2ecc8c508f2127417b95451e3d0ee6079802885170a2c14683b88b7b1e4c82793b1275604ea11fc16f07de0ec43e185bd0fbe08fa2ebc47b2065171ea3d8df48a7714ec00985a71c4104d6327813480db171c03645538f9205ec94645518f3a449a276c4ed209d152e49e88ff036d151e9d585458f1e1e24040453d8e0a3cd229dc5b7002514de3e4817b05f1102620487bb2a9114c624082508a0314042824487890e0e043cc451f8a6615147cd451b884e255a280c493284d13fe15583f289bb4b8c28242218d86088226dc7b90d350ee61c283b889b31b046fa44d7a936454c97c44cf8d920892101c49f040501061f488ac800300040204039800200e2255c0010f8d117e000931685570004155400b8002002a1f7c00110b50fa6000884e8773000447843b180021bc21c2c00110b10c56000885084df16646fa426da93240d40fc426b8d82194c4d442318d823112116c4f10cda567a112c425280508863608d148407126c67a41ff9dd61b7a0e8d5310cd63dba0c9c2b72a120414a36415f8972090c245905f10924e241b29165229d055622f90cc828319fc33e88ed22f60ee2022c4910efa205c022413582f6175a041c8f70a4d006e3358fb08027006c5b58083179a1ab40a08baf0972004c423853b128a2d042488b57173203f435381351791050636784ab0916213426790c10dc902160af8084818b2124a44408580ea07e201ec74d26ba51441cc86fc80370214062803d003503160628847010903165ab8141175e11f424f801b092a05544878b890986031447a41558036041c5df8bcd0b2e2f120a0c01b02662f342f085ad177d04fe15183d8818b40148658bc48037006c24b80c5175e2dec0418bcd108e243c9448b890efa420c3b641358d9a2f142cf86e10cc22eda00dc01b018a2ebc24f8b5716f6265ca9694cb11ea23dc5df900510fe099c1328135171204fc5e68847121e07fc248879f0f422e6480b8bc902761c8c5d283310cc62d0209fc001093e54b447b887f2b66168c77495ab02b2034c01c413596f651ec5e240c5826602165e680838b462f12038c1371e1901be1808377229501b60c7895a808b0f7c1449564807b211c834401b8d922f12009c6d5203612e4a81919b048604cc356853b108e2ebc894914f00261d3437e940f026a02f41d840138a0a006c36a901b174a466c009914880374c2c5ab95b30d4e2f343318bc88027109c136826b00262f142d1801b1799004e0e981db0366041409588ef00263654a2c849b084e25fc65a85271da623d4061901311c200f46ae82f7069e1e5c9f387dd12020fd46de838b0922266201ed0130936125401e87dd27ce1e5c1a782f50706421201ec8e1120236f41c1941c8027109c136826b0026006e3748847297a3e32009c26b00de074c4778123036604ac022801300da23dc43f842711ea238400d8071049e059447d88612026126c0828d9d0106388c80b8dc30922090c3ce834f05ea0bdc23a8d65070600f2041c49b084e074c0ed826b020a090c739879d069e020c40d82f50fae47d2041c26b084e1acc739849b03a6076c0d981050486020c0428f891f723ddc112881f081a17d423a85c5088a0e92042c79d069e1eb422e93bc81071df441684951aca1e7418a834e80e325fc95d8cbc8037126c226847708fa0fd400d87dd197a211c8a7406d8a4e573423b801b0a7632f2022c427008724f447f84c4803713840c940138d82026c36d859714c618dc32880131c16385c27992fa8027026c10880031c0613dc97d40038d6203ac27e90568003020c00080030c6e18fc3288013131620845768b0f0036182c4cd8597024e02a497d84f115f9006e8cd80008027020c2d180830006194c00084b925e62722006c7530aa5001e2a489bc8007020c0068003000e004c3608043008a272406285ad134d004e0228003001a004c04186a30db6006c49a841d0862109c4e2887f1372186438b4045800212e400980830d4608ec26b84dd09b2136c9799149008646dc72d8e530a36395a001c003010626cc00980830d4608ec26e84db236e011400980830d46137426d823b236e1b6c499891f000613640038abf00da147c75085471d2d01b60018007157e135c26c806d1d1a39fc2a88e8f0fea1ea474a882f1d2101b60018007157e135c0368e8122b23a643d487f51d3620bc74f406d8006020c26b84dd09b2151c2a68e830fea536c743861b15a90116006800309ae136474e8e931d0a151c0038abe801b000425c80030026020c35184d709ba1f0400686db126624d448b85d3008a2b2456786210fae2b5454793a725e626fa022c045001b000c04186c11592020c36086bf000212e4006806d01061b0404280710085021600980830d46126c58489c90fae0ea454b4071955e4bfc000406d81061b0406289c900863e540004045802611f404186a30476137426d91b708b6431a021c26f010500369798b0e8003000404185a31469000e0008003095a00344248043008a1b444908a390bb24ac450e40458086000400688490026020c351823b09ba136c51d86bf236e181444940438002003404189d10c7e1acc2df8a3a801b000c04186d5275a) (q (ReplayFast.packedGroup 6 0xda420b46318a2a1d1c31843c9a2aa0f224d0c6d11c91266e27d858292d7195c4b5499989c6411a1e4c3c90f4525ae09d85150ec6156a164c2c90c591b3e14b86ce92a7145c03d45078aae157402487650a0d2546424806a916f11d436f94130c5d1a5e34b86de9127091445b47bd852e512482347378216043c5f746e1867a1cbc19b46df8f7a11d230ac6d303ba1cda035c06b0b9316dc30c44998b6e1b820d4c6b31e0903de07b889319f903de086810f19a50386246903681470f6cab190d680d701ac2e489510c2501d636887890f1e279c2a490ba80d7184c08380a30b6e01ac32f8bb480d7028c31b806b0b6e172430987932ab606a409b904f0faa1e2c3e786d10d6e123407083991c9212cc150896b0aca52743bd85850d2e03dc36f935b00ea18d2150c399086e104a070d5b309321b6c49e88ff1266401407082a10a4e2caa0d4c2431f2a06a2150c4992b66266407090cd054106a636884b923364524a4094011d46521430a80bd03521a6c40e88192b710a865b48b2d1b422d12051c9530c2616dc2e481071f2a242482787d50f1604dc5da94b50dbe0a8407b84f30146553a4a9c61300d616dcad985c90f26413caad885912a6126409b86db1e0224f44988b3092a71b4497f89532335266624d849d16fd252e89e90d69077170c3eb955b0d661b443c4878f0be217d42a4894b0c561cac41d46138b6e184a3c5c82f0f151f663ec884c932f170c31580772281147698f80ad0a39265633d8a6292a712e4121848d2292540c4a9804e9323088c8a4498d8e9218c24a9c3c72219254682787d50f9e25f2460c6b707cd20f63248cb28f171e2c2a445c98b6e172430cc5a3175517262d182850c3201ac2db8b9516a611e485c85c916ce4cac47b887f1fea0594aa586128b9316dc03582850c32195c41e85c3172a2d4c9d38b3d22620ccc2e4483d8b6e01acad986190b860a1432b8b9516a642e412186d30d661a6c24a8479233623044a880bd17425484898849b107a0e343a985170fd23b4c47a88f70422151406188d912a617d230cc5b700d6168c5a98bc3172a405c43f88f721721864ad6498b82ca552a4c2c87f126a298a4c1c5a51b5526063e6897d85b2162a4b7c64912e5254e3e0814092a3466c36985c304861a6c05e88c109724524a0081e71ec647cc04549498fe2105a4a2c7932781250e24d83a892772e442ce8b94925b194468248d58d461a7c64f4893821635fa444c62f0c5607848c24851909e466a2bfc6950afd213e0ee86d312a244c230dc61b12850236180808c907b56b42938b4a90531f245a547c7969e405c5c7477b848a501a36fc83d01ca00a20d3d36f16aa2cfc0b98b9680d716dc03581a712ee184e2d185c98b5a2eea24cc6c30d822d9a1eacb8121962eaa0d3c06b25aa069a1e4c3050679069e035828511e20f243f487ed0a9215143928f93034e197c056855e879324ec32f86d1296a18bc2e58888850b16dc5da408b8602022a079c49f2b5901ae03582410da2170c35a869b0b6e3ff490a865b1fb2392449685ad112503865d08b9d16fe2d8408e88a080d701ac368849304821b5c7fe80f30cde126435d92b9132603844da87f10fd21fb430982850a8a0f9c41987c71f25038683486d10d76418407084190a2e18d42e483c907aa15143b1882887ab1b44422846b0d76418407084190a2e18d434a84931f260f543bd83390faa0f9c428884e87931aec83080e10832235495c8241106e1b7c8aa945107923e4a36fc93f0132156224ccffd0da209042f186bb093103ce2db806b10b21b4424982410dbe3ec43f887e90fda20cc07985450d764ae47c983e70f8f4e04a4e46df8dbe1f1a24cc8f1104903ce22486fb1f0101ae0d985b70da2124c120885901e63ff485286bb20c22a4c95c815b077201ac03b89450c3e45147ec88450932553442549458aae1f1a079c0f320c11f1e7fe8bb28dbf18bc36f87c692874f9c8ca904a927707840eb8888925b1bec2248f810cae2eca488c7d30a91243e03e821a91e31e248f38f9291ab4ae40c6930b20c2090418084b7205e0f247c994d30f1e22ae4f389c0913f3c5482546fb91561bec44f48ab8df622aa0f4c1f103d200a2464c6c31a1522ae218842d1829227e610842f1b3d224e3298b3a91130ee483048878c922ef2370c6e117511b7e31888870a2e1b7c32d48878d12473a42dc43723b521663248653167d21561cc841a907b20f4014485185820b3c88095990b921ecc31a484f8ec61d62079c0e101e51cde25a8736909b13ecadf483d92ea3eca41dc515010103ce07982228d171a2c06048298a320b043ac47bf8b921efa412c01f0b96481a411c44506ee0a5c04a92d2904319246c946ef83c21bba1dcc0e10771206e3248df28fff194c3248c428ff30e7c2c947df8c9238423e3c4930d12172c32d84c701e606b23e1c46b2a0625d23ddc6d3096a403c13981e705651ee62d285af1bd51e6634f86a11a191c2e32f94b48de3168c5b346ef83ae00a2374c5170aad1b9632f80290ae64b12370c59717551b7e070841887030e04b0646cf89c648cc1ee46cd852e411c19d881728911ab69c091ff1f261bdc93b4685803e05748f64663aa6254dc6264661856e10fc98c45d78d92175a323c4312842546a310c7c91021186622a80ca8a774aec29d4617821a) (ReplayFast.packedGroup 6 0x17fc8aa91bf107e11d4200929c935f1b5425c95032292466c121848b20be4aa41b289ae80371b5c00d4a8b89162a1e42488c3870e230a542d0a127cd29f61cc84b314f92a06a4e8a7d886e257410687ef057e42b2030c10500c129de2cc8baa94e728bc0434a7191c22782536c0ed070610dc14b904709c60c0c1a08091057a498a1edc46f08ca0f6a535c2f7008929a65b993b7169d299e0e087e50c11296632091d690ef0c5443b47bd852e1ef42ef83dc92534c2c88b92b8801724a40054a55812605424c7c4a5226d0196032918c91931b0446443738856263a032c0650c2509ae2e18f9c841f11ec23c8d2e80cb0dcc032826b041e16b452a84310ca648b452c847b08f234ec6638d2f2b761bb434f8d5494b3296c26088f5200a283436190cd14b1296e24d849f19e12956135820f0b5a48b4325847b0da21fc42188023141a1b0c24f89fd027206cc34f89bf1443168c708464b8b46354a24cc5a71bd509ae32589ec841f083c2d6826b079b2d442d28caa84d716b4107806b09320f341008a2125fe1a8c2db8b9f04d62eea510cb650b4a342a24cc64b041e1262104cba90b4a37aa100c47d0d461b0c24f82090db625cc100954c93d346846d449cf8b6637924c7c4251b45083e2d68a6706e616b4325820f025646e44f68431098a23dc43f85a31ba632ac24d8da123423fd40b285ad0b4638446d985c30d66008c3eb898e879b11ec23e8c6a841f0dcc2d6864b13d2083c506864b0b5a1b0c1e68a5b0d46326c6478c6b093e11ec11243cd926624f480288ff139e586c52a420f86e616b432584b713d20c041bc849500ea0f3437d8e4d08ea0e2c50686c314421a8c64d8c8f190a127c1074a2194b624cc49a93d110fe323c8d08da293d3288450689e914cf1a8c530c5a3195527a652d8933126a24f4802887f11fe29847f989e92c3631aa530c7f1193646845018da894bf1a8cadd4a5b8d863bfa325c3730c960194309464b8b5a168c3254a598b46374a52accc7219a34ea528cc5b23423392505ca0b19c90026359931b0011271e4e38b34949f2f442938bfa942f1e0c50b44f989f202943b2855a87ef10941fb4a4788f611e45b74a43893610949ed4a1788f6532c22b8a16948302e47ce42a78d76125c12084b70da21fc44d091a70f3e0c1c1b1882510aa07c427082a6947b42ec928836e94771acc09d86571ec6450251cc17d02da00e251ac2b705dd28ce25790f8945f0fa443441a18342063c515c125145304a40144a2782520ae41b74963856e258c763461b856e4ca2107c4790449082623e820f0c364cac44a82091eb9083e7fa847d0c36083c9954a25896e1b44961879f0b5221043f487a1092a151403348abac36319a03ac4b706f2526472384b706f20c0403a91cd1ffe03a415188aa879b12dc1808449079a391c03a4a21895e0de418089a10f42125416f81291c8e022c858839f0549287e23d8c4e943b12b4368827303ce47dc121848b10924aa452d884106ca1fa4a494a1b837610a47284a19870e4ada50bd3b701aa543a50ac7f7042d284e35d85be8c971b44ad389210c9528362d18d0a94174e9c62d49c39ace468463d464b9876342c7088dd30c961a7cadd49ad870e400a41dc6530ca23022152c1f30a8a0cf419d830512ea0a9404042c9859218aa37ac42f15450f0e424938a86e720ec3688849095a21043f485bf0d1a42fc3a6892109160dcc8aa86f50eee56f43ed847507864aa21ffc649181d080610083fe8a6f10c429b4575894615d2384c6b11359187621587088c371a8c7a443d18c3a186a026c48100990f161e883c48cc312bc33049798c7242222eec64f12f1075e0eb89c285271c6414944a7894e1772203c4072125281e035853a80c30c040304a03895e3aca0a3c49b028d27fe20f95d493fb127c8b349fb885238c24eec4831f3d181634f86049077008c2d6883b0b46342c4f68c3b08621b0c4ee84c50fe223d447e86d1200a246c7f98a63036626fc70849f98c9656ea4e2d073140920ee2d6883b138a16dc5dd49c5938a01ac4f685a50d822e0c5ba849d08f604e44bf95b2938b30ec2d28b3a907725fc2d689ed0b46362c61d8cab0862127435183a9134636cc708955b0d66195c41d89c493ef1a8c23e897293eb25fc5ed49f3884a18924f8d3b71a8927be2d18c9c93db168c2d68dea93d71a8c3508c7a93d311f47fa82012655277636185a30662374a4ebc6c119ad275618183050ad527461c1833c939f30ac8668dc49107220c00549cd8d821b0c67e49c9893a54b21e3cbf7276e2f4a19fd14f0fd21fb408184b9048612544c8899f0a8a209c1b986b30eee479ca4e83c7067d271e23d95cc938b170c1218f9d0de61dc42b587a30f2a048c9f3931b0c3e412a4c8c0e901ba26424c4c4910faa209a3bac22304e51cd623d89568d1707cc82342558da6262412a80e701b623bc111827084ab1b4c4c482550e6a088c477868a84ab123c0cf82548d17403c235868b161518a636985150c4618a434d93e70eea1e8a153c34104ad011e153804b008e095a1b4c6d11c921fc41b446df8dbe3e724dfc657228126e60f787f109e926ce2538ade93631c943b349a98e9615122f9c6b109f617ca4d3cf0f02863b2a4a8c4f30ab101ae035895122150dce9ae8372934b1b4441786348e8f20743c4920686d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201ca99436786020ae41b383a303e5019e24a878f00cd14ce18084af0ff113362af87490aad10d6612842718590f362cc8c4687034d9c5fa42958482124c045426d8842082655091a0818b1bec062801b086a16b4032826d052a297c4338208852b190435f897f13860a541c083cd01da1f94266867315aa1824663892708f6290a266c425093656ec4b9847b198d0f36212825727ca059475882171a1a222c3f2891f24f50e063208aed19f50a566e28cf10862519c266847b02ca253c69d426d9bae14ec6f7897f0936194c68786c32b7608942f4847b27ca03b46ab40c58b5a0a541e683810df610d403280c5003616b414a91490daa12e4a8181f9233614ec32086bf0486410449e88ff13e62ea49778d4304da3a8a14ac381052a04f400d86fb074e16b42998c9b10cf1f940e086410d7e3fbc45f88f50f9719cc43345338382190435f9041126624dc48f888f10be1f9421489fb24f6237430694dd0c1208640b8805b0e2a14cc2e0852b810e1f2c4a6886c87030a5400d84350b5a37146479041126224f214ac01b086a16b403289e8818b006c21a85ad00ca031432089c3052a0e045768c5a8703190435190412b7624f42958cfa852b3714647820119e103165288cae80371bec21a85ad00ca1b5c42490d90036031414a86530cd607dc29d89c31e99006e37d884921b210d42d680652b0227e4566914f0fba006c50586bf0c822afc0e08933123e40e45698bbd25de0e046aa4a0b80ca21244fc8acd1532004a00dc5ad00ca21244fc8acd086a375c6478b9f0d7e1904977801b1a7527e637d884921b2560421a85ad00ca1b5c0fb8a0b13f219044e1866b1e9927e64fc8d0e941756046eb8c8f1baa33c455f8175226e24d42258f1a93d3375c6578def0ca610a424d8add13ed1bee03289e90df614ec21a85ad1416297c56d838d14e2082252fc5b7173d282e29d80c5109207dc52f46fb886a16b403286fb14161b545464ad3991e2b4c6564a5ba62a24024f4ca5b12fe27a237dc6fb15be1afc3208ae11b4632146d48aef893627da570c6bf15de0e345708a71893626ac53888f495c34e9c64d4adf95c232ba52dca0b080216b421a80650df62b7c32089c314b6368c6728aed95aa19ccadd4a5b95da296c33381fb19e223d41c68a7095db33ecb0b8dc495bf375c6878db71bde06ec361847913f9282e21a80650b5a282a52fc9c31e81282e56f86bf0c82282c52f8aed2b922bbe9d38c8e94bf368c52f8c8495db05ccb0b8c8e95bf2b7c65749c3838206f467845ff816e03fa2c8c7c10fa61f3440682d9297d10d621a897f15da17fc21a82410b5a019454785911a1e33ec3cc86bf117d164632986c315de270c81a85910d3e561c6aa847b28cd16460de86c3047a1b6c89b83211266116c24f891f1bda16ec37391b70b2237aa4e1c9c3200a23d44998abf2726561a577cdef0bd222fa576ca7f0bff16b42ff8a0c95d711e4483880d0f560eba573c4b3108a4efc20d45ff80ca16b421a85ff1312190457392b902ca2bac266820895d710bc2188da895cf01942d684350bfe26240de86bf245a27b4573820f13f92b9e21889ec9387568caab938c9313168c70945ff8bfe10d62d6806513862b9c53086a313121afc82088bf08692ba621b832a886b24d443f86a3086a12449e383991552350c2418a4d049e37b40b2955b0fae1dcc9208794931310d424893c705ea0e646f78431098a191c47b8e1710fe2314aad87d721b23fd40b2804507be0a5c6ab443589224f1c424905f086a453c3bb87ef052208344c4872f28912b9e4e189e98daa16b40328a8d14c21a8c57086bf157e24d443f88bf13d12b866db93a715bb1b047094a8d8b5a019436b88491242194c33581ab1e562a34642817b19592a360b981751b69270e2d68065138629fc5468c9b195e316c24f84310d7e19040de95a3226e39444528673111e248c30486070432168c2db87e10a5e47ba546c5ad00ca1a8c52886bf117e410449a887f0d4633ec89b844b049e54640b28a8d1bd9270e2d68a610b5a019435189c314a22afc4998935200a21fc8d08adc94a337bc1008d0e93871a8c25985ad00ca21242458adf157e24cc49a900510fe29448d09137131e48dc22589c3020a54646da8db312421acc9ec86930ba24acc5c987cd0fa60b7c1bf8f210de6277a56fcd0f0d864e9c6db4add9b52568c52848bf8ca610c445f4283850624a488e4adb8b6e2e4a195d55b0fae1dcc1ec832b21312b5e8a98a4c95ab128c3f290bc93d327a464d49f993f2385a569c1c120712b3e8038734954710ac5514acda6ee26ba14ac4ad052a1002550c173298127c64f88c9c933b11d418693f11541138637d84491e6911660e081bd19dd0a0e228845902460a0c4ce820b08c6039c270832f24892b260e087e523912b1e6708c571d7e33fa562c1f71e712afe35f90dc957705248304ab589662a9a559c4372a092ac63eb8aaf886e4982556c6bf02712aa625c8243154f125454040858972021482548b3893622ccae64a8187322a02550d3fd20952a7e9ae87a30ea23bc254dc6d5097251f254cc13d15252a5ea008a958606081c9fe401b90921b544908a070c82019400d4a9380ca14ea547c399086e4452546c7d7086e1c5a307c6d70c1d17fe3098401891212b4120884925124ae483092212552) (ReplayFast.packedGroup 6 0x127c2b684bb15ba282c588847b0f0654b4218946711f621842d58af913421e5c3d6875b0b32382465b87f11342124425982410d762a3c8d389930eee1e8c18687510e9e02fc42a91450aa92be612f8d9d159e38824ffc9b51081186e30d84bb0ada054c4ff842b03fa12ec1be83a720912b7e6f194711c4127fe25d856d02a6127c23c842b098223d4802861b13fe2b7c6bc94711b2d2b7e24f84790856130447a9005047a097c5678adf1bbd27fe6948d41219a06ec4ff4adfa19a19f437c461b893e12ec2b6815315e2186a308c6112719258e25789628c372b7c57c89a10f2e0df458a83a7008e12ec2b68153093e11e421584c111f6218456f861b0f062b7230dc5ab0f5a16643ad861b1c11011e24b86bb2532011a57cc4bb0ada054c33385991c412b7e24f84bb0ada054c56f8af18d520ea256fc4bb0ada054c56f849f03f623d480290cb271a32dc71082410d7616ac4d087f10da2382429b8e1f0b86195c989862b15db14543d14537893e07ec47c888f11ee236447a9013085605ec3278537042e11741c581b315cd2b3e87a8a8c944b11a44f3c46f073a46224e0cdd10396383a3f1c8d90fc5208e09180a7033208ba3f1c8f70e691de66318c971976389465e445f996e10b456790ca85bf23d480294e082a7054c6f883cd05be344422f922d196211f40ec8d91093a3e548cd914928fe386c08281b31c2a37643ce84272045117e6ac847b26ce466ca3f8d91020a3854a0c8dd907630bdc3ce834f11a223ec28d42df82a637c41e683b1245a32c43bc8dd905be15d43f18e1b144a364216fc7791bb248b4658847d084e57342ba88f51c362384368845f00ea38546dc86c9136e0e344fe8e1905be528a22fc7791bb248b4658847d2b9a23d4802845f1b211de69168cb108fa127c1528d910ef2130a3f1c47d0a361de647a900508bf432c70a43b182a60f343bc913b1ab20ec46ec8df1093e109c96088f511ee401447088d90fc632c47b88e1b084e127c1be8f691c2a11143648db90b42099408281b308bd0ec66f8913b2c3623d480283b08fc74ae494392d502ca386457c8db88ef3054c6c88d590e1f51ec70a44ff86fa2bb222fc6d1136e0e3470c8a3d105e450a1d8c4b706fa10fc70a86c9032509f6213849f047a1be41c6816d08be204c27f87e30761020e23e827d04fe2adc42b808282a7054c29942a3892a0c0419c9051096e526415189c10f421e7c4f3868d07cd1a2e24093c4827f0e6424a87ef0522083409f4627888a3fc2299c5991bed076688e812b03a607640f98b0a86cf1b5425c934a82a72c0c1e6870f26ce2b8c25b82a510460de41808495093e054c3688a2500ea1a5c58b86a91da6030c8288e470e8e049458542df8fba20bca8a82a90c4d054e1528af1096e48b465e8153191652641bc83010d15054e152922d192e12dc1bc8301092a0e3480f924f11ce0414492926b06d647643d0879f1976054c09d86b300ce0d9c8c4882c854b12dc1bc8301092a0b7c0948e470a6642c415282c50f42189a387c3cd162e1c3c3bc4b2183e62662588c5991b7d1de63bc8383014e2b8c3fcc6d5229212e4a8181d303e6055a3bcc59915ea1de41c18f7a8e1f0f34a3f870f0ff233b421c84b316211fe611d85990ff221ec6df470f879a2c846cb8cdd085a1c3a590cae308fa08ec2cc87f916123bd447b8f251c3d2c7e25983831c8e2a9a58dc18115f12c6631b865f2a82204258bd22d162b166465b4b1187062a9c37f8e7c960716645814b0f86fa0bca585c0a706fa0532581c3cd1606285c6af4b09885a255a582c31526892c0e5818cb6833306240cc802896071aec83092b920524a1c06181651abe36fc70f8afd8f064a122b7d0050add2be63e48eec95ef1aec8149287251249e496e4a438d66120424a951d04a2059406185f5102e41423fcc49f08fa365c71086c7098623d447b900510fe4f5413287f91dae045c0ac80c302ca290c21689991b7d2bc62cc8af490470de4180910929321a2e411868a8ef3127c3548ddf0a4e109c47b83b310fe030c76b8af102ca12544db8e1f0cb21acc2e183830bea391c40b87791f392bd671085751bbd1bfe1c186fe8e1f1b2424f83cd07664cb406188f5200a099c08283830e1d2bc62558dbe801319642e1800895db10fca614ae38b32345a54ccd5f1c422a646ef4ae195ba4c8c56fc5991b2d2b762cc8d5e93330e0c4cc4ad38a921caa4ccc297088a26624ffc67d13fd225e66e8d9b1ad610b480b8897265928be6bc857519b9177e66785751a8112ae24a8383088a177a0e4c1c9145e48c21f7c3ef09552a866318cbd192e1b1c21381cb0fca0c9c22689fc953353349db4575884e15d2546d32b0982127466e46ff94fa0e6418286fe94e316ec31d83348c032044300880a94bf220c0c24a43887e0e0c73d8a4304fa09fc4764a519c46405c6e14a4381620e0c21f80a71d9200b45178ae2943b527c2614a0ba646285c6c247378e6e30340868be493f32f3c0e58bd493d3466c082912693871d2c4d849af943a26ba3bac6d30ee9253ea098844929b119418393a48df3127420f838d0df21cd22efc6cd0bbe1b3a498ce251899249e3f28068867f1fc4573403d8972040c8a782432a16279c19f803c90db0de482848678262307a1e6d2bb079a3102403c37d1d8d1fe635495888747)) (q (ReplayFast.packedGroup 6 0x21fc1278165051a365c36489fd0366029c222822e851b282c0d483a30d4e21fc127816f02fe2cec5898117027a029c2228b051d71042624f823d16fe12f447a90050212099c33e86c9166a377c37c8d9684fb30a460986f9183d042624f8b7f097a23e442f88f711b221fc47a88e10da208f435b8a0b16262cd459d9017089a0e8c1c686590b860ebc0b2817d2a9617d43e0926d02120a3408b86f9102a09f2084cd970d9227f40d991430fba04246c443af91b221fc127824b076e0eec33b831706220eba3a0c08315c22edc3a0887b14151d0624f952d11ea404c4d087970fe2097c5058ef503c6225c17b834b055210fc20b400b8e82002c3f34269823a1e7413488a9224d219e28d9315203d0c263e78bbd05b242b418482c50419201e0d984648b8b46c416c4465887e2f221b8c37d087e54247eb4189a952449a041c49f04be12ec0a98ae1291e06244038371154211945df8083083a51bc1be80a70b8a20d6ac182668b8b20d408286e30b8920d624f94b88dc712dc24893a1068e54ea2e2cb890d4e584c1284083977e2bd424f825f097a23d48028bc504ca04640898705093e08f409e837d014e111473d8f291d92020c0ac802f1609119624f8b6b2a590dc625d910910ce127c25d8153097a23d447b900510fe2e645d9901716ae12dc5c48af5177e2f1408c811313fa04141be85c508ca0dac1b882bb0f3e04ec9f5859f138117161a3813d06fa029c3718bcc868f3b9435b879f0f4226d416c834702761714883883500c617e423883f88dc73b9425b86b706121b8c1b7846f08e60aec4ef83470276171488380630bf220c41fc4bcd893e08f473d8f291d92020c0b6817d160915be17b856e900f062425d815315c2523c4038c09083a127c60a81b32a5a23d48028bcc982b12448d982890732547c259849f0d6e476c4da8b41052215948ee82f52a5a23dc462831901861612604c49f181212f2607cbc504ca04140d98962981323d4802849f16f606cc5e6cbbf04c92dee24884b30d6e2acc21b91b323b60b3416589b516823f3a403c4bb02a62dec403841d0c361ca605382b706fa554c17882e90e520b6418482910e192f269cf8463014e0adc1be92cd05e20ba43948bbc900f2efc24f8ae1291e12f4403949e977f1b1c5df4807893e2dec570948f097a23d48028bc5020a2f242328806979306cc24f84bb02a62dec570948f097a23d48028bc5020a1adc4b14bc5a7aa099c5dfc6c91c412ef635b89b506120a424b1c2b706fa258c4da836e975f0df47b44b7b975e2dea5dbcc8328f632da5d7c42d16692dee570849f291e12f450588f5200a06245aa86c704ca10fc93e4b3b822604446cb4b13950651ec5894189893e2b84a47818916f654b412f8aa102ca127c47a88f7200a21fc59d824f04ca1a9c382819d17112dee25d818922120624570948f175e2dea5d9d507192d2ebe24f948f097a23d4802816511ee21fc59d8267020a219c12f8aa104962e960618b0a9733369c7b88dc2972304f4053837d160a3b22433cc4d10ce30a25bdc165093e097c5058b7b16fe06745508b890d4e52e41274b899bc215d47114b7fa33251ec9888b3496f7127c25e8b6b91ea2d5e8028b5196aa3dc45934189893e54b45a8818908ca2b840b2849f291e23d447b900510fe2cec1338105100d2d460c4849108ca118c25d8153093e282c59a9113085a127c5aa86c711ea401413281b304ce041447c885f09662d443ee8e3507462d5c21f925496af062c10880eb1f650e8e6cd947b1c3d062624f952d15c212ec0a98165093e523c47a88f7200a21fc59d826503660e8c0c48be11416093c3538c4b0fd7556c3aacb411405062625986b7033a062421c950523b61d543f589b51682173441583e7106215947f6461b885a307a1d1cae1291e12ec0a988f711f2217c47a9005093e059443f8b3b04ce09941d181b3020a13fc43f81650d6e523c5f081ab04963b94061861b105a4b5c1be8ea687472cd4505842d16aa0e8c5a84b559b3a51ec7104b51806e06cc301843f1efe41ec20b43a38d6e1f744da8b41105a1f0457c8601140210fc1d18f8496831e1c3c68290967719c4363824f19792b8605f849715c24e0c6ac4a578862295a570c49727062b8259cccf711ba3472593cd7928f6377a570c97f164e509423d8ae1017e0d466888dd9084a12f447a900506a24332593c49727062c9a1b1c47506c6106a59acd6b28f636fa594c7dd136a0c241488ee51c46198c9154b2792fe11ec57080bf1a22127c3878d912c3623d4a3390051c361fc470a86c9162f099c1328b03820a06cc3084ae1892e12ec9c181529417311ca3d8c128c371e1c148861186fa258a2b1c2f713924d4cab24555885641140fd44cf95c22c52229d38d15bd0a9e24f8c8b0c2232f205fcadd017e285c58a897f15c502fe25d856d02a602fc30d8add097607f4a37847b142e114c153849f192e133c65b42a788f6490c24f952d11ea401456f88f9111e1bb42cc8ddf1c3e06ec1534453893e36fc2678da6889b097c6bc8acf1bbd0c9e2268326854f193ca2f40bf8966186c25d856d02a602fc22987f1054e280c69b42a78ada285c2cc8dbf054e32da229c5551abe34dc6b2946708a6158ca478a8f1ac5155624f847b2a5a23d4802938d1b86388421886c913fa06cc15b8ab2817f) (q (ReplayFast.packedGroup 6 0x337468e8d171a36127417b85512ab64364082877d008a1db40b280c30e1d117e9218b548723318c9218cbc801700bc326842b005e2b8432684b307c6502ca4785d50bfa1b444d087f10f2e00dc54688f511ee4014809845f02e603f476e86470ce219dc06480d30e3228fc66e8d17093a0bdc78f855102360d2c1c8838f00151c6624f826507460ebc0d985c30716106c386c6350c3726fc84a445f9906117c63145d595c200bc2ea948f0c35193659a8cec8c372a3430d864d11ea23e40b980c32026223c3868cdd1a3a345c24e8551020a1c3e322890f029d1c363338b548cc3523c2ea864d9dba186e67692431b8517561538c628ae334443878d9088cb1c648fc43c58d6e10e418487552b350c2624884b70faa0c221c0c4f125f50dc625b828d08c61cec20d8b4105550a3625b8ee5177a1dbc85d423f9512495c34541cd89721b5420e8239038f402c14e893f21d6553a0a3d4190976442496088f52026238404185511b3a35e492d8d6a810738846ef925b1b7d01a62599013123e0d2c154957324e242b2017c0830976054c570948f047e12dc1c093672816318c51f8d17051a509467b944f2a5a23d447b891f118a01a40e18d1d0d8a1f944448d09294a346c353927b1da607340e380c9005d01a69b394252a5a23dca278cf719da0e344db83af1a3605940348d1d0cb217ca034cced289e33dca1287e500d222240d98d0901521e4433284f127d622f43e08146851b020c25d8153047e0e0414680830976054c11f838106e2124421c839906fa029c50193212b0a2ef21b8c23f15c2020c1c093671a3a12ec0a98c630d6e33b45388d1b06e204a4232857103aa15bc3c68b410cc20df421f82d90e190dc6041823f07024d9c676842d06e10aae9d887230baa1f4c3d0857c84fb1b543c3878d168214448a782d9102e46c211fc0830976054c570948f078a09f47ca8c63147e337424e82f705560e9c43d81a9289e33dc68b8d1b2b9a1e743538ed311ea0324809823f0aa2017c1a542ab81062b841e2948f0976054c13e8f9518c62134a0c80830976054c570948f0c9909f625d89d317c2304c5fa849d2a5a23d447b901304fa0e9c623879d0aa2041408d8115237230a4a37823f18961f5caa1859f187108fe24e952d11ea404c17b834b055a23ec43088f7118a21fc3538ed3049e034c0b783e9115a0a4c3bf878105560e5411f4293aaca0a4c3d6427d90fe08ec25d8c1f0c36405c62589b904fa112472743c5810612ec0a98ae1291e0f143a08885283222a48cd9149020a048c0d9952d05d623d447c9013123e217c49389818fae51d2493d419124e36746cb8d792076366a493c5511c42377c70f842721ca1f04a3a41898312320a454d4190d6e318c66e8d1d19ee513c17b87e52b9a23dc47c887f118a217c4448d09294a346c35390e5049e1f040b2959b0efa1114a5895649113190c76d48858d6e1244a47852d087251fc6318cdd1a3a346c17b86a70b7618ec4e488f710fe231448b824f04a20594061915f23661f0414485d32aca139c3be85870d3250ac8d347418106304c5fa849d13921d0447a47fb8f0e0c323a0d0130e82304a0a2c94102890f1604184bb02a62b84a4783c50ff62134a0c84bb221212f447a9013110a50648cd9149020a06cc44488979ad615446df4889a83222242a88d9d124e35e2444ce21124e377a3afc8f710fe23d480987e70aa21d7c6b54885a832193625d91090c9a12f2426c7fb010651fc66e8ae1291e0f1425d81531392193647b88fb10c221fc11d8cdd19da345c0c190170f3a346c061864d0efa160c27888018b3e3422326c7ad0b3e1d6c3268d088ff72b84a47808317ea304c24e861b097a23d48098741988e17663ce89e88adf160c2c284fd0ace00a21e2cbe11906318c645849d196e51fc8cd879d192e0414893841f1109060e43f95ab049619dc2ec4109aa862222041c0830976054c57081090306070e0e187870f1a25f42a487cf0e55070e35b959b276223043ea87a10b1500be1be80a7088a39e47648b91006200bc0168fc91e520c6417a83c48307523c2b7849f0976442425e88f511ee401443f81830f7e17d43f381c327d917d636886590b8617cc0b2824f0ce209940d987408be7170c35b85f50be626020e1c4bb2212127c25e88f5200a23dc43f87e70d920994089823d0ff637046f08b1d071a0ebc0be81c3027a0df405381c91d6d1fee24f84bd020a23dc43f86a7174a09423dfd10908922eba0c1c49f097615bc88484bd11ea40143688be1192e32dc64586c904ca099c0d981050226060c65d86590b861d068a187e912fa0c4e3e9884c8307070c1c68a09093e12f447c885f11f6218447b88d911ea2384368813d0f923bb49368b19030607241be80a71d96051c51e8e2b0ff61e5c18987ac8adf1adc4d087f10f3e1e842b78399041a0f9c3df878d12f915be2b7849f2a5a23dc43f88f5200a1d0413386c9188e3bd43f347418ade127ca9688f710fe23d480281050e82078c27f47e79b7e405c70f474193421e843cf87f1219e1b4460f8c47202e1b2462582650b8604ec0d98a3b0c6a46c484a880112f915be5f0828d83c61192084c0830976054c570948f0e822edc24f81092a5a23d480282670d92377c2b78d96821304241468427164d0a3650581a907461a9c24f952d11ee) (ReplayFast.packedGroup 6 0xb8c16b8ec482f308ec381824f0426034c207867710d623b41c98314828f12ec0fe946f283228246418189196e041408a811b209606cc2cf8ca9028e32ec0b5c7d72a85051e3278217043205e40b58a7280835064a4784bb03fa1adca3784bd11f2217c44788f7118a23d447084911c8a06d4020914880a71adc3eb81a509fa4152020c4bb03fa51bc2488e450972090c0fe93fd002206cca0c89a3047612f447c885f111e23ec43088f7118a23d4470901309220e9c35b81472ab61f5c3be8787061a11d4511838b00a601dc0208d9d1bc6388417b879d224e0fd447687ad0fea16347494041a83219144f082171af22adc6ef817102ce0bdc3ce9127052604540204147a83237846cd81471c4506d6a0c8c83192e32f40a3c2f702d227ec041c7c12b35015608c86b701ae5064005802f03fa2b84a4784bb28de12f447a9013036a01540a38105112e020c8a44147a83212f447b887f2a3623e442f888f0d6e12e436a8243209606cc0418dc1215215942b38277013a13f40a3821702ca552c8358db10f8239c20a3c5c303fa18dc32a8f6312d636c2041c1b3283212f447b887f2a3608ec47c888f048605cc55183af042618dc32a838d00fa37446f084f10c52155a02ac23b283212ec0fe946f097a23dc09e80551bc60e446e14055a83212ec0fe946f097a23d48098055036607048258d791bbe04142a84055a83212ec0fe946f097a23d4470808311f2223c32281471546085c10c8055153a35ac6d3817102ce04543f28315111243f20dac0d728322b84a4784bb005e07f4a3784bd11ea404c00594a70311046600586d501ae5064121802f15c2523c05f8cb11bb2364411d842505ee0dcc39a88f511ee23e480988e110fe231444781192a36412c70c86b32ab6436437981691c36170c34d91550ee24f9c3ca861f263505a646e89e102ca0e2c02240d780164d9c00586d5017e2b8401783510d6e12c4121948f01ae12441cc91a728561a6c0a2914903de07942e6955b1dca1e1c5a0808127ce05a43a88ed5098905a624886b70daa090c8d3942b0d3645240f781e50b9a556c258877d0fae0e6447b88c5086e423a06bc13d0862035c0b4849d150635ac32381731dba13146cd80c901a623e44dc888f1b2e0a9c6ce4169886212f40b491b9137204143af4169886212f447c888f11ea247c80988f704760f8c0b48a9d1ad6370c6df82f70c8a1b143ce8551022a0d2c082811b209606cc10b817102ce0c541c288bb22a2181c34185c1072e215a0b4c431097a23dc43f88f9111e23d4489901304760f8c0b9861d075e0324069845d04fe0e3c0b48d9d1c4229442a88105209606cc0f58aa3042618dc9bd807d070105a61d486770ce219d411d81690c8a2a8a0bbc4cd027505a60d981bf20960c5408288bb02d2365c32281b50fba180c2ed4169a24e0d243cd82b481af10c409e8a091906322c24e82f70e6a23d447b88f920262314447885f196e06243ce8115020a046c1a591b9209632f40d98645042e08640bb8169062a0fa4435887301ae0c641da8e710e010d46a478cb106a2364409591b91c36090c82581b30862191c32284c51c3223dc47c86b3118a223c42f8aa3042e16446dc81652b3612441cc91a721b20bd4022435199621274218864712ae386447a88f711f226e480988c5111e386c3228119209606cc55182171b7205941cc955b14d6436208cc1050aa23852005c02f15c202fc005811906a10e460b9838d075d0d460fe948f07220d440e1870503ee0df47994351a84a0d421c8c1fd09761efa1b9ccb11b720dcc6ec817303f60e341c84119801600bc57080bf291e046422f84ef18c6191c3f58d1a89df070c35b849f2a5a2efc24f849111ea4014607445f9a22519c70d87f1140504660fe813d086204646318a3f19da345c3238d1b08be347436889a10fe2170c3cf87a11476200222fc4c511f2223c76e80d3019205cc153c6451546086c0df81b907d221a42cf8086836b131447c885f15d623da08cd48f08be10c40fe849f054e12f408c88f511ee1b444d087f1200a21fc3cf87a12a3606d46df8dc10d92170c1338265147604140d99307212a0dc20dac49f097a23d480283a90ce22c5a08cd48f08be2efc153849f03fa12f433088f511ee23e406480d3200a21fc42f938d04ce0994a8d8e2114a22c9408c81b3036a0fa4481913b020a370c30886b716822ca4417883127621cec28884030e2613ec2778f7c854f523c6458cb7054e10ac36487f10b422c0c4fe445f895e502c6588d111b7205cc24f842b03f60ea447a88f70ce21a9c80283af04ca38649c6838b0366386c36890cf13421fc42e189a5137e576a005c02f03fa2b8425d948f0016506422f946f097a23d447b901310fe17546318cdd2a36346caad877d0eda030c68b8551020a053c2cf80ab1a111c3e3368f388bab506425d81fd28de12f447b88c510fe23d48028bb70baa1134aad90d903764334338867d0d92093c6cb816504c219361c58a6a88bf5064a05864d08be318c66e8cf7075219dc37c445fa83207ec47a9005176e0ea433890cd164d0e461d788f6801700bc570948f017e12cc005839907221b444d087f1028a15c422f85d518c6191c68d45d5976e191c1d1445f8922556c77289bb05410e462188a8d11f2223c47b88c511ea404c1c8864708be)))) (q (q (ReplayFast.packedGroup 6 0x26dc6fe8dfb021319642e183130da2162c4be87e90f9a04220a3c1fd02a610fc39440cb810e4824065411b81560542065c00b02363612043c00b010e032c6a58ccf18064a5442484ad18e643646b18175028e350425181bb1c4a359436888410fba10a4a0f41479092124446140cb810e032c0a39295109243640aa8bf518c6346c52681751132223c59c86d10bce05a20aac087028e4a540aa86d10bce06241bf85fa8313133c2b84155810e032c0a381551092436494a877924422d4456b83a282f319143314155909243641e68c2918961adc2df8930828f032c043800b1866340c6e684a30376051c6c281551be21adc0e1946f1bee2efc2298dfd114a191471287e5242e248c56a8dfb02ca18342dc87d70a1617e42788de882ab002c29941478016046c68140cb810e124454380870016340c0658df728f6361408cc6b7140610dc5a083092b35032e0058114810f002c04386b70196352c6678c031a6e41b42f385d118e61af43e08a8b1a8206d486640cb810e1adc00580cb023236b46768c1f1b4e16fc2e88dc317321f04452885f13f5046635b811920da16fc2e887c1028e2fd46318cf702e601344488b38828f1adc2e887c10bce1af42df906d02aa05e40e681470311073656f8de3036b228c46c804c8313377cb0b8e2082f33134b0b8c2882ab325c5f08cbd0fca055208ccc331a06373421081bb0232328c0b98449279a138208cc38d1866108423f84972c1605946fb86c9219a0554ae488a311b21fdc1dd40cb8016032c5458dac8197021c00581191516092423f8c331a06046c6c28df7085e051c6fe86d113421fc43cf87a102f2032c0d995d31bf6170c51d859f1bd1032e3f886d1186610bc25982b708360e2c23180cb051a37ea0a3c6c9085e05cc0de86450412085c339888b200a247c91b858d0c0d046ea3d8df682332a2c005814708fe021c6198ca30482125c077960b1bee51ec3648d85023226843cf87a102f2046c2178165036607c4728821708aa222c446900511b2098c1dd81050f9255441058dfa82f319543278de90ad237ea08dc7f1134212cc1b183a1073e25f43c68ee52156160a08cc42f092e582c0b280ef0d6e37f40de8645042e222c8029237020a258c1be920302a1021e00583cd010e352c6ac8ccf1a6e10042678c7321160dfc35484d32342107444a9005219a3504ad38d65037a19141044087879a002c08c81670236045442484ad02d205e404384211bb1021e24181791c2a376436484a3219a021c45141798d52166454c8ddf0da2128c0dd92cb0e2105a65718d1082cf2c446dc411b80162a2c08a4119879a002c0a38167023604646518cb1192e212425684cf196e1b240aa87dd107e21043cf868725664d342e841679b5a100464541479a061004631411b8016046c08c8ca306fe122c82c41198016046208dcbb702334a5408ac5331be102fe23d8f7511ea23dc47c88e111b2223c05f40d789360892017c2ab0e461e1c3c687cd05b215f2005c02f26ce002a05fc04d1202020e3fb8aa28017002c041802f017e35645708c73291e333c6a0849b0bbe422cae68d65044a23d447b81c31806401443f8d370bea4462041c02f017e002c6ac8ae118e6523c04186b7025646e46b285251806412c0d981eb03ca10c432280eb2ba6358c13e856e8107002c667802f017e3564570948f010634dc1e281c31806519c6b24083801602fc6ac802f199e422c24f8ae118e6523c21684c113fa23d447b81b3200a21fc1339017020a358c0418c0328ce359436887f10b861c341b8408380162b8405f8d59005e523c667842d2116201c4fe402f8016020c6a08d29093a2b8463980bf1ab2523c0178c03084a12f447a88f72026238448f887f11b2546c6b181151a6e1f5c06b8c031a8235940e087e513c219146af845d0f3a1b141a7858d0c19045624e838d009a27843e08d6501af550c6a8859f1abd00be041802f28b212e436a800b1a8234a424e80bf1ab22b84a478f9523364524a818d651abe041409181b303a61e7417580eb01361f9406b8d370332073446640d79aca1f9420f890111ca23e44ab402f8016020c570948f199e35046948427005d020e00580bf1ab22b84694849d0d6e31cca4780831806035c69b8491086212fc32388f51ac64014aad8d5f2196167c6678d51278e13c4a1591bf0b01035e24e8a65085605cc1d481fb0d4e23d447b88fb11f2358c802901310fe2184447824b0186538466789b91aca357c322859f0f3a2a8c10d8d51036606fc0dc802d09e2412c2c181050efa0d3c17f834d08ba0bf499f83ef0aa9020e694849d291e51fc66782df098500be5678d5e8017002c9b3802e808327ec0208082810f08ec1c840558aca04ea020c49b13c211740b4402f8232002c25c86d501ae506401781fd15c2523c25d813d00aa51bc25e88f511f2404c4478041028e268c0438491048604140918127022a556c854942b0af2014c51141159b36154470f4087897607f435b946f074e12e436a8243209607b40f380eb010e42a42b3805304ed021e82581ed03ce03ac0d99419134617f425e88f9111e23ec43088f7118a21fc47a9013048604f46f08d9b1c3e2c7417b879d0aa2167c1a58115023638341568629015605440bc817102ce0c541c2886b121a22d4043851305263aa476683170f56) (q (ReplayFast.packedGroup 6 0x4af46518df70f3a413c3e091091b5a05fc2408d03023a058c429833b05ea0a2493688d720260d3a029c00b0f2603c4afd800b092a1e4c078886d020e21246c2947f1a0612946fb811d209e09fc5df8dfd09664af46518dad02c6214c19d846f060a0a24399829100a637ec0f5813a80a712045448053122a1074802941083d710fc15f918e82c70e0c005415380160f0c0a941138226084c0f5816300161e4c07895fb02ff45240e986d5001612e4a818f95092a1e4c078886d0d6e413c12191f3293a05fc0b492fc82ff1e8c542416382c611f4005810709761b5482787c1092a1e4c078886d0d6e311c6098c2928de255c47b88f911b2217c2cf8c392396161439884f309e21a542b385651896439458d8c4d183e1e2c11186350a2a23020b1c00b092a1e4c078886d2832413c3e0922d29062f8464b8cb719061e747ca8cbd23361f941368105101a07c44aa89572026573a0a0c2eb0d121a1c139827108d2049c477834502c5044e10981eb00161254078879310da041c82787c10d6e089423e811317ea33dca278d1719ba146c47c885f0b3e34248e585850e6213cc27885671a36439468e865f0f161bbc9744113844a002c24a80f10f2621b4141847d00161254078879310da15b4a12830f027a05046cb8a831af228bc36484270a4e2be44fe88f511ee06cc802887f04ce044c1498d9b0d4e5624127817f01b3000406c42938da20a320a0c00b01e21e4cafd847d001612ec24a80f10f2621b482787c1284a0a4c88486d1089a4cb456788f511ee36fc802887f11b20e340a082650fce06cc146c33322850896005849501e21e4c4368225257a318a112c00b0f2603c424a9383290632dc641811d0f3a0892109c21303d6002c3c980f1245a12eca3f82a517c2304c23e828d12ae57ec7e8428d801651fc1528c13093a1adc3c980f10daa0514623904f0962090c47a90130b3e30e48e585850e6213c427985670aca1f6c8be832f05220e6417a8ae68427084c005828d03d6413c00582a504fe0a0c5fa427f934221ec77a827e851b084c14681ea854f13c48e5428d80160a9482787c10f2611f41468d1d19ba345c24e84c311ee245c2cf8d092396139c2788d1b0c7616ec87b428d80160a9482787c10f2603c415395fb1b3a2efc24f80f108fa35ac2168a8d13fa23d447c900510be2f1430081050ec20a346c442a78016413c3e0879301e257ec149c2930543432c08e88a7200a234447a879d2ba10a4e5df80f108fa38846df842d161227f42d088f9020a217c30087611c120a361c1811a8507127c23e8c47182651a4865427fa5fa479c3d14213801612540f580f10f264e0c6318cb7054a320c3ce811d044a10b4109426d801603c431b86430c7632a465d826384b6443a112cc63093e002c0f8895708f2084eafd8c8a83e3002c24a88f520260d3c17a89d083df48b400541eb8976054a0e6c1252605062e1cf818b2489051e0e08146836b53c47b7416981d615ba0afc4412551053e3278620810f029c80e405383021f241de8a888097029c0a7400b8096002c50c8d4a80972864005804b010e014c96a8ca3090608ec0fe81530922090c7ca86d509724d9ca3f919b1c8a37dc6fe8d851b9a04143ce87e505ee128401b8ff7105e4fc4733918708e9014e0058c330096021c4bf86d50972328c241936723364524a818d85024606cc17b93231be2057ca3781691496079c1118dfb01d6014a0c4c82f2b260b620b4cd851b9a1284a37897f194608ec25c8c330922090c6fe8df70c8a070436295d31bf6556c3c38169071626720b4c7e5038219144f088e311ce215c49286830c11057e35b84b90daa124412193c7285645240a2869b03de0794065c5cd2ab63b943c38b4101024f9c3a882a08097021c02580cb0297057c8cd40cb810e012c0058dad26ce002c23f80871b0a0bdc0fe8153257a328c11d8d851f2a466ca3f83671bee37f40828dcd0f3a0e343f284a1006e474c4178e66809728640058c331b5a10bc043804b0892032c09582832372328c6fe8a710c8a37ec08a814b1bed032e025800b1b5a11fc6c280cb001630cc6d68087257a328c35b8449096210bc12186d523364524a8181b3080a0fec0f28a4b229e4f9c0758dfb06ca11d440f856e82971b140b9904b036607ac0f28217041203ac4458673123e181c284850b1bd202ac278855905c6046a025c08726ce012a0a3c1730c8a23743f286c504da1f2c445404b801630cc6d680871b0a032c95e8ca302e608ec17b842f08fe012c6e6838d094226dc44e83af1bf60eec44688cf0f8223746fe95431bee37a42a88655020a227a025c08709721b540058c331b5a4af465181730d6e3614217919b22923da478c950325fe07940d785891bee05140a581ab00961e742b78f870f1a46a44dd82ee8197021c0058df1264625fc65140878196002c6a580872ace032c69b80870016352c66781470d6e4aa421e8d412c2e16fc6b2414781962b746ac40cb8196051c043800b2ace340a065c147010e032c0fe900102a6002c1be8445200212441e284b7038637346fe8e251bf61f5c0ce83e127421b8c2378471024a04a451141558d4e0e648d983d902ca1f042bb4147810e002c0a38d03091633b422383871ed241642118cf6828f021c065929103fa002c0a98dad257a328c0a38dcd2c2e) (ReplayFast.packedGroup 6 0x15842738a44813f160c85784fb12f5024e03a8ece81230d94a2d40758a6a14fc2a08ed080a701dc0fa400f813e024c014400b8016003c2f0800b001e03c43c995fb0016003c82780f10f26058c19d873310a60c0c18280750daa12e424a886d00a607f47e88091027624fc14c87750f8645240f2844928b20bc4055866d26f63f2a048d2fd0fb60f243d993e680eb002c00780f10f2657ec02981fd1fa2002c1c190490016003c078879307060cec14d885306060c14235846f092a413c436829100ea04ec15f918f08360b749af814c80eb1f6c92f8144807b05248cd400f801e0244005803d00e90246005805303fa003c03a8aa909721b541c18297092a466c8a49503012257ec9c283390b1207cc4ea83df10322b02048d19b02461b541c182970f121e3c40b881d0ad62b0472588ef15a6152404e85450e8a4f9a03ac0750786002a03ac00f02ce024402981fd00160de41808495096e01d4a3781f70e0a037471d83bf282a151a06ec1f70a790246005800f02ce0244916805303fa51bc1c181350226037209ad50b07060a5c24a882b104e4e149c886870d1a1f3ca4e884310821d34040411380a6002c0078167012248b486c950b0f1207c409a87cf041a044c8dd89bb235206d2089c1fd03ee1de40f58b891bf502460b3805303fa51bc0058383001e07bc04880dd852e12546818c631a2233dca1289f313460ecc47b8d1b018621fc3eb90471dae11bca75409180160e0c007829700a607f424a81130d661f5caad80dd07be11a4237839d0736411c2a28b0103e60b0404882ed127e1d8c347866d0a0503760058383001e044caad8e470fae014c0fe81ef02ce51bc14b8165034a06440df83c1040e037419681f30b26024441c88371066441c2a282c105da1d243b18147260e084c00a888d2a0221fc6c28d911dae320a0a3c1fd28de051a103c00f02ca002c1c18e470d66014c82389d504d6051a0dfd55b0fae0e0c366895d03e60e7404885450582498a089c05303fa07bc0b3946f00160e0c0078297092a081c40b95170f9e1f54afd93910672030c0748473022628dc0dd81bf079e08bc0da893f0ec61b4433794f1158908be160893912ea1a3c368956e840f014c0fe81ef02ce51bc0058383001e0a5c0f895fb2436030c4a594d102273734a128112836b002c1c1800f052e014c0fe82ed015619bc0da41f180160e0c007829702ce014c0fe84950f121e3c09a81f103ee252c36885490e560f7c2a284690736101c49f94ff05d907c602981fd03e219ac0f58f390c8a388a0f8cf3d00161e3c3c4800f00a607f42a4872b006e15143fb87f51e723cec3b1866e83d707f43358f390c7a198a0dfc4950d9e252c79a413582ce014c0dd813482f31a3434989ff26a1059e00784b30016058c0b38473154d059e0058e47040d051e0f58a57242e12946c2411f8d763e4c1f383cf0fde0b1c8c740ed802244aa042c1fd02f1003e00583c3001e02146f881ef19461aa402981fd1fa236b40768dcd071a07bc651800b06f20c040298495096e37dc8d08e5d028e22541448dfd27a20cdc4c88d02810b003c0f780ed00a607f47e8808502ce003c25b800b06f20c0408f812b20960dac0d982a91459047e1c6849b001e12dc02981fd1fa2002c1bc830103f607c49e888f4810b002c1bc830100a607f424a8da7192e37643548af108aa509472e824302560234144808513220cda076c2a50015003e076800f1b0a37c40f780530016373465186a903fa11246d68ca302e612041c684a1084207f424a824f136e225444c8dfb11c2236c35989e1009a37f43e085c3105a1e243c78549023e13d40d98f630c6e082208fcd030376393c130400f81da003c0298da7084a07f40058449037d017e02f8877023d06fe1c18f68826b37642cc8dde801f03b40f78053283206fc09a81f104661acc12181fd0892002c13685c31f3a27540078173162a32c2007c2430972002c2c9838b133e1b54029842b08f207f424a85550f8220b43a39149001e44ac117426d88f2014c215895711ea50648a488e100a607f4008912b045e05cc64b8ac9197908be117800a8467014c21581fd0892002c0d58961045f0e0c794413580a610ac0f78134844b1e3c3e98f928427170c4cb82750c6907c66888af118c506fe1098d9081db045402981fd1fa203b40f781f115fe32c470a8db91b2234443ce8173093a3b7426280fd0c8e23d447c86750ce238648098913111e26e470d86451546086c0d981bf037200b482581050b2a0d3c17f850d0c060bf41f78a0083e3014c0f781f1190635ac35480fc83e32c4424e805315e207bc58a40ed80a607f47e8811500a603b409ac49f03e204d4109cc8315e235aa09acb11093e097c23c8acf15e232da076c053001603b412b816514ae07ac35d8241093e1b4486789a10fe207c409a85c326261e8c3a789a50c5606cc31b86571ca21b242d58e0883e3097c70a8db91b2211e4567413591e2059452b81eb0d76090424f81fd0da2433c4d087f1104a1e8c0d692fd001e3e4c3a385b903e235ac6cd81fb0d4a23cc09a41f19622097c23c8537159e387a0f5ce210b32386a0bfc46b08de10fc2084153846608bc05486688227325c1d98dd880a7054c089800b01e21e4c0838849186657ec00584950f2603c44368107109236140298dcd0942))) (q (ReplayFast.packedGroup 6 0xc562d18df284e734e432492ee8197120c52695d310fe06cc49a82730d7a2812020c0410196039e2d18d68819701040738f9528fe25fc06583038b46321a065c49d0b46032a073c5a301ce01044bf8c8681cf127402080e700ca1bec60e81038d7e0a0a073c0410b4611f4351849d01ce306c5568dbc81cf01042d1849d183636846dd85b31dd2262c6d740cb9b7a369435f863f008b109c4fb400789fa13ec00340418206010402280cb0606039c184cc7b0b2e31f2181c0cb008a03144bf8bd281970114351847d01960a6c25c86d51f2a466ca81812303320c0c49a893d10fe23fc1288527018635c406a89991a410c0eaa382f59b1e165c6ca40cb8492090c03280c505be30446059395126a24f443f88ff078e149c2468c0509722a02022c02105fe032c25c86d523364524a81812303a603ac0cc899901960a6ca2c919b02464524175809b130200ac36a84b92a0606640d98f9508fa1a8c0fe813d008a0bd44998935127a247c43f88ff04a23fd42938d771ae629bc6908d750dce03240b7850f11962c1475a40cb8042032c17fc5a318f9032e351847d01960b7c17a8935127a21fc47f82511fea149c061816506060bfc3c982970f5e4eea17fc6b709221b5412182ff028a469c8a4942b03ca53f2181c4910fae2abc17fd39318090b7e329863f1821032e13b814105fa1924065887f1fea546c16f8c050d82126c2c742fd8b46364a17ac6a30db64e543608d9485bf4d3c60640cb8d4623dc49a8aab019507b6aa5883a819730344f98d728083040c02080e703da032c10342b58b4631b2103c5a30b5a32aa065c0410daa12e4a81919b024606648a481d31642032a0f6c04101ce07b48a481d30daa12e4a8180eb2336048c0cc82eb28fe51641034293893a32d464a829318e10a6631f86510552529465342078136168c2d98ca5088a071c31341ed808245240e986d50972540c075919b024606644cc80cb88fa1a8c11d804122921b5425c95032336048c175809b03320414a3f8f95093a011486384c30cfa1afc36088f511f235746ee901310be0bdc8938427069223b43d483ed101d011631b927e8083032c02080c512fe16b45ec40418196008402282c70082079e2d18bda8083008421880410f26413caad87c1098a09d447b91cb0d3e245c273921d117d010621884911c8a1adc01086d50486131447c888f0082469c0a29149285606cc0f2869b042e17340b28ab0808310c426288f910be223c47b88c511ea23842d18cb51922010463640458042032c24e827712ce01145ea8bdb17a2109c39a88f520261762022c0cb056a00844b382770922391435b84b9093a090c218820711ea23dc47c88fd118a223c48d814104ea298c33e867f0d8231b423d82f711da0e2c23a9149285606cc0f381ed042e03ac0b280450b0909d62d18cb28283124436a84b904861f5caad8ee521520a64aa182750f0e159c0d283d10a920502163c6530c7e2f7a065c0cb018a019416382ab0d7e08c2163c0c500ca18fc118c5ad187d032e24e82c705be032c3c9955b05561afc36082311b423872155c49d0b1d032e16384911c8a1adc36a84b904860aac8d38145229250ac0f280cb0d350aae16f847d047612742c7867d0d7e1b0411882ab1aba368426082f71c3a3ba447a88f711da556c0b288c50c990b7e2d191b4858f124472286b708fa1a8c11d86d509721274121827712ce0b1c2c7867d0d820aac76984c1018623d447b887f118a3fd40b2829905be0bdc476838b08ea011490942df97fe36846ad42998d6e0a62163c27708fa1a8c12486530ca2081c47b887f04a2030c2d182c18c6e1ffc61a87d70e110ad612a86370ca6192413a8bdc855712ec2188434855318fc3248cb885374bdc21c81db08a2208a14cc7d72ab6170c1fc906a84631afc1184277886e1a0213ac6d5048642a42b385650b861f642a489bd132e3bcc0d28002836b06d447e422386063eca0a0c277044618d42e588ee81cf40a495080e701b6050202fc34b069e09ec02f4103820607ae2db85a31709040e0f5849d02062e54360897f169609d45b78a07050718fc2c74275972a1b0424e91471dd2163c5c981650c7e192449d853b2a962e5a081c1eb020625fc13a410388fa040cb018a0711fa18fc48d939484eb169464341eb8b6e07ac13a81eb09760e24141429388f60ec2141d2d50922127414182710cfa19fc35f86c10a762d4c5bb81dd10f6466c23e8ee905ee532c4e48ba1020a05945dd88f511ee391480988ed118a0d3c1a4838b008a1e9c1f58f468507192413681a9045f168c5e141eb83d612ec1c48491048608bc7b784b90daa2a6c8a4919b28024f1c05e93fd228a1adc032422f90b24674117806484eb01ac96a849d04da01ac29d86bf2b661b6c49e88ff0486163c262842709722a9c5a64271ab66163c863847b168d09b631f853a83d701ac12181ea84c3529414242338b4a32ca117c491048612e436a91491536466ca0093c7017a42a49fe4207939213142188a4e83e7077436986592286147439e41f18d3e22fa0f7c6d70f6219b47d841eb89721b540dfca97229106d648d897882071a8c7fd810283230bdc4ee41038b4a34c2048c2430972040c8a7919b012245220b3c38d09423c7c8b14163894a48ea0a4d01f11d243920a3c6b112d1044e0ea83aa81bb) (q (ReplayFast.packedGroup 6 0x17e01e805f05cd08c60b2895a80bf00f407381eb03e20b7c02f85a30b5a342a02fc967046204f40d4805f0c920bd62d18d1280bf06a4248887b093a0bd447a88f711f223f4809887f118a217c48d85a31a2631746648cf30d3e2b2c11d847d1dd2562417b84270cfa059401a816f019223b402f838b0f4e1ea4ab2872110210bd64e494e909890b7e01e820c84630194106823102d60b762d185b31a0908c62d18c5d1a26191c5f741f183e20b74010939b046107c616f82f525aa0c240f88231818a08c20f8d2d5157a1b0c2d181f086171a7c56590c7127a11ec47f85ea83e331140f88e1c8613171c6a442f5891e4b54032960b05ea019437684a50d86168c3ff830911ea23f4802891b04ca2b2c0d98c430d3a4e5c6ed4309aa5a13142188bfe85eb1bb4a6f86ed0d860bd44998acb06290bd603284a50d8640148658265185a06cc0dd869d1b8d0b7e16f82e78b46345216ed39b05b90b7e96a82dd80420192106c5a319f907b624e952d098a10c45f141eb807a039c0f581ed0a7601ac0d485b70c3208345bc8239a8f62f0a106c4a50d3e1924450811d0d8601ac863847b16ed07b601e815483d714ec54981eb041a07b425286c300d616dc2d1885904e22eaa106c16b050907b60f685b716d107b62db8b4516c6191c59641eba42a07ac2db822e83d7055425286c30a762a4c35b93af242a1a7c2db85a310b2553456581b312661a748028b3d17564e5c5d041558b6e1bc20a6c6b30b7d039e0738001829a559c00040dd833208e2065c485109212b40bc84a70732110c2698a312ae61fbc15e82cb23660f640cc804586160832000c14d008a000431f86510c92361c6cc94a505e9010631f8d82800300f40a6804501ba053406586c30002055402092d513d61b6c49a887f06123fd41969588836b04fc8ed415592ce010624f92d50d8601040aa86c325aa127c020852d0b1e0d340da8c7e82ab07ac47a88fd200a246c7b8939518e901062c78c808003053406592d51b0631dc9ca8933126a401443f88c5122e3dc46b684390a5a36042dd800100821bfc0834001829a35b42968d81087231dc3518a75092207f46918041090656ac1278155018600d406481650512457c3e085d309ce1adc361823d0002115c22d831b063246da000c165265e55340d9800116f623ac21940cb829a032c0f692d505ba07fc2d68b8283db127c36181ed0b1e0b762db8b4883db471c0a641cf83962b5209ac43907321244120819504ae469c1eb82e7016e0ca206eccd319b6124435f863f03da4b54628823b0d4611f49ca8935127a21fc462891711fe3fd4ac482df02ca030c668915f1332111429687c1197e46cc66c952d142e0a242dd845708b6335418d85d3236e1adc06e4045829a00f402282dc814f111405384ab07061ef493181cf026a1f3c4d44045808a0532196c16501862662022c0450352168c410404590f61b0c96a85a31afe35cc63e849f008907ae0f5852706990b7e29392d518a10b7666981a919b2192443d8cd10936109c96a82dd18a105360a680e685bb275c4fb41ed8b6e2d720f5c3371ad905360af803d03d6053406285ad181505364b38491029a0cb43eb8abd06760b745f28bd30d86127c774858f02ca07b416f433b99a6301c6918c770d86194c35184832b761b6c6b68935073221fc53d9374867311ec34f912c829b0cb43eb955b0f0e391c55e814d06920b761a2820105fd05362488cd3180e348c63b86c30ca61a8c24186db2b7624d46b6887f0732469c12791ab27e205940a683df05ba1c5a196c33b06960cb41a282fd0d862b2c49e88ff067208041a6434b99a6301c6c0834b0d8627121a6d61b18c90d2e6038d231b02293463b433b8922582c14d834505fa0cec1a4c5a318190cee34f849f0d86281489b893d069223fc19d4349926624f480288ff1cd23fcc19b81b30d390d162d18cd68677586c6934339ac362fda19bd61b1a410cb632983fe851f0a5c187856d12b21e4c3358fa91ea61c6c14788b111be1e143b4876b118229f47d5874f03ee20bc1e98f9a8537168c6bf40cb8b6e2e02020c5ad1af900f6020803d01960cb414d884906cd0a6e6d585991b51032e065829b065a01944248acc865b21e414d43198ac2291214dc03d008209de2d18daa819700f402080cb04ee16dc2438b8e84ef0c64065c6d5007a01040658b33171e179c06240cb807a032c062803d0daa01042f389828197169460d403d819600f413b41c7801a467c9f3403d888a0a6c25c919b28b2452409182eb0daa540c0cc809b0472507401e81c684ef12e419694ef04ed0cce246843924d10cb60658319829609de02085c884ab16dc5a741bf975a05162d28df2819712e402081bf135a050406589670189032e06584b9135a05062d18c2c8197032c062919b0246452436a84b90486051424881412ab61fec8d34145819603148cd812322921b5425c824309221adc0a08399028a079456c94fc82831adc248950304860044725942b1445032ea76827700ca09540a084b929be27bc2d18d451b8e032c6f9422d8d2a08b2065c429019507e614f87d0837f07e436a84b9048626bc03581be845b1ac411685f8862f2a7c3bb84a683f3010436a84b90486466c8a49503153650047518317017a0e2424891a703f2019485486b729be45c218bc06b1529) (ReplayFast.packedGroup 6 0x159c1b690d085730bc40fa82b9010200a4183941485a70e9c0e1801685a3550c1e7954a859706f40aa42bf874e005c16886d702c20b2c1d3801706860dec35b81c3023219ac0fb8f3905a64ebc15f82b91ec20b7c7c083e50b6e2e7421890e085bf0e9c16b82e305c20f3c7a98fa71d763eb438f8e6085a714ec102893d11fe16dc870939308b10b460e1953085970e9c00b86d70386074215fc6b9204a106215dc6a30d422f62051c491014611d2148cf1b12690a3e062806505be05ac5ef8a1718010a0e79e88031e7508b64e38b2e842b120c351824e82c30e9c00b919b0256058430941b58ec61d9404040a389220cac0514161836a17f41d38017096a090c24881610232466c096812f06aa288c0089148840b25e49ca827482c345241d380170dae046436a81b50bfa12d400893fd23360acc00a81d10d621f5c116816083eb0aec3b182f0800f170c12186b11f3a159400341ed874e12a400b41c186f20c04246933a80ef01dc0e341b5836a0e9c9b38016836b14ec1d38017038601920d7c5fd2a6219cc35081cf1845064639b8b3081573dc40e590051266551c33986d915a9005e0af85fd066e005a02dc485136500b625684850d6e21240bc92b3062e2d0441f402197d63dc46104017807a039c0af8017004200b40a0804500b6256431f849d0d7e163c5ec86a10b5e55345958b1f13f1016e2d1849d0d7e17f4a98858f17b501162d18bee805b485401681411ffa168c25282410bfa54c40228c3d0d4216bcaa68b3f039629b461240458bfa54c42d184a5091a1a7c4bc954d127a06cc0e588ff098a10746128399096652740da402da42a2fac5f8824112f224f447f84c5084e2ad45f44021802e057c2fe803d0dae1904062828f020d005e01e80210922057c2fe80e7005a01141cc84b3002e0e2409e8437032210dc25983990bfa1b5ca98866b1cb2469c02d83fd21ae547c8d982db0596104c14887770ee653ea02dc4371f023ce455982cb05a20b4c7a98ebb1f4e00c42328204802f005c022c5fd03ee01141c481c100b618fc25286bf01560994aa690050d4623d45e889c917ad02ae35f81ae80b7173c09e84a50d7e17f436b80c5131e19040de938d0ada19cc79c88a50cda248c29184f10156181c79b8ead00b613420e0c5fd03ee1b5c35f95310cd63ce40de81af839627e41558c20808b17f40fb84a50d7e011479981cb13f20a0c6104045837a3cca016c03d004212440af85fd01ce00b41cc84b3002e0e2421b804503231accaad87d707c24dd41ec82cb2ae6104c0d789b5168238dc19591a6808b1afc2fe9531046a0d2436d8935127a21fc47f81ed198a33fc5268c56802f12cc1cc84910bfa1b5c0e88e470d66556c8d3877327e20c3477d8017003e07d442d89b5168225c4201832a805b039c01e86d702be17f40fb8045027a06440628641005a15b479c8f330cd619b42e787d70a4613c40558f3d1e6e3ab438e802516463cbc1658f3083231afc5f58bcf093a0a0a022c5fd03ee1b5c1c481d11e66556c3be802d17c62cb40c88bce805b1afc32081c108b20aac62a4021807a057c2fe833f01ce0d2c2528241092200b490a95310042469c21b80452ae6463c0d987dd207a5532022c4370732124416582bd057e0f641eb8045068100862fe92152a62129401080c5042a0d4433981ce86a31afc36d954d127a072c47f8c21069b586c5fd402d807a057c2fe80e706961b5c0168a8f03a100b601e815f0bfa0cfc24880e703ee00b40628919042b16b4611402d8bfa07dc36b92152c1603bca98866b02ca00b47a281cb1842309c19c8bfa805b04f425286bf131e06f49c686731db2229485e888f12460854303802d0a5e1cfc2d190f086971afc2fe833f069654c41a4802101890d2e55e955b27ca03143be80c317d61db45f1434997d62f8c5f8849d0c090cfe36b8389242a074219bc849066d0cee638947b19690cde86c860e865b19446a743298b461ffa0afc15f00bd0b7e0628c3e859341e416442c78c92194470042c1a19637ca126d0c70b1e287a11ac6a30d3e317a0f8c0c517e507ae23e8ee90986059401188f501524014af58234814f192464f405f81ce07ac01e81f100be029c0d485a3094a1b0c12682c10d46080423e8ee9098623d447b900510fe099c7f995890222045c0ac8035058e173c0c28881161a0fa2163c6491c390b0616382990b5a32ba126c1a90b461294361858f196906a62d18df482d7031461840a780be00f407381eb03e2029c07385a302d6093403281a90b5a1f7a126c0650352168c25286c30b1e0934659416b81ce05ac2d184a50d860b7c351820108fa3ba426185b311ea23dc802887f04ce3fccac48111022e05640618035058206a43248319960e297a16fc83d0352194c5ed416b8b461294361858f049a32cc0b585b31949093634f8acb117e24f45ed88ff10f613142138c90814f039c02f803d03d607c412685a305be029c4f743098b5a273a053c0650352235436186db126a21fc2d18deb014e27c2126c9ef049a168c16fc7270352206a126c5a3049a37cc0b585b31bcd09362d186a30d861b6c49a887f094a55340d982df185a09340b285b31bce197c054931c849b093c1268483018625946a242df8da21a8c36186db126a21fc4999013094a55340d995192b76113c6e38399067d))))) (q (q (q (ReplayFast.packedGroup 6 0x5aea2e8cc4825316cc955411f991a02ac65040dd84ce099402e8159030a22041f48aa503962b42013c025004e047c06e41219a7202ac6a4411f86fa11140ce87d72ab64e841f0944507b611a41ce839b053e0b648c481cd145104060948b9c81bb009c01282610c25029e2db8b5a804f009496a802701ba029c6278ccb046a00942548cc502023334aa38933127a247c47f852702d6330a080c0dd038603862d68cc6804f009c053809d038619242d68d54813b18fc30540278d86029c0138c6f159624cc48f8025088a0384638811f013a31a2070c1c30b5a31aa013c6c30d46038424f802681c31b0c35186db1266247c05380250952351c0708d491c4a05ac69c40e18386029c2d68d42814f0374053823501c2317c2548c572b5203740808c612a8e1afc499893d049a247c47f849b098a315420e809c8203070c10340e181ba029c07081012afe285c0e194e48203038406e80a7046a0094080812110f60f140b795470b5a343a0b7c025087224cc49a891f10fe4edc687809d1a1904862d18cf28203037424d842713ee4ea405281c31419038605380dd0952083206fc1ff0d46127c361952d0b463ba447a88f7200a21fc7f982672b5601740ac80d30192061409088751101029e012816f014e037c2d68cad03860f1414c8cb9023e324a06fc69f0c920632053c4a902de327c0b786c3004a1a7c06f84450952029c36d8933123e04046508e25013a0382080c13d0386326c08080d10b563b9c32f8c9881bf05bc324869f0d86009436d8933126a247c43f80df200206646508e2502d632320ccc0252002070c64d8597193905be1d3802503fa05bc0cc849f0d461b0ca9685a31dd223d447b900510fe3fcc13395ab02b2017406980c9063106660b7864909061a8c896416f82de16dc012819920020694a9485ad038637b20d2c6a30d86009436d893510fe4edc6f681c3078a37e408f8dc8833312a45d6416f8b6e1b0c5318199035e24d443f93b71266247c012900102de128c0f681a5004a400425181d083db37bc1e28dca82df24cc49a887f276e247c012900102de38940d281d1878a073e2d18dc6834b05ac6e2416f92664014361826504ce1a8c49a887f2b3a05bcad580d306862b440d241af8d4624d443f959d02de56ac06993b712664014012819920021b0c1a1887b0386371456184a304ca099c0d2c5a300710666361898501bf009425480df03860f140098e251739063636186db031321bc49e416b887202761cc8a03013a4e7a0b0d567004904be324832c825316946e3411f8946072c0e786732a9903ee0e589fc81bb4d9c01280dd015a0a1206ec025088a009407d919b025a04bc06e40fb804a4b54012919b025e04b40cc86d5096a52f4121849101f6047c09483d707ba138c1ce87d505b24f9c20486fd1a3e0bba094c025053a141208fc39906c103ee8cd812f025a06640e18101088a07cc32f80fb1fb655da07dc9090c2903861398c8c81bf29a45d44025804a0e9c00b80e10146037c8c640e18146469206fc4b7293212341bc80df1c8e022a06fc48d06020de407880c103820cf437080fb0051028e01283a7002e0314180879301c20ddc151409d836614a204ccc8d042a34e2012c491004a01941d38017013a12bc1cc80990482485498592b91466257c307818d060e00a408f88170f2a1cbc21b94488133009404e83a7002e026406f84370145049626288fd1236551a051c7d7073212bc24880a30e2e558c15b8ab303f2091c239801d002a0dd206fc099004a019404e83a7002e1b5ca98866b1cb210dc051c3990922427451984af06a655cc4e587d5014502660f68025013a0e641d38017095e124404c8e4715d228ca04cc025051e1afc06282bb074e005c257806502c254c430786db126624d4802887f013210dc0c9409d82c200940f6809d051e18fc06f409d804a058490a809c81bf031415d828f0d7e049436d8933127a401447f80211ee20d3204ec0652a62031404e8125035e037a092c5ad17d9037e1a8849f0946308204ec0c500ca07c40b58c490d86080c185409997da2f3c9db8be2804b00941d3801706fa3dec1d38017023202641d38017004a12dc24887d71dca070c0c4837d02c207dc8cb83a7013a005a060c307024a159c06f80c081f704a44f3409d839a289c075802909fa069404e9576814b1afc1104099804a0b4c36b83a7002e0df40e84025857e43641d38017004a070c136402582c20b4c1d380170dae026408c81f7057e1f5c29d80fb0e1e173c29184f11e6e009479782d705b6029207dc5b705964382052c2831e69026615f955b0f0e124477287d7074e005c25b81611c8e02645a091a70bca06241838081058a2154826836e81333dbc1d380170dae124415f8ee50fae0624169853b02c207dc8cb84b7242a19b407d809903ea0b541b791a502aa16dc08281bd2b660c8204cc0a5013107d607d82bf05a61b5c33684f1074e005c2488ee50fae06240fa84f1264a15620fac2bf242a05841d3801706de0bb4a3991230796575a07dc2d30dae19b41d3801703da124415f8ee50fae556c0c4853b02c207dc8cb8e470f0e1afc25b921507c202640fa82b901020e74a0a83d9060e0b3407d836f282e0414ad986db126624f480288e111fe0b7c116802085bf48dc5b188b316c1026604c8029060e) (q (ReplayFast.packedGroup 6 0x7dc0d441db852632820b3c0cb000607349b385a31b29000e0658259000651fc0b381db02961afc103863f055616b46e241db82ce4d9c001947f1ae6165c6b84167819609649b39149000600f40d9814b13da1afc24d841f03b618fc4fb4003819651fc25c86d52a0645240e993672336048c10882eb013613f407580510512000c0b381f90296073a0fcc1f70b4634f20fbc6b10ac61df40b441678b4635ca001c0cb04b24d9c25c86d52a06466c8a481b303a600f409182eb0422000c0b3814b03eb168c6a2416783ea08ec9b39149036600f40fb84a1071a1afc211863f0fca059c1fa868320dd07de065825926ce12e436a9503233645240d981d3007a048c17582110006052c14d41f5819609649b384b90daa540c8cd91490366074c01e812305d60844001814b13dd000e35f849b083e076c4fb86370005076e15a849b0fca296c88941cda5ea049c091821103ba196440285c310a1032e4bf80ca838b137425a824325721aec1728497274a0c1c3568474834b0bdc23c841f0fc61cd477688f70f82231496c8f92828b10b457d40cb834a0734065814b1a8d032e06581a5039a076c0e2853b275a05120e2c0cb034a07340ed86bf113607120edc14b175907360d280cb000208bc0ed81cd0b4a356a0e6c6a30b4a2bec2168dba839708cc11741a5819606940ed81cd03e6072a0e6c1db039a00f40f9d01710fe24d432481f2839b076c0d280cb233616dc0e641f3932a0cd20e6c47d03ba073480b889910fe236c47b842d0982115434541cd8d3e00045ca86c10c921b6c49e88ff2b9a07345c641f18b4a32720f6c7f10339076e06581d18b6e56c20e6c4c5083a0da20b5c7c902d506962db80cb0002004c4bc893510fe06940a587c6834b032c0098979127a23fc49a887f039a00f480b81a4839b032c0098979127a23fc49a887f0b7618e435f869f0daa090c0008a47039a08ec80b825116de03545c995cd171a076c35b952d08b621c4a02819d0ac2136a0e6cb4b13562d3421f82b703b6105c41487dd085a28020e5c001275a260c5c741a5968e27245a4419d887e4b32065c14b033a3e5406580dd8b463872065c0cb033a4d9c01e8f9528fe03749b3803d28fe072c0d2849d020506966928d75034a36320e5c6bf26ce466c091914905d6026c7ca807705fa12742d185b30b1e381431b84f30aad07160a58c9e833b032c0a59367007a405c43f88f728fe3e5449a8979033a06a2065c14b019506be2d18cb48197466c091914905d6026c7ca807726ce032c10341a58936107c9d4419d935635dc4e48d3e833310b44b7416f8b462e520b5c42321c905862d18d5a82a71afc26c40dd83520c540e7838d084608fa065c9ef055200f417f8479093a10b425f88f910be09d43e488110eb625440944099a6ce00f2034c5a318b900b62db80278b462dda000c025005a4e3c00086a10d4600b404c83a7004e00f40128c5b294a16cc62c4001805a00949c783a7004e057c31f80cb005a0e9c0128099004e057c35f803d00021b6c49a893d10fe23fc03489c92aea33eca5285b319f1032e1d38025005a14b404c802702be17f401e8c4f02de05aa04cc3a7004e057c065863f0131032e1d38025005a4e3c034955b0efa14b43eb8491004e0004252823d033a057c2fe86770d46047c06582f7139211ec2b188f511da0a24a7140cb815631a204cc3a7004a00b49c780690a5a009c00084a50b9e057c35f85fd03fa4cbc36d954d022224cc49a893d0396401443f88ff0196272464680992b56034c06e40cb804a00b49c7852d019631a2034d45d005b00b41d3802702be1afc2fe803d00020094034957f02c24b5411a8c57093a0932034c02d074e009c000802502c24b54034869f11aa31bc4e488f5200a432c6594069874e009c0af85fd005a009496a82a902c2000425286bf265e1b6c08e893d11fe01a44e48c9c80d30e9c013815f0bfa00b401292d505520004252932f023a31b2016c3a7004e057c2fe803d005a55fc9ca893d11fe000403489c902c2083208bc69915b101a61d3802702be1afc01e8001004a559c1558cc4805b0e9c013815f0c7e12441d38025005a10e40cc86a3004e057c9ca893510fe56740b291b305121c5c3e0839900021294aa681b32b56034c49b885f118a24cc0e2932f022e044408e848305ee1afc0fe84b3082a1f7418c85bb063601a43d28808805b0e9c013815f0c7e06641d380270002129401686a302be17f401286d7265e4e54aa6811d126a24f40d981cb10fe23fcace89c902ca371c221815283330e9c012802702be17f404e8001094a1a8c997811d2ace17f404e86bf0b1e3512065c3a7004e057c00084a50d4655340e5932f023a34f2016c249074e009c0af86bf0bfa00f40008199019655fc9ca8935127a21fc47f81a525de27245b1802d2af1032e1d3802702be1afc2fe8001094a06bc06581cd04da163a0e6c2f70d4654a4a7a88d31755032e0cc83a7004e000425280250d46057c31f954d0366032a0d7c3a7004e000425281990d4609240af86bf0bfa009404e94f52a9a06cc065827116e506661d3802702be1afc2fe803d00020664abf81a525de1bc20d2c3a7004e00f405341998d461afc2528199015618fc977932f023a2e820ccc4a50bfa0274a7a954d03962dc20b7cccd29d2330c31f86bf15dd) (ReplayFast.packedGroup 6 0x246c11086da80731a8c0018001039a00e447b88fd10fe246c80b85a31a26551c0848d148073000400181b70399009e11986c3001a041424f8267200a23d400095ad11550036013800d0c2500be3618198804f00342e4800d03a200e40ff802703fe127c361847d0d46000401790c71dd22ed431f81652a9614ea01cc0030002029c35185a316ce0514673403599fa16945b1402f83fe127ca9685a311ee2f0c7928b94803f19f436080a51dea332466b86f919e50036090801f03ea00d40178039003e003431b863f016203246fa947b008102c63288d7b28f6379a01ac56d005e00e400f813d0162038436186a30db624d443f800114a634ac69185312a3a129401a932f2a9a044406c402f803e27b4017801f001a042431f81a8805f00bc090c01f13d900be05886a300721b0c36d8933200a007c00680e10d860424017812081c302c401c801f001a1a8c36186db126a21fc10a81652b56030c0ee80df8b66034e2d18de68163007c4f7402f805e12dc1be819a8073007c001820c803f02c4006801f01be18dc31f8651007207e4064c0a913c9017612381668073168c6a6401f801a02c40708039003e1a8c24f86c30c6e04f400085a3142e586c77488f511ee059480288e110fe3fcc13395890366017406180d3019205b431f802301521e440a8841d087e0b5c0ac81b3093e08f46c58db31c26374c57985c30da218bc1c681c90fba09841f9416d8d46586c47b887f2b12030c47a90051fe606cc24f8ee902ca16cc2d18637221e425c27d863f1c0e170c368862f0fd21fb42a48787013d007e15a85ad003e31eca3d8caa803f586c47a90051fe606cc31b863f02da170c368865102fa02a40c2801f048e059c77a82c912a505f663c947b194905b619d8c808073038400685cf035e081c01c80df8b5a192a01cc6a30686127c361813d03fa168c06f8a172c363ba447a88f702fa05b4802887f1fe6099cac48af3007106be07080b1001a06bc0fe8637068608b4084863f03f108b6351849f0d86173c09e85a301be586c77488f511ee16cc0b2817d02da401443f8ff304ce56240618039221e2b920d7c00d016218fc08481ae830b02a4278954b0aae145c10840e1816200340c280e104660886001863f047e168c7748d15131624b20c2c25901c1032e001822c816302c400680cb0d46081a065c0cb01c3000c0708235142e000c50640b1801a0614137849f047a173c05886a3044211e426188f50b4640147f981b318da1a8c33b8479098623e442f85a311ee0bfc09482f71e3e1be405484f10cca0e2c648855709663bd42168aeb20f649ca110c5cf01621a8c110426f80060614006826f000608b42a5800304661b6c16e823f014a262c7744185801a096406586a3056a032c3518221093e54b447a90050b463fcc0d98109196a585c27f8c908197173c058c6c30db624f447f893510fe127caa688a103fa586c065805d000222ac5248ff52b1200d40ac81850162220a12cc00304b209be351806884b3003400185a304b2042468a8125885a049212cc00119cd0776332910e833710fc0c9400d801a0c54324800d062a003446a80010006083436186db126a21fc0cd901704ed066e00689ee81f7127c3618f508097107c07d400d83ba066c0068259009607cc0b0404b83ba003423e86a32c3623dc43f82510186012a130c27b0df20ab44098815051638a212cc259000219242d18dba84b311f4351849f0d8627dcaa686db083a06cc49a887f2316093a006c1dd04ea1924006422180020c0a006c00304420032126c5a31a16285c6644235800616b462d41dd846a0772124c003046608fc774818105e908fe24e8344846b000c11a823303e60bd211ac0010c9233a20eec003045a000c11a82330a960772119c00300d108b600081cd8b46339a0cdc19b11aa18dc001820d0d861b6c4998935200a21fc0e6822d202e08cc1608d80846718dc0cd88d50006083436186db126a21fc0e6822d174a14c2116c6370d861b6c4999005000208b407390cb1b5508b631b86c30db624d443f80011a562e94ad541cd8c6e066c46a8003041a1b0c36d8933200a4b7c63b90cb1939066e31b819b039a088624f86c3044210b44fb42218196080e34f827483ef12cc20d41cd839a066a0eec6db0d82076e0f98d12839b000c31b81cd0a964e540f98d190b66197c68341cd8006317c2a589790b66318432f8c58833718dc0cd849f0d86000c2c7800c8337000c0008c5319d208d4660819b12f216cc675865f19c5066e49a893d10fe23fcac489c901862c2c07340cb88f244b2006c0011912319c19c8c52800700340018612801b032c031800c80a315fc840400d8006032c000828509e21994028800d2421059e358869b0ace051a028d14f27ce12e436a914928fe074c0b3940112820e940284167a29e4f9c35885050f421e7c0cd84fd02760d1c2fc881f0afd018e32c85c30da6077431691430ea6090c85485650276550cadf884f07f253242308062829747ac9c0908080a3159c121900f290202ec31990ae8007000ca3f80cb039a01442d18ddc80a3032c0019367007a466c082947f039a0964028842302ce12840a581db03f209bc9d4898880a3032c00191492336048c175809b09721b54a818211039a074c07584fd00a20a240b3814b03ee07e62d18d5c83ef))) (q (ReplayFast.packedGroup 6 0x10ac02140f18f26472a04cc09900924af4074c63f009221e401181410046079c2a5939481cb03c43c9849510d9034ea338a5708ee261a064c6bf140a1a7c3e49181206102a695e804881370e2c57340498046029c074402d802e00f45f34023800600b47838003005a0c041bc885313da000c01682a500460de407280d301f602a424f80490136109c2d18da4805b000c1e18003070600b40a380e7027e032413b814701ce00b409f80c9094a1b0c07d80230152000c23e809b083a040c0a780f102a20414a3482668207129436180fb0b2e052431b8102829f168c6d94149894a03ec2b681ea827f03ec36184a50c7e1a8c997811d020655340d980ab000605246e384b30872476c09f85ad060a214c6f541038b1e36aa016c00320fa051c001802d041a039c001802d020603240e64103893a040c07d4147800641f4069802300060e0c07d81f30152012418a80030cca051c0788262828f03ec05489ed0093127c02440d380060e0c01180a90006034c01180a90ff2000a069c5ad02ae03c45064049885a026a011c04900060c041bc88530045017e361849f028d012600183c3009216cc02f80d3029e03242d18dae829f03ec23e86a30c7e44b202fc0fb009216cc09e805f01a6012425280fb03e6120400186c30b661a8c216804113fa54440d9811d1c0e1b44702828d0045017e24086c30d4629e46bd849f01e610b447b89fd1da6544443f951d0b4628e2024c00320fa16cc07d8003009200b40738ce319f21274081805e80930e9c2d98159029e33e40248de70b2e37920a7c0fb09021a8c6b78041029e3e542d18e0682b351fc0a7c5a31a09052627280fa828f10b4a8840fb81f641f400140fb800648b44f78147029203ec3508a6101f61a7c00180f1025209d412d81dc81f7000c10384790f2603ec2d1883d054e04a20a4c207028e01a41d38048828f16b40018a61028b03c43c985a32bf6321a072c379096e0394a4c82a314561e3c5128e47205d017602e8146825f191453341278d6205a2091c42f029d048637b8ad2822311e458440e9a31a0f32072c0e90381036e233817881b31b0c5df401b83fa006a046c2430119032e0738d6a814707f40514017874e005a064c3a702bd03160728222814f07f4062409d896e064a04dc47d14b9023e24686ce80f70914342404980061e4c078849510da413c024919b2292048c09382eb042213f404d93368093479c25c92fd1f2a51fc36a87a321422112016c1d90079007e4c5951c801b1b0c14886da800750ec2d6801f005a000c24c8ba8800716b4006802d003e000c000807b00920c22043c7c90846052203dc6d719f636a46f78047250e4ae483095871bda059436e8a0f011e2454470901f1b8a2414968843f057a021c55d82ef00f6153433440518d7e1b0c680402d814e0144016809c814f0144064849f005a007c0008b751a5e56b447a900527de354a04ec5970b5e2dda028c00d0192127c361802d003e4a1c06586a100a211e404e8049025e3d4204ec479093e1b0c04e8f5080a3007c01680c9001a4a1c065849f0d860004053893d11fe165c02840cb8002083c6978d550d3e00ba064c02d0006007c66380030b2e3322016c5ad0059012695c90610dba023c94389930cbe1ba2017c49f005d00b6016801f001a090435d80db0092036c06586c308f6007c064869f214a40240868e108193000406c80c90b6e221a06dc0cb00020034023802d003e4a1c95c930b20c2036c36e86ef011e264c24f86c308f607f406c8111046e10744fe932b11ea4014133810502421a7c0a282c70a2e254c16a855a828b3d4c75d8f910a721c1a090c9730dd20b1a088c6370cbe032434f85b31c01036623d8db50d3e192489640cb801a1aec016801f0482000c0008ce5019610b426288fd12360364024c1970b864b9c12b8049148203fa06ccd0d1192298a065c01f00060004672800d005a4a1c95c90611a1a0594061842d0f92032c66a87e3034a0be442e8cf08197007c001800119ca00349438d0d005a4ae40b290610dba07843e48187261611ec51580b109fe33c2058c7570161010635f8040805b003494385ad0059032623d80fa805b032424f86c308f6007c00080cb0bd236dc0168f508197007c31f818d0d3e2882064c01f001a000c00080c90196000c006801f2afe1e6435f86db127a23fc001800101b206dc070c5b716bd03664e4847b036e418495c81872616039cae68a2b19be241427f40cb9a3233ac95c906102ca030c57e40c999ca343c686842d008625e2058c49b2b69010631f8f50805b192470b401f8b6e00b400f8618805b010400f802c814f00040534051ab5a34c2020c5b70082007c0068197050a199403684f127d6276c028855f0f9a1e1c0da40418082007c0c486c314c608ba020c003003e0552013c7251779007e95e800d803e27b400f85c9004e007c006800101be168c05480411be613c433285570abe03248bb404183e636aa013c9ef003f009c006801f00821b0c082849f04ce401447a80012c3656b469785971a6101063618105093e099c451887f1fea0594351900511ea56240618933008256b40008d310b3a34b40ee80a794c634ca052c5a31a61010624f86c3020a20d200fc003004e007c126403983aa062a00fc0270072032c351823b0006092400f81b711fa) (q (ReplayFast.packedGroup 6 0x63c0b284971dca137c120801b03521b442e190a90aca159c2a48029132e17b47c992dd209e02644d081e92362153c4d240338ca6572421780a7003629640de921711162234447844b08aa1294802891f11b224dc1dd9237157e1f0433980df0c0e1824868858d0fba1a446e38d7f0b8a42ea006c0210066003402280570d82076c62e4057885e194c9d38c5f02f61f2402b404588f21b0c24f8201040604e2006c0330042194c00d88d501e2011424081f3001a33fa022c01b13de00ce01a8021014e10bc32984972c160594019804505ea1f2402b867b0aa6247447f88651fd5015e34f8479140a25cc49a845511b20be2022c03308f20e9c01081fd014e00d407784972c16059421786530d86199c079849f00be27f4ae488f511ee04e47af81050366404c34f807d02a2037402281030b46376a022c69f0cee127c11e838302c2168c3688d931bb60bdc78f87f1013500ce01080a7006a125cb058165027a10bc32985ad003627340808935126e245c447885f042e086c022805719fe177409180330ec24cc49b44045804210bc24b80a7006a582c0b2865300360e9c0fe89cd020224dc447821b00fa085c0d9885f2b92011406480fb008e03ac0818dc90892048c3ad8b0e8207125cb058241013e05741d090ab12fa1e34ae340eb82ca194cae4824103fa006c04c801b01d60406502831481d705942178653126a24dc48b888f1e2a040204ccdc701d60262080c6d1014e1adc0fe801b0dae1fc44d081010b72154c18a41018c5e18d49898aed0cdd03ee077849700361e4c827886d11e24bf43d189a1039d032600d81a8808b008424b80a7006a582c0b280ef085e006c0648a59242e222c25290051b0248dc1be81050236037a01ac021006a01140aa84790d86127c09c80a98b6e56ca022c0a70482125c0228ee502aa11e421780a70d86199c4fe853b03661b4485482850aca15244df404583fa4ae40b280a71ffa125c12083a70bc624a40ae815508f210bc32986c30cce127c02f80d70a7604e47af869f02862de45d1809f02ad00d6010801b006a011403dcc57139a4e9a022c01b0d864e9c12a4035803600d400d802125720594053906101c6125c12086b7085e01141058ee500f614ec36885c31f3a15945488549105a17b44cb407b8d86194c52c81bd1116223c802891f126e48dc55f86730b6e181c2c68baa808b006c01081fd2572059436186532b92029c7fe849704821adc21783a70bc624a40ae80450a761b443bd856500f6040404fc4b70fe20d8c4d0407b871201ec7b484b30891011606481be8043008401181030152011421684790d8603cc24f89fd11fa06cc48d8a6301f6168c0118bdb0d463b4c4fb80c3013d03ee24f86c300462f7419489f6813b2ef4161809c813f18dc0248023236a1b448a087ed0fd203ec04f40a981520082081c02101b7008c00d8140813b30dc39681f6804300843098ffd00db000c8d2401d80ce0072028c2d924a5010621f81130772077c970402f80361722010c5b7005e014429d802108f256cc020849f16ca16645b3402f804201b42db84792b6601945038003165a00bc59f406d804216dc21695b300ca14ec50385c300062cb459586c301e6127c47b89f710fe18dc0a7958c80cb56cc0924021803600843dc801b004229dc5d4405180ca01ac00140218036008403580030b6e2cda010c06d074e006c028853b0c7e008446a81492a8e24cc49a900510fe024406d8495020e1e4c0818bd7023e0ddc21f809c82070c04240825101860ddc19e40db80062ff49778bd6804301b400d810300421a8c0f8402180da006c29d81032a8e24cc49a900510fe036c5eb802109024b94a8e825117fa059406184950f260d1c8578ee527621a44288410380362cdc06dc5bd000501b600d806d00d6000c5fe8beb166e2f5c60386c309ad02463e38bac80db006c03686a303e256ca036c01b0a76551c49990050b6e0f545b1400faa96195c278806d001e1ba4105401b9092122c431801a803b494c15b801c8037212400d803d01ce02440118049252a005c2f381070da2036c0818ceb027e34d2081c1cd131e168c3518c8681b72fe460d947b17cd024600d803d02d901c60008003183216bc599401b909212b406d848b074e0244038801b1092179c368810702ce05b494a8179020632020bcc16d252a01c400d8849091613543be810702ce01a40bc80ab118631d20bcc23d131e12942d18677271a31b4451842f242e11fc17b88c51e3e0eb418d416d80e2006c2f3813710921b440fe85ad25524adc0f78f0d0c1e13c417182e11f323edc2758ec282d304740858b5282cf059c00d85e70d7a4e9a0b3c3a7109212b406d848b00e2024682f8879229e01243a692a9256e45248cd8091080a102c03590a10b261034ade40719432212425680710dd6000a038c19100e1057e21588ff10ca4a0c0fd41598d6a231a0abc239170d053e118951c82930e9c56387c919fd051e0b98181188504fea3d8dbc82070cec63040fb8f1a1e1c2a440f182e605ec64f40eba8f634e204cc0e71ada572460340438132012401e8f5700862afc33c86770b461b542158641040a31f4094849d09e207ec07888f511ee23e46369013111e217c17b86f91e3e2bac648838b0fba11448a78ae70366079410b80eb024e059440b95d68087) (ReplayFast.packedGroup 6 0x21c0174023803e4a1c120849701160e8447893ab00ce020200fd2bb0002007c01180cb000a2e2a011c97f003e0104011800100664ecc96a8dc08067015c96a8032800b0004002403380022e6c6d38ced22121f9419380328047010400f802300863ff409a4043800237044bb80428083007c02280410047007c3a1824100ae008c2478195234e10e48d991c725420a742ff4023800234dc5cd8ced08f6008a02bc00125aa36b2020c01f008201160228049800200145b68e25174d01160008da71c4a33b2020c01f1ffa000409a804080870004020c325173500f62918088803f25fc00f4035800204340858d96806712749aa9490805f4a1c5e540238d8e531200fc01f00464aec000847919ba2e2c3639009021a365a011d2bb004500b60b58025a50e346a011c001003e008c8fe8b6c8047000423c86c7298a008c4338ba6804711e436394c500024ae40b29287179641842598497048210b408887c90c7623dc47c88d910be0be4915838b0fba11d402091bf1ff246aa00fd293003e00041d3928725c63ff495d9061257237ec02383891a06038c0c38029010e4b446e6401f803e008c91c802480474aec0008df10b362ec200fc01f004600964248af68047007c010884715ed00860008df6803f007c91c908d1be5007e00f8137247200046fb80f7108e487c788401fa47200045d88b630362021c5ce4017827646c2006c66b1e39001e21584c4800740b407c40018006001c00084b70602123400b80070006000401280230602123425b829706ee411c006952506da11b4a0a401b888a0ddc047401784865054006c48d052e4eac2a29524800f006c001804901ca008c00b800d003e00840e685a30b66321c60d8daf0d46191c45f8dbb0d7e36f432b80068043003424f80212c3623d42d1900518364e34019402197f20804633401f801a25fc0e6801b000601240728023002e003405285a308f6306ca338032803716dc006816e802f006c0068276800700340018023002e00f40e6802d0042007c10080030046005c024800d01ce00bc2d180338d860cc40068d311b4a36f423d8431117e1fc436889fd0b661a7c0d98daf137e36ea017d48d200a23d406988aa805b008400f80030046005c006804904021adc36185a3028a097445f869f04b636ea00fc0030046005c00685a31835000e006803d0006028c07086c30006008400680e7003e042c21885a0803f000c00680a302dd000e006801f005a000c50386bf00d6039c010849d007a00bc01989591ffa55fc01a858f0b4a317201ac49d0b1e2d12019c5b7001a007c01e884a805f003400f803d01c1007e00680e7004200cc00f802e80671b0c000800317f23b8c599401f801a00cc01a801f015100d62d185b7172900ce00680e7004201ac361849d001a168c2db8b95003e09b4997858f02d100be006802f00e2281c01980170b6e1a84852852d01562e7a019c6a115b500be0068071140e0084aa3800d01ce12743618933200a099c0388a072196524449e88ff098611f4017801702d224cc8028a071ee2524409a85ad173d00be0068b948043003400d802f0046005c13b401f9ffa0002007c0c5016a0c8a006c00d0042003c0198035003e01244bf85a30b66010c4dc80070cae04a46e786a31285010e1438cb4806b0034010800f0066007c2168f5712fe010c095904b0d7e01242d184c5117e23d4339891f025e3244228827d03ca049a00fc1b711ee21fc00f40078daa090c2e190a9062615942b38549000e4f9c8b695c10e9e04ea00fc97f01d2012401185a30b6627d46228c350d46007a019c021001e0124006897f0daa090c00d80330ca610bc06f89ef0d464e9c1048153036642a4aa184f50aca2442019c0db001f003400780330b6e45240d9842f0ca656cc10495b08067003c017806d0b6e01945034021801a00844bf803500660a1c13a403388f200ca01ac01b0b4637cc4bf801b03e627ba019c69f02f61f2445f815f0cf624742a94021801a006c010802312fe00cc21684c511ee21fc2d189f50d46051ca8e4021801a0e9c00d800f004210b401a853b140e000c0d592ff08923c642db81a6806b18fc0078035272a25e40e540358a960086007801b0042281c0018033985e07cc5eb4021803623541d39547126a21fc2db8090801f25fc006c021001a003c0198035050e01a201ac479085e1b0c333820113fa035c0d985a3192232d409486d10fe226fa019c00f0042006c03d80210036003c36193a713dd003e01a8021014e0034022803301de0b748688567001e0b9a019c021006a003424b80a72c1600cc02b8045031e137c077805f0182068401482dd06fa295202fc6bf014e03bc21784c5117e0b741a288f511ee19dc339867921a2127448f812f0b4633cc66484b31e3e0e2c08b405784b6029a022c03308f2003424b8021014e00d4b05816501de10bc32986c30cce03cc24f805f2b9223dc47c81391ebe0414447867700fa05441be83a7092e029cb05825b008e03bc0c781651dca137c12081fd0036011436890a90aca159c2a48029001e265c10985ed0a3201e4040876705de46c42244045847a168c6ae8ddd1b2a12cc78f85b30716381c08b90d08067006c10680350042029c006849700362734b0581651dca03bc32981fd2b9200cc02280c912fa1f34aa180de808b)))) (q (q (ReplayFast.packedGroup 6 0x1e0878105013610fc21b808f01924bfc0098645229206cc551888f11f2001a087c879005d003e0079400820f1b2404840a3814602cc23e809c814711e424080a2806b00d4083810f00f5035611d847901a903c60f491da81ab03340c140d1800a03c2050c0a10202035404d40a181a203340504127884a10ac07f40c182ea0302078c0b3014603ec4db80f08103002c0964017802e020208dc42f242d04662e185cb03590366121835529f20aca069c133070e0dec08680cb9092009a057c489015e0abc08640afa47202ac4bf80e10222128c509809104d214ea021c63b01e500a60058019824e006409580de803304b400c8029008616c421680d28053107408d8019025a0e6400280cb020211f450b86a90156123414b80af236604340b2849d28d6093a00cc12d023600a406580190251032e43d80050a76007c04d4029825a046c23e812f00521fc4065800501c2046408682a10121032e29d812d0236010c09a8027093e1b1ca6280cb098623d480293d500460992014c12f025a11f408d841d0272280c09a82b7033a127c01481b309860364a4f4139825e04b423e811b09661074000813910f600148ed853b01c206cc3638a1c827304bc096800108fa046c02180cb098623d48028135021604dc77d8389209e4f5413f853a826b10b4073412fa8fe046a096c04b0209046e08d812d000a0412096c11b084e0014088412b811e10b400280c4819710b40654129885a0272093c431085e02cc002800b0862041208bc11702361302092c08721960082000c00128c1048e0008960823f0004382411b8002442208bc001284904560008bf482270004601411180022e9a086c0011715041e0008cdc820b00045d8410380023852080c001178103fe0008da681f700046e640f980022f2a07bc0011a3503ce0008c4a81e300046fd40ef800237f2075c0011a2103a60008cf681cf000467640e58002340a070c00116d9037e0008c3281bb00046f840db800234da069c0011b7103260008b9a818b000460f40c180023702059c0011b5902c60008c28815b00045f040ab80022df2054c001199d029e0008d5e814b00046a540a38002328a050c001196102760008c8a813700045ac4099800232da04ac0011c3d024e0008dde812300045e3408f80022d0a044c0011b2d021e0008d8480fb0004623407b8002345a03cc0011b7d01d60008bb880e3120c508406f825a0cba036c7ed285d01ae3278a1a80d30004aac400b8002002a033d1490fca4db2030c4f127e6205c2f8405780024aec00540458d92185a020d2bb00330064020801f0a764ae4114821d0e4a02b4033404180824ae40c380190e4a418401f801f0a76437c0228f931362416c7ca86d10e921d2c37990bb03ae43bc07a40458032010494392fd1361010695c8187250e00fc83084970d76007c29d806b003e14ec32f92b9030e4c2c94380190e4a418424b86bb007e09043688041008a087c318806105c6017c35580571eee20cc01789a70fee00da02fcf930af20a02022c01f0a76197c95c818726164a1c83086bb048208dc37281d701723e74311850680831b4412091e70fb615243da870b017203d42b5402983c6252200cc001257200a4113822b250e01a400c8165007e01946f48db11c1a01143e480b1247900a600092b9008208741148187261600fc83084970d76007c29d8241012a00a405c80b71f3a01b4a6a805f221101b625b81ed0d2d010603492b9030e00fc00f853b008e125c12086d105de01041c4909d06b20adc1ae894e80d74b7497e91e701661c2c07a8af680d3007c29d865f2572061c94390610da201a4113855d0a2e03d44c9855e80d3007c29d865f2572061c985928720c21b9405c80e304a6264c05682370c46156a033c9b120b62632032c09300ea150c29c8fe680c3078c4d081ed235209fc7c9405f8fe207b41c487fc80af565407f80b7116d011600092da808700045cd842d1761010617489c305e500fe00f853b007e1abc32e403fa4de3ff4017c001178e16645e0402d88f202c2013c001007d009600094bb2936365a00fd2d52576007a011c105036612bc15b819d02fe1ce200fc01f256a00040118b9b003e09046d6897f096e33b436380271a6e0c042c980250716369c8849614804f000423d939d201100960008dad173636fc30b841d0039008e00f92b5003e008c28081c48047008c01780250002009c0228ccf000233dca12802d2225009e00091091b9a0e3402040258002011c0258043004a0004667801f00024ae483081650186009c94287831a21010e00f8001093e1b1c23c84972012130c082810d11ea23e4802885f04ca06cc02b8e1f02b200e42d880431c29015e71a87dd0339012e00093f6804f10fca02849701c603d40508fd3004e28d2017c023005e000400f829522120e2c020804519ee26ac016c8f910be00b2022c00108f21b1c02590331bbd01060008dcd1a061b2c6fb403380023734b0b8d02805f007c037802f250e000414a838b0066346c688842d0f921a9495c8165141e495c17c40338d8e11e4216932b11ea401403093d2805f000408a402380022db45d88023008e00cc0008b7d085a127c00f911311f2217c020802e808703d4772809c808300043e4863b10221d6c3b0843f146a02b45dc402380022db40118033974e) (q (ReplayFast.packedGroup 6 0x4dc01a8efb24de0e22009c1270025019641785c480bf009c001405b8eb204ea027c761003901363e693de809301942af801c805f002c003402b8c8a1bd2011c0050b4e01e200fd367000d004e058841f0189003e0658002800f0014001c003003e000c0038437001d001e00392b9000e25fc0038003033e059400784b30482123c8d3808f0026006408280e1093e485c830853b016e1fc4078401fa5aa001a009c00f14fe000a007c0070222000c007897f28ba284c07080f91c4a004a007c003000e1aec0079029011d003e00381110d76003c082849b0006001c90a93af01f20594083806a800700ac0018007008200bc00f85e32572057414a810d00460242017c0070d6a007c2498003020a0324020808f085611e4120802b01c23ff4333932b0cb6131c29d88f511ee23e40b288e111b2223c01781110b863e747ec89a0805f10ac0dd887d142a3bb200fc003020a007c01580e10192001c020808f0cce14ec23c86d100da127c12086bb092e418495c930b02ca04647ce80b9274a017c2b287c10276155401689290716027c088402b92fe001a00fc0ab021a007c04840238006041424e80c9000e0104047842b08f24d5c070401f8006041406480070082023c215873511ea404c0d1800f92fe0382001c0070006003c509853a801f03e4003897f01c217f400f863b0cd6023c0de884912523d32001c0910266024406480072766023c217897f01c2003c0118013037a1914015808f000e25fc07080d3094a04743ce8163114e2294468888f224e000c05540238122032400393b3011e10bc007897f01c2122402480d30686047409b8023099215ea011c4891e265284495802f00450126007802b887600aa017c0e303d100ae00384cb001d008e3f889a10da2170c4d2861b1291007695d800b00d201d200dc01b015a03140c080f28037048c060809c802f191410d400f815e001a004c005000f002400b94ab01360024003800f022203244db814d01f1003e0038017219d001e0098017000e003c064801b009204b2007c013000e038400484ad002e003c20e809109a6034c375947b0155006e004801700b5003e04d800701c2002400b848b2c2e0444485800f07e2023a004c017000e038404d810500320024009847d1f1a490c2ba808f087e0442004c09b020a11f400380e1093e006400b8f8d098223d447b900510fe0244867811108fa1b2486580d7021a023ca1c84b70f3e16a400480f9202e11140644017800e038404d8849020a006424f847d0046005c06488490032001c0708105093e026c23e84c111ee21fc00e80f90d4e546c769824f011e006c05580a103860f1402480128037059400d401d81920064082849f08fa130447b887f003a14ec368806d038604049db80ab0fae556c3c481210a890076064849f08fa130447a90052b463dc4047852d0221005e4248019000e0384082849f013611f426088f711b221fc11d901701f2005c0888575071a14ec00e810d005604040178eed049e092c1db87c10cee413c42b8311015500be0b281730be61964047402b820a11f426088f710fe405c07c85c30d524edc57880ab011e19641bb8a42803b127c23e801c802f026c4248019000e0384082849f08fa005c011c10d003b4d5c04840178136212400c800701c2041424f847d098223dc43f901701f223d480280170026568c9e193d50046023a00bc9a10fe21b440368ef50f3e005c0478af10c3a0404061878d1335003e08680d3241d001e01580ab005e001c00e810f020a043424e802b015600bc258809b08fa006425e88f710fe1b5402680f9012216640808793001d013623e86a72a36405c127808f01920594199402b800e043c00c830f29aa00bc087804d25fe0064003808f002619147c0866d0a4619ac2e7914923360f8c1a1806f012201dc01584f70b323dfc7be850d09d23da4481835b11720ac47ad404da8fe00be08781050222126c003809b08fa00648a481b3009e023c52580f913e623d447b88f911c22364447808d005e03248e48083009900be4ac802e811b041423e91490366292c07c919b097202ac05f80c91ed212443eb838907c20362027c0070136043c0888f9500261f948a481d30366466c25c86d5020a126c00c8243009e4f9c04688f511f2238442f925b07ea03241c58491274211d407c836521ca525c3e1408d820a1894088404f9f2a12e436a80191fee503c0888f9500261f948a481d30366466c25c81050936090c02788f511f2238442f925b07ea03241c58491274211d407c80bb21ca565c2f7404f89720414088849b08fa090c28d92c1021a02ac04693ab13c6504a003c0070222026c087810508fa00640948445011e45240d98a4b01f2013c095812f105e00dc3f2853b05a200ba099c599020104be0878105013604a423e8019088a023c8a481b3149604b686c80f8825701d42cf8090809f45240d9808f020a044424d847d00324f9c3ee852711f2223c027896d00ea251c32a89070a3e0862027c111229206cc00c93e70fba041424d852711ea23841fa8395071623e442f888f11ee21fc047847d07ee292c07c919b074e148c02780130c8a27ec46e8907043205c438a80590a55013e25c824305a204049db80ab091a40bc0274129821e001c04d84491f2a041408880c90a4e23d447080670025) (ReplayFast.packedGroup 5 0x2d043c6881700ca42ea011c00b003202040008003098a23dc43f88f5200a1adc0138007005a008c3c9904f04fe14ec2d3801d011201e4a48901700f6025436a803927e6199434a805c8047002c00c80810006001c01685a70112029c05080788003002c00180290002452497f8081036614ec26288f9111e00ec011802c8003002c001802f000200b4025802b01ce045407e8edd0d52030c06680eb015212544a2402b800600a499688f5200a52ec015853b2b4601f201fc04f011e203a015d32d11ea4014a5d88f710fe127c06789a100da01f403c81030f3e268c0b9809500e204ec82780a680434f640104001805200b400080810016000c97f84c511f2223c015803b8b4e01f2015c00b000614ec8a481b3004700ac011402582e6008a000c02f014600b400080df010e0394059817300161294001810b0b62046c06e80ef13421e5c09288a3114e21fc46c88d100e20d3c052845d09d9000601780a30002130447a88f7200a21fc005800300764fbc03e800b000600b401191a10ce2009201dc00b00a2000a016c00b0006169c04c401f807e007c4ec806b0052000c025802f0d763e4c023800301064ae4830802d02ca1f0424b84c511ee236401d804907160be403b404985c60b8415b84af2572125c017824112be11d41aa8357134242d4029953922ba0122029d2b902b624a4202805300b500ee00184c511ee2364120802d056e12bc0b287c1007601dc03482f90716257c23a911f036a02340ad944d01e900b60b280030f8200b2035c9d9000600bc04192b91f2601ac7708f690027004c04e80de805b01dc025802d0b4e024a035c9d9000600bc041801f1ee64ae40b2930b20c200fc7c987c1092e01dc035853b00a2012c120849f0b4e029c03e878300ea040c1c580e303d2027a03bc0e70166036c2eb807880d7014403581130156037a035c667009501462d3807a807f4a24424806a803f00bc01f8f93092e09044ec92b900d60c0425b808b11261edc9c085e3044a0142004d2ff1f2a25fc25c824310f200a400484490d6e3da4034801f153641941c484950dbd01a60348002803f21e43dd92ff1f2a466c8a48029003e11247b4835f27ce162c30f852109f101ce03b8073038d02be0b28070801f002c00740ad8016000a055c5d700f9028639a80d511ed027600980fb084202ca04dc0e71ee203fa019c0330165019e033853a80af015c04bd11b000502463ae87e1101d018695d80f680bb13c4030805d0be2159404b8176803b16d400e408f8c860072046c3011299010625d8040809b1acc0264083827a0102036c6d100d901d623c855480df09e4145406b8006))) (q (ReplayFast.packedGroup 4 0x1fc0068217037a06e4065801101ca131447c885f11ee00140738479027a00040b2800f0a7641840058091018602a400a877d003d0056462831f246a0c7406382fb0f8a01ba006c13d001e0032008d149001e001c0fe801127fa00548cd40018196001400781fd027a000c00080ed2291003e00781fd001304f400d8009012d006e017813d0006090435d92b920c24c2c08c8f9d1522007a006c6450a75002e7fe80568007000c88d8003000a028c00e801900be00ac29d8033022e23d447c801b200a238442f809b001603a492d800d0fca047c25b8037007e20c433284f1009a1fcc49f87532bed00ae35b801d0032000c002800d00da006c08484491c9a01a413580552a85006e00280a3005a034408b88f710fe00e4022803a801b007400c8003000a04dc01a8efd1df6112416b82cf05c20e240fe82e31dee3be4755830f1e0600c44978059009e22bc01e400b808a001404d81310125001e00580070daa2482005c97f0039001ea3f800b000e25fc0d5801b25fe00ac006403b80f2405c04a403980c2405c073402b810a010c3314025804a00b2011c0bd016a161a00ec0ad223600b4000808108fa002c00180070032131447b887f003a008a014d04f0bee02bc053401d8d6e009c2d3801d00f2405c04a803909e219947e0805d0afe) (q (ReplayFast.packedGroup 3 0x9c00c84c511f2217c47b887f11ea2384001800700f2024c80b809500c614ec03987e524b600fc0d984f10cca412c014814b0f82205c9e5880b004615ccafa4003805e12ec000813d000a000c08a4005893e001423c84c311ea40149f7800100fa12ec09e802f0005001625d813d005e000406280038082000a000c0cb027a001412f8001001900160658081000a032c0058001001e001c95c8001019600140fe80251571003e0658001027a003695c8002801707f404e842b000e039a000c13d0196006409e80cb0022003c29d80011116223c80288f9098a0084072400182ca04f4007853b002e04f4007853b02ca) (ReplayFast.packedGroup 1 0x257602b40658081000200bc00280c508f212ec09e8003000e004c0588f7511ea23840048066800b015c2d386b7027a00bc020802d0976)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39780 : (runProg 6 (evenMask 217) (s39780,get4 s39780 0) p39780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  intro h16 h24 h40 h56 h60 h64 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3066 60),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z568,Z4162,Z568,Z568⟩,⟨Z1393,Z4960,Z1393,Z1393⟩,⟨Z2199,Z5754,Z2199,Z2199⟩⟩,⟨⟨Z159,Z3412,Z159,Z159⟩,⟨(R u113 (R u65 Z866 65) 113),Z4399,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),Z5109,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2306 45),Z6543,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z297,Z3620,Z297,Z297⟩,⟨(R u93 Z1070 93),Z4602,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1760,Z5262,Z1760,Z1760⟩,⟨(R u113 Z2513 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z478,Z4006,Z478,Z478⟩,⟨(R u84 Z1238 84),Z4815,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z1972 u104 104),Z5535,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u56 Z2747 56),(R (R Z7437 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z3200 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z599,Z4206,Z599,Z599⟩,⟨Z1416,Z4991,Z1416,Z1416⟩,⟨Z2229,(R Z5823 u103 103),Z2229,Z2229⟩⟩,⟨⟨(R u84 Z181 84),Z3460,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z926,Z4451,Z926,Z926⟩,⟨(R u29 Z1564 29),Z5142,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),(R Z6651 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z323,Z3718,Z323,Z323⟩,⟨(R Z1121 u24 24),Z4655,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1817 u103 103),Z5419,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z503,Z4031,Z503,Z503⟩,⟨(R u93 Z1293 93),(R Z4841 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2037 40),Z5588,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z2831 127),(R (R Z7458 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 (R Z3260 u125 125) 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4234,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1450 84),Z5024,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2249,(R (R Z6298 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z244,Z3506,Z244,Z244⟩,⟨(R u84 Z972 84),Z4516,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5209,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2384 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u40 Z357 40),Z3774,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1147,Z4745,Z1147,Z1147⟩,⟨(R u40 Z1836 40),Z5449,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2590 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z522,Z4080,Z522,Z522⟩,⟨Z1336,Z4871,Z1336,Z1336⟩,⟨(R u45 Z2095 45),Z5633,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2946,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3335,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z745 u16 16),Z4343,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),Z5067,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2279,(R (R Z6330 u16 16) u80 80),Z2279,Z2279⟩⟩,⟨⟨Z281,Z3572,Z281,Z281⟩,⟨(R u84 Z1032 84),Z4555,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5236,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2482 u104 104),(R (R Z6935 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1186,Z4772,Z1186,Z1186⟩,⟨Z1871,Z5488,Z1871,Z1871⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7416 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z547,Z4130,Z547,Z547⟩,⟨Z1359,Z4916,Z1359,Z1359⟩,⟨Z2166,Z5688,Z2166,Z2166⟩,⟨(R u60 Z3007 60),Z7734,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u60 Z3073 60) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z575,Z4169,Z575,Z575⟩,⟨Z1401,Z4969,Z1401,Z1401⟩,⟨Z2212,(R Z5763 u103 103),Z2212,Z2212⟩⟩,⟨⟨(R Z165 u20 20),Z3430,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z883,Z4404,Z883,Z883⟩,⟨(R u93 Z1529 93),Z5120,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2314 109),(R Z6565 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z307,Z3641,Z307,Z307⟩,⟨(R u93 Z1083 93),(R Z4623 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z5272,Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z488,Z4012,Z488,Z488⟩,⟨(R Z1251 u120 120),Z4820,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z1976 u104 104),Z5546,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2769 126),(R (R Z7441 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 (R Z3207 u125 125) 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z606,Z4212,Z606,Z606⟩,⟨(R u60 Z1423 60),Z4997,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2235,Z5975,Z2235,Z2235⟩⟩,⟨⟨Z185,Z3465,Z185,Z185⟩,⟨Z936,Z4471,Z936,Z936⟩,⟨(R u93 Z1581 93),Z5152,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2338 45),Z6722,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z332,Z3733,Z332,Z332⟩,⟨Z1127,Z4676,Z1127,Z1127⟩,⟨Z1822,Z5426,Z1822,Z1822⟩,⟨(R u113 Z2552 113),(R Z7227 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z507,Z4054,Z507,Z507⟩,⟨Z1309,Z4850,Z1309,Z1309⟩,⟨(R u40 Z2041 40),Z5599,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u56 (R u40 Z2846 40) 56),(R (R Z7469 u16 16) u80 80),(R u56 (R u40 Z2846 40) 56),(R u56 (R u40 Z2846 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 (R u126 Z3294 126) 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z671,Z4317,Z671,Z671⟩,⟨(R Z1462 u124 124),Z5036,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2254 60),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z255,Z3531,Z255,Z255⟩,⟨Z988,(R Z4523 u103 103),Z988,Z988⟩,⟨Z1650,(R Z5214 u103 103),Z1650,Z1650⟩,⟨(R u45 Z2397 45),(R Z6818 u24 24),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z382,Z3830,Z382,Z382⟩,⟨(R Z1169 u24 24),Z4754,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1847,Z5458,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R (R Z7342 u24 24) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z529,(R Z4091 u103 103),Z529,Z529⟩,⟨Z1343,Z4883,Z1343,Z1343⟩,⟨(R u109 Z2121 109),Z5656,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2962 60),(R Z7501 u24 24),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z750,Z4351,Z750,Z750⟩,⟨(R u93 Z1489 93),Z5090,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2289 u124 124),(R (R Z6338 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z285,Z3579,Z285,Z285⟩,⟨(R u84 Z1036 84),(R Z4560 u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1734,Z5240,Z1734,Z1734⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6940 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z462,Z3978,Z462,Z462⟩,⟨Z1193,Z4777,Z1193,Z1193⟩,⟨(R u109 Z1917 109),(R Z5513 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2681,(R (R (R Z7423 u16 16) u24 24) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z554,Z4138,Z554,Z554⟩,⟨Z1370,Z4925,Z1370,Z1370⟩,⟨Z2176,Z5712,Z2176,Z2176⟩,⟨(R u127 Z3037 127),(R Z7781 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u60 Z3078 60) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z585,Z4194,Z585,Z585⟩,⟨Z1407,Z4973,Z1407,Z1407⟩,⟨Z2217,(R Z5789 u103 103),Z2217,Z2217⟩⟩,⟨⟨(R u84 Z173 84),Z3437,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z906 u20 20),Z4428,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5130 u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2319 109),Z6587,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z314,Z3679,Z314,Z314⟩,⟨Z1101,(R Z4628 u103 103),Z1101,Z1101⟩,⟨Z1788,Z5280,Z1788,Z1788⟩,⟨(R u113 Z2521 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z495,(R Z4020 u103 103),Z495,Z495⟩,⟨(R u29 Z1261 29),Z4828,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1990,Z5554,Z1990,Z1990⟩,⟨Z2779,(R (R Z7446 u16 16) u80 80),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3243 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z613 u80 80),Z4220,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1432 60),Z5006,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2239,(R (R Z6042 u16 16) u80 80),Z2239,Z2239⟩⟩,⟨⟨(R u1 Z195 1),Z3491,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z958 u20 20),(R Z4484 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1591 93),Z5160,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2360 109),Z6770,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z347,Z3756,Z347,Z347⟩,⟨Z1135,Z4737,Z1135,Z1135⟩,⟨Z1827,(R Z5435 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2556 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z511,Z4066,Z511,Z511⟩,⟨Z1321,Z4854,Z1321,Z1321⟩,⟨(R u56 (R u40 Z2046 40) 56),Z5612,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨Z2916,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2916,Z2916⟩⟩⟩,⟨⟨⟨Z87,Z3319,Z87,Z87⟩,⟨(R Z695 u16 16),Z4324,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1471 29),Z5059,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2259 60),(R (R Z6310 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z263,Z3540,Z263,Z263⟩,⟨(R u84 Z1021 84),Z4529,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1656 u80 80),Z5223,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6842,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z402 u104 104),Z3855,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1173 u24 24),Z4759,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1858,Z5468,Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z536,Z4100,Z536,Z536⟩,⟨Z1350,Z4906,Z1350,Z1350⟩,⟨Z2156,Z5667,Z2156,Z2156⟩,⟨Z2982,(R Z7639 u24 24),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3361,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z772 u80 80),Z4374,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1494 93),Z5096,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2297 45),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z289,Z3594,Z289,Z289⟩,⟨(R u84 Z1040 84),Z4572,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1749,Z5249,Z1749,Z1749⟩,⟨(R u49 Z2505 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z470,Z3984,Z470,Z470⟩,⟨Z1198,Z4801,Z1198,Z1198⟩,⟨(R u40 Z1936 40),Z5523,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2713 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z558,Z4146,Z558,Z558⟩,⟨Z1381,Z4930,Z1381,Z1381⟩,⟨Z2183,Z5720,Z2183,Z2183⟩,(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z3196 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z590 u16 16),Z4200,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1411,Z4982,Z1411,Z1411⟩,⟨Z2222,Z5797,Z2222,Z2222⟩⟩,⟨⟨(R u84 Z177 84),Z3454,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z921 84),Z4443,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1553,Z5138,Z1553,Z1553⟩,⟨(R u109 Z2326 109),Z6631,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z318,Z3710,Z318,Z318⟩,⟨(R Z1116 u24 24),(R Z4632 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1811,Z5292,Z1811,Z1811⟩,⟨(R u49 Z2526 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z499,Z4026,Z499,Z499⟩,⟨(R u93 Z1281 93),Z4832,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u40 Z2033 40) 56),Z5566,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u56 Z2791 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3247 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z617 u80 80),Z4227,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1442,Z5016,Z1442,Z1442⟩,⟨Z2243,(R (R Z6111 u16 16) u80 80),Z2243,Z2243⟩⟩,⟨⟨(R u65 Z227 65),Z3498,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z968 84),Z4494,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5172,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2364 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z351 u103 103),Z3762,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1143,Z4741,Z1143,Z1143⟩,⟨(R u40 Z1831 40),Z5443,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2579 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z516,Z4075,Z516,Z516⟩,⟨Z1329,Z4863,Z1329,Z1329⟩,⟨Z2083,Z5620,Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3325,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z720 u80 80),Z4331,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1475 29),Z5063,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2272,(R (R Z6322 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨Z270,Z3564,Z270,Z270⟩,⟨(R u84 Z1027 84),Z4533,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5228,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u40 Z2446 40),Z6925,(R u40 Z2446 40),(R u40 Z2446 40)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1179,Z4763,Z1179,Z1179⟩,⟨(R Z1867 u104 104),Z5476,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2626,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z543,Z4104,Z543,Z543⟩,⟨Z1355,Z4912,Z1355,Z1355⟩,⟨Z2160,Z5675,Z2160,Z2160⟩,⟨Z2992,(R Z7667 u24 24),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3385,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4381,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),Z5105,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2301 45),(R Z6450 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z293,Z3616,Z293,Z293⟩,⟨(R u29 Z1050 29),Z4595,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1754,Z5258,Z1754,Z1754⟩,⟨(R u113 Z2509 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z474,Z3998,Z474,Z474⟩,⟨Z1230,Z4806,Z1230,Z1230⟩,⟨Z1960,Z5527,Z1960,Z1960⟩,⟨(R u113 Z2726 113),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z562,Z4156,Z562,Z562⟩,⟨Z1385,Z4953,Z1385,Z1385⟩,⟨Z2187,Z5732,Z2187,Z2187⟩,(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u60 Z3067 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z569,Z4164,Z569,Z569⟩,⟨Z1395,Z4961,Z1395,Z1395⟩,⟨Z2209,Z5755,Z2209,Z2209⟩⟩,⟨⟨(R Z162 u20 20),Z3417,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4401,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),Z5110,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2307 45),Z6547,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z299,Z3632,Z299,Z299⟩,⟨(R u93 Z1076 93),Z4603,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,Z5263,Z1761,Z1761⟩,⟨(R u113 Z2514 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z479,Z4007,Z479,Z479⟩,⟨(R u84 Z1239 84),Z4817,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R Z1973 u104 104),Z5536,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u56 Z2750 56),(R (R Z7438 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z3202 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z600,Z4208,Z600,Z600⟩,⟨(R u60 Z1417 60),Z4993,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2230,Z5838,Z2230,Z2230⟩⟩,⟨⟨Z182,Z3462,Z182,Z182⟩,⟨Z927,Z4452,Z927,Z927⟩,⟨(R u29 Z1565 29),Z5143,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2333 45),Z6655,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z328,Z3719,Z328,Z328⟩,⟨Z1122,Z4656,Z1122,Z1122⟩,⟨Z1818,Z5420,Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z504,Z4032,Z504,Z504⟩,⟨(R u93 Z1299 93),Z4842,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z5589,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7459 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 (R Z3261 u125 125) 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4235,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1451,(R Z5029 u103 103),Z1451,Z1451⟩,⟨(R u60 Z2250 60),(R (R Z6299 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z247,Z3527,Z247,Z247⟩,⟨Z979,Z4517,Z979,Z979⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5210,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2386 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u40 Z360 40),Z3813,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1148,Z4746,Z1148,Z1148⟩,⟨(R u40 Z1837 40),Z5455,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2591 49),Z7323,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z524,Z4083,Z524,Z524⟩,⟨Z1337,(R Z4876 u103 103),Z1337,Z1337⟩,⟨(R u109 Z2110 109),Z5638,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2949 60),(R (R Z7486 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3337,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z746 u16 16),Z4346,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),Z5068,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2281,(R (R Z6331 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨Z282,Z3574,Z282,Z282⟩,⟨(R u84 Z1033 84),Z4556,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5237,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6936 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨Z1187,Z4773,Z1187,Z1187⟩,⟨(R u45 Z1873 45),Z5489,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2664 84),(R (R Z7419 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z548,Z4132,Z548,Z548⟩,⟨Z1360,Z4922,Z1360,Z1360⟩,⟨Z2170,Z5693,Z2170,Z2170⟩,⟨(R u60 Z3008 60),Z7735,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u60 Z3074 60) u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z579,Z4170,Z579,Z579⟩,⟨Z1402,Z4970,Z1402,Z1402⟩,⟨Z2213,Z5768,Z2213,Z2213⟩⟩,⟨⟨(R Z166 u20 20),Z3432,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z900,Z4423,Z900,Z900⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5122,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2315 109),(R Z6567 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z308,Z3642,Z308,Z308⟩,⟨(R u93 Z1088 93),(R Z4624 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1770,(R Z5277 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z489,Z4014,Z489,Z489⟩,⟨Z1254,Z4821,Z1254,Z1254⟩,⟨(R u40 Z1983 40),(R Z5551 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2770,(R (R Z7442 u16 16) u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨Z35,(R u126 (R Z3208 u125 125) 126),Z35,Z35⟩,⟨Z607,Z4216,Z607,Z607⟩,⟨Z1425,Z5003,Z1425,Z1425⟩,⟨Z2236,(R Z5981 u24 24),Z2236,Z2236⟩⟩,⟨⟨(R u84 Z186 84),Z3467,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z953,Z4472,Z953,Z953⟩,⟨(R u93 Z1582 93),(R Z5157 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2357 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z334,Z3735,Z334,Z334⟩,⟨Z1128,Z4733,Z1128,Z1128⟩,⟨(R u40 Z1823 40),Z5432,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2553 113),(R Z7277 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z508,Z4055,Z508,Z508⟩,⟨Z1310,(R Z4851 u103 103),Z1310,Z1310⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5600 u103 103),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u56 (R u40 Z2852 40) 56),(R (R Z7470 u16 16) u80 80),(R u56 (R u40 Z2852 40) 56),(R u56 (R u40 Z2852 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3300 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z692 u16 16),Z4318,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1468 29),Z5037,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2255,(R (R Z6305 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨Z258,Z3533,Z258,Z258⟩,⟨(R u84 Z1016 84),(R Z4524 u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1653 u80 80),Z5215,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2409 109),(R Z6822 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z385,Z3835,Z385,Z385⟩,⟨(R Z1170 u24 24),Z4755,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1848,Z5459,Z1848,Z1848⟩,⟨(R u113 Z2605 113),Z7343,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z531,(R Z4092 u103 103),Z531,Z531⟩,⟨Z1347,Z4884,Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z5657,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2971 u62 62),(R Z7636 u24 24),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z767,Z4352,Z767,Z767⟩,⟨(R u93 Z1490 93),Z5093,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2291 u124 124),(R (R Z6339 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z286,Z3581,Z286,Z286⟩,⟨(R u84 Z1037 84),Z4564,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1735,Z5241,Z1735,Z1735⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6941 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z463,Z3980,Z463,Z463⟩,⟨Z1195,Z4778,Z1195,Z1195⟩,⟨(R Z1920 u103 103),Z5516,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z555,Z4140,Z555,Z555⟩,⟨Z1374,Z4926,Z1374,Z1374⟩,⟨Z2177,(R Z5717 u103 103),Z2177,Z2177⟩,⟨(R u127 Z3038 127),Z7785,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 (R u29 Z3124 29) 45),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z586 u16 16),Z4196,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1408,Z4974,Z1408,Z1408⟩,⟨Z2218,(R Z5790 u103 103),Z2218,Z2218⟩⟩,⟨⟨Z174,Z3439,Z174,Z174⟩,⟨(R Z907 u20 20),Z4432,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1534 93),Z5131,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2321 109),Z6591,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z315,Z3680,Z315,Z315⟩,⟨Z1102,(R Z4629 u103 103),Z1102,Z1102⟩,⟨Z1789,(R Z5285 u103 103),Z1789,Z1789⟩,⟨Z2522,(R Z7127 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z496,Z4022,Z496,Z496⟩,⟨(R u29 Z1266 29),Z4829,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1996,(R Z5559 u103 103),Z1996,Z1996⟩,⟨(R u126 Z2780 126),(R (R Z7447 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3244 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z614 u80 80),(R Z4222 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1434 u20 20),Z5007,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2240,(R (R Z6043 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨Z218,Z3493,Z218,Z218⟩,⟨(R Z959 u20 20),Z4487,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5165 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6779 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z348 u103 103),Z3758,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1137,Z4738,Z1137,Z1137⟩,⟨Z1828,Z5436,Z1828,Z1828⟩,⟨(R u113 Z2557 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,⟨Z1322,Z4859,Z1322,Z1322⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5617 u103 103),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u113 Z2921 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z88,Z3320,Z88,Z88⟩,⟨Z715,Z4325,Z715,Z715⟩,⟨(R u29 Z1472 29),Z5060,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2261 60),(R (R Z6311 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z264,Z3542,Z264,Z264⟩,⟨(R u84 Z1022 84),Z4530,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1657 u80 80),Z5224,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2421 109),Z6863,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3857,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1175,(R Z4760 u103 103),Z1175,Z1175⟩,⟨Z1859,(R Z5473 u103 103),Z1859,Z1859⟩,⟨(R u113 Z2615 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z539,Z4101,Z539,Z539⟩,⟨Z1352,Z4907,Z1352,Z1352⟩,⟨Z2157,(R Z5672 u103 103),Z2157,Z2157⟩,⟨(R u126 Z2989 126),(R Z7640 u24 24),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3372,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z773 u80 80),Z4376,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1496 93),Z5097,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2298 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z290,Z3613,Z290,Z290⟩,⟨(R u84 Z1041 84),(R Z4589 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1751,(R Z5250 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2506 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z471,Z3990,Z471,Z471⟩,⟨Z1199,Z4802,Z1199,Z1199⟩,⟨(R u40 Z1937 40),(R Z5524 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2714 113),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z559,Z4147,Z559,Z559⟩,⟨Z1382,Z4931,Z1382,Z1382⟩,⟨Z2184,(R Z5725 u103 103),Z2184,Z2184⟩,(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 Z3197 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z591 u16 16),Z4202,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1412,(R Z4983 u103 103),Z1412,Z1412⟩,⟨Z2223,Z5802,Z2223,Z2223⟩⟩,⟨⟨Z178,Z3455,Z178,Z178⟩,⟨(R u84 Z922 84),Z4447,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1554 29),Z5139,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6639,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z319,Z3713,Z319,Z319⟩,⟨(R Z1117 u24 24),Z4651,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1813 u103 103),Z5293,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z500,Z4027,Z500,Z500⟩,⟨(R u93 Z1286 93),Z4833,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2034 40),Z5567,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u56 Z2794 56),(R (R Z7454 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3255 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4231,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 Z1444 84),(R Z5021 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 Z2245 60),(R (R Z6234 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3500,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z969 84),Z4495,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1606,Z5173,Z1606,Z1606⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6786 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R Z352 u103 103),Z3763,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1144,Z4742,Z1144,Z1144⟩,⟨Z1833,Z5445,Z1833,Z1833⟩,⟨(R u49 Z2587 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z518,Z4076,Z518,Z518⟩,⟨Z1330,(R Z4868 u103 103),Z1330,Z1330⟩,⟨(R u45 Z2084 45),(R Z5625 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3327,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z721 u80 80),Z4332,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1476 29),Z5064,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2273,(R (R Z6323 u16 16) u80 80),Z2273,Z2273⟩⟩,⟨⟨Z275,Z3566,Z275,Z275⟩,⟨(R u84 Z1028 84),Z4534,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5229,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6932 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1180,Z4769,Z1180,Z1180⟩,⟨Z1868,(R Z5481 u103 103),Z1868,Z1868⟩,⟨Z2628,(R (R Z7412 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z544,Z4122,Z544,Z544⟩,⟨Z1356,(R Z4913 u103 103),Z1356,Z1356⟩,⟨Z2161,(R Z5680 u103 103),Z2161,Z2161⟩,⟨(R Z2996 u124 124),(R Z7671 u24 24),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3393,Z139,Z139⟩,⟨(R u49 (R u1 Z846 1) 49),Z4384,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),Z5106,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),(R Z6451 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z294,Z3617,Z294,Z294⟩,⟨(R u29 Z1051 29),Z4596,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1755,Z5259,Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z475,Z4002,Z475,Z475⟩,⟨(R u84 Z1232 84),Z4807,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1967,Z5532,Z1967,Z1967⟩,⟨(R Z2731 u125 125),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z563,(R Z4158 u103 103),Z563,Z563⟩,⟨Z1389,Z4954,Z1389,Z1389⟩,⟨Z2188,Z5733,Z2188,Z2188⟩,(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u60 Z3068 60),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z573,Z4166,Z573,Z573⟩,⟨Z1396,Z4967,Z1396,Z1396⟩,⟨Z2210,(R Z5761 u103 103),Z2210,Z2210⟩⟩,⟨⟨Z163,Z3422,Z163,Z163⟩,⟨(R u113 (R u65 Z875 65) 113),Z4402,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),Z5118,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2312 45),Z6559,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z300,Z3633,Z300,Z300⟩,⟨(R u93 Z1077 93),Z4604,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1762,(R Z5269 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2515 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z483,Z4008,Z483,Z483⟩,⟨Z1241,(R Z4818 u103 103),Z1241,Z1241⟩,⟨(R Z1974 u104 104),Z5537,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2759 u62 62),(R (R Z7439 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 (R Z3205 u125 125) 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z601,Z4210,Z601,Z601⟩,⟨Z1419,(R Z4994 u103 103),Z1419,Z1419⟩,⟨Z2231,(R (R Z5970 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨(R u84 Z183 84),Z3463,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z928,Z4469,Z928,Z928⟩,⟨(R u29 Z1567 29),(R Z5149 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2334 45),Z6675,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z329,Z3722,Z329,Z329⟩,⟨Z1124,Z4673,Z1124,Z1124⟩,⟨(R u40 Z1819 40),Z5424,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2550 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z505,Z4050,Z505,Z505⟩,⟨Z1304,Z4843,Z1304,Z1304⟩,⟨(R u40 Z2039 40),(R Z5590 u103 103),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u56 Z2841 56),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 (R Z3263 u125 125) 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4236,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1453 84),(R Z5030 u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u60 Z2252 60),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z249,Z3528,Z249,Z249⟩,⟨Z980,Z4519,Z980,Z980⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5211,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2393 45),Z6800,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u40 Z366 40),Z3823,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1160,Z4751,Z1160,Z1160⟩,⟨Z1838,(R Z5456 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2602 113),(R Z7336 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z525,Z4084,Z525,Z525⟩,⟨Z1341,(R Z4877 u103 103),Z1341,Z1341⟩,⟨(R u109 Z2115 109),Z5654,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2950 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3339,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z747 u16 16),Z4349,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),Z5088,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2283,(R (R Z6334 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨Z283,Z3575,Z283,Z283⟩,⟨(R u84 Z1034 84),(R Z4557 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5238,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2484 u80 80),(R (R Z6937 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z459,Z3974,Z459,Z459⟩,⟨Z1190,Z4775,Z1190,Z1190⟩,⟨(R u109 Z1905 109),Z5494,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2670 84),(R (R Z7421 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z550,Z4134,Z550,Z550⟩,⟨Z1368,Z4923,Z1368,Z1368⟩,⟨Z2174,Z5708,Z2174,Z2174⟩,⟨(R u60 Z3009 60),Z7738,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u60 Z3075 60) u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z580,Z4171,Z580,Z580⟩,⟨Z1404,(R Z4971 u103 103),Z1404,Z1404⟩,⟨Z2214,Z5769,Z2214,Z2214⟩⟩,⟨⟨(R Z167 u20 20),Z3433,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z901,Z4426,Z901,Z901⟩,⟨(R u93 Z1531 93),Z5127,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2317 109),Z6575,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z309,Z3644,Z309,Z309⟩,⟨Z1091,(R Z4625 u103 103),Z1091,Z1091⟩,⟨Z1782,Z5278,Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z491,Z4015,Z491,Z491⟩,⟨(R u29 Z1255 29),Z4826,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z1984 40),Z5552,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u126 Z2777 126),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 (R Z3209 u125 125) 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z611,Z4218,Z611,Z611⟩,⟨(R u60 Z1426 60),(R Z5004 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2237,(R Z5983 u24 24),Z2237,Z2237⟩⟩,⟨⟨(R u84 Z187 84),Z3488,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z954,(R Z4482 u103 103),Z954,Z954⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5158,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6764 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z340,Z3737,Z340,Z340⟩,⟨Z1131,Z4734,Z1131,Z1131⟩,⟨(R u40 Z1824 40),Z5433,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2554 113),Z7283,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z509,Z4062,Z509,Z509⟩,⟨Z1315,Z4852,Z1315,Z1315⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5603,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7471 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z3306 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z693 u16 16),Z4320,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1469 29),Z5042,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2256 60),(R (R Z6306 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z261,Z3536,Z261,Z261⟩,⟨(R u84 Z1019 84),Z4526,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1654,Z5216,Z1654,Z1654⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6830,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z400 u80 80),Z3847,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1171 u24 24),Z4756,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1852,(R Z5465 u103 103),Z1852,Z1852⟩,⟨(R u113 Z2612 113),(R Z7382 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z532,Z4095,Z532,Z532⟩,⟨Z1348,Z4889,Z1348,Z1348⟩,⟨Z2133,Z5658,Z2133,Z2133⟩,⟨(R u126 Z2978 126),(R Z7637 u24 24),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3355,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z768,Z4370,Z768,Z768⟩,⟨(R u93 Z1491 93),(R Z5094 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2293 u124 124),(R (R Z6341 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z287,Z3589,Z287,Z287⟩,⟨(R u84 Z1038 84),Z4567,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1736,Z5242,Z1736,Z1736⟩,⟨(R u49 Z2490 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z465,Z3982,Z465,Z465⟩,⟨Z1196,Z4779,Z1196,Z1196⟩,⟨Z1924,Z5521,Z1924,Z1924⟩,⟨(R u49 Z2688 49),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z556,Z4142,Z556,Z556⟩,⟨Z1375,Z4928,Z1375,Z1375⟩,⟨Z2178,Z5718,Z2178,Z2178⟩,(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 (R u29 Z3125 29) 45),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z587 u16 16),Z4198,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1409,Z4979,Z1409,Z1409⟩,⟨Z2219,(R Z5791 u103 103),Z2219,Z2219⟩⟩,⟨⟨(R u84 Z175 84),Z3451,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z908,(R Z4438 u103 103),Z908,Z908⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5132,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2322 109),Z6595,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z316,Z3707,Z316,Z316⟩,⟨Z1105,(R Z4630 u103 103),Z1105,Z1105⟩,⟨Z1799,(R Z5286 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2524 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z497,Z4023,Z497,Z497⟩,⟨(R u29 Z1267 29),(R Z4830 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2003,(R Z5560 u103 103),Z2003,Z2003⟩,⟨(R Z2783 u120 120),(R (R Z7450 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3245 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z615,(R Z4223 u103 103),Z615,Z615⟩,⟨Z1440,(R Z5013 u103 103),Z1440,Z1440⟩,⟨Z2241,(R Z6055 u24 24),Z2241,Z2241⟩⟩,⟨⟨(R u65 Z221 65),Z3495,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z960 u20 20),Z4491,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1593 93),(R Z5166 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2362 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z349 u103 103),Z3759,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1139,Z4739,Z1139,Z1139⟩,⟨(R u40 Z1829 40),Z5437,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2558 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z513,Z4071,Z513,Z513⟩,⟨Z1327,(R Z4860 u103 103),Z1327,Z1327⟩,⟨(R u56 (R u40 Z2049 40) 56),Z5618,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u113 Z2927 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3321,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z718 u80 80),Z4326,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),Z5061,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2262 60),(R (R Z6314 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z267,Z3560,Z267,Z267⟩,⟨(R u84 Z1024 84),Z4531,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1658 u80 80),Z5226,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6902 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3858,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1177,Z4761,Z1177,Z1177⟩,⟨(R Z1865 u104 104),Z5474,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2616 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z541,Z4102,Z541,Z541⟩,⟨Z1353,Z4909,Z1353,Z1353⟩,⟨Z2158,Z5673,Z2158,Z2158⟩,⟨(R u126 Z2990 126),(R Z7641 u24 24),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3382,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z774 u80 80),Z4377,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5103,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2299 45),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z291,Z3614,Z291,Z291⟩,⟨Z1042,(R Z4591 u103 103),Z1042,Z1042⟩,⟨Z1752,Z5252,Z1752,Z1752⟩,⟨(R u113 Z2507 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z472,Z3992,Z472,Z472⟩,⟨Z1200,Z4804,Z1200,Z1200⟩,⟨Z1949,Z5525,Z1949,Z1949⟩,⟨(R u113 Z2719 113),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z560,Z4150,Z560,Z560⟩,⟨Z1383,Z4932,Z1383,Z1383⟩,⟨Z2185,(R Z5726 u103 103),Z2185,Z2185⟩,(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 Z3198 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z593,Z4203,Z593,Z593⟩,⟨Z1413,Z4985,Z1413,Z1413⟩,⟨Z2224,(R Z5817 u103 103),Z2224,Z2224⟩⟩,⟨⟨(R u84 Z179 84),Z3456,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z923 84),Z4449,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1555 29),(R Z5140 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2329,Z6643,Z2329,Z2329⟩⟩,⟨⟨Z320,Z3715,Z320,Z320⟩,⟨(R Z1118 u24 24),Z4653,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1814 u103 103),Z5298,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z501,Z4028,Z501,Z501⟩,⟨(R u93 Z1287 93),Z4838,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2035 40),Z5572,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u56 Z2797 56),(R (R Z7455 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R Z3258 u125 125) 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4232,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1445,Z5022,Z1445,Z1445⟩,⟨Z2246,(R (R Z6235 u16 16) u80 80),Z2246,Z2246⟩⟩,⟨⟨(R u65 Z233 65),Z3503,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z970 84),Z4496,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5178,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2382,(R (R Z6788 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z353,Z3764,Z353,Z353⟩,⟨Z1145,(R Z4743 u103 103),Z1145,Z1145⟩,⟨Z1834,(R Z5446 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z519,Z4078,Z519,Z519⟩,⟨Z1333,Z4869,Z1333,Z1333⟩,⟨(R u45 Z2089 45),(R Z5626 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2939 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3328,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z722,(R Z4338 u103 103),Z722,Z722⟩,⟨(R u29 Z1477 29),(R Z5065 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2275,(R (R Z6326 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z276,Z3569,Z276,Z276⟩,⟨(R u84 Z1029 84),Z4535,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5230,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2467,(R (R Z6933 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1181,Z4770,Z1181,Z1181⟩,⟨(R Z1869 u104 104),(R Z5482 u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7413 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z545,Z4123,Z545,Z545⟩,⟨Z1357,Z4914,Z1357,Z1357⟩,⟨Z2162,(R Z5681 u103 103),Z2162,Z2162⟩,⟨Z2999,(R Z7676 u24 24),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z141,Z3395,Z141,Z141⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4390 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),(R Z5107 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2304 45),(R (R Z6490 u24 24) u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z295,Z3618,Z295,Z295⟩,⟨(R u29 Z1056 29),Z4599,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1756,(R Z5260 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z476,Z4003,Z476,Z476⟩,⟨(R u84 Z1233 84),Z4808,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1969,Z5533,Z1969,Z1969⟩,⟨Z2734,(R (R Z7434 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z565,(R Z4159 u103 103),Z565,Z565⟩,⟨Z1390,Z4955,Z1390,Z1390⟩,⟨Z2189,Z5738,Z2189,Z2189⟩,(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u60 Z3072 60),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z574,Z4167,Z574,Z574⟩,⟨Z1400,Z4968,Z1400,Z1400⟩,⟨Z2211,(R Z5762 u103 103),Z2211,Z2211⟩⟩,⟨⟨(R Z164 u20 20),Z3427,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4403,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5119 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2313 109),Z6563,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z304,Z3639,Z304,Z304⟩,⟨(R u93 Z1082 93),(R Z4621 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1763,Z5270,Z1763,Z1763⟩,⟨(R u113 Z2516 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z486,Z4010,Z486,Z486⟩,⟨(R u84 Z1244 84),Z4819,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1975,Z5545,Z1975,Z1975⟩,⟨(R u126 Z2768 126),(R (R Z7440 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 (R Z3206 u125 125) 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z605,Z4211,Z605,Z605⟩,⟨(R u60 Z1420 60),Z4995,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2232,(R (R Z5971 u16 16) u80 80),Z2232,Z2232⟩⟩,⟨⟨(R u84 Z184 84),Z3464,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z934,Z4470,Z934,Z934⟩,⟨(R u93 Z1580 93),Z5151,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2336 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z331,Z3724,Z331,Z331⟩,⟨Z1125,Z4675,Z1125,Z1125⟩,⟨Z1821,Z5425,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z7211,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z506,Z4052,Z506,Z506⟩,⟨Z1307,Z4844,Z1307,Z1307⟩,⟨(R u56 (R u40 Z2040 40) 56),Z5593,(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,⟨(R u56 (R u40 Z2843 40) 56),(R (R Z7468 u16 16) u80 80),(R u56 (R u40 Z2843 40) 56),(R u56 (R u40 Z2843 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 (R u126 Z3293 126) 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4314,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1456 84),(R Z5031 u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2253,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2253,Z2253⟩⟩,⟨⟨Z250,Z3530,Z250,Z250⟩,⟨Z982,(R Z4522 u103 103),Z982,Z982⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5213,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2395 45),Z6809,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3829,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1167,Z4753,Z1167,Z1167⟩,⟨Z1846,Z5457,Z1846,Z1846⟩,⟨(R u113 Z2603 113),(R Z7338 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z528,(R Z4090 u103 103),Z528,Z528⟩,⟨Z1342,(R Z4878 u103 103),Z1342,Z1342⟩,⟨(R u109 Z2116 109),(R Z5655 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2961 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3341,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z748 u16 16),Z4350,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),Z5089,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2286,(R (R Z6335 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨Z284,Z3578,Z284,Z284⟩,⟨(R u84 Z1035 84),(R Z4559 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1712,(R Z5239 u103 103),Z1712,Z1712⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6939 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z460,Z3976,Z460,Z460⟩,⟨Z1192,(R Z4776 u103 103),Z1192,Z1192⟩,⟨(R u109 Z1906 109),Z5512,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z551,Z4136,Z551,Z551⟩,⟨Z1369,Z4924,Z1369,Z1369⟩,⟨Z2175,(R Z5709 u103 103),Z2175,Z2175⟩,⟨(R Z3025 u63 63),Z7748,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u60 Z3077 60) u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z581,Z4172,Z581,Z581⟩,⟨Z1406,Z4972,Z1406,Z1406⟩,⟨Z2215,Z5774,Z2215,Z2215⟩⟩,⟨⟨Z172,Z3434,Z172,Z172⟩,⟨(R Z905 u20 20),Z4427,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1532 93),Z5129,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2318 109),Z6579,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z310,Z3651,Z310,Z310⟩,⟨Z1095,(R Z4627 u103 103),Z1095,Z1095⟩,⟨Z1783,Z5279,Z1783,Z1783⟩,⟨(R u113 Z2520 113),(R Z7111 u24 24),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z492,(R Z4019 u103 103),Z492,Z492⟩,⟨(R u29 Z1260 29),Z4827,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 Z1987 40),Z5553,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u126 Z2778 126),(R (R Z7444 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3242 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z612 u80 80),Z4219,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1429 60),Z5005,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2238,Z6015,Z2238,Z2238⟩⟩,⟨⟨Z189,Z3489,Z189,Z189⟩,⟨(R Z957 u20 20),(R Z4483 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1590 93),Z5159,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z6766,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z343,Z3741,Z343,Z343⟩,⟨Z1133,Z4736,Z1133,Z1133⟩,⟨(R u40 Z1825 40),Z5434,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2555 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z510,Z4064,Z510,Z510⟩,⟨Z1316,Z4853,Z1316,Z1316⟩,⟨(R u40 Z2045 40),(R Z5609 u103 103),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u49 Z2895 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z694 u16 16),Z4322,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1470 29),Z5058,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2258 60),(R (R Z6307 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z262,Z3538,Z262,Z262⟩,⟨(R u84 Z1020 84),Z4527,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1655 u80 80),Z5217,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2412 109),Z6841,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3854,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1172 u24 24),Z4757,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1853,Z5466,Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z533,Z4099,Z533,Z533⟩,⟨Z1349,Z4904,Z1349,Z1349⟩,⟨Z2136,(R Z5664 u103 103),Z2136,Z2136⟩,⟨(R u126 Z2979 126),(R Z7638 u24 24),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3357,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z771 u80 80),Z4373,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1493 93),Z5095,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2294 u124 124),(R (R Z6343 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z288,Z3591,Z288,Z288⟩,⟨(R u84 Z1039 84),Z4571,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1737,Z5247,Z1737,Z1737⟩,⟨(R u49 Z2497 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z466,Z3983,Z466,Z466⟩,⟨Z1197,Z4800,Z1197,Z1197⟩,⟨Z1934,Z5522,Z1934,Z1934⟩,⟨(R u113 Z2708 113),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z557,Z4144,Z557,Z557⟩,⟨Z1380,(R Z4929 u103 103),Z1380,Z1380⟩,⟨Z2182,Z5719,Z2182,Z2182⟩,(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z3195 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z588 u16 16),Z4199,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1410,Z4980,Z1410,Z1410⟩,⟨Z2220,Z5796,Z2220,Z2220⟩⟩,⟨⟨Z176,Z3452,Z176,Z176⟩,⟨(R u84 Z920 84),(R Z4439 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5133,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2324 109),(R Z6599 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z317,Z3708,Z317,Z317⟩,⟨Z1114,(R Z4631 u103 103),Z1114,Z1114⟩,⟨Z1800,(R Z5287 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2525 49),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z498,Z4025,Z498,Z498⟩,⟨Z1278,Z4831,Z1278,Z1278⟩,⟨(R u40 Z2032 40),(R Z5561 u103 103),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2787,(R (R Z7451 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3246 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z616 u80 80),(R Z4224 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u84 Z1441 84),Z5015,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2242,(R (R Z6110 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z226 65),Z3496,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z967 84),Z4493,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5167 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z350 u103 103),Z3760,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1142,Z4740,Z1142,Z1142⟩,⟨(R u40 Z1830 40),Z5438,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2578 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z515,Z4072,Z515,Z515⟩,⟨Z1328,Z4862,Z1328,Z1328⟩,⟨(R u56 (R u40 Z2050 40) 56),Z5619,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R u113 Z2928 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3323,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z719 u80 80),Z4330,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1474 29),Z5062,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2270,(R (R Z6315 u16 16) u80 80),Z2270,Z2270⟩⟩,⟨⟨Z269,Z3563,Z269,Z269⟩,⟨(R u84 Z1026 84),Z4532,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5227 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,Z6907,Z2435,Z2435⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3860,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1178,Z4762,Z1178,Z1178⟩,⟨(R Z1866 u104 104),Z5475,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2617 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z542,Z4103,Z542,Z542⟩,⟨Z1354,Z4910,Z1354,Z1354⟩,⟨Z2159,Z5674,Z2159,Z2159⟩,⟨(R u126 Z2991 126),(R (R Z7642 u24 24) u64 64),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3384,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z776,Z4378,Z776,Z776⟩,⟨Z1500,Z5104,Z1500,Z1500⟩,⟨(R u45 Z2300 45),Z6387,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z292,Z3615,Z292,Z292⟩,⟨(R u29 Z1044 29),(R Z4592 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,Z5253,Z1753,Z1753⟩,⟨(R u113 Z2508 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z473,Z3994,Z473,Z473⟩,⟨(R u84 Z1228 84),(R Z4805 u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1956,Z5526,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z561,Z4152,Z561,Z561⟩,⟨Z1384,Z4952,Z1384,Z1384⟩,⟨Z2186,(R Z5727 u103 103),Z2186,Z2186⟩,(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u126 Z3199 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z594,Z4204,Z594,Z594⟩,⟨Z1414,Z4986,Z1414,Z1414⟩,⟨Z2225,(R Z5818 u103 103),Z2225,Z2225⟩⟩,⟨⟨Z180,Z3458,Z180,Z180⟩,⟨(R u84 Z924 84),Z4450,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1556 29),Z5141,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2330 45),Z6647,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z322,Z3716,Z322,Z322⟩,⟨(R Z1119 u24 24),Z4654,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1815,Z5418,Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z502,Z4030,Z502,Z502⟩,⟨(R u93 Z1292 93),Z4840,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z5587,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u127 Z2828 127),(R (R Z7457 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 (R Z3259 u125 125) 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4233,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u84 Z1447 84),Z5023,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u60 Z2248 60),(R (R Z6295 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3505,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z971 84),Z4515,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5208,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2383 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z354,Z3773,Z354,Z354⟩,⟨Z1146,Z4744,Z1146,Z1146⟩,⟨(R u40 Z1835 40),Z5448,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2589 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z521,Z4079,Z521,Z521⟩,⟨Z1335,Z4870,Z1335,Z1335⟩,⟨(R u45 Z2090 45),(R Z5627 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2942 u125 125),(R (R Z7484 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3333,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z724,(R Z4340 u103 103),Z724,Z724⟩,⟨(R u29 Z1483 29),Z5066,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2277,(R (R Z6327 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z277,Z3570,Z277,Z277⟩,⟨(R u84 Z1030 84),Z4536,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5235,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2473,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1184,Z4771,Z1184,Z1184⟩,⟨(R Z1870 u104 104),(R Z5483 u103 103),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7414 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z546,Z4124,Z546,Z546⟩,⟨Z1358,Z4915,Z1358,Z1358⟩,⟨Z2165,(R Z5682 u103 103),Z2165,Z2165⟩,⟨(R u60 Z3003 60),Z7690,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨Z146,Z3397,Z146,Z146⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4392 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),Z5108,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2305 45),Z6535,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z296,Z3619,Z296,Z296⟩,⟨(R u29 Z1057 29),Z4601,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1759,Z5261,Z1759,Z1759⟩,⟨(R u113 Z2512 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z477,Z4004,Z477,Z477⟩,⟨Z1235,Z4814,Z1235,Z1235⟩,⟨(R Z1971 u104 104),(R Z5534 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u56 Z2738 56),(R (R Z7435 u16 16) u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z567,(R Z4160 u103 103),Z567,Z567⟩,⟨Z1392,(R Z4958 u103 103),Z1392,Z1392⟩,⟨Z2198,(R Z5753 u103 103),Z2198,Z2198⟩,(R u60 Z3062 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39780 ok39780)
