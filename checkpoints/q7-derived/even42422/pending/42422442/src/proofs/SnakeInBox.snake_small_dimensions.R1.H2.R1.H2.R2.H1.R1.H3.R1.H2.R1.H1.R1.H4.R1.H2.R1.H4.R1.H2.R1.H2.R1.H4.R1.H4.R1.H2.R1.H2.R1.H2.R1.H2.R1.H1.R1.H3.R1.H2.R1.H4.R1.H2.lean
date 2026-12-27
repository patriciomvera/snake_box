import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s30680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774698305241579536) (lf 57349) (lf 57349)) (node (lf 8781505959783715618958) (lf 7379562404179991855128) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 129756131049668) (lf 8560081958509419560968) (lf 129756131049668) (lf 129756131049668)) (node (lf 62129856913457) (lf 1153040265016705092) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11611021451) (lf 1008913530458210348) (lf 11611021451) (lf 11611021451)) (node (lf 1499191) (lf 9371864818334892130348) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1153040261392826382) (lf 135804116066455) (lf 135804116066455)) (lf 7986815033)) (node (node (lf 963870385950048390) (lf 123158389325908) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564843) (lf 9371864822732938641460) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 9076590807967389319204) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490079)) (node (node (lf 7046897703) (lf 7379562399781945344016) (lf 7046897703) (lf 7046897703)) (node (lf 127008023060679) (lf 9372026963314640552008) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161893) (lf 9076861025044543668262) (lf 7584161893) (lf 7584161893)) (lf 3342673))) (node (node (node (lf 4630585349) (lf 918823943845543952) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605713) (lf 8855355973274968883224) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192781) (lf 8707754990291166740488) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347177) (lf 1099005860212703312) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956871) (lf 1008913530995081268) (lf 9731956871) (lf 9731956871)) (node (lf 101717107859607) (lf 7896017207143898185774) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 6494001593950499291158) (lf 6510288981) (lf 6510288981)) (lf 2097396)) (node (node (lf 119307280507017) (lf 6641512492847125954576) (lf 119307280507017) (lf 119307280507017)) (node (lf 1040447) (lf 900819986669961270) (lf 1040447) (lf 1040447)) (node (lf 1925351) (lf 9002893903664964468772) (lf 1925351) (lf 1925351)) (lf 3375413)) (node (node (lf 3154485291) (lf 8855355968876922372112) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 1144046255204073556) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1062946276331094064) (lf 16040960235) (lf 16040960235)) (lf 3490139))) (node (node (node (lf 13355786375) (lf 1144021517400522768) (lf 13355786375) (lf 13355786375)) (node (lf 864788446912544912) (lf 7895990184446622285868) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16309215443) (lf 9076473702282449567758) (lf 16309215443) (lf 16309215443)) (node (lf 1108019665060905138) (lf 1153056760912593012) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 97316511015049) (lf 918841539252813888) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655861) (lf 8855337970971087274030) (lf 3825655861) (lf 3825655861)) (node (lf 123159866572952) (lf 8560181045397803286550) (lf 123159866572952) (lf 123159866572952)) (lf 17249067249)) (node (node (lf 4362280977) (lf 774698306382430224) (lf 4362280977) (lf 4362280977)) (node (lf 1153027620231119024) (lf 900825484228100160) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709733) (lf 8707836070477622345764) (lf 15906709733) (lf 15906709733)) (lf 3522875)) (node (node (lf 11879686309) (lf 7379472332187444281368) (lf 11879686309) (lf 11879686309)) (node (lf 128106595147973) (lf 6789041405042750504968) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057823949) (lf 1153056756349190192) (lf 132507057823949) (lf 132507057823949)) (lf 3244399))) (node (node (node (lf 110510650499207) (lf 1008889885857701912) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339638579237) (lf 7379562415175108132908) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 792711605111881742) (lf 48934106488855) (lf 48934106488855)) (lf 140204310421719)) (node (node (lf 5838675991) (lf 963880282359513160) (lf 5838675991) (lf 5838675991)) (node (lf 101717107974297) (lf 7527136372163099492404) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 7969741127546529169444) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 127005875364007) (lf 7084360451406527102992) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 9371909865326282195008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 7969786164642314584102) (lf 7449927719) (lf 7449927719)) (lf 3260743)) (node (node (lf 131403519221931) (lf 9371729699350954491928) (lf 131403519221931) (lf 131403519221931)) (node (lf 1679563) (lf 9076536749378697986056) (lf 1679563) (lf 1679563)) (node (lf 16175194343) (lf 8781695115361749106744) (lf 16175194343) (lf 16175194343)) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 878297594512916496) (lf 286739) (lf 286739)) (node (lf 35737416622125) (lf 8265006119719660945432) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966907023) (lf 7305739390291907379208) (lf 14966907023) (lf 14966907023)) (node (lf 62129722499121) (lf 9076861041537218084932) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1417361) (lf 810743601377476654) (lf 1417361) (lf 1417361)) (node (lf 65424633159703) (lf 1144008871808499756) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 6493992586751244533782) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7852466233)) (node (node (lf 5972893719) (lf 1080981565829988419) (lf 5972893719) (lf 5972893719)) (node (lf 4362575917) (lf 8265105214304626065460) (lf 4362575917) (lf 4362575917)) (node (lf 17181712606) (lf 828752496758816804) (lf 17181712606) (lf 17181712606)) (lf 3326247)) (node (node (lf 7046832165) (lf 8265006115321614434320) (lf 7046832165) (lf 7046832165)) (node (lf 15503777927) (lf 1144026463994544204) (lf 15503777927) (lf 15503777927)) (node (lf 7584161865) (lf 7969822198936891752496) (lf 7584161865) (lf 7584161865)) (lf 3473749))) (node (node (node (lf 1543577607) (lf 79170474893328) (lf 1543577607) (lf 1543577607)) (node (lf 7583834161) (lf 1080947480969510936) (lf 7583834161) (lf 7583834161)) (node (lf 53331750363153) (lf 1071931485487497224) (lf 53331750363153) (lf 53331750363153)) (node (lf 9445818464107210014896) (lf 8707908156658962727000) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 783705509597364358) (lf 864791194952532022) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802505322663) (lf 7379517380278345973806) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288921) (lf 8560081966206000955414) (lf 6510288921) (lf 6510288921)) (lf 14093884496544902529118)) (node (node (lf 14564139161) (lf 7526956208386795044880) (lf 14564139161) (lf 14564139161)) (node (lf 12819292335) (lf 9371846809433940754486) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 8560181053094384680996) (lf 1990891) (lf 1990891)) (lf 3506485)) (node (node (lf 8633859947400709554314) (lf 1080943082922999824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 9372026976508780085344) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 1153040263674527792) (lf 16040943787) (lf 16040943787)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 819738699561877528) (lf 11208417415) (lf 11208417415)) (node (lf 1080969475564880016) (lf 7379508371979579588652) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 64327135158341) (lf 7231862345302922264590) (lf 64327135158341) (lf 64327135158341)) (lf 16443662517)) (node (node (lf 1237139) (lf 963875884313002048) (lf 1237139) (lf 1237139)) (node (lf 466999) (lf 8855355985369596788782) (lf 466999) (lf 466999)) (node (lf 778323) (lf 8707836062781040951318) (lf 778323) (lf 778323)) (lf 141304358904001)) (node (node (lf 1400995) (lf 9371720687753653223440) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 9371846814931498893376) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 8781695104366632828964) (lf 16443613413) (lf 16443613413)) (lf 3440961)) (node (node (lf 1062946280693907620) (lf 8264916047727113371672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128106595147913) (lf 6124994647185017716744) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676941) (lf 8560172056890246201400) (lf 15906676941) (lf 15906676941)) (lf 3375473))) (node (node (node (lf 900803498022609030) (lf 1144003925751349272) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11363716799950966136882) (lf 8265006130714777223212) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 103366625961301253300994070) (lf 9076590795872761413646) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 140204310323383)) (node (node (lf 100615582834835) (lf 1008916280780783688) (lf 100615582834835) (lf 100615582834835)) (node (lf 864792845495992472) (lf 8855301945472603127860) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8523604055) (lf 9002758795676143108132) (lf 8523604055) (lf 8523604055)) (lf 3326217)) (node (node (lf 1035927981531652258) (lf 7896017190651223769104) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026932878649893058) (lf 918844280784126024) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040927463) (lf 7969822193439333613606) (lf 16040927463) (lf 16040927463)) (lf 3408201)) (node (node (lf 105015240155279) (lf 7896017195049270280216) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388921925) (lf 7305658325498614562824) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194287) (lf 1153055657374416952) (lf 16175194287) (lf 16175194287)) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 819744752043212816) (lf 1335431) (lf 1335431)) (node (lf 3288719377) (lf 900803493995544600) (lf 3288719377) (lf 3288719377)) (node (lf 122059348295822) (lf 7305793433487435923464) (lf 122059348295822) (lf 122059348295822)) (node (lf 13577312605488242360368) (lf 8560262136579375169606) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 112161729937546) (lf 1144009973803499566) (lf 112161729937546) (lf 112161729937546)) (node (lf 93696104703966975552176150) (lf 8855446056262632734764) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348821) (lf 738672807629848598) (lf 53332287348821) (lf 53332287348821)) (lf 1693418338862694456)) (node (node (lf 5972893705) (lf 1080987068958376032) (lf 5972893705) (lf 5972893705)) (node (lf 4362592303) (lf 9372026952319524274228) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 8781478931584518651940) (lf 942181) (lf 942181)) (lf 3375405)) (node (node (lf 3825606665) (lf 900799095949033488) (lf 3825606665) (lf 3825606665)) (node (lf 48933166964805) (lf 8855446073854818779212) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080992019110461640) (lf 9076626843361478115376) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408215))) (node (node (node (lf 2617368583) (lf 1008895936393117712) (lf 2617368583) (lf 2617368583)) (node (lf 97318524526737) (lf 9371909843336049639448) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396644407632368042000) (lf 8707836055084459556872) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1990771) (lf 9076897081329353392216) (lf 1990771) (lf 1990771))) (node (node (lf 3288473615) (lf 1008913531129298998) (lf 3288473615) (lf 3288473615)) (node (lf 9076653869361651925142) (lf 864786791604420654) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509721) (lf 828744800177422358) (lf 123709622509721) (lf 123709622509721)) (lf 115457101795695841518534718)) (node (node (lf 778255) (lf 8855121781696298680336) (lf 778255) (lf 778255)) (node (lf 1581121) (lf 1008906378532257846) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 972867685371740196) (lf 1990819) (lf 1990819)) (lf 3424567)) (node (node (lf 90673421238059478307651620) (lf 9371909838938003128336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933703852041) (lf 882787998591647766) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129722466349) (lf 9076843016143592292400) (lf 62129722466349) (lf 62129722466349)) (lf 3162467))) (node (node (node (lf 1122313) (lf 878307490654584856) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 8264952087519248678956) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262711230546) (lf 8560027918612425900046) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 8523800691)) (node (node (lf 14161207443) (lf 1008911876090257472) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 8855446057362144362542) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844770111562) (lf 8781713111068560949270) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 17248821441)) (node (node (lf 98967590576290) (lf 7379481334988652527632) (lf 98967590576290) (lf 98967590576290)) (node (lf 1614019) (lf 8855355995265201438784) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 8781713118765142343716) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 61026049777679) (lf 6715398552731947221016) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 6125057697579801018376) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 8707755016679445807160) (lf 1957999) (lf 1957999)) (lf 3482023))) (node (node (node (lf 109961364504713) (lf 819749701120606252) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416622771) (lf 900814489111822380) (lf 12416622771) (lf 12416622771)) (node (lf 119311441748119) (lf 8707691943194918322190) (lf 119311441748119) (lf 119311441748119)) (lf 1144050111280365750)) (node (node (lf 118209782161559) (lf 1008918477656555596) (lf 118209782161559) (lf 118209782161559)) (node (lf 516157) (lf 7896107282434980642868) (lf 516157) (lf 516157)) (node (lf 1843423) (lf 7231916400593078714404) (lf 1843423) (lf 1843423)) (lf 3162391)) (node (node (lf 3288653861) (lf 7084369458605781860368) (lf 3288653861) (lf 3288653861)) (node (lf 12027736550504451858498) (lf 963880277192114248) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 1153022670817132582) (lf 16577847527) (lf 16577847527)) (lf 3375437)) (node (node (lf 131403384971431) (lf 7084369463003828371480) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947140) (lf 8707610875103090622472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 8560181070686570725444) (lf 16040911023) (lf 16040911023)) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 878307490117713936) (lf 1597579) (lf 1597579)) (node (lf 62125695688721) (lf 9371846792941266337816) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071978770662473870) (lf 8707745983091911983112) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192107185) (lf 1044953867785797712) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3154239495) (lf 900818892459933748) (lf 3154239495) (lf 3154239495)) (node (lf 135802102669491) (lf 7084360467899201519662) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288983) (lf 8781388851895389683734) (lf 6510288983) (lf 6510288983)) (lf 1040507)) (node (node (lf 10268893321) (lf 1144046257687216240) (lf 10268893321) (lf 10268893321)) (node (lf 516151) (lf 8265006136212335362102) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 7305793448880598712356) (lf 1925349) (lf 1925349)) (lf 3506477)) (node (node (lf 10920724719606016802824) (lf 9371846788543219826704) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57729796874311) (lf 1080981565829988436) (lf 57729796874311) (lf 57729796874311)) (node (lf 131957033582792) (lf 8560172052492199690288) (lf 131957033582792) (lf 131957033582792)) (lf 3359067))) (node (node (node (lf 4765048839) (lf 1080943082922860560) (lf 4765048839) (lf 4765048839)) (node (lf 132503030849681) (lf 7084333445201925619756) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728595) (lf 1153049057083326472) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 9076861061328427384936) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435957257) (lf 900825489529700416) (lf 5435957257) (lf 5435957257)) (node (lf 1515577) (lf 9371810776238875213870) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 882787995705966614) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1153061708850118846)) (node (node (lf 794649) (lf 6715389541134645952528) (lf 794649) (lf 794649)) (node (lf 141300197744825) (lf 8855446061760190873654) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852630117) (lf 1098968476817162276) (lf 7852630117) (lf 7852630117)) (lf 3391803)) (node (node (lf 11068532865974057410596) (lf 6420241640352802766872) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 99135754527523827993837576) (lf 828759096714264624) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132507057873101) (lf 9003083061446384140336) (lf 132507057873101) (lf 132507057873101)) (lf 3342691))) (node (node (node (lf 4899086345) (lf 83568521404440) (lf 4899086345) (lf 4899086345)) (node (lf 16308953267) (lf 819749695819005996) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 9076536752677232869390) (lf 1761367) (lf 1761367)) (lf 7986798679)) (node (node (lf 1482905) (lf 1144019869408149568) (lf 1482905) (lf 1482905)) (node (lf 532537) (lf 7527091336166825705524) (lf 532537) (lf 532537)) (node (lf 14899888330) (lf 6789149506826970382372) (lf 14899888330) (lf 14899888330)) (lf 3318163)) (node (node (lf 1368103) (lf 8264925050528321617936) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1080969471202066496) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 9076897052742051069988) (lf 7047274567) (lf 7047274567)) (lf 3293509)) (node (node (lf 91277957943850287122169870) (lf 783709903683698712) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262138234951729288) (lf 738665111048454152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13503521126143666995246) (lf 8560262128882793775160) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3375481))) (node (node (node (lf 1400971) (lf 94568939421740) (lf 1400971) (lf 1400971)) (node (lf 134702591025317) (lf 9371846803936382615596) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 1107963581578215438) (lf 119311441649815) (lf 119311441649815)) (lf 7986913385)) (node (node (lf 963853893275631750) (lf 1080976073842098252) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516139) (lf 918833285667848244) (lf 516139) (lf 516139)) (node (lf 2089183) (lf 8560081973902582349860) (lf 2089183) (lf 2089183)) (lf 3424537)) (node (node (lf 3825606695) (lf 7896026197850478526480) (lf 3825606695) (lf 3825606695)) (node (lf 12027736550504384708614) (lf 8265105225299742343240) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 8560262118987189125158) (lf 16577781927) (lf 16577781927)) (lf 3490125)) (node (node (lf 7010555477762724118670) (lf 7896026202248525037592) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124504285601153092) (lf 7231916385199915925512) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129856946281) (lf 1044942872669454404) (lf 62129856946281) (lf 62129856946281)) (lf 734170311808974864))))) (node (node (node (node (node (lf 90117) (lf 878296495001272336) (lf 90117) (lf 90117)) (node (lf 8781505959233624260750) (lf 7527136356769936703512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681671) (lf 8781442887394336833544) (lf 16040681671) (lf 16040681671)) (node (lf 62129856716849) (lf 8707908145663846449220) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13758505099) (lf 1080958479508570156) (lf 13758505099) (lf 13758505099)) (node (lf 31339772698647) (lf 963864884029325356) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 9076861011850404134926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986683961)) (node (node (lf 1253401) (lf 131948912214083) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 1008905279020630068) (lf 1466539) (lf 1466539)) (node (lf 141302345490649) (lf 1153018272636338212) (lf 141302345490649) (lf 141302345490649)) (lf 3211559)) (node (node (lf 7046750217) (lf 7527136352371890192400) (lf 7046750217) (lf 7046750217)) (node (lf 118210990497927) (lf 963882476215369804) (lf 118210990497927) (lf 118210990497927)) (node (lf 860261) (lf 7231952435987167510576) (lf 860261) (lf 860261)) (lf 3375445))) (node (node (node (lf 4630814725) (lf 918813493921603600) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446957) (lf 9371864807339775852568) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395921) (lf 972852292208951304) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057856689) (lf 1108013059601662032) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11745239183) (lf 1080962877555081268) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669479) (lf 8264952088618760306734) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 7305658333195195957270) (lf 5973385289) (lf 5973385289)) (lf 2097388)) (node (node (lf 119309428007063) (lf 6715299469142098378768) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575607) (lf 7896107283534492270646) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 9076680879959936892964) (lf 1990887) (lf 1990887)) (lf 3391797)) (node (node (lf 11745468587) (lf 9371864802941729341456) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 8855446079352376918102) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726091) (lf 1071953475720052784) (lf 15906726091) (lf 15906726091)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 774708756306296856) (lf 10134610055) (lf 10134610055)) (node (lf 1080969475564880044) (lf 8264925065921484406828) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134419) (lf 6125057700878335901710) (lf 14430134419) (lf 14430134419)) (lf 2007157)) (node (node (lf 11879456905) (lf 105564055699520) (lf 11879456905) (lf 11879456905)) (node (lf 4362543159) (lf 9371846805035894243374) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 1044917583902015510) (lf 778333) (lf 778333)) (lf 17249067233)) (node (node (lf 319523) (lf 7895981161854204739600) (lf 319523) (lf 319523)) (node (lf 140750441922744) (lf 7896107289032050409536) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443580645) (lf 9076770951952484466724) (lf 16443580645) (lf 16443580645)) (lf 3350935)) (node (node (lf 130304007577765) (lf 7527046284777389129752) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 8559928836122088685576) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177933) (lf 7305793459875714990136) (lf 16175177933) (lf 16175177933)) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 1008913529116033048) (lf 110511187370119) (lf 110511187370119)) (node (lf 64324987412517) (lf 7527136367765052981292) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 8560081961807954444302) (lf 65426915254295) (lf 65426915254295)) (lf 140204310421687)) (node (node (lf 47832447000599) (lf 963880284506996808) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719513) (lf 864790090139303988) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338135) (lf 8560036937906308562980) (lf 6510338135) (lf 6510338135)) (lf 3178761)) (node (node (lf 127005338427527) (lf 7379508356586416799760) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681115941660810297348) (lf 8855446067257749012544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 8560081975002093977638) (lf 7986798663) (lf 7986798663)) (lf 3293511)) (node (node (lf 105015240155303) (lf 7084360455804573614104) (lf 105015240155303) (lf 105015240155303)) (node (lf 1925323) (lf 1153011673687425032) (lf 1925323) (lf 1925323)) (node (lf 132507192058031) (lf 1153049060304551992) (lf 132507192058031) (lf 132507192058031)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810737552788455440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189365777) (lf 8855301930079440338968) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040648847) (lf 828737103596027912) (lf 16040648847) (lf 16040648847)) (node (lf 62129454063665) (lf 972886377069412422) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1679505) (lf 819750800632234030) (lf 1679505) (lf 1679505)) (node (lf 93694038668630720082395158) (lf 8265105209906579554348) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 6789140491931134230550) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7047159865)) (node (node (lf 48929945346057) (lf 1144031961552699459) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074925) (lf 8855401024664405458996) (lf 4094074925) (lf 4094074925)) (node (lf 17181712600) (lf 7969822192339821985828) (lf 17181712600) (lf 17181712600)) (lf 3375401)) (node (node (lf 3825508361) (lf 8855301925681393827856) (lf 3825508361) (lf 3825508361)) (node (lf 8486466154191170060422) (lf 8265105227498765598796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 860233) (lf 8560118009296671146032) (lf 860233) (lf 860233)) (lf 3490133))) (node (node (node (lf 2617319431) (lf 107212048072720) (lf 2617319431) (lf 2617319431)) (node (lf 7583703057) (lf 1143997876692221976) (lf 7583703057) (lf 7583703057)) (node (lf 62127843385361) (lf 1107960283043332104) (lf 62127843385361) (lf 62127843385361)) (node (lf 1085498367919587504) (lf 1153049062452035672) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1187857) (lf 963870386754863158) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 8264961095818015064110) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973286937) (lf 8707655918795945803798) (lf 5973286937) (lf 5973286937)) (lf 14093884496544902529086)) (node (node (lf 119309428007049) (lf 684626313834856464) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325175) (lf 7896125297933001785398) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 9002902910864219226148) (lf 1925315) (lf 1925315)) (lf 3522869)) (node (node (lf 1417261) (lf 1143993478645710864) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 738668412469018638) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071986469458493610) (lf 8707908134668730171440) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3473761))) (node (node (node (lf 13355901063) (lf 864774695634100248) (lf 13355901063) (lf 13355901063)) (node (lf 1080969475564863632) (lf 7527082324569524437036) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 64327403610181) (lf 7305649321597894688782) (lf 64327403610181) (lf 64327403610181)) (lf 16443547829)) (node (node (lf 1466515) (lf 963875879145463872) (lf 1466515) (lf 1466515)) (node (lf 3825655833) (lf 1008901980485746734) (lf 3825655833) (lf 3825655833)) (node (lf 778315) (lf 9076770944255903072278) (lf 778315) (lf 778315)) (lf 141304358772929)) (node (node (lf 1466531) (lf 6641611572038928285712) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 918839882737614912) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 9003056033251550101540) (lf 15906676933) (lf 15906676933)) (lf 3473729)) (node (node (lf 1433647) (lf 8855211858086892765208) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 7305586267904576503816) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676909) (lf 9002893914660080746552) (lf 15906676909) (lf 15906676909)) (lf 3408241))) (node (node (node (lf 109960827576454) (lf 1143997876692082712) (lf 109960827576454) (lf 109960827576454)) (node (lf 11363716799950764785700) (lf 8855301941074556616748) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103367511432038939215151126) (lf 1153018271159943182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204310192311)) (node (node (lf 118207768879251) (lf 112155823800387) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717040857240) (lf 9371810779537410097204) (lf 101717040857240) (lf 101717040857240)) (node (lf 778327) (lf 9076545771971115532324) (lf 778327) (lf 778327)) (lf 3162383)) (node (node (lf 1035923583015338118) (lf 8264952072126085890064) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125357748953282) (lf 8265060189303468556360) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577798375) (lf 8560118003799113007142) (lf 16577798375) (lf 16577798375)) (lf 3424585)) (node (node (lf 131404458762415) (lf 8264952076524132401176) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928551710789) (lf 747672310303211528) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718443) (lf 1153056756886061112) (lf 17114718443) (lf 17114718443)) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 819734301515366416) (lf 1597575) (lf 1597575)) (node (lf 7583703087) (lf 7896107267041817853976) (lf 7583703087) (lf 7583703087)) (node (lf 130855441318030) (lf 882780299124572168) (lf 130855441318030) (lf 130855441318030)) (node (lf 13577312604388730732592) (lf 1153040265150922822) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1171471) (lf 819754099167117364) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 9371954890327439704108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603593) (lf 7969732112650693017622) (lf 48934106603593) (lf 48934106603593)) (lf 13872483031964266987576)) (node (node (lf 5973155865) (lf 1144037461594194016) (lf 5973155865) (lf 5973155865)) (node (lf 532543) (lf 7379562420672666271798) (lf 532543) (lf 532543)) (node (lf 827459) (lf 9002839860469435924516) (lf 827459) (lf 827459)) (lf 3391789)) (node (node (lf 7046897713) (lf 7896107262643771342864) (lf 7046897713) (lf 7046897713)) (node (lf 57729259987013) (lf 9371954907919625748556) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957033582820) (lf 1153022671488221232) (lf 131957033582820) (lf 131957033582820)) (lf 3424599))) (node (node (node (lf 4764852231) (lf 1008885487811190800) (lf 4764852231) (lf 4764852231)) (node (lf 132503030849709) (lf 8855446045267516456984) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226405969936) (lf 1153040260990173192) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7986913395) (lf 1153055659521900632) (lf 7986913395) (lf 7986913395))) (node (node (lf 5435957263) (lf 1080963977066709046) (lf 5435957263) (lf 5435957263)) (node (lf 9076626847213796245654) (lf 7896071250339426730030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441666201) (lf 8560117995003019984918) (lf 119311441666201) (lf 119311441666201)) (lf 141304358953199)) (node (node (lf 1288081174635397134) (lf 9371630615761105649680) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4362543153) (lf 1080963973643927606) (lf 4362543153) (lf 4362543153)) (node (lf 8929278100447367282850) (lf 1044925280483409956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506487)) (node (node (lf 11068532859376786292772) (lf 8855446040869469945872) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 57729796874249) (lf 747687706351681572) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930162339885) (lf 1153049059767681072) (lf 59930162339885) (lf 59930162339885)) (lf 3195235))) (node (node (node (lf 1140924423) (lf 900809545872900120) (lf 1140924423) (lf 1140924423)) (node (lf 12148170899) (lf 8855247897879028072492) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623812) (lf 8707601871202370748430) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8523800679)) (node (node (lf 1253523) (lf 1008913531800387648) (lf 1253523) (lf 1253523)) (node (lf 466997) (lf 9371954891426951331886) (lf 466997) (lf 466997)) (node (lf 1827027) (lf 9076861016248450646038) (lf 1827027) (lf 1827027)) (lf 141303419248833)) (node (node (lf 1026919682631049378) (lf 7527055287578597376016) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 9371864829330008408128) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 9003074047650059616292) (lf 15369543845) (lf 15369543845)) (lf 3178821)) (node (node (lf 91276186993368266130636814) (lf 7084333434206809341976) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044953874296258756) (lf 6493992579054663139336) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 69826572574827) (lf 1044936275599687736) (lf 69826572574827) (lf 69826572574827)) (lf 3506545))) (node (node (node (lf 1138699) (lf 864785697394393132) (lf 1138699) (lf 1138699)) (node (lf 134702591025331) (lf 7896107278036934131756) (lf 134702591025331) (lf 134702591025331)) (node (lf 122610110881991) (lf 9002839848374808018958) (lf 122610110881991) (lf 122610110881991)) (lf 1144050111280234678)) (node (node (lf 118209782145171) (lf 1008918473160097859) (lf 118209782145171) (lf 118209782145171)) (node (lf 499763) (lf 8265042163909842763828) (lf 499763) (lf 499763)) (node (lf 17114603743) (lf 7305703376888051138596) (lf 17114603743) (lf 17114603743)) (lf 3227927)) (node (node (lf 3825524773) (lf 7379517363785671557136) (lf 3825524773) (lf 3825524773)) (node (lf 12027664485213765386246) (lf 1008916274136907848) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911047) (lf 8560172046994641551398) (lf 16040911047) (lf 16040911047)) (lf 3391821)) (node (node (lf 105015105872015) (lf 7379517368183718068248) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249052440094493458500) (lf 9076545756577952743432) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 17114718383) (lf 8707755023276515573828) (lf 17114718383) (lf 17114718383)) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 900799095143424016) (lf 1335443) (lf 1335443)) (node (lf 4362477613) (lf 918817892505059352) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 891787498379329544) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363561) (lf 1062968266563715152) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9961448974183116652550) (lf 900827139937992756) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015777091751) (lf 7379508373079091216430) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 9002749780780306956310) (lf 5973401673) (lf 5973401673)) (lf 17248985325)) (node (node (lf 12416393367) (lf 1144046255204073539) (lf 12416393367) (lf 12416393367)) (node (lf 8523341879) (lf 8855301946572114755638) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 882795692287361060) (lf 1990885) (lf 1990885)) (lf 3522861)) (node (node (lf 10920940896786177097736) (lf 918813494458548240) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 44535120453641) (lf 1144031961552699476) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957033566408) (lf 891809488611885104) (lf 131957033566408) (lf 131957033566408)) (lf 3391835))) (node (node (node (lf 9597689991) (lf 1080971122617221136) (lf 9597689991) (lf 9597689991)) (node (lf 106114751766673) (lf 7379481350381815316524) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 9076861008551869251592) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 9076870070726705397868) (lf 16577880275) (lf 16577880275))) (node (node (lf 5436219409) (lf 900825483422752832) (lf 5436219409) (lf 5436219409)) (node (lf 35737953558581) (lf 7527172397661583638574) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866687640) (lf 7969876227838769135638) (lf 123159866687640) (lf 123159866687640)) (lf 1153061708849987774)) (node (node (lf 532497) (lf 7084324422609508073488) (lf 532497) (lf 532497)) (node (lf 141300197744817) (lf 9371954895824997842998) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693637) (lf 1107975676206120996) (lf 7315693637) (lf 7315693637)) (lf 3440955)) (node (node (lf 11879686315) (lf 6641602569237720039448) (lf 11879686315) (lf 11879686315)) (node (lf 99135754527527676485877768) (lf 1107982273611743280) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726093) (lf 9076870037741356564528) (lf 15906726093) (lf 15906726093)) (lf 3457387))) (node (node (node (lf 4899151881) (lf 963853888912908312) (lf 4899151881) (lf 4899151881)) (node (lf 16308920467) (lf 7896026213243641315372) (lf 16308920467) (lf 16308920467)) (node (lf 48934106587207) (lf 1153011674090078222) (lf 48934106587207) (lf 48934106587207)) (lf 7986667575)) (node (node (lf 12080840850) (lf 1144019866924638272) (lf 12080840850) (lf 12080840850)) (node (lf 4362543129) (lf 8264961099116549947444) (lf 4362543129) (lf 4362543129)) (node (lf 6510321749) (lf 7231871364596804927524) (lf 6510321749) (lf 6510321749)) (lf 3326211)) (node (node (lf 3691372583) (lf 8855220860888101011472) (lf 3691372583) (lf 3691372583)) (node (lf 46734412161093) (lf 1144019866924777536) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 1153056755543883812) (lf 7047274535) (lf 7047274535)) (lf 3162439)) (node (node (lf 91277957943850287122137102) (lf 7895990173451506008088) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044953874296258696) (lf 7969732104954111623176) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175194347) (lf 8707836081472738623544) (lf 16175194347) (lf 16175194347)) (lf 3408249))) (node (node (node (lf 1663115) (lf 963864889196724268) (lf 1663115) (lf 1663115)) (node (lf 16443187381) (lf 918828887621337132) (lf 16443187381) (lf 16443187381)) (node (lf 135804250415255) (lf 8560262105793049591822) (lf 135804250415255) (lf 135804250415255)) (lf 7986913369)) (node (node (lf 963870386017198226) (lf 1144026463994478659) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 417835) (lf 7896125296833490157620) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 8707655926492527198244) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 3288653833) (lf 8264961079325340647440) (lf 3288653833) (lf 3288653833)) (node (lf 14430052551) (lf 9371909869724328706120) (lf 14430052551) (lf 14430052551)) (node (lf 15503777959) (lf 1153040263003439142) (lf 15503777959) (lf 15503777959)) (lf 3178833)) (node (node (lf 8781505959783715651750) (lf 8264961083723387158552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285802504260) (lf 7305703361494888349704) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129856946257) (lf 1062957271447371844) (lf 62129856946257) (lf 62129856946257)) (lf 684626312694005776))))) (node (node (node (node (node (lf 155653) (lf 783715955024183312) (lf 155653) (lf 155653)) (node (lf 1450033) (lf 864774696976515096) (lf 1450033) (lf 1450033)) (node (lf 13624729743) (lf 1153018270757289992) (lf 13624729743) (lf 13624729743)) (node (lf 62129722695761) (lf 9003056050843736145988) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1417355) (lf 1080958476085649452) (lf 1417355) (lf 1417355)) (node (lf 65424767508519) (lf 1008900880974118956) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 9003083042754686468110) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7852597337)) (node (node (lf 1677910025) (lf 139646433132611) (lf 1677910025) (lf 1677910025)) (node (lf 12752142506) (lf 1080962874132299828) (lf 12752142506) (lf 12752142506)) (node (lf 15101313240) (lf 7231952429390097743908) (lf 15101313240) (lf 15101313240)) (lf 3227943)) (node (node (lf 3825606693) (lf 864770298930003984) (lf 3825606693) (lf 3825606693)) (node (lf 15503909063) (lf 1008918473160163404) (lf 15503909063) (lf 15503909063)) (node (lf 7584161865) (lf 7305739412282139934768) (lf 7584161865) (lf 7584161865)) (lf 3391829))) (node (node (node (lf 1105927) (lf 918841536031588368) (lf 1105927) (lf 1105927)) (node (lf 62125695672337) (lf 963853888913047576) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418129) (lf 1044909887320621064) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347121) (lf 140753058463824) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11745222795) (lf 1080962874132160564) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 8855247898978539700270) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385241) (lf 9076545764274534137878) (lf 5973385241) (lf 5973385241)) (lf 1999084)) (node (node (lf 12416393353) (lf 7084234350616960499728) (lf 12416393353) (lf 12416393353)) (node (lf 12953575599) (lf 8265042165009354391606) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 891802891542118436) (lf 1892547) (lf 1892547)) (lf 3424565)) (node (node (lf 11745452171) (lf 963849490866536464) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 9371954913417183887446) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 8560262124484747264048) (lf 15906726059) (lf 15906726059)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 783715955561054232) (lf 11208351879) (lf 11208351879)) (node (lf 1080961229026328720) (lf 8855220876281263800364) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16309182611) (lf 6493992582353198022670) (lf 16309182611) (lf 16309182611)) (lf 7852564565)) (node (node (lf 96766755192968) (lf 105558753960000) (lf 96766755192968) (lf 96766755192968)) (node (lf 4362543159) (lf 918829987132964910) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 1062931982679932950) (lf 761939) (lf 761939)) (lf 17249067201)) (node (node (lf 1351843) (lf 8264916043329066860560) (lf 1351843) (lf 1351843)) (node (lf 140750441922736) (lf 8265042170506912530496) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638241477) (lf 1153040262869221412) (lf 15638241477) (lf 15638241477)) (lf 3375425)) (node (node (lf 15906250925) (lf 774702704428941336) (lf 15906250925) (lf 15906250925)) (node (lf 128107668906183) (lf 8707502788712033533960) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175177901) (lf 882806687403638840) (lf 16175177901) (lf 16175177901)) (lf 3309935))) (node (node (node (lf 110511187435657) (lf 1080947480969109528) (lf 110511187435657) (lf 110511187435657)) (node (lf 11363464596172608782372) (lf 864785692092792876) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 65426780905495) (lf 8781442890692871716878) (lf 65426780905495) (lf 65426780905495)) (lf 135805995245751)) (node (node (lf 5838921751) (lf 1008916278633300040) (lf 5838921751) (lf 5838921751)) (node (lf 106115288703129) (lf 7896071253637961613364) (lf 106115288703129) (lf 106115288703129)) (node (lf 8523620447) (lf 8707610890496253411364) (lf 8523620447) (lf 8523620447)) (lf 3211529)) (node (node (lf 127005875298439) (lf 7527082309176361648144) (lf 127005875298439) (lf 127005875298439)) (node (lf 125907840344261) (lf 9371954901322555981888) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 9076590809066900946982) (lf 7986798631) (lf 7986798631)) (lf 3342663)) (node (node (lf 97318524477583) (lf 7379508360984463310872) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663115) (lf 6494001586253917896712) (lf 1663115) (lf 1663115)) (node (lf 17114734831) (lf 9076861034940148318264) (lf 17114734831) (lf 17114734831)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 810727102260609040) (lf 1138823) (lf 1138823)) (node (lf 62125695688749) (lf 9371810764144247308312) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040845455) (lf 8560117987306438590472) (lf 16040845455) (lf 16040845455)) (node (lf 13577312605488510992432) (lf 1044943972181082182) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13758734481) (lf 864786796906020910) (lf 13758734481) (lf 13758734481)) (node (lf 93696104730989123407855654) (lf 8855401020266358947884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 7231862349700968775702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1693418338862825560)) (node (node (lf 48932092846103) (lf 1080987066810892384) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564735) (lf 8855446060660679245876) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 8560118002699601379364) (lf 843877) (lf 843877)) (lf 3424553)) (node (node (lf 7046897701) (lf 9371810759746200797200) (lf 7046897701) (lf 7046897701)) (node (lf 1646665) (lf 8855401037858544992332) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 8707691961886615994416) (lf 132506789404873) (lf 132506789404873)) (lf 3539285))) (node (node (node (lf 4764803079) (lf 963849490866397200) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446929) (lf 8265105198911463276568) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192721) (lf 140746615816200) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731804336) (lf 9076861052532334362712) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1140973577) (lf 1008906383028650038) (lf 1140973577) (lf 1140973577)) (node (lf 7010591510958326464662) (lf 7379562416274619760686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103971162662587912732344344) (lf 9076590800270807924758) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 14093884496544902398014)) (node (node (lf 972878684850667656) (lf 7895891089861657165840) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325167) (lf 8265060179407863906358) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 9076689887159191650340) (lf 1925283) (lf 1925283)) (lf 3359031)) (node (node (lf 26941055131685) (lf 8265105194513416765456) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 882783600545136654) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 8781695110963702595632) (lf 1941613) (lf 1941613)) (lf 3490145))) (node (node (node (lf 13356032135) (lf 864780748853870616) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 810742496564248620) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 738668409583337486) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134706416615604)) (node (node (lf 1728659) (lf 963877535526600768) (lf 1728659) (lf 1728659)) (node (lf 4362543157) (lf 1080959575597416494) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 1153040261929697302) (lf 680011) (lf 680011)) (lf 17248952545)) (node (node (lf 1351717) (lf 6715398548333900709904) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 7896125303430559924288) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 9076843009546522525732) (lf 15906676901) (lf 15906676901)) (lf 3506497)) (node (node (lf 26941189316623) (lf 9371720692151699734552) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502109321) (lf 675614716265152520) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906480301) (lf 891813886658396216) (lf 15906480301) (lf 15906480301)) (lf 3441009))) (node (node (node (lf 109961364447366) (lf 783720904101576748) (lf 109961364447366) (lf 109961364447366)) (node (lf 11363716799950966136868) (lf 9371810775139363586092) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119311441748167) (lf 7969822180245194080270) (lf 119311441748167) (lf 119311441748167)) (lf 135805189939383)) (node (node (lf 100615582834823) (lf 112163272949836) (lf 100615582834823) (lf 100615582834823)) (node (lf 105565532897432) (lf 7527172400960118521908) (lf 105565532897432) (lf 105565532897432)) (node (lf 1040479) (lf 1153012775078117412) (lf 1040479) (lf 1040479)) (lf 3244303)) (node (node (lf 1035927981061849222) (lf 8855247882485865283600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125358017388738) (lf 8855355999663247949896) (lf 125358017388738) (lf 125358017388738)) (node (lf 15638257863) (lf 8707691956389057855526) (lf 15638257863) (lf 15638257863)) (lf 3457353)) (node (node (lf 131403519221903) (lf 8855247886883911794712) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132727140421) (lf 7969741112153366380552) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943791) (lf 891820483728162884) (lf 16040943791) (lf 16040943791)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 864780748316999696) (lf 1204363) (lf 1204363)) (node (lf 35737416622097) (lf 8265042148516679974936) (lf 35737416622097) (lf 35737416622097)) (node (lf 130856783528078) (lf 7969876220142187741192) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192107241) (lf 8707908146763358076998) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3154255887) (lf 864790095440904244) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 9372026947921477763116) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 8560027923010472411158) (lf 5973401685) (lf 5973401685)) (lf 1693418338057388088)) (node (node (lf 48932092846089) (lf 1144037459110920259) (lf 48932092846089) (lf 48932092846089)) (node (lf 8523358271) (lf 7527136373262611120182) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 9076626836764408348708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440941)) (node (node (lf 7046832137) (lf 8265042144118633463824) (lf 7046832137) (lf 7046832137)) (node (lf 40136939708425) (lf 9372026965513663807564) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 7305793455477668479024) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490135))) (node (node (node (lf 2617434119) (lf 1008913528579162128) (lf 2617434119) (lf 2617434119)) (node (lf 106114751783057) (lf 9371954879332323426328) (lf 106114751783057) (lf 106114751783057)) (node (lf 12396716473473078722576) (lf 8707908112678497615880) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16577896691) (lf 1153056759033544792) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398543) (lf 1144014371850010678) (lf 44533509398543) (lf 44533509398543)) (node (lf 9076653869361651826838) (lf 8265006131814288850990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622395033) (lf 9076626829067826954262) (lf 123709622395033) (lf 123709622395033)) (lf 141304358887615)) (node (node (lf 204817) (lf 6420241635954756255760) (lf 204817) (lf 204817)) (node (lf 11806208975238779568176) (lf 8265105215404137693238) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 1062939679261327396) (lf 1876069) (lf 1876069)) (lf 3522871)) (node (node (lf 11068532865974057410602) (lf 9371954874934276915216) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 57730333745161) (lf 792723702625468452) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429734148749317144620) (lf 8781713125362212110384) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3228003))) (node (node (node (lf 1140924421) (lf 900827138058944536) (lf 1140924421) (lf 1140924421)) (node (lf 16308936883) (lf 9371756731943835041836) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262509879364) (lf 8781388847497343172622) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8523800663)) (node (node (lf 12147957907) (lf 1080969474624847936) (lf 12147957907) (lf 12147957907)) (node (lf 3825639449) (lf 7084369478396991160372) (lf 3825639449) (lf 3825639449)) (node (lf 1827019) (lf 1153056754604359702) (lf 1827019) (lf 1827019)) (lf 1157564758318907584)) (node (node (lf 125355869642914) (lf 783705505637187600) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663171) (lf 963875879145603136) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 9076861023945032040484) (lf 7449944167) (lf 7449944167)) (lf 3195205)) (node (node (lf 91277957943850287122169894) (lf 7379481339386699038744) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 972888033719779464) (lf 6789140484234552836104) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826572574767) (lf 1062950674377605176) (lf 69826572574767) (lf 69826572574767)) (lf 3252619))) (node (node (node (lf 2885804043) (lf 864785690951942188) (lf 2885804043) (lf 2885804043)) (node (lf 16443154611) (lf 8265042159511796252716) (lf 16443154611) (lf 16443154611)) (node (lf 135804653084887) (lf 9076626824669780443150) (lf 135804653084887) (lf 135804653084887)) (lf 1112522164304265398)) (node (node (lf 118209782145159) (lf 1008918479804039244) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 8855337974269622157364) (lf 499755) (lf 499755)) (node (lf 1827031) (lf 792723699739787300) (lf 1827031) (lf 1827031)) (lf 3277079)) (node (node (lf 2617548809) (lf 7527091316375616405520) (lf 2617548809) (lf 2617548809)) (node (lf 12027736542807803314182) (lf 1080973869248577608) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 8560181054193896308774) (lf 16040911015) (lf 16040911015)) (lf 3440973)) (node (node (lf 131404458746023) (lf 7527091320773662916632) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124497688531386436) (lf 1153012773199069192) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9372026984762366017710) (lf 9002902928456405270596) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 900809545336029200) (lf 1597587) (lf 1597587)) (node (lf 3288702993) (lf 7896125281440327368728) (lf 3288702993) (lf 3288702993)) (node (lf 62127843418185) (lf 7969885227341442498568) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074417) (lf 1062977062656868432) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 96216999387275) (lf 1008905283517022260) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015777091735) (lf 7527082325669036064814) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401625) (lf 9076536757075279380502) (lf 5973401625) (lf 5973401625)) (lf 17181868268)) (node (node (lf 14563877015) (lf 6346364587667236257808) (lf 14563877015) (lf 14563877015)) (node (lf 516143) (lf 9371810780636921724982) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 7969876235535350530084) (lf 1876163) (lf 1876163)) (lf 3359023)) (node (node (lf 10920940896786848186376) (lf 7896125277042280857616) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 57730333745223) (lf 1080987063388209236) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 8560181059691454447664) (lf 7449976939) (lf 7449976939)) (lf 3440987))) (node (node (node (lf 10134560903) (lf 1144003925214478352) (lf 10134560903) (lf 10134560903)) (node (lf 132504104607917) (lf 7527055302971760164908) (lf 132504104607917) (lf 132504104607917)) (node (lf 7718215763) (lf 1153056753664835592) (lf 7718215763) (lf 7718215763)) (node (lf 16577880243) (lf 9076897092324469669996) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956873) (lf 900827140743299136) (lf 9731956873) (lf 9731956873)) (node (lf 3825655861) (lf 900815588623450158) (lf 3825655861) (lf 3825655861)) (node (lf 119311374549144) (lf 8560172038198548529174) (lf 119311374549144) (lf 119311374549144)) (lf 1153061708313116862)) (node (node (lf 794641) (lf 7379472327789397770256) (lf 794641) (lf 794641)) (node (lf 141300197695665) (lf 9372026953419035902006) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564549) (lf 140748494864420) (lf 7852564549) (lf 7852564549)) (lf 3473723)) (node (node (lf 130304007577771) (lf 6715389545532692463640) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485861384) (lf 891820486613844036) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726061) (lf 1153052358302613552) (lf 15906726061) (lf 15906726061)) (lf 3195245))) (node (node (node (lf 79791760533807327459983364) (lf 963877532842246168) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8929043885775664726162) (lf 8264961094718503436332) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 52232775721031) (lf 6789194530728616263694) (lf 52232775721031) (lf 52232775721031)) (lf 69826975031351)) (node (node (lf 1237015) (lf 1144021520621748288) (lf 1237015) (lf 1237015)) (node (lf 466969) (lf 8855256909476329340980) (lf 466969) (lf 466969)) (node (lf 6510321741) (lf 7305658340891777351716) (lf 6510321741) (lf 6510321741)) (lf 3449251)) (node (node (lf 88859811120685952352403462) (lf 9371729694952907980816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412128261) (lf 8265105220901695832128) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986864231) (lf 6789194543922755797030) (lf 7986864231) (lf 7986864231)) (lf 3211591)) (node (node (lf 97318524510375) (lf 8264925054926368129048) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044953874296242312) (lf 8560027915313891016712) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507192090799) (lf 8781623057767711047736) (lf 132507192090799) (lf 132507192090799)) (lf 3424633))) (node (node (node (lf 13624270987) (lf 1008900885470511148) (lf 13624270987) (lf 13624270987)) (node (lf 16443154597) (lf 8265060173910305767468) (lf 16443154597) (lf 16443154597)) (node (lf 118211661586583) (lf 9002983963562884136974) (lf 118211661586583) (lf 118211661586583)) (lf 7986913337)) (node (node (lf 7896026202252887867526) (lf 117653516222531) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11585104751533025017898) (lf 8265060178308352278580) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321745) (lf 8781442902787499622436) (lf 6510321745) (lf 6510321745)) (lf 3408159)) (node (node (lf 7046832167) (lf 8855256889685120040976) (lf 7046832167) (lf 7046832167)) (node (lf 15503794375) (lf 8855446071655795523656) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 8707908129171172032550) (lf 1908841) (lf 1908841)) (lf 3211601)) (node (node (lf 8781442908838841073806) (lf 8855256894083166552088) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15906480331) (lf 792708306576998408) (lf 15906480331) (lf 15906480331)) (node (lf 62129856946225) (lf 140750642348100) (lf 62129856946225) (lf 62129856946225)) (lf 878285499884830736))))) (node (node (node (node (node (lf 286731) (lf 783705504496336912) (lf 286731) (lf 286731)) (node (lf 3288719405) (lf 7896071238244798824472) (lf 3288719405) (lf 3288719405)) (node (lf 16040681615) (lf 7231952413996934955016) (lf 16040681615) (lf 16040681615)) (node (lf 62129722695729) (lf 9076843027138708570180) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1679499) (lf 1144008874291871788) (lf 1679499) (lf 1679499)) (node (lf 65424767508503) (lf 1080958476085788716) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 6125057705276382412822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7852597305)) (node (node (lf 3825410071) (lf 1008923970718318659) (lf 3825410071) (lf 3825410071)) (node (lf 4362575925) (lf 1144013269855010868) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668568) (lf 7305739405685070168100) (lf 140752589668568) (lf 140752589668568)) (lf 3309863)) (node (node (lf 3288637449) (lf 7896071233846752313360) (lf 3288637449) (lf 3288637449)) (node (lf 14430036103) (lf 1080976068271833164) (lf 14430036103) (lf 14430036103)) (node (lf 925801) (lf 828759093828583472) (lf 925801) (lf 925801)) (lf 3424597))) (node (node (node (lf 1006706695) (lf 89619862028304) (lf 1006706695) (lf 1006706695)) (node (lf 4362477585) (lf 1008889885857841176) (lf 4362477585) (lf 4362477585)) (node (lf 62128917192777) (lf 1062924286098538504) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419314353) (lf 1071986461069115472) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11745222791) (lf 1144013272338382900) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 9371756733043346669614) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288969) (lf 6789194535126662774806) (lf 6510288969) (lf 6510288969)) (lf 2089087)) (node (node (lf 14563877001) (lf 7379382255796850196496) (lf 14563877001) (lf 14563877001)) (node (lf 17114341567) (lf 8855337975369133785142) (lf 17114341567) (lf 17114341567)) (node (lf 1892515) (lf 7969885242734605287460) (lf 1892515) (lf 1892515)) (lf 3473717)) (node (node (lf 15772016811) (lf 1008885487811330064) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 9372026971011221946454) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 9076770958549554233392) (lf 16040943819) (lf 16040943819)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 819744752580083736) (lf 13355835527) (lf 13355835527)) (node (lf 8855301943827497320592) (lf 7084360466799689891884) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1089988771729391762) (lf 6789140487533087719438) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7852433461)) (node (node (lf 1204243) (lf 107215269298240) (lf 1204243) (lf 1204243)) (node (lf 3825655833) (lf 8265060175009817395246) (lf 3825655833) (lf 3825655833)) (node (lf 761931) (lf 8560262110191096102934) (lf 761931) (lf 761931)) (lf 141304358904033)) (node (node (lf 1368227) (lf 8855211853688846254096) (lf 1368227) (lf 1368227)) (node (lf 140750441873584) (lf 8855337980866691924032) (lf 140750441873584) (lf 140750441873584)) (node (lf 15638241445) (lf 8707908128071660404772) (lf 15638241445) (lf 15638241445)) (lf 3408193)) (node (node (lf 15906218149) (lf 7895981166252251250712) (lf 15906218149) (lf 15906218149)) (node (lf 119310502125705) (lf 9076437670186895654920) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057627309) (lf 7969876246530466807864) (lf 132507057627309) (lf 132507057627309)) (lf 3342703))) (node (node (node (lf 83572548509830) (lf 1080947480969371672) (lf 83572548509830) (lf 83572548509830)) (node (lf 93091568025198314593337380) (lf 7896071249239915102252) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 9002803819577788989454) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204310323415)) (node (node (lf 84023517546404981246148614) (lf 1008916274136809539) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565532897460) (lf 8265006135112823734324) (lf 105565532897460) (lf 105565532897460)) (node (lf 794719) (lf 8781397866791225835556) (lf 794719) (lf 794719)) (lf 3227913)) (node (node (lf 819750800901554310) (lf 810727103401459728) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112163609419970) (lf 9372026958916594040896) (lf 112163609419970) (lf 112163609419970)) (node (lf 6912794663) (lf 1153018272770555942) (lf 6912794663) (lf 6912794663)) (lf 3375433)) (node (node (lf 131403519221927) (lf 7527082313574408159256) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 6789149491433807593480) (lf 1679437) (lf 1679437)) (node (lf 140203907735727) (lf 9076897063737167347768) (lf 140203907735727) (lf 140203907735727)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 878300893047848976) (lf 1204359) (lf 1204359)) (node (lf 4362477615) (lf 7527172385566955733016) (lf 4362477615) (lf 4362477615)) (node (lf 130856783528134) (lf 8707691939896383438856) (lf 130856783528134) (lf 130856783528134)) (node (lf 13577312605488510795824) (lf 1062958370958999622) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1679533) (lf 1008901984982138926) (lf 1679533) (lf 1679533)) (node (lf 93696104730989123407855638) (lf 9371909854331165917228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 7305649325995941199894) (lf 1777753) (lf 1777753)) (lf 1693418338862825528)) (node (node (lf 3825410057) (lf 1080987063388209219) (lf 3825410057) (lf 3825410057)) (node (lf 4362592311) (lf 9371954894725486215220) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 8707691955289546227748) (lf 876645) (lf 876645)) (lf 3522857)) (node (node (lf 7046733833) (lf 7527172381168909221904) (lf 7046733833) (lf 7046733833)) (node (lf 44535120453701) (lf 9371909871923351961676) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789388489) (lf 8781478938181588418608) (lf 132506789388489) (lf 132506789388489)) (lf 3359063))) (node (node (node (lf 1543626759) (lf 963877532305375248) (lf 1543626759) (lf 1543626759)) (node (lf 106114751783085) (lf 8855401009271242670104) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396716473473078755400) (lf 8560262102494514708488) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1153054011597586608) (lf 1153052360986968152) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 44531361898505) (lf 1008906378532118582) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925158) (lf 7527136368864564609070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 1153018271696814102) (lf 123709622509769) (lf 123709622509769)) (lf 14093884496544365527102)) (node (node (lf 188431) (lf 8264825971336519286800) (lf 188431) (lf 188431)) (node (lf 1144019871287656622) (lf 8855355989767643299894) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1990851) (lf 1153030367264423972) (lf 1990851) (lf 1990851)) (lf 3408183)) (node (node (lf 11068316686594672508964) (lf 8855401004873196158992) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 57730333810761) (lf 738672810515529750) (lf 57730333810761) (lf 57730333810761)) (node (lf 59930564993069) (lf 9003056039848619868208) (lf 59930564993069) (lf 59930564993069)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 864774695835664408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 7896017206044386557996) (lf 3691421747) (lf 3691421747)) (node (lf 12544200349672429731908) (lf 7969732108252646506510) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2023543)) (node (node (lf 12013723795) (lf 1008911880586788928) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 8265105211006091182126) (lf 4362543157) (lf 4362543157)) (node (lf 1007699) (lf 9076843001849941131286) (lf 1007699) (lf 1007699)) (lf 17248952513)) (node (node (lf 3557138469) (lf 7084333429808762830864) (lf 3557138469) (lf 3557138469)) (node (lf 680003) (lf 8265060184905422045248) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1153049058962374692) (lf 16443547845) (lf 16443547845)) (lf 3522881)) (node (node (lf 61026184060967) (lf 6641611576436974796824) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 8707538817509052563464) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855504637150434525356) (lf 8560181064089500958776) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3457393))) (node (node (node (lf 900803498022609030) (lf 810742501865848876) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 101716973740197) (lf 7527172396562072010796) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 8560117990604973473806) (lf 135804250415315) (lf 135804250415315)) (lf 1144050111280365782)) (node (node (lf 118207768879239) (lf 963882476215304259) (lf 118207768879239) (lf 118207768879239)) (node (lf 105565532881048) (lf 900818887158333492) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101321431) (lf 6789194542823244169252) (lf 15101321431) (lf 15101321431)) (lf 3326223)) (node (node (lf 8486322024707295297670) (lf 9371756716550672252944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 9371864833728054919240) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 9076626837863919976486) (lf 15638257831) (lf 15638257831)) (lf 3539273)) (node (node (lf 96218744414351) (lf 9371756720948718764056) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 8560036922513145774088) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 7969885260326791331908) (lf 17114718439) (lf 17114718439)) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 864770297789153296) (lf 1335435) (lf 1335435)) (node (lf 62126769446959) (lf 8855337958876459368472) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783495310) (lf 8560172030501967134728) (lf 130856783495310) (lf 130856783495310)) (node (lf 141303419363565) (lf 9076861042636729712710) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3154239499) (lf 878307492533633076) (lf 3154239499) (lf 3154239499)) (node (lf 101717107957911) (lf 6715425586424339398702) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 8707601875600417259542) (lf 48934106603545) (lf 48934106603545)) (lf 1693417238545760312)) (node (node (lf 10330573028832560988168) (lf 1144037463741677664) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228309039) (lf 864791189650931766) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 1153022670682914852) (lf 1892581) (lf 1892581)) (lf 3457325)) (node (node (lf 7046897673) (lf 8855337954478412857360) (lf 7046897673) (lf 7046897673)) (node (lf 48933703852103) (lf 1008923970718318676) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108541542600) (lf 882802289357127728) (lf 128108541542600) (lf 128108541542600)) (lf 3277145))) (node (node (node (lf 4764917767) (lf 1080953530431176720) (lf 4764917767) (lf 4764917767)) (node (lf 132504104607919) (lf 9372026936926361485336) (lf 132504104607919) (lf 132504104607919)) (node (lf 101553901350691461164236816) (lf 9076842994153359736840) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16443662547) (lf 8781713156148537688168) (lf 16443662547) (lf 16443662547))) (node (node (lf 3288473609) (lf 900825483422728227) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 8855301942174068244526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687688) (lf 7305793441184017317910) (lf 123159866687688) (lf 123159866687688)) (lf 1153061708850118878)) (node (node (lf 532505) (lf 6641602564839673528336) (lf 532505) (lf 532505)) (node (lf 106115691389105) (lf 8855401025763917086774) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 1071946878650286116) (lf 7047258181) (lf 7047258181)) (lf 3359035)) (node (node (lf 11068532865973856059428) (lf 9372026932528314974224) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 99135754527527676485877828) (lf 792724802137096230) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175177963) (lf 9076861030542101807152) (lf 16175177963) (lf 16175177963)) (lf 3309923))) (node (node (node (lf 1677860873) (lf 918817891968114712) (lf 1677860873) (lf 1677860873)) (node (lf 12282388627) (lf 7379517379178834346028) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262711230532) (lf 9002749776382260445198) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 8523800631)) (node (node (lf 1482899) (lf 1080969471201927232) (lf 1482899) (lf 1482899)) (node (lf 4362543129) (lf 7379517383576880857140) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 6494001601647080685604) (lf 1728715) (lf 1728715)) (lf 3187075)) (node (node (lf 125356406513826) (lf 7895990169053459496976) (lf 125356406513826) (lf 125356406513826)) (node (lf 1728707) (lf 1008911876090396736) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 1153051257985663012) (lf 7986815079) (lf 7986815079)) (lf 3227973)) (node (node (lf 91277957880799342247591950) (lf 7527055291976643887128) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044945627757707400) (lf 7305649318299359805448) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503584177088541573222) (lf 1071957873766563896) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3309943))) (node (node (node (lf 1171595) (lf 918828887084392492) (lf 1171595) (lf 1171595)) (node (lf 12416622757) (lf 8855337969871575646252) (lf 12416622757) (lf 12416622757)) (node (lf 135804250415303) (lf 1062927584633421838) (lf 135804250415303) (lf 135804250415303)) (lf 1144050110474928310)) (node (node (lf 819738705199775878) (lf 1080976068271767619) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 516147) (lf 9371846808334429126708) (lf 516147) (lf 516147)) (node (lf 17114587351) (lf 7969786163542802956324) (lf 17114587351) (lf 17114587351)) (lf 3408153)) (node (node (lf 7046750245) (lf 819734302656217104) (lf 7046750245) (lf 7046750245)) (node (lf 98531217821732469624815622) (lf 1144024264971288648) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1044926379995037734) (lf 16577781959) (lf 16577781959)) (lf 3457357)) (node (node (lf 131403384938639) (lf 819738700702728216) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285802504266) (lf 6789194527430081380360) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1974385) (lf 972885277557784644) (lf 1974385) (lf 1974385)) (lf 3539327)))) (node (node (node (node (lf 873787397950750854) (lf 900827137522073616) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 7583703085) (lf 8265060162915189489688) (lf 7583703085) (lf 7583703085)) (node (lf 44535388905489) (lf 8560181037701221892104) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363505) (lf 1071984262045827152) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 96216999387271) (lf 1008905279020490804) (lf 96216999387271) (lf 96216999387271)) (node (lf 135802505339063) (lf 810743596075876398) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 1153011674626949142) (lf 53332287332425) (lf 53332287332425)) (lf 17181868268)) (node (node (lf 101715094462601) (lf 6420151563962208682000) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341871) (lf 7527172402059630149686) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 8560172045895129923620) (lf 1876131) (lf 1876131)) (lf 3457327)) (node (node (lf 1400875) (lf 8265060158517142978576) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 1144037459110920276) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261412394) (lf 1044931877553176624) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473755))) (node (node (node (lf 11208302727) (lf 1143993478645571600) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607889) (lf 783720898799976492) (lf 132504104607889) (lf 132504104607889)) (node (lf 5704933395) (lf 6051207674188580175886) (lf 5704933395) (lf 5704933395)) (node (lf 16309182643) (lf 1153056760509939822) (lf 16309182643) (lf 16309182643))) (node (node (lf 11879456911) (lf 918839882200670272) (lf 11879456911) (lf 11879456911)) (node (lf 31339772813337) (lf 8265042160611307880494) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627905540248) (lf 891795194960723990) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1148553160883421374)) (node (node (lf 794689) (lf 7527046280379342618640) (lf 794689) (lf 794689)) (node (lf 106115624272048) (lf 7527172407557188288576) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778560549) (lf 8560262117887677497380) (lf 6778560549) (lf 6778560549)) (lf 3506491)) (node (node (lf 15906218155) (lf 7084324427007554584600) (lf 15906218155) (lf 15906218155)) (node (lf 119310502125765) (lf 6051171642093026263048) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177957) (lf 1153055656837546032) (lf 16175177957) (lf 16175177957)) (lf 3211631))) (node (node (node (lf 84122371432583) (lf 1008895936929988632) (lf 84122371432583) (lf 84122371432583)) (node (lf 1482805) (lf 8855256905078282829868) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 7231916388498450808846) (lf 65426915254343) (lf 65426915254343)) (lf 113039213249465437307715638)) (node (node (lf 3691192343) (lf 109956800512067) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719541) (lf 7379562419573154644020) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820749) (lf 747687703466000420) (lf 6241820749) (lf 6241820749)) (lf 3482023)) (node (node (lf 100617059360903) (lf 6715425569931664982032) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943860034904130) (lf 8855401031261475225664) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927751) (lf 792724799251415078) (lf 7449927751) (lf 7449927751)) (lf 3227975)) (node (node (lf 97318524510351) (lf 8855220865286147522584) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 8707601867903835865096) (lf 1663051) (lf 1663051)) (node (lf 140203907735783) (lf 8707908139066776682552) (lf 140203907735783) (lf 140203907735783)) (lf 3449251))) (node (node (node (lf 1187979) (lf 1008900880973979692) (lf 1187979) (lf 1187979)) (node (lf 1098979476296319140) (lf 8855355984270085161004) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122609976533143) (lf 9076770939857856561166) (lf 122609976533143) (lf 122609976533143)) (lf 7986815065)) (node (node (lf 963870386017198214) (lf 123151745450051) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1564851) (lf 8855355988668131672116) (lf 1564851) (lf 1564851)) (node (lf 6510288977) (lf 9002803831672416895012) (lf 6510288977) (lf 6510288977)) (lf 3440927)) (node (node (lf 3825524745) (lf 9371765723749927010320) (lf 3825524745) (lf 3825524745)) (node (lf 13490512007) (lf 9371954905720602493000) (lf 13490512007) (lf 13490512007)) (node (lf 7584161895) (lf 1153049059096592422) (lf 7584161895) (lf 7584161895)) (lf 3244369)) (node (node (lf 8781505959783715651726) (lf 9371765728147973521432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906480325) (lf 7969786148149640167432) (lf 15906480325) (lf 15906480325)) (node (lf 62129856913489) (lf 8560262135479863541828) (lf 62129856913489) (lf 62129856913489)) (lf 774708755769425936))))))
set_option maxRecDepth 524288 in
private def p30680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb47cf8f2f0a3a147c28c85431a7634e43198cdf0ace050c1a581eb0a2a3e843d941eb9a6a167469b861d1a7a07ac19e82ef04a20adc18280c900f2007a7d0c7e71f413cbe69a85930c3a34dc2ce8f9919be3d8c7cf8d3b0ace050c016834b1f421f9c3d985150c663cbc7bc4fa18eba3b6a7cfc2a51f3b04146484f639ed63e6466f802d1ec33d8402e46318a3618c42c985150c3a3d8a7ccc02d0696051c2b78eab02da324414082a31a763cb4232875b0ec21f943e186e30dea3e64698810b1f37017400280e69f3300b47b5810500b90dd6692802d069605fc0c88cdf19ea051c2b7816b1eba07940e58d37189a157c1ba875b0ebe1f943ea86e30dda026c001810f00b93e5e2a085929f2b15047c44f938d0634ea7c8c5a10b9d3e3e151816c9f1b11642308c9101fb046c07e4f8b8c42164a7c4c5931f0f188469e4f859a7619ec7938d389f0715142cb447f88fe13627bdc0211e763cbc7bd4f818c3a16627bfc1a706093df620580c49da33b443aa4f7b80423cec69c85430ced3de631886331a723dde2a1864c9eeb11643374f738ade189c2c94f718ade3aaa7b7c14702d93db62b78147055605b27b5c0211a363da61a8854507960daa7b3c61b1a793d9622c86749ec7167469b4f618dd21d0c3b28eda9ebf0d2c2b1845f06ed3d760f38ea49eb732447acc12f18993d5e09580709eab0a041764f539e8e2f640568c4d008a060c66f4f5183760c127a7ce951a713ce60ae8f390e113d363a187649e97003c7a4c27b01b53d1e01d8c4d007a3d160978c909e870cf469e4f418ae21acc7748f3f8a5217d279ec1e91df53cee1a4853d08960d8a79cc7430eca3b6279bc6891a71122e1a983c306d5122624484d309153cd60518c4c9e430d2401b839308ca3cb479080e69e6713041bd84ba9d93153c7644e5586a23952798c68b0d0a3424797c27b1a713c8679087609e5b158c23283769e57048401e806c856b15dc020838a85670acc17f82b49e5302f477b4f278a86165a792c7d50dd93c8e23c838a9e431f0c37a4f1f87a201c278ec4f506f6120a744c04d1d113c6e27885089e3313e42f286b69d1f0cb47474f1786561aea78ac06701ff003404840fb81fe003c07d4151828a0542789c2dd05b2278a788c3e108213c3e36685088e2f1f4438b407d882e103c03e80a88e371d4438d4f0d8b4217d2785c1350276282a784c13502762132783c32905593c1606480f89cdf39bc1824f038a2e3c0628c85f48bf3374c6eb85f91ba93bd609a813d13b9393e0ec86991c9d1c4e77a87129dff18d47744efd8192036a77dc07701513be627a84d89def01dc04846778c6a1932339c6730a4619da6d1c135139136866d08da30bf2367a77ac7e90fdd3bce1ff836c9de304d409e8a3282df15e40b747418fee0bf43a887409ddf0a3c776c7f10e631f7c3984eeb8cb619544ff4e318cae38c2774c5710d6619c2773c3510a9e0db2772c13d026a04ec5044eb18d6a0c942fa4eaf9d5e3ac2771c6b30be93b86192833e9dbf028406246d78dae1d6c76c4edd802214ca76dc5671db30d2c1ba41eb83d61ad42fa4ed784a20c12037c12100dd1b6638386d90ec60de276ac0d108e2111a769c575007e05aa768c7e70dc93b3e761877a8fd71fac3f687829d9b068c0fc47878fbe1e1a765c5f301521042764c351079a0daa763c5690b251f7618883348dbb1b743ee4ec586920d821b8c34b06e13b0e3f2875a9d832d1c09b8a169d7f0dfc1eb4537869214dc1d283609d7b06f41824ebb89e2141275cc63709b13ad634c86550d510fee2798eb487eb0fd426383fa9d6f136c24f85009d6b1b2c759c3270d793a8e74286fe8b570f8c27c85eb0d7a0c042d54e978d421a8c31a85490a6531f60a2855104f2055a037c03d00dd31d672587a498e708bc19f46f98fbe1be2636c57d0af63a5c6398c7f18da120415586750d0e18d463e4c738af61a2c3428c7518e612047514eb19b4a362c3418db09d5f3abc6c486811b4d3abe345867f1b213ab619686be9d57051c150816c9d530cac35c4ea788ee0e2a752c1470ade05aa751c2ab1d293a863138e9f8a86164a74ec5770c6a0a9433a4e9b84b20c1274cc251055d03f606480fc9d2f3a5c63d868118d93a5e341867f18dd3a5631a86748f2f032c18241e383c6077418245578f861e5a2aac5550aae36ea749c57902d9033e06780f69d23032407b4e8f89f217cc35e4e8d828e15ec0b7472b8b86173454846e18dc21caa745c7e70ea93a262bd816c8f1f1fb43c74e878fd21c4a3cac7af0f293a1636e87929d071e543d787328f6314543d887529d03161c0a78cf89cff1f3c3074e7d8fd61fb43904e7b834607ea73cc56b0b21166e28b86708b33166428b859a9cef18443e7c7eb0fda1f2236fc6df0f9d39d6172833e9ce70c0c1014e718292052c1824e6f819e007a736c5cd0d4939ae138812c9cd31d1c391c7e90e45399e1aa835709b1399624a843b08a1398e21d846a9cc3094472fc1a30609397621c84d89cb70b6c16789e49cb304ec4cb4e57849e0a3a72ac54f06d51d3e370874e9c9f393c3574e5381da04b2728c1d91c9f1fcc38fc7d10e3d1c763f6871c9c9b032400f46fb8fda1bea380c7af0e01392e3f687ea8f631f943d84e498fd61fb43a24e478a5214643528e4581b21932721c3e3081d) (ReplayFast.packedGroup 6 0x456692802d00a602ac05b8cf506c2337c0bf8d09015a313403b8631022a34ec2eb87b1192214942938d3d0c4e0cf41248e6f049504566988d25005a14d4289850d0a1e15ac08a85931a6a17dc313861d0a7234dc69c86350eaa324415286710cea13dc79e86bc8c6305fc6848d25005a18c469d85d71922048c3818f2e8f6314d47cf46318a6a18c23acc27b05dd1d5623083770ec61e8c77d87c503961762318c56b022a165c69a83cb0a76346a0f5c271060907a61f0841480a70154055836119be050c0bf817b1a1233d40f5856d1036346c0298d3b0aca1ef40568c4d03d23d0c75341e99a6234ec0f68d371f3e0d242a185411a7234d43198f3b0b3a1ec2029c1eb1036346c1b08cdf02f633d40bf8d0900a6014408a83c11a6a34c47bd87590f461edc38381e90a21158614c829f1ea107a67a183c11036346c1a4856d028602ac3eb81cb03d207b469b85610c62057414082e705da19d43aa84811cd51f5e0558ea683d70d8466f817b19ea05fc68480530156014469280ad189a01dc0f58d3b0bae32443eb8d3d0c4e0cf4752824b049214942938e6f837607a47374ea79f3609223ebcd251a76175c64881231e5e349469d85d719221c0e14b829d0fad175e2b3834b02860a2479687630f461c1c0ae81cb1df507ae692817b19ea05fc68480510ad6045469a87031a62175c75286270c3a07ac11b8efa83d705fc68482a50ad605ec67a8efb03d207ac3aa4ea58b2616642a283d48eab3d4476845d78ad6159c1a5814319223a9423083770eba1d8c3f387a30f661d543e286311ef619c468d85d70a8a164a381c56b02f633d40bf8d091d4a1c0c19e83371df607b40ef8ebc8e0705ec67a87031df607a47538ed19f36092a75ec30503d718f433881eb0ce93a9e2b582331cbe166431e84b30ce93a9614c829f0faf0c140ef8efa8e0705fc68482ed05020bbc1288567069605ec67a81430ad6045414f8d351ea2090412581cb02ba1c0c38487e70e861ecc3b287c70c620ddc2eb8f748f7b0f14378cf9b0b311bbe2b68353078a3c8a32fc1e51d4914f6221848686c30d8475281e50a2302b4626436987fe0da21e0c3530ad60f1475343758abe3b621b0c0b719e907ae27b86bc800f34cc003853503d6337c0bd8cf506c215b440d85931a36188c29d8d3486c30dd40f58cdf02f633d40bf8d090a6a014469283c11f2a188c292859906c205ec67a817f1a120f0431185990796346c29e8d390d3634f21e0cd3b005614442868d350a7214ec69c8d1b1f4a34c47af845f0ec61e8c3eb865f1f360f0232fcd3b05020a24648827b02360baa1e0c65f0d4e34f419e8ebb0da90dd60f58cdf02f633d40bf8d090a6a14342b581150b26165c69a86270c3a14e429d8d391a3618d41e583c11a6234947d18e950ce213dc759827b05cd07ae29a81470ade05b42c9859705021bbc69d83751a123aac64881eb1a3614ec7c38d3483d70f2c1e08d3103d634921bacf931a620f141ba46ef8ade051c0b68115054634d4684853b06ea206c68d46e58c720c12154c2a705520c12003c0071a65042e08580291da107ae08585631ec5001e003854103d615b47c441eb800e04542a080511a4a3e5429285210ade337c0bd8cf50c4616640f583619de60f520f5c17b19ea05fc68481eb0f7a3d920f5c6230b320f2c68d8f6b028634ec2b1802d069615041408f6503d6072c194815d0e061c243f387430eaa1d941b08f2d07ce32442e782971d7907ae69e8103067a090c17781bd04a20c1414e8f9c822b15042b585930c4633d40c8817b1a12337c1518f6e800f07ac2b680071a62045469d86e519be1bbc2c985430cf634e2372c1eb000e045469d881b1a3634c42b68353028e05b40b58f9305020ca46848eab052a324423186f0822b206c68d80211a62045466f802b02fe34247bd87550fce1b94088805c822b15b40a3811502d9206e2b683c11f051bc608580290042017437187e50de2039c063801f00f20c1208acd3105460aac6848c91022a00a440d85450a86346c69c8ed180423cec768805c903734240c88cf51ee634f2003c1eb0ada0d4c69a83c50716165c2cc8f2708f211dc28f85451a72324469d8d1b0c6600a41a4800702d6337c377c17b1f3633d2003c5f7039617a469b859d0aba17643df87c70fce1d0c3d986ef0a2a001c40d809b1e6916d63b185d90f461f120f5cd25005a34d41ba8d091f32337c0bd8cf503d6148c28b85690ad634dc2ce8fa10b6a1ef60818f2e8b6b34d42b48d370b3a15ac69d856702860d2c1408edb0eba1d8c3f387a30f7a1ecc383851502ba072c0e88c4d1ef202fc16f8249048217dc0d585b49f4b0f2c2cc86270d453e8669d8567028600b41a58f651a623d7c3ae87e70f6614543198d391f1b09ec3264f65805a3dac7b041eb9a6a3e6466f817b19ea07ac69881111f32337c0bd8cf5005a3e847cc8cdf0ace3e8c0a1802d06963d9402e8f8d06ee1d743b187e70f461ecc3e286310ce2175c01085930a8a346a2ebc6a70bee187469b859d0bad3d961a586e50dd21f9c3a187b30eca18c47b283769f470444140802d1ec632441528fa19a763d7c3ad87e50dc601740108d1b0a8a3e7e2c98f9b8c4e34f27b1c02d069611841bb875b0ec21f943e186e30dea3e6a0f5cf63020607ac797cf4305d907ae7b181031f32)) (q (ReplayFast.packedGroup 6 0x296052801e8a6b1a2c68443c180560f040a38cde8907051c1558e888813119c26887930fbe1e721e0c02b0052337c64883bb85423a221b5c6811a7500260048bd8852f18d42a78f8c833715e47c740538be63ab2012c129097900260ca8007800e0e34029800917b200940208f3a801300246998007071a0a5a08ac04b0ddd042e20484d8816f0d4c0258481071500260128d330ada001c1c68cdf009a014c0a3816d05460dbc00482b903361c3c3a8876f1f0a0eea004c00700b600940268d330ada014c7558c9100520e347938d39028e05b41518d3b0c660a040b581cb06a60e2c22c881b0b32165c68d85f70bd214d42a083491a6e34d42ae859d0bb21efc3e087e70faa1ecc379800880a7014c6988d0902163cda029cd33004a02dc0208052816f02dc7a2410b804a001c1c68d330ada3c9a05bc025000e0e34699856d009a34242cb85431a723bcc6998007071a00942b6848280a734242b68007071a0f0408540098a2a00240734025816e0094692834b1a660dac5ec803d007e00ec6488cdf189a050c2b380530ad215ac69b8d3b03a2119414486d880a7001c1c68d3306d62f642da85991a4a014c68d83911a6204ac78f811519ea187411f8f54822b0dac5ec8d33000e34941c685970a8234d42cc80b70076313401f8cdf007a32440128115039a159c0a1834b0de21f043ea875f0e0a0de4072815c8b6b02dc1b58bd9007e337c01e8c911a120a0c2da861d9a4a02dc1b58bd9007e337c2b38143007631340128007071a34cc2cc85f70c3a188c69b8d3503a21674318815c8de316742fe85d886d702dc0038d25072a346c699838d0a8a004c1b546d98db2057223ac61d0825105e1f084d88827104c26a8416816f3494003838d016e11d4698839f1e762f6223ac6f108e91bae3f286ea8de334cc003838d0de11cde3ea87c088eb001c1c6870319ea34cc5ec84750ade05ec66f447588ea2f6205bc007071a34cc37880b68e07049c03646318bb21c243a187c688eb34cc00383951a36151423a45d789ea01f22d5c6c70ac313cc28440b7816e175a14cc16b014601c205bcd33000e0e343788d091a660a6405b8f5a85330a6469d85610a861c0a2b0cd330ade001c23ac38d0b2d0a763f6873705f90a667b68d32821734ec7938702816f33d405b8007071a02f403540b79a1206445ec40079a66001c05b8047189a01045ec804b1922013466f856d053234c40bd8cf51f3e02b40854299878a0a5e0bd86f119e902de0038f47016d077e19386c9068902de69980070c622f643e28cdf1a4a3cd405b817b19ea010c012800f03be3cba120c5210b25077e140829d052e077c16f80da83bf159c0a18f39189a072c0e88d370c3a3d4412140b797b2324408287c51922349466f8567028618c41a58025016e34c423083770ec61e8c38381df19ea09040558f66848334942b38d3117b23d8c1448ea51a75077e0bd8bd8816f1f146488d2519be159c0a18bd90c620d2c0128f61015602dc67a81df1a763cb414487630f461c1c7b241df97b23d8405b8cf501561f140278f351a4a337c2b386310696009400781df08b211d423783770ec61e8c38380db04e2136412082ed066e3d441f08ef68483050c140856105be05740e5824083bf15ac79a8631002200340ef829f0532158418280a7048209140d4833d0c4614a42d5866e83bf004400682eb05da19d413883370a523d4418281df03513d865ec8f6b0f8a349466f80251ec13dd631a866e9e6b18c408d8d250f8a337c2b3814317b218c41a58025192204a4698846106ee1d8c3d187071e6a02ac05b8cf51ecf3a9469d82891ecb057469e81cb067a189c1244f3597b234942b38d3102063d8c144817b1a7633d4752c56b1f363a923e2c0491ec918c679a803f19be34243e2803f07a218c27b2c50f19213d362a085a10c2a173a1b9c34b06e53cd679a80491e8b337c684817f17b13cd66848bd9192205fc66f850f808a3d62085c5450a86346c0858d3889073c9c2414007800e2f646998f350a1d3d0e0a38e889e7b04640364f3587923cd479dc12500d93cd6684856d0792165c2a18d3909063bce3448d30890734e468483c109053a9e199821f140e31cc4e3450f9a66001c5ec850f1d4e3bca791c11f00cd3bce0038bd91da304940334ea79a66001c7538bd89d7b150c30d8ec69d4f34942878ea700ca0f4469880c3017a33d462680331d7a337c0e6812f19223a442b3814305020a940ae8d3b0e123d347af4ebd989a15bc7558f449d4f01ac3eb8c911cdf047c0364e6b86a20daa3ebc0bd1eb11f16698817919ea1a243418d3d1a7234ec3dec6270f63150c3aac56b0b251c0e33e8d388c6316647cd85d799be34242dac17919e9144e2c98533034e17740ff450f9a1234942878cdf02f233d4061806b00ce0f44698851302323242289c5670072050c1a5828308c20ddc3b187a30e0e05740e5812f1df63132287cd09028e15bc0b6850f07a234c42898c9105563e4a289cd250a1e0f44698856f028e05ac0e58d0908c200dc1a586891a7234f42a185930bee188430d8d351a6e157c2ce85b506ed143e2b7814702da34240358597017a150c6268d39025e324415584838cfa34ea08acf671a6d014e1e78f82800f34cc003811500a615b440d8d1b0a763e5469a436989ae120a1b0c35106d1) (ReplayFast.packedGroup 6 0x31123a8c56d04e51d0e05989728e7f1a046a146f18ae21bc239ec1291e910d7e2748eb482bb0d241af4143828605721bbc34b06ed1aae34c86aa8d631a6435846ad8d321ab2354c6990d510de61a583788d5f1a6435747358ea21cd2288c7af0a211cee3d787ac8e731ebc3c5472d8f5e1de2005c74300151ba63a186e88e4b1e8c3b1459f8fa2167a386c7d10eed1c263e8876c8e0f1f7c3b546f58fbe1c92377c7df0e19143e3f4850e888f1fa422346db8fd21dca29ac7ed0a691ace3f6872c8cbf1f543bf459f8f76167a28ac7b90a2918ce3db85148c3b1ed428a44d18f3a13422aec79f09a114d63cc84d08a231e84268450f8f36134217ec73f05f9120639d82fc88df1cf417e44478e720bf2005c6db00150dd60198374878304a47a542b586a60ad21abc3571da90e2e01c8eda86db0c94639436b80923aaa0d4c149035105ae0a3816a82d3051c0b44157828a055a0a9c14502a505560a2815482cf051c0b3436786a20d9a14fc35106d909ce1a9838a84bb052c12e41f386ae111a067c0490a1d014e27c8052816f15dc05b402f80923dc2003c0450cbd00160268e8c8007001c001802f007a09cc6928005006600e46268cdf028e0a7c1b580c119ea064c68482a102ce07cc0f780cf06090dae001802f007a0a7c03342ab803e14940b5429f84e63494002803919be00bc001811f053e342214cc0c300cd09ce001802f053209cc69881210f090a6600183c71a6209ce01780070d1619fc3428d091a7634e42408e9c81fb09d4182402f805e34240018c91000e09cc01b80fd1a4909ce0028003005e342400380fd81fa09cc69840fd8a6a00be1b58003055634c409580fd007e051c6488037005e3494626857b078e0a621b5c003055634c407e803f000a0f1c79d42ab800603f42da855c81fb337c00386331922337c15583c106d603f469843c1824a000a1b5c003006a00141e38007025e313431980c11ead0aae0038d090a22324466f8d09000e00d4002800304e70dac063c3c706a611dc15a400584e600140818003000e0aac68480c71a6219fc69d8d3d0b6a0a943598cde818f0aac68480c704e50aae16e8004853f001c34582ab1a6103f6003868b1e62342407e8d3c84e71bbc67a8003000a040c30e8cdf078234241398d3b1a7a0cf417682ef04a20a7c061800300ce11bc01d861f08251bbe003861d02fa337a30ec00319220014081803f0fae019a1b0c54b06c111be1248e5f049507c61948e6082db00fc0a38ed30aea07c40fa816c800b000c003857d000a34c4345867f0d0a342469d8d391a7a04942da829719be0f4c35982a502fa01c43778cf4800b34940018007024e00141c683931a360d4476483671a7212f4260867909de34ec23784168b6b00fc0cd40058006049c0038d250ab2001466f8143078234240638d3d0c3a33d419e82ed05021bbc033803b189a16d43b187a30e0e05740e581d10492187c69b46ef9922000c0608f588c3b05f4003447b8e861c22139c0070cf234f469c817d04f633d407ec33d05dd031e0018127000e00f40648f491a7219e469d82a508f603f2002c003024e3494003803f04e632440028d0903361c0c69d83cd0cf2346c69c827b05d6036c14080c71e4100161398c91000600fc00386811a76064c0028cf484e7001c1398d0905571a0469d857908f60aac30e416d82da1bb614a83048d67001c0be86d919e918ce0be8cf48c6315c431945d78b42390a139c007000600fc0cd8d3b0cf234e409581470542059c0b682eb05da15d41398325060a07bc20945118d1634c2287c14705563a4a1e0c181000d00162bc81470009039e26b848c8007001c5ec81971a12000c01683c11a49002627a848680072f6400381971a12060c66f8003077632440048cf5028e01342bd800582d607947ac400397b200146988111000a001c692855906962f641d086b308b20ddc3af87d50dda1d6c3f286e30306337c0cb8d0901ce012402286310912313402e87bf0006072c04d40e7800e2f640c18cdf028e065c684800919ea066c24482a10ddd00160038bd90306337c0cb8d0902520014648805585420124748400597b204140038bd90306337c28780071a4a15641a58bd907421acc22c83770ec21f0c37a875f0faa1bb40c18cdf028e002467a85110006001402a80e70502059c0e581e501363132288cbd9000e34942ac834b07421acc22c83770eb61f94371818319be002467a805d015614440a381e502d615d42eb46b3800e2f640c18cdf032e342435982a1009203f23e0c2a101f51ace0038bd90306337c648850f0d651efe0a382a30af205a2359cc91000e2f640c18cdf032e34240cd8d3b0d6619fc69846b397b2041435947b387c2103a3c9c14702da05ac14a81e28d672f6400381971a1204a4692834b0742060c66f819b1a763cb43b087c30dea11940a3857d10ba284c1eb86b302d6059c28b828106da039c0638087003d1ace0038bd90306337c00486b319e9066e0a3819a8f0b11e425e476f8f4e1c3e3f487848de715e41518e948de33cfc33746b383ca1aca1b1c34906c51bbe75581670aea079420946d9867a0bb2359c1e7082518ce359866e82df01240a382ab02dd18c67a980068c3b001c3438f4e8b6b001c2cec5591db115762ae80068a6b14d400343bb828e0eea2aec67f1a75))) (q (q (ReplayFast.packedGroup 6 0x9469b83c70fc93aae3ab84329d27156c01e87ed05311e2e66e83c719c1156e2ad82b51d263a94012848f06b21e2c1e94ea59a121a2c0928c729d270094247855b056a0d641e980411a7b046414c455b8ab63244012838d00060e2c3af865f1a1202cc69cc0030f6a34ce27f80028ab7156c646c03d0531156e0018025071a047c05984ff0ab6338c36cc68b19b1156e3df803306de156c1c5875f0eca197c23d84350b0e343434482c91a96353c0a1807303a2352215ac025056a1b643b0c12f19191b6601283c31a5219fc34287611a590ad606e86d90786347c345867f0d0a0ad468246d99a521a2c33f8d071a5a34bc08f82a50db1346e1c58ecf086133d614c803d1a6d327e0e58244993715ac7cb4c8f96f23234084846112592de601e80668fab0a6401e87e48f330acc3cc89788f8f0cac182477f867a187c1244779867a092a21bc65f086d1dae64c8c9f00e6326a3a8c75119d91d8e31d86308ec334ac697875180e6104a379c4a9093224b22abcc8719c219fc3428ceb1d3a33a215acc8d1a463a746904025804a00fc15a806c897f3b3c21940738c6a18c2012c5570de631140128d331896310c0398c3f0ea20ad41c5875f0cbe01c405580030ec2042425f8c4e8ec3312c0018a1308c2104c62785690ed61dfa2abc07319221d8400182b500e61d44012812f07161d7c32f80710156155c25fc599097e17dc3b14761804a34cc03987e48de7009469986f2804b1d846218c51004a05f462240258ec2310c6288073187e1d4415a80030f16312c03880ab0302311c1c5875f0cbe1de40848025189d1de65098461189e1de43dac58708691e2e02082988ec301cc3b0812f0f091d8e27d84348ec30ad406180708ea30ad425e87508ab7156c2b38d288ea3000c3a887d5189e34cc1cb8c4a8ea30ad400180730e8604bc68d4743808201b215ac12705691bce7c084128b2b064c64444ad825634f215ac2b5095a312c0398c3f189e11842ca8b78895b12b415a859500e61d0c02f86f30ade05ac3c584128de701cc2ca82b50e8602ac25680030fca04bc2abcc93190e13fc3da44ad856a1654081807300061d443e38c3f18a2313c625855908c200dc1bb87610aae13fc3b184ad1892112c33f868b18ae31643798c46989b324c22f8c9c8fcb04bc64747c78ea201cc2ca82b5007e1d0c061800308263aec2ba816b0bd204bc6498c95191213fc3058b7c8ea304943a847858f0a321a3e1c12f0f091e8669c8d3e8f0b32540be8c888ea30ad42ca807300063aec3c2474380063aec05987c6856b1654039800300820ad43a8875b0f8604ac67a874301861e846394743856631cc6488c4d0e851f0e03987c300821d4415a812f0fc934e60be8cf68fcb324c64a867f19391f0e69c8c4e8f1717a42cc459580061654039878b02561f943e18413096e1664278861b0a111f9e30d85908fcb01043a8875b0fca1f9a746c56b1ee93a264be80e5135d16562ca87c506ce3c4427884b68b2b1f140018d250b2939863d08d0d19b205f46774d3d98e634240c08c908fcb1f9469e83a51a1134f668f81811a0934e602087511a72314269dc03f0f391e6623084631a591d5e32f87568f171e2c02087510f3234741d28d3e96f3000c27f8ebb16f11d8e34287629a730ad433f8c589a6f04bc64947c7932a04bc27f8c928f0b34dc3c28c8b1a0e1f1c6854d37990e33743e38ce08f0b1e140c08c951a521f1e27f846116f11f1602087c68f7f1efc3e24d358c4e1662699c0410ea134c62b484129a4b15147354d1b99260e5c6474d09825e325267acc5918a2337e3408c46992304bc6434c73825e322a626c283050a32725ecccdd1a0e05e467947ad8f5a341a42ecd2919ba05f467947ed823e04843c2c7851a151f0e3e18d29074a34623ccc3af0746347a039c073007a000c3cc875100d601b479580ab023e3aec6858d0709fe0e5c5bc845f1a2a033c3da8cd88fd31f5c1c547b98ae609ca3ccc7b90f311f9e62883a518911f9667183a519b51f1e13985171cd51e66039803d00061f1c2ca879900d601b4055811f188e342c6868d0719de00cc27f87df8ab2182c76c87d79d9e10d23e3c073007a02dc73787c68fab313c1d78c508fa3182c3018d488f8f342c3e2cd150cfe34323b5c5f70c121dac62947c387320e3c68f47bf8d061a2c6a647bb8c1618246a347b9824212f23dbc4d309ae1042157c329055d1ebe3d78cf68f5b33cc0c98d288f4701fc00f47639cd6153c62b45958ec6349c1cc8d3e80e700f4001806b00da3cac05587990f46051c067875b08263aec2ba816b1ede072c2f480e90f5a1e2c3db8c4f1a4e33dc6a180330ac63b643af8f25013601cc00f851d0b2a064c69f47b789fe2de44748b7d003e020453a821f19e61ebe22f8d008f5b0d4400f808306cd1e8e00187a308263aec3d687af057213fc3d087b719ae0ccc5a283470c3616623dbc17919e61ed61c5875f0cbe10d42fb85988f5b1eb43d7cce102f233da3d6c39719e605e466e47a38ea21e863d081810326335a3d0ccf902f2338a3cfc4130f3b079c3cdc57502d51e6601e80c300d51e2e3c58d27071e34723c5c3a3072e34623c2cce1030234fa3bfc4350ef313ec25f47778d0234023b9c4f11e211db614080fa8ed715042c84763875e0e5c694475b8af609ca05dc0b30176) (ReplayFast.packedGroup 6 0x941e68d1f000602cc0008033071a158c33e8ed91a96353c3af865f0d361eec6a383ef086512b60cc800089070d8c0128031000211ec1e68003016600cc1c685591db21d7c32f84ad0906182c0c984331a2a341468b83ef0cf21436687869b1a2512b6067812f0b2a31ca241c77719dd11ee23d8d0b1a7e1a046a180cf1a6d11ee3df80cf1a121a2c63940758fbe01d222ececf1db10a661b7829886eb35243e887d706e90d8e000836f00620a6601f879e83330dbc209409b88be13fc691400180620094000809b03320a641b1838b82da104a1b1c57d040a1eb2199c5a9056b01e40d44299806200941e381931a160eec69b409b8062026c000800309fe0a64694856f007e3dbc0b58329040a051c19982b50d121a0c6958d2f1a5a150c74686350b261b2428986c711a50cce19982b59a0e00bc3f24299806200941e482990776342214cc7bf0906342204dc0310afa026c648867f0b6a34b204dc0310afa1a2c33f812f01360eec2da8c9c81371efc2418c8a80030094000809b0333066469483d11a4d06661e383c91a7d026e0128001006200fc04d8199053233ca0ccc03f078e0a6467b409b800200c401f809b0f3e33ca04dc02500620f1c69b811f019e1cfc6854001800602cc0128031000233cc1e48cf900eb1a2c33f8cef0b6a3402000c031007e0a64018803f0f3a00042098025079204646844001800600942c3807509fe00042be8065091e0e3475d8435135a1df47458495056a160c1b14075800600c401f879d0b0e13fc209802500ca00c401f848f02b20e3402880030af605ac0e58ebb086a26cc3bd823704661bac4c4894501360c2403a81af0e2a1bbc3458198833b1a2c67740318006067405d8031188600940ce845d189e31141e8838a88bb000c012838d0062310c0ce8c4508ba312c23d84ff0fd111ee30586090c063144629847518a9117662283c9071705f46284031806200cc001845d033a00941c680b30716335c23d8ce307a20f3c6708cdb09fe12b421a877d0ef63a2c7618ed906ea0dcc2868ce7092a11d40ae83ef19c912b600186090c06339423a8ce688f700cc1c685590c163b643af865f086a13ec27f84bb19c10e2e001819d016600c4019845d004a0e342b3838b0eca11ec25683d1079e155c0e6855b1a6e00cc1c5876508f6159c0e6875f0ab6197c2b2c56509fe10d22b2c6090c0615940978475192d15960978c988aaf0e2c3b2847b016633dc67884ff1a360fbc67d81430ace00cc2ad81d108ea33f2256c025071a00c41c5876508f6159c019845d095a07342ad817d1a1112b6012838d0062000c0ce80b308ba33e425687b519ed12b60ce8cf9004a0e34018800307161d7c32f80b309fe10d43028cfb1a061a6c3428cfe806300940188cdd078e0f2467186d9025e155a018c02500620f243f2845d007a3c12018c19d004a00c442e83c70f4100c60ce80310f85050e0978c88806312b40ce885d0062000c0ce80b308ba00941c684ff0d0e33e40e680fb00060a041528d4d0aca19ec0a18d4b1a9e1c1432f84350d361eea343c17d0cfe1a146808e9d19fd156e3b68142895b0674730445d804a019400180b308ba12b41e883c919c2337427f8d2308c2117c6438ceb023e3364344875119d112b622e8003016600941c68ce30ab600cc2ac8ed90ebe197c69c87ed0959156e22e802519ba1e2c1e386d9023e3a9222ec12508b911d62b485410c2a164a22ec003033a02cc0128065071a39841e883c9079e2f641c5845d0ebe197c23a84ff19ee05e468544758006346c691843507de17dc23a81790c06343c68885411d8d11d63d78c9b19f5117667881791a0906760ce8c43004a0e34001845d189e0f441e383cd18a2312c62484750ab60e2c2c38eb48ab7030c1f383ef1e2a071462940738d021a1c62c8c5700e6316a23ac12b0302311a22ec19d0006123c27f845b189611746238125191a30fc2308109145a142c19e8a070276030c496445d8d161a243418c5118ae31643de8c5a88b700941e48c510d161a146238c5718b60cf41f6c1250eb1067606183ed000600942ad83d1033a338427f80b3079233745bc8d2308c2321a1f6c003004a156c1e8819d19c213fc05983c919ba0194691846108be321c675811f0ad633643448ce91d4233b20cec0250ab60f441f68cf501860fb4012838d00061f542ad83cf07922de422d80b316f200941e783d10afa0e34028819d191d116e001838b0ebe197c23a8d2087db00942ad83d107da046469b43ed804a01941c680030faa156c1e783d10afa01443cc811f0ec202cc0cec2b9040a000c27f80031a360fb41f4819d0e16348c230845d08b62ebc29a4d239d7626b23ccc02500ca0e3400187d507161d7c32f855b079e0f24690811908eb02cc23a8d2318e6000c1c5876508f6159c01886891a66346c1f782c90286072c0e882450ed607143cc8d571aa601cc6a84d238d0619ec68984130a863b1a690cd05016613fc3448683086a348469185f70f611f56012855b07921f5401283c907a2349c7698d07023e1f92769c6890d0634ac69687bd1a5d3ad63af865f085e3a4e27d84ba8ed71dac64e46d999c61b646704c919a521a2c683455b8ab63a4c75a84ad192234dc6848003016600941c680030f6b0e2c3af865f097613ec3da44ad895a34da75ace930ab6)) (q (ReplayFast.packedGroup 6 0x1dda3ddc6d10a111ed636883468f5f1b743d6c5870d2d1dde09c8137026a26544c087770f4307143cfc6d10d451e7673f86ae8eef04d409c8995026e260427887768f371b441a247778eee26643688507068a0d1c191897301be1a8c35085cb0e7a3e3406486350f33195c66a478b8da63c6a3bec13b026e249a3acc6990cba093c3ac477b9d7219323bbc3270d960d123b6c6571c7d1dae34887658dba1fc23b0c72d0fe91d663a086b08ea308d439fc32506891c2e32e86ac8e0b0c6c377c6570d591bae3ca87f48db315440a946878dba1a5a340cc7b025e331a32cc32305be0cfa2d4c54702a500d619182e3068500ae19486ed040500a6014802b007200dc5e4402b80522fa401a8bca805300a4015802d19451656064811d01b5160e0218e4c8acb3b5c326455b8f0611522acc0cb04b911ce2398304804b01140124557853a1c84134453f8a521932289c29d0e2206d2268c55302a9122e741846a890718e412e447b8aa611ea23fc1a9060911ce2d481a888c714a428c864c88c3154c735445f88e611b426c410b880a042a219c5430b210e2e29f8ec484df0944158410d878a165a04dc57b02d5001e04d8c3b021a35540ba8d81030e36dc0c78e39031637940038c83005e117a086c09b18760e2c6f2810d1b02060c0bd826e8717026c61d8191032e09be6db84331c710436137810d1b6d09be0e0815502a2145c28c826f0f26078c006816903520a6c182410d813630ec0ca8e390a8e030613b8156813703046db809b021a37940958461078e0f4471c817d1b0200fc03380bd0715118604d810d1bca04ac0608db700da010401f803b1b0205c40be8d551c72151c6988596821b03046db810d030a3552086c10d018236dc24181791b01043671c80c1032636da084c78709a1033e2a88156813738b42308d55019e01040868e39021236047a1809b0af605ac0f8848a8137043471c84611aaa38b404d8156821304340848e38821b033c2308d550a8e0f242b68596819f033c086846308c235542418d8108fe03046db812f02f2334c6f284ad807a39ba241c03f0905122e0aa809b8aa2026a23fc47f021a01842308d55018236dc1e984830a8e36040ab848b02f23792245c46104ee355223fc3cf019f033c71c447d8a8a122a230c46119a604340978463817a320a230c0c108c236da086c10d007a03046db84611aaa118c6f2819302f212b2230c18902e2061471c8d81005e3792090c47d08fd033e0678e2c821b334c09080c11b6e00ec03384611b0205e408644618076019c03b814708c2385c1a9857b1e86007c0b5832904ae049415844618076009471d806b071a01dc6698e2d018200dc230855f06ee1d7474580cf1c720f3c241856f1c1235540b5853f00463b140f783e70392024225fc5690fcd033e0608db70326062406744ad9c723604241c56f0a8e11ee7b7816b02ae07c40aa4463807a3c8a22fc12f19a5116e27a81e8886f0f1c03641f784ee0542060c0c119a600f469e40c1818204860978c82818304846f280c100763b42090c1f71aaa10cc0908e388867151c0e0815486eb0304150c03b00d507de0c681731c72001c6c04121818200ec09080671aaa070406c8150824300ec06081771b02079477d410d824a3792084ce2d02ee0604067cd551bca31f404dc6851c7901ce22380318e5e0a3a012c1f70f3500060018025000201cc0188c4b078e313c22d80ba806301cc018800306de104c69d80ba80e700c4084838b0002042462580cf187e01cc62784610062026c623810d0826311c01f85751a7605ac62281f5032631440908ea7145d048630d8c5a80e700c4000810900e60e2c623407380020094084841307a201cc62840cf800204246258031007e009400180cf18b2048462783d118a20dd42ba8f6f0542337a1bac109082504860678c59071a0484628802f0d06311a090c0cf18b2117c27f8563007e04842ba8d3b1ede31141508193188d048662a85ff0fae0dc204dc0250002042404d8c4f07a204ac6288c4700e6104a04dc001013630fc01280650212312c001848f09fe1184691411f85c60cfa04dc001004a01940848c4b0062000c09080cf189e026c62c4109823e00c401f8001004a0f2462883c7086630fc6278109000613fc75d8375145910ce1dd8c6c823f00c401f802500ca00041e48c51078e047c61f8003189e13fc75d89ad06eb118c62c868b0336311a08fc11f18d90dce1828363837e0a662d282b4834f182c2ff8cfc833315e40b54143834e14ca03ac4d309ae1052000c031053216d40008033000600fc012838d00ea0f4401781991eba050c1b1875f1db20dcc32c8c4d08c2350a1b1c02f0166197c2b2837480eb000c0188299000200fc012838d00ea04ac1b181990aea3dbc1508143016600cc0978c951d261f7a03ac299006201d41bac12f192605b608f87c080eb0d8c00180b300620a640008033004a0e3427f807502da0dd467c4299800200c4012843307a20a6432780cf0332174469b8c730d1204bc3b54299804a0e34018800108660f441e782990ade000c0598033095a11d421b8d1d1a8633dc6a0856307de182425f8ed8886f11d427f847b1a2a33bc6828d0f1ebe0fbc30484370ebd11ee34486831ab2356c2a1861b0b2510ce018847b06c6120c6868cf9086635340678d088867) (ReplayFast.packedGroup 6 0x87c71f4edb864a08d419f4ed588421e72769c54d02a93b4618e8af315ee2bb427384211d3936061928d809c4b1b445bfc6a10a7f1a8c2a4853f0b9d01ce3bb80731c4a04d409c87c116fd337e2918f3e96ff2dfc53a899501162dac2d884ed064201fc66f8751157e0834753c5d50d5e1fcc36f8ce699bf29d427683211da20b7466f82fb049a0bcc7538b250cae1ab43f78e87043e06d2753c3231d4e196266fccdf164a0c8c32c82511d4f3a9c1824cdf89da0c8432b80df19bd3b4627683210d322bcc16a8ed1164a195c06f824f19bd3b4653a8af306160c8c7688205046a3a9c55f8305049a06842894ed195e629d42fb8eb58b320544740c21f1d013a9e2fb8235067a16640d485870b4a377a752c6990cae093c3a086ac9cef022c5b54b7f8f822dfa726c0cd1a5718ec0f94b7f932a022c2fb8b7f0d8a1a843518d2b1c99389673b8a15027a38944934e8d89422842712c08b141e10844e085b10bee3a3450c86c50b32161c7124e8d89ce2704190821f13823a744ea8325046a0cfc15c85f70f3a174405181ff0402067c0ac8ea513e63a3432c859902a2161c67c4ea58dde195c750c7ef0fe23a1c39881b505e60a3274ec20d0fc93a5622f84bc9d2718f42ac4e8d8cb2053c4f24e7f8d221d9435640738eee01cc73bc6d11a4d158636585609ceb053c13640739cea2df450a8a75026a265411f81df16fe0c8434c86cf0d421d441a38345157e0ae413d832303422bcc592830b0cae037c12780729ceb04f409c89271382285c11f81df14321a6419086cf0d421d441a3834513aa09ec19181a113ca27cc18586ef049e1d02737c29d0e2206c272cc5ad0d4539365bf84f91d6538fe185824f057a053c1328d49037138f62a681528fdb056c237c319090211bc398871f0fd938ee1fb84cb0a0134b610f8d2c9c730bec13346ab8baa1aaa716c1770c19385e26d8e09894214026f2c325046e0d126dbc1b91a9209b2377c4e50ddd360611a8e749ab312842284d57834208340da4d5587c210026a9c6471aa30c2469e8747066a0be417b81b51a9709a46a4c6f50e2934f674387231a5934ee39d845707de140269cc2f704d134de1c484129a67088c5ec4d31887612542354d2f89de1422696c1b505f609a2695c5491f21349e284850b09de12f2691c6cd1e35348619a87451c96313a68ec6e10fc5346e10b8d929a13057c7834d0789d2313a66ac3150d59328e16687dc823f0c8c08f4c958fb21a52140c28102b60b246b58c931bc1207626084868fab161c30947c389ca1c123bbc7770f8620745008c9501b22b7c45c88bd1932023c59f8b4109be31546518c9b16920c842768cd50faa2d0c646c43b1a091f565a387d50c9e161c1698c8c9a0b125432a84510fd61ab2651c08f167e2d0426f848f0962328c5a18783087633542284cf589e61b0c2844ca389622d0c27588bd1172392c3c78ca3162631ec5a48321189d31ee27986c306561a8c35d86bd0b7a31ea673c5870c19320e166822906692f6616c8334903f175435740818102007a40ec13b17b202243be8ce71322191c40e881f19320c4c18382cd19061df25ecc13b17b133a6276870499cf022406c896299bf0a3c77686ac99b71a8436186ef169133565a080d90c8e2b7a669c5870d29328e24784b116862d0427580e50cb6398a64dc4f30d86141a64cc08501a6007a64bc1290a0d32565a2813d0112260237fc7310dfd324e2ba81689923027c0624c8f8cae323635687650d1d321e0948eba9907320c62a8e58990708a42c383350e921b7434b868f092a193c3ea899297b304fc5ec4c7b8ae23a5a636c45118b71ce43f04c5782ea358a62ac6cd0f7d314e366850a989f19543564c4d917a04fc4744b79864e1b141a247ed851604bc0e947c381121fb43e18b790da21a8c35080350e7e171428584b1189a26645948ac317022dec339821901ca196c4a8811d195931361fd832709e61aec2b88e949893161c115861296f32de45e5c3270d8a25441a24b7996fe04f44cc4951838a1a8a3f6cbcb06da2de43e087c312a20cfc19187ed027a2afc592808f04322dac21280d91b0e0b0457947ed97961f045bc836d12a20cfc1918c53189e17dc3f6495189da0c84102823b189226544a885870baa1abc04787f3131e1b7c2108610989313b4190813d157e023c2c385d516d61abc2128e7697972de42fb87c109da0c843e182b905c60b942cc8bcb027a2c94579808f0b0e08ac5b58bc9084a2afc1178d9e97971f0c1718c530f860b9415c8bcb16f11cfe117873e979713b41908c4d049e161c32b8bc90d5a313c3f8822f03460c9439886dd051a1a3c0ac864703f2028c4c84b798f8213b419087c31796312401a8b79068a0d1c19282b905ca314c6268bc9189d314e0448972989f02244a84c4d8112258a625c6f504d931263e187c117961b3c04489969887191c3484c3f870a14ca61dc15b05192f660448994979704f45be823d0d9e13b41908035068a0d1c592832505720b9455f8af31793093c32b815b051a1cc43f8870496f308f411d899690bb13bc25885068fdb16642c382130592362a3f4c4b11d751f9e022801e8fcb17543ce47d589620e1c07784888f431e841a381290fa313c428347c38eee1f0450a813d0112249a3e0c6d11e351efe2e286a28f7b1cec28047778112)))) (q (q (q (ReplayFast.packedGroup 6 0x12f4366869b16920e1c76084110f6e104c2d883e30a6615c4003848d0cae03d4589411180e6077c50081351302022c59f81110eee1c5c1008a6119ea349c5a486cd0d363b042d884f11d76036c00780cd09b22afc0518407155a08342ea8db4957f1c0c062411180e6077c177877700e6077c500813513021b645308adf018602fc0a782d1188e2f5463981110b2a342a38bc139027e2802100cb45026e28520efc0730eee077c100813f0e2e29d418980d915e60b3c321830904363c7c3918747066928ee1678d508e2f080409f813b132a313438b8a7516fa088c0458b6b0b6203645798b730e330b3c6a94717827e29d409d899500fe1c5c38c48e58612082451d471991ca036435086a501a62bcc2d68625003e017c16780c51aa2027c1048abe8e2f04fc06c8af30c8e2dca100cb45027a2604100855d81162cfa100ca610aba2d1427382010b5a03643528adf0c862d0425087170e523c7a38bc4dd0e7234ea377c24f0dde39f4135455d8616036456f4201968a04f44c088b914c2313406c807f01a62d0400f8201027a260402f8adf09ba139c53080a1018a081411c8aad02a229cc0a78e3f0e2a1c6438b800316261bd43c3872d09fe03b457883f9164a15742248f1e964b2ebc0978baa95e313341f4844e84032d1409e89811172313403f80d3003e2d045a38af107be02845928aad1aae1c6439d8200964b2d045928b4909f2014c2f984d90c762c8c0f94b2589ce0c8410087a51c962a6c35685d1164619545a14b2389ea0e1c20c4af1968a2d1c21084dd07ee1b6c3d3820189ba38220fec201060207f2539c207147706840da49738b8610020efc0730eee077c4b9499389d60c8421d84df0c8e34124b9ccf5169213b419080d915be29845a086470fd22d0c32a86ad11c71fbc470c7231e3d1b1e36385e71475077e3bb87e903be04ec06c8cf514f22bdc5bd897316de2ddc26f878c913303bc09641df9d76077c3bb8313027613b444c848f0962226c32786550cae2c8c539813b0962264c16780d9190e1ddc47088e301a6047403f82b3003e01140a8814f15df31cc623489b8d5a1d9459241df8eee0c4c09d84ed11320c1c16786a71d76123c2588a7103be2dc43f887f70caa1b743a78691066a190c1118b750d9a1a8244cc0d912c62bbc75d80d91136226434c848f09622bc421d86550d5a1fbc3f88e8508ce0dbc045807f01a62bb400f84df0a1e0f7c27880a108212c961678c4295830b643da4a578caa34c251dc32d0d7925ce04589988f6b13ac1898d208f1b191c24a843b08a21b863c686e11e3d077e5bb8c4f16e101ce3bb80731476077c3da897302520cf43e8497380e61ddc51d81df0f6a0b8c15c80d90d961e2c53b8b7517022bd45938699064213b418586471e3e195c12787210dea120472586b3033e0684358828d158217440ac832503f51ed63da80d9040a1e2c53b8b7515ea0c2c323814f1e3e1c9c38b8f470f3d077e0ef8a57040a25cc5be8b73046e2afc0d080d9164a2bca4b9c205027a2ca411f86cf006a1a8c06c89730b5a3c92594c205132e2dd411a8ac10342036457a8b258616053c3238b219e3e35240d74ac38af205a252bcb79023e077c52b8b7d164e2e0418c82c90cae1bbc3f88b750dba128406c86910c8e2bd252bc6cf068e0b946f2811f0d421a8c0a88129024a16b42df864d0c6a2c8452b8ac315ee2aa45944b2195e62afc5928aa9840e38fa52bca5715522c8425082071b51295e32b8d5b187a061c6e041df94ee29d409e893d14e208fc25081df023e29e452b832105921bbc32b87f10dba1a4432186cf0d4128ee039877714761f0479b813d01b22bcc53a81511e7d3d2619282449e8f16b40dc4f3f829e17dc2cc82d30b0e3cfc6a74f378bee24f406c89631e6e39640a885991e8b053c16985871e7f3a0419e8d0c9e7309341824f3781b2258c4c88f2d0e2a1bd47904f2d8616087c7964f35870e3c42798c6d100693cbe0d085d50e3b02546ab81d90e3a1c42796c14f03713c9671f89629e4713bc2588c978da2141a365c3270d9613cc64b8342947701cc3bb8a3a9d4f01140b34a3b94763c6c3688a3a96d308340d085d502b6075258fcf4308252aee2ea8a9b864213b43574a6f85a634b251dca9b14ea022c5388a6f09be12842108e090f561ea436f86dd15763b6c51d8587042618442ea8abd14f12aee15c82e51492191c3d64a9b953616c45b48a9b0b6216b455d8ea716d52aee76d8a9b0b6216b4273808b15760c740d08abd1c8e01fc5b781a901b21a642ea8aed0d5e0c2c75287ef088e2c7c126832306093a9e3528e7787c239542004a9b95363c8c73b84e71db6022c55d831d041a2af47538b6e9c5b38b40ea4f2395362da617182e50572022c5b48b6b15da2c7c32384a10616161c0a7824f04ce3b4668e869695af1bd41334abd864e1b141a14a9b87ce2af406c8aef15e6137c2108e090f4a1e9c72586db0e1e0fdc2668d590c861a843628af71da20c843778a9b15ae3ad61718eda9c13139c2108e08957b0c2c75a8abd063a08346ab87150e323a1c37a873b0f963c845b984e7084213742808e9d0c1e12645bb85d116e21b1427b8eb29e43191c78fc30b029e0b4c1364eb584be17dc11a8eb4957b2afc55e84e70842137425086470a021e9c779c6db0e1e0fdc2668d589ddb) (ReplayFast.packedGroup 6 0x29a41128b62963f2c7c0fe46758a52148433a47358e6a1f8a7d6c5790ce93eae0a4814703f5080605282008dff1b7c306428b8dfe0a2a7d4c5ed0be214ca7c7cf8f03f908060fe820102be007a7d3c21d04562a427c0cf8103fd3e961f280909f4709ec3504fa18dd6119a7cfc44309b130fe0438cda91eb105420983e3187d23c647888f5003d24361f082f68a9b09fc2a6890c9f3b170c3524f9b834206ba7ccc6cf068539462ea831f1ca2207a011c3ef00453e5e18f8f958baa07627c9c5850c253e4618b831f167511ae32d843b092a03942354f8f8af219c27c5c18d1ac53e265f38bd1031a2fba35fc5690d7d3d962f58f649ed7089c1158b6298af3dac67c8c5718013dae7b58183031e335a7c3cc931acd3e160e286a49f0700ec01f81f89f0317c47b781f89ef703b46844f7985b20b745044f71844e084455a46ab862e1aaa7b6cc051ace05d46814f6b97a605dc5f24f6785920b744fd4f658bde077a7b1c21104562b427b0c191032a05ec6b54f5f8cae37aa7aec37d08253d6e32a8b349eb30e4c60d4f5784a20ab27aac03d01ed1afe2b586be9ea7056c1648d5c9e9f0dec647c4f5081d30e63398c40978730e45fa4bc189ea323a5dfcbbf178206345e14f4b8b0a18427a3c31f1a0d398e19383428def1c3c37b4497892e398a79fc0df051d3c5e6498f16812f012404b4f378f6e1212792cac3000a059c02484889e2f0014753841298732f8c0bb8c389dbb19ac35f46ab8cae1aaa69bc5f1003e029469b4c8f991e1212769c4b31d8b0dec1ea4ec19cce3a5a6a9c32b0bca354a747c6c11d1d3a762e186a29cb713e42f282f69c730dec2094e0981de0e0c2444d5986b60fd26a9c4f90d79029605380a483a70bec0e942c585b60b144fd4d3b833e0c120a1c303028534ce0728a2c9a4f0c0c13f4d2181aa007a682c9fb01c22cd212ac2550c8124360aa827e8cd32434488853284a7094c00f46638cd2198a66dc0d7003d323e26b840e989f07ec62781fe828739c40a1830498e70934181828d02b2080a0cdc0450335313e0228f6e989b146c28b86748eef0d543bb4c4385f6075261ec22d04422a42331c6630a6517861bf84128bb7176c2f08532975f13d420a4b7b834607225a0c5dd0bc614ca578c31f1d391df618d8c8e816b02d43be44c7898e2bc259fc4db1ab1207e18f881e8e2f138c5a04215842a1c5a429c02d10a51c2e2768b7a87170c6c38541e989e207a2011c0230715015608d8054838f15340e3427584ea2cfa3adc04d0eb516ee35285c90b7613642208532975738e40d74b7b86421ab2385c4e90e152dde2798f1696e3085c3ee4b6b8d9e0d125a0c4911cc51f9e18a85d5042e1e7235cc1fb03fe01dc3f342f785ee10522e6c5cd0d450bde77d8047081d0a4e19685e70d71071e0e3815285230a4c17b8290967f032c2414b29808602a2579c3a500152afe0098edc8a97152c1ff829e955b15047c54a61814e080a3bcc6250ef109062a0862304822702509c58b0015284634d834293cb15340e3815493ab04e409b88d29383188c45cc5410b9d22de31185988387070c7694855875a002a429c3951db120be1ca800a8fbf0e6c00547ad8766002a04dc04d01351df61cc87de8eef0d4c207472587a2165a36bc6d70e2e24ec106898a8e2f082410b89468daf24d44ad8223129d17062a082410b9d16e62a085cf0a4216422d3c56f0b25167e4178491105516061c7800a86f31c941bc457f8762002a2aec27b0d4914567558ec48557051c15544d5871a1b5a23dc57b009a11ea21fc5b90b8214ca1aec5a709b10bd613e86d8840306940ff41e18b7e16dc29941df8c92192c29941b98a46145c32641b389ae135424340e783720bd40d9409789ea039c20c40739bf230941ca8e0c8017077c00581370efa01cc0458a0e80e7077c04b845900e61c5c10084bd1d75025e55f800b026e077c04b8a10822302841c3841281330c246994097801604dc0ef80730e2e0804509877d012e3aec277885510a61ddc4e086c30d9a01fc50c8ec10d3213b404c864713ca035c00f80a1070e2c9420985d115361fbc1ef86db09be143c22483f88133088c276830910aa214c189809901ae007c1c381110142104c4ea85d11aae1c4c54d4111870e028c20985990b0e044416c8c8f13e504461948251060a03d468481e104f636ba04cc9e51cb6354204bc1df0eee002c09b89c100e61c5c10085b10d9a3b02005c07303be280409a89810aba01cc0ef871704023c6c03981df0e2e0804366807303be1c5c1008ebb00e6077c500813513021c5c100877714c22bcc76081111692140c5a084df091e16c427683210d3222dc45d87ad155a08340d085d51d3a2a6c3f787f30fea1b6c387871f0dbe2bc40ec860d0a22167c1fc8097013215fc2c0843d087e14541ae800a8f5b12f4247807f09da0c8450088bd1172028c59283df16521eb43568a9b19b6193c2e88b1308260ca41c38479003e035c06582ef05611eb62d887ef0fe21b6c36e83f908920b743d64b2989da1a6445e88b90a6a14443c187f508a22a6c32385d115be104c06b8387003d2c9622f841095e701cc0ef871704021b0c55fc07303be1c5c78d820082230444039877703be1c5c1008a01026a260403f808b167e22e445e80d7003e192c3248a6109e23aec78d80a119ea)) (q (ReplayFast.packedGroup 6 0x3c06107821b1269396627184669b7b0844103893a989713ac0728132979310747c94b698a5e147432646ff9e02355a0d8cfa703610a661718abc836307640d88b0d161e25ac0458afd0ea20c84551829915b61bfc11d8dbc8dff2a8c56d8b0d161e29448088b6885331d4455182130baa0c8c1a2823b0b0e294454d85b103b71bfc3f941b183b20a645d489b501162e4c3a88ad3063a06c40448ad31676056c1278213152605440a7830b034216c47378f17176506c65d481d9136a1d44569821301162e4c191834503b608ec549814f061606842d881b10d421c543218c4a8533076472c829901121cfc4bd831b1fa6256214cce5905323fec04587511f2213b4797821317913cbe521821f1ffd2f265e48f2e9fff2aac5218ac71ed716c471f4f2f9e5e2974596814f061616c47b54ffb9cb20a640ec897b03b20af427689a71fe7161c7eac6470ef93966191834512a20c8c14c8e590ea21a847f986a29cb30c8c72c82b9068539660ec8321128a087c18586a10d46190c2d68d3d1ffe1fbc68389ac85331a640ec89b30ea20c8456882991672093c044900315220c2c10381a11cb239ba14cc1d913661d445688323068a081411d900315220c2c0d086a30b5a0a6479c8e6e9f9f3f3c3be4dbd842617546de4fd389da2f227d8c213043e290a5e4c2bd179137a63278439091917c60b085f103f91b6636c8de89ed706c4780cfd50e211af676385691e0107660ec8fb101b23b920eccfb103b21af41958fc301560cb41248f6a9f9b093c2234d3381da057c15946bd83b239c427c86bb8d7a34cc35d4f6b85ce3ec47b58d92852b0c1414a81f8854f0a9c0f14fb183b23e9e27c83271ce23e1e35d8eb31a6717ac2f78ec09a0b34cc6824f638b0a002a628cfed18a214ca7afc13b11a53cbe7e68a5c9a67037c6994473802a095c2394db7802a003c0544c51957e00640544bbf977e065c6284c43988e31bc0c78bbe987b053c677472b829e161c686471d8b0e0b4c68647138c7a09720ecc1d90b9a07643898135146a03644a886a30d4215245d480350e7e2cec5698f630372056c2c381690b26358a389c1d90b9a07645498ba9044a04d451a80d9161e1a8c2d680351c7e2cea2e6c13b16c9076609d871303b2173406c86a30d4215244a88b631ed606e42c385931b6505960b282b28e27076461e8a690d421a8c72c86430e262c6418d85cd01b22b9c1858fc31a7a3ffc3f78ffa8e271a84351854903b229a472c8c3d0b9a0364573830b0e3a0ca4190864d04b20c147ff819f16ba06d43898d068e3b29a461e8b63156a3f4c79745cd9dca07662e6803503b21cfc7b186a10d46254406c8549068e033c092871c89c3056c1648c43187507662e680351f0e1a8435180d90c86152436c827503b20c947bf83430b9e06e432682b9024a04a439583ff07fa164c1ee8eb9001613842158003029e3ec456d41d98d42173401a82750d46036436c854905320c140ec8125066e3e9c38ec1b902d2164c62b41d98b9a00d47c886a30b5a1a8406c8f87068e081438e81b91fb636dc52881d9154536de1608f5e8e3b29745558adb0baa0684185871c83b3068410c85d5063607626d1c30b0a2517367c38da30b9a1cfc35189510b5a0d14806830d202a109410c85d509da1e726d1cfa71f0e402c15c86a10d463e8c32185ad1b46403c0a78db6a03709141a2500b868e0d0c102830d06460c94806900b0baa1a8c4a885ad1b4606840ecc6ab0fe61c7c36f81d90166183a7c3c6991de200d459c831b1f0e0b9432b901b0e7e2b447b1815b0d421a8c4a885490c9a06e431a81691ac9406e5868ef1006a2ce45488fa70d4640662d68e3e9f0f00d459c8347068608141928ad10d46254406c85ad15222c340d0830b049e144a6dbc30b1b6d36f66de815b1f0d405e1698ae6a02b04d450f50138eca1a52808c71f0fe61aaa3acc1a10eb13f260728fc8a01f04d44f5500d826a2772805c13513f54026077803b0259401e15e831f179140160bb8c24a007053c5484fff8a923ffa7a4cf490685400636c8e3d0d3d3ffe27a864d0a523ae41f085ce9ffb0c1c1344ffb9a0e33a459a4ff9838a091a7fbc78f08d13fd618c83211675111e0d0830b088d3cfe12782bf1e7d3fce2a4864d04b20a641824ff1802a036a131ce87088e098c0d840d181a213627f7c54f0c993fb600b801101513fae32d84950d213fa615f828e8c7f18fc221825c84cf093c1334641888a19027adc6571eb509ae321826a9fcf0dec1ed4fe586b6115a158c25705612b5e335805289032b5c2404fe387c2079c20a4fe18b5a3f727efc7ef1a0d3f7632186a49fb718d43384edd86563b727ecc64704d13f5e21d844e9fab392c40f4fd386220c7c5b24fd18c6a06e43384fcf8c8e2b2a7c8cf9115560c6c5694fcd83422aaa3acc3170baa13a43ac4fcb85f609840d74fc986361974777838a9f8f095c1824fc5831e362a0edc2d3161d075e0ed82f903ad31460c58c509f873f0c56d82cd16313f0e15e82c315cd3f0606781c89f7f3e8c1a14fbd9f763d6c59d4fbb8cae196c5d24fb9864a08dc5b54fb7861206c27dac309036932be06f8cae9f6715343524fb18b0e1df2395c72b14ba3ebe276858705921df25b9c58d06fa0f5a255cfaf095612945b94faf944e128c50a4f3786f613d479b4c3d987a) (ReplayFast.packedGroup 6 0x23a609f88c091a713e41a9801306aa0064765840e885310a4210898e91630e8460948a1896e37ba440d04d2095218e16f8342906b0d4c1aa84f920ad1c7604a8c6a837f03645b4416b8d9e1a8435185c5207e147429780191ebe0242003c8e911a6001c41a816b20ea07620b5c8e911a61b3c38e800711d2234c0b589010a4a0074297801901b2024436288a116d23e1448b86470d4a047c0df88b10ce2097432b82c1060a0ce46f3471d922223a4469816b0a4a147406c808f114222040a985930e3a0cf4740416b90c641c4003d07711d2234c36789110d8a007400980190116022483e88f111021a942d882f5000e0c8c83f80c3067a05aa83fc8e911a62444292851d0cb222842c98e80800f245c292852f116219c432b8006a0ef23a4469851d0a5e41fc35090751ebf08fc7c6834693ab022c044907691d323a4450833101b2275443148e9866223a47af883491d3097c28e808902a6220416783310436053c843908105de33bc06188e8a10f097c00e908701b5422635086250d49421e12f812912022da43238d12a10b191c732501d8d463a7480e469f8b8a1a7a474c35306a237bc1ea88e8a107053c10d8ceea10337bc5fc88e8a03b17140484c0998124074606507f83b21a8c41a907d8a56147404580890b9d41ee36281b0a0f31b3c3df471d8a5e1474292852b0cd2164c0a7871c847717145bd416b8a4a14740098edb067e05ac11f823b0b2631e283bc5cf0d4541d600c9073a07e1b3c3df8090a0e304d441a4c0998120e841d68dc2a0df1b540ec4bbf812a2efa5f9c15b0cae3594675818717e50ab612882df06460ab2836c42d104941ae3d38500a0bb31d42804bf986a60d4482e497386aa0d444b94777a06a2fe43bb850aa06b2fe4292851d0b252fe66f7835306a22fe2766c2e51dc1382e1928ecc87230d4c81a8e0b07220ea41d18e0ca0d308fc1a34def9bde41a481a8e0aa0d337bc1d183a907220e34292851d06a6165c7064e0b86a60d447058df1075e37b2705c39d072e37e26fbc8c106b6231a6f7c38d0a4a14741a98df71bde165c7084def86a637dc1a88def074a382a6fbc38d0a4a14742cb835120d237dc1c98e18a0d30e641c78dfea06b0e342929034a0cf036444b4d899b120e7c1da83ab1be141961c8839d182d416e28e852506a60d4482d47778c3613c43bb506389e213627acc3ad1eb141861d183911835417e11a8658a0bb01941ea505b8b260f4a82cc5031ccd415e2f2840e8ddb13cc733429b85361bb282ac5a10b4a07fa829c5170a42173a828c38d0a8239e2827c03f1e752fe61e9800a872b0e545fc504d8312412c0c68d86a097374c0c28d9e8a73161c2c58b7c806700cc2ce444b9f223b9449781371311057629c844b07de057279ec03d1e7941260b98d66a08f07042685003a0062c325f8c14f05a233ba214c429132e106c4d044298852108c5b64bdfa08e2f7c607817317e1411e823818b02fe3392823cd0f02ea35b24c7c427085a263a822c03f02d5410e36886a0a083088c19a503f8d9e3a7281ec2bb066940ee0a78002a0730b3c3da50378642341a625c69903421d0440f4c43864204ca5dfcbbf18850e561ca83ad07423652235c4eb08d502d601980b48c830c64625425b84b6190235ccfab0d712eae1858baa964b13d45924c8d89d23232377c31b0ddd34f61858d3c8503072c1404ea586363a92537c30b14dd34b61858d2c9e0b010c782489b862a226a81ac51d0b2d35de0c481711aed3e4e23c902e86d313d41b44c15982a0e946174193827e3e4a0c8c193032206145ee4c7982aa35e2615cbfd02ea357a5e3c0b901662f1a056cc2b015a31e2819c0491e0940c630d84129e5f13d424244d389a63cba817c04b04e509f613e86a4a05b063c0ba8d769813301c1c98c08872b36641ca8d9ca03b37241ca8dce97f7362460a901d185d2fe66008bf907262fea815c2ff04fd40a600a8090a04f05c40c38beaa03f051480f5025830e000a811c3ad1bed408606c8f909b1336246ff83951c21407e0a481c8a03b0e4c60e4d8987420eb46f74d6389ba136c5a54ac589ba136c5624bff9b122ffc0c58cf693e70eb44f9417982f2358a80ac4dd09b6266a805c5430a8e09fa7b0c65b19951d3639c874c99c31b7434a4bed827224ca476c4dd09b623b25cdc49909422e6a343c6870f512f6e0ef86a482f33d840bc817d03262f9a0bccf6117de05e4606453b97b6402a28ac3ef0a7614525edcce117da05c45ed4ce1830e05ec670500f894e2d0a7c4ce0b1c320e84611436986d2103a512c4a9093228923e3c2510f8d35e66bc9011201e05dc0c78f88a02335e40cb81811f11403e5ea818319b135e66bc900f02e6062c7c4500f9ad605d46064d799a1a338c0bf8bdc9a7f34fc6bc8177031e2fb26bccbdb0306338269fcd3f185e05d46bc4d63a01e35746b1819717c9403e8078c0103022fda807c18302fe362a806c49909422d52805cd6117fe05d467b4fff84e6148c0f940d581aa0292780c043008a3d5a6decf011b79094e738825306093fee25084a7132136f66de8a39043a253a780c2271e01163e2c7829e9fa7162c34b4f93827221326eec4a7001535a62548f92839f36246b481cf1bb93e9e18b8c3a9f2313ec77281391f213e4e2508a049f2304fc4924f2f89ae1062512c4a11449))) (q (q (ReplayFast.packedGroup 6 0x5146354c9997ee05d46ae4c7b9abe05dc6cf42af828e052c1574c51883a0d6c6fc4bdb8cba2f6a627c01718aa3a74048423b846608ea61fc6d50d4530461918e7097b7093c7f44bc78b6e1a8a5b4c6631d512d0633386b6964f0ca40d1830504ae021400f4b1b936a195c4bd4add9e8636ea537cd8917f641848328c1094bf13d41bd8f10931f0394160865b0632395a266c3f3099a113a480c5d10825230646081c39672070c09f8b1a91eb128c1ad84df08ad23861839038918323044be81c302762c6a463c2090fb9230646389fd03862302466c4df06b60fe2463cb33118e33d459e48c7918e1fa459b48c781162cbc26f81c316360c5406c8add0723191c64641c3838623344808b3d06420e4459988f512fa022c59784df118e22cc06c854f0112034c56e8a5f0556191c02f8c8d166e263c70b88e10f4d263e20d8ed3164d240636281c291eb070c09e88cd8da22ce21c8c9fd12021b440e1c1c313fa04e447a41c383862ccc1c8812502522334619439183862ccc1728add0c8e04a44668e330d4606e42a48390919b128424a8b39119a2cda1c8c0c10b261a8413a864d0c6a0e446a28d4f0cfe356a1c8c18f030e0e446d981e302d1070e1a389510385240609c8b3883872fbc0458343064a0d1c06186a30d42414c0e1854902d2164c6bc48f59e362ce2478c64708a1237633386610a55234e1bd8f2e8d6f13dc35b48cd89de141a463c4e7167213ac59b88c70fd227f2463c4e7167213b459e8561118304dc58d48bd8d861a8235dc4f30d750a1e2f785eb0a550a0e14382831ac90a1665682851941225e0ec883090a3018c00f48418f6e3c722cec399085e3b3c2ce400780ee001a41dc5710d46168429745738b4215cc29540ad978e02b22c1c4f907c617ac20a454f8a960a7c2a786a4800f001c2c1482b800e2f6a06ac00701a9094e0038252904b001c690480f800e336a100c007040120260038fa88ffb001c7b247d7800e30fa3d1c00711e9176e00385da814b001c0524777800e34da0a1c0070285198e00386628d73001c35c46ed800e32622ddc0070b75167e0038b4083c3001c0f0443f800e10fa0efc00703bd020600380808a67001c63d452f800e3a5a295c0070a65007e003801e8a3b08e40fe403387321f5c019440d876a002a1d0c3a100150d561cc800a86a7145c3374351829e039a041c0070106007a155c0070f4509762a58fef0d4905ae1838c82800f203c00340138caa226a003c013027e001a009c01302d6103446e416b8a3a004c12e835502d63d3c32a88cc82d71c2c3f886dd055605ac28e806500260d4c1a8890107aa15f424788c70d1a036432388968a3b147429780068a3b004c29588dd117a37bc0b584b10a3914be009816b0556231c04588c109be37dc29588dd117a37bc24784e50836385c3d3870f20ce191c22b452b931e004c45e8def0dda12da292c7870ee90aae00988d311ba0aac3bb8a6e8557004c1558a6f0a3b004c46686a702d6149429780d90cde225c5b488c70caa191c82c8e40855705ac00984b114dd06fe213905d103d05ae009880f10a2001a009c013011206fa009c013011e06fa009c2ab02d620ec0df880f000e097429585250a3a0d4c1aa852f11e2209426e87fd002636ec628880908322ebc27c88410baa167a155c80f105509be191826e803b0b7c74c401989ca207a009c1bf04ba14940098325045e068c7338c4e802700740098019055536ee192822f1cf535ae6b281d11b7531d682e87c284df0b7c1374c4b97860e460ba818f1afd06167308391030a06240b88d6a87230e440b98f8a985731d470b4bef9e920d1a450c31f1895200e10f8c56837f2fbc45085250a3a0d4c1a881bf20b6049c40141bfa07e06fa5fcc32119192fbe40780070ffa022c0df48a1901e22820dfc80f037e22861aa825d06a6103c27a88a100152bc62d88af0922f07bc14d41bf84ba245c1aa8f4f17de05ac40781be97df0d441a983d504ba3ca4209497387320ecc60848ed874e002a474c003204e30aa12ec8e904ba001c82c877691d3097478d8006906b061c0b8818917dd206666c8cef02f62f521c8cd5d02ee362a12ec8190722382c12e439192e623b4474883509ca174454d87f50e7614041c8848f17f10e462808391001537de6fb88bc9ccf0b8c1b648e984ba23a4705c16b10a123a6474841b0016206412e835306a201941eb861b0c2a1a8a474c97304ba05ac474481984ba05ac40c483584ba20d409f816b11b931ae6818d4f02fa33b24b9c97304b929be40c8006931f13dc733491780320242401c59307ad097612e840d89f2399a12ec35506a6103420884f1000e200c12e808b122d10362068e66922f04f441d4803901e200c415c13d000d200e12e85d1122e022c4208a9b0fde3a1c3918802901f13c4733480386aa0d4406c8401011e203c2d688031056191c53749178116399c27887fd000d1cfe03280c484bb399c27884f5206a09740dfc52b0a3a02242e786a5037e12ea12ec5250a5617d473384f1000e103400e852f003202440d1873f0daa0c94117836d052a0c140f5825c8e7f1cfc40c459f89ca04f454d859f20b9206609f8818922308bc70548f989ea1042478c8f11076108c47c490186a60d441eb48f1884241b2428c139027e21423fec13d02721ff240cc13d1031) (ReplayFast.packedGroup 6 0x147c298881085af051c0a286250c46312c5e18ced0306353a161c2c305ae211a363c4b51d7519a633489130d8d19a64228668922719a400b9072900b051c0a28819100a32622c4c6551a0e127480940598b1201641de427984f2071a46ac5290b9d154e0dc843280470fbc01185fb1d5503062a980c08d3b150c2a0869c916b0b8c33948819102000a040c329034607e40af8fc7010108061948200900b081440243a5874a3d620aec3a302b922ce3608bc6803b0c8c00e48ad89da310a0a1c3010285098e1858262852b0ca414a44e1862e1382455c2ff18e51d66185875884033eac10047a389ea1e8a453c1e51fc5228e1798fca8eef149c3bb489d8572404244bc3191e7d22261918b6a910f13dc441c3270d8a3e1a43ec6c11d3921ee12b80e91e0d1aee36186ba90db08144368871911e209a3fcc7f9060921be196830490db081405488730452083c441886d015221cc41e80b10626221c09f887d01b21fa4437887b1a0e1fc4398898f10e2210e1948e70907b02a44398137108520de1278fc89063051c63588311ace05dc6d9483182e206246bf48278cd214b428f85311a422086044808b0b9e2046352855d0c9920160a38145103205c40c38be68ff30ce40c2476d8cd214b428f89d48cd3052c41b852d0a4e14c4738866918220c9c1928811107a20142fa85d50ff220c436886710ed91fe60a5882102721fe2410c14b1ce20c944028327107a00643fa873b0fde13b434c8c1110220c3406c88271016093c22387ff011e2084434c4211c2d19a6363814b102a39c441b8011003619a436188bd065a0cac3518889100a3fe440880f70ff2085c657466982962054738830d107a13b409b87f901b2222440588270c8e19a440283291022195c4488e7d0d5919a60a5883d102a20dc29685270396085c2ea85f510d236e20a5c669029602ac36348918576093c7fe488f8b8a407a058c147029202c2334c0ab002e41cc0a58e71027a02ac1928fed0a5a149c19385f50a3e14c444788970cd2244c04a833b04321754632484186f6210243cc4af1d7521a67c28246829704ec73885270a6221e436686d10d86236444880d911122254461864710d20ca40a588a90ce20b046438de690d302ac2968527111a3fb42fa8869012a3212448c8790da23c2243cc6a1111221e44488f08912709ec17448919ce202ac2968527002e0c941938951108a3fb42fa81e9012121e6350801b10f20d1c445c73d0fa121e643c86a09113147c2988e4490f3147c2988e451e11052e0a3814b0c9e195c32a88a9119203c419482b690d3235444685d511b121163668c4e8d8f1b1c09f813d10291b1e467813b10610bf65f48177183d0a162c3828383b62a6a058c32d016107ee20e800a835b13cc36340b18bce07ea054c0b1015239c41928323064e149c28f8011003614c433881ad110e2244103828301ee0b9408e8eaf068e1b3c2c94283828e0a0c17282fd10d106b62988e71064e0c8c2938671016202a41928011003606b417280f7050a051c0a2865710f2211406f8c9d02e2329243cc147040e056c42180df19490a1632b828485fb056c06f8ca0850b051c6b28cad02b6037c42241ad8a6239c419383230a4e19c405881ad05f90a0e43c8283050a329a141c2890506357243ccd91050632b217ec657059236420d6ce710a620c9c19185270ce202c40a381450cae0b246b781711a2902c60548e71064602c4438417f828e051468190491b2502c619183251116081c19388b50a4e051c008853102960514338817f035a09fc058833905ca3db46e08f3b0cf6195443c8da9095e22aa0bfc3230a620c9c29386710a3e051c0a28cd71a02340c19c818519de165c0bf868317a60f4467b41cf8c2a33f20d6c3230a620c9c2938671064a222c10388b5028e004400d8145035a05d40bb8173039e3db46c98dc11b660b9432a8f2701ee22ac1e483d10911073e19183251116149c28f8147028a0ce40c28bf70b263af42cb83d10da6361c0e784ff115906b629883270646149c338851f028e05146b38d65067206146ae859703161a0c5f283d11ac102c60a5814504fe0ce46df40a99ce20c9419183270152229c44388b51122051c0a2820702b6053c66b40a985fa02c473883250022005c05481ad0646147c298888910e2204410580950c9a319a444ce7105fa02c434c830d1112202c3ff86570582093c223872f187522262988e71064e0c8c293867105fa02c41928011002e02a404a82110cae31a2058ce71064a004400b80a910da22244028323064a222c19385270a6205143388657029e31640588d0085fb147c298864d05fa1a9243cc8ad0272211a0d6c1ad10de191c43c41ad8c861a942988e71064e0c8c29386710b5a06b217ec52d0a3e1a8404586cf0b9d06b632186a1064e0c8c192864320862274186852d0a4e051c36783391d6206b445388b512322244185824f0582083427381a11b2235746c78bb905fa07441448701026506b634c84e5035a22cc449888b041a207c18581a104c61fba0d6c4e5028a195c3e187f30e3e06b40a38889114606841068d6b1f2906b632b830b05823a946c881ad1a29227648988ad111e34dc44e4d5b8616093c4504d37861613b40d08ea49a4305140a3818519b7149c28f859297c72f8c0bd8cec82fb05f45ee4c6b828e)) (q (ReplayFast.packedGroup 6 0x16141a4834b09460edc3b487070e1e1f342298fe10c250b6e1f8867d19ea23ec29f882d062a2054477858506920d2c43b8ebb0fd2123c42b82db0e4a1d2c384805b077119f6261853f105a16142fb8349011e13c475d83e109b2022c0668087003620ec25e81f30252146c2918eb90c7639ac2c88dc91c0a19f4703483b8bee0cc4592845f014e091c41d822d0dad20ee1a4834b1b3a3da46ca474d8e9a114a29fc53f104a20f441d8902907b0b6c167886701b2229241dc82d094614fc0478825110a022c41c8221061233d448d83150692050419a88670e8e036438788a50c8e114a412c6cd1d3914fe1f88d2311ed0fc61f8853f1935205624d881487e3209441e83f11076240a41ec4c30946002a412c8250d320fc441d890309da0d2426f834f069a042241dc53f18a5209629f83f118a6246a29fc82507e214fc691891a8a7f20ec1f883e7098612f406c813b0b5620e445e86c3011214fa412c825107712c41f8883b026e219a41dc4ef1e1d209624783f1104a348c484482789da14d2084c109089d0fc61f8882709be04dc75d8859091e12c441288fc904f0fc4276869906920d3c1a685350ee2209c1f94069808201a21f8c82d104e0d241a7834b069a20ec482858509be128c1db87690db61c3c1f88fe1089920ee2618349117a1b0c72a8dfc905b130c0054827898607ea297c32d0a5d209618a8815869e0d2c32a8d0709d23e823fec50f1fbd08c63fe879108d10046118801083d302940f4480b811623aa261c4c31d75131641287ce8987123c25784b5098a12bc24784c30e1e202c09b8815104e20b42b0813706920d3c45e8643089a20c626f8135104120b61a488db208620ae3218452904f13ac40488259d0a1fc481b4821917e022c40b4815895e130c387880b091e13ac40481371d0a1fc44628561206e2412405c8fd1042202a261c4af091e1e4440a84c3101223f4410c4df11de022c09a882c902b12bc40a84ed09d633d448548158f22123c1a7834d101223f440587830a6a1a644858561026e232a407c32b0a5d202e2478349069e113a404c34f0696038423444c5869e0d2c42d885909d613143c8846708d6193c32a884910d61b0c5bb44c586921c3c26284df10ae022c3fd813b08a6213c3219042898b0d3c38783490ffa113434c8643117a21aa229c453098a115a402c25700351ffe2e286c10d451ff61a6834f0a1d1f3e26284c30caa119a308c6110f9e2a6a3ebc971027a2c623d9d02b1ead1e8e06982aa8edb0f3c692472586124102376c17b030e33aa144cd7b0512333217fc2ff1ce51b96044808b20a61a8a35dc4f10f65198e05e8066810315242d1801e8023004404045db8022220a2ddc011110d001e00880068b3f00445b44597802221422b9c0110ae50a1e00882868a67004446e4531802220ea297c0110d7514ae0088b268557004415540838022020a293c0111055035600880d48a3f0044412443f8022203a16bc01110110b0e00887fc855f00443eb425380221e8a0f0c0110bb5029600880a483bf0044331419380223b020a5c0110b750526008859e828f00440f04145802210fa07bc01103bd02c60088532815300443764023802214ba00fc0110a55006e008801e802f1b943504011802e004436688208023052c0088725032500460a482d7028e05140c2857d0296005c293851f0022006c2c985970152188430d80b1055e3eac5bd830d064a0b0c07b883d100a008c10d83c907a21224413414985ae051c0a28185002e149c28f85310b26186c05480b11f560ca433840a985ae051c0a28185002e149c28f85930c42052c0a480a900460b6416e8253109902a616b886d0eda06ac05440238296004416b880500ce02ac0a38145030a149c28f8597079e0e3400b85930c3618846778d8d1b0e363c0118d8284a70724054414b829605140a482d7028e094c0c280170a4e147c2c9862103920364418881511b2202c3ff82d9187920c640a82d7028e051412981850a4e147c2cb8065119d205616b883101b2225440a82d7028e051412981850a4e147c2cb806505a6201240ac84302962052421c2d7106321c4054476d91b21db4446425381b2094a3b6c20710d9094e392825311b221b4103888d10860b9a392c017067239c2129c01705ae149c0a38145024a315c556851f0a621934352417f829e2eaa00bc76d05ae223c054817f0296205443988c90a4e147c418859700ca213416e8725040e094c00b888c8e4b05fc16b888f015223240a588150a4e147c418859700ca21343928da9094a230a0bfc8c905ae223c0a580111232019c454812502fd2466293851f05ae20c42cb88c9111e02a403288d902fe3e8c177472585ae232441885270a3e1c9246cc21b10d9233e16c880491930b5c0a381451eda051c4648171030e2fd2464c147028a2f8a454c2d70152205410d87fe84a7051c0a28d1702e235c200bc1490022005c17682ef0652094a161c2c311520b1c426485f863e393a413c8d9109a1624464482185ae209a311c6270c461a8a296ca6f0015064e2968193026e217a408c5cf0d4919a60d08f968a5b064c46742d78cd2030c16b8147028a336c6bc86690a5a147c298882085af19a440880c305ae1a8a489c1731afd211e1698f12908b378c6b881771a2d204633480c30c4e051c0a28d790c4a) (ReplayFast.packedGroup 6 0x1e7c821879b068e09e419183251f4625e44ab855b024a22d40dc816917e5156e1a686d10f360c8c4bc89b1125a0d3e07d80df0ce61e621a6c9ad10162de44d6880b135a0d344ab832513620cfc15c84e51f7226bc2ad8969069e047c4d28ff312f1156e1a689571f7226bc4d688171286087c2ad481783460c944d8833f060a07ac4b4834f023e22d409489a512f209d425086471c610d364d6834d101704fc4c3434d935a26c41a689af00321fd439d84e51016250c047899d0842385c4d2480b935a26c41a689af00321fbc74381a1041a156c4b4830b0f9f053c0d7455b936226b432c80d912f219cc25d86f30cae369a1a6c9ad069a41e44a1434f827224b21a6c4e503420d2c4b4830b16d60c8c752897886971b3c7d1834686931b447df42db8d821a8212ac44104a909760c984d90b461a8a118c37b07c2323a084c23105b60d2448a810911fe125448384f70946239c2528861091e16ec06c88d101a604ec4198065055603bc1c1825d090a18ec244434985b608c408488ff094a1254430890701b20d24069889f107e191c3e7834c869308c416d810911fe128c4738495120e1294430832109da123c06c80d3113e191c1a687cf011e20e441e887f070604b418584890572193c35687ef0e4609741348665049e22ba12ec2db046223fc44f86470212128c473848f06920d2c12e83d91eee37d21a6c349069e156c1a7834d0d32209a2edce69112110263628750846304f42ed84e50d3204242478231081204fc41184a11052202c253808b0f46137440b88df0a9e017c07783830d9e0f6424488438ad61fee41685928bb704243fd85db021120fe0778838907b018c41c483b87c2136422183871073021c00d45db89f2176c09f8822905b150c2a086a490570e1c7974231895208c2411c4a111891fee25089048813126425088fc87e3068442f423189422162084c231081204241f884e50d320d241a7834d027204f43fd808b10ae137440b85350d9e1dc4433842107e5205e1a4834f069a1a8c2d6883a87e3042409f83f086c339541b086a487e308c40848139109d08c6204810909ca1a64118881707e223f240bc4e50d320d3c1a68321027a0fc4414808b105a1e8c28787ef10271abc406c5d102211b86259800a8213102416d880d10c213b447f86990692036444f8109011e21fc32386e108a5203634c82db09da04d4419808b0211200632b87cd912e1cc43e6410985b60d241a7834d11fe1f3c084440984620b6c2048907122a0b6c2dd88d1027604dc41988610116022406c887f11fe1f3c44f88010c8e1b82403c66b101a3b72204c8070812136c41585bb1209102640388130b76102409c886a881316ec1a4890509ce04f41f8883f011610243d14813827e201c09c8349069e0d3442788c501a6113c3c184e7027a14d440b808b055610262a780ef08122ec2406c4030919201e118890b104204fc4654613864e1b2440a453f8126297a14cc62707ad08c616d82990c2608c441987cf05b623cc29f813b11a114fe16d8349069a23fc40087890a7e1c3421283f9121e16b441e480185b60d241a7844f11fd08c611882990c2604f441188010a7e20a2400c421107204fc40b907901b21b3c7dc8801101a1a8c01a88070b5a2aa4409483b8a6a1dc41fc483181d203b415547cf85b620b447f84df11e5184e118829910621f3c14c82310c2620b41a4834d11d6153c3d1883b0ee20fcc1fc84210b5a240c41ec6cf0d4520ee275834f06960d343c78535081211a2418c613105a13ac1a4834f0696153c3d1844f07e210247fb87828f9f0a6411886130f9e20b626d84dd11d51f3e11882990c261f3c3c18349069e113c415c13f11891f3e275834f06960d343c7853508d21e8c2a7840986920d2c204461389d60b6c1a4834f06960d3447f88f30a9e137c3d1844f0f061e3c29a846908132ef4097804717590a6604582310532184a1f8c349069e0d3426d8108853340fc06c83f106920d3c1a584090f9e136c22787830f1e396432d813d107e0a6440947cf827a20a21f8c2db06920d2c41981d911fe227c36289150c8e1f3c1f8461385b6184c46882db027620ca309c13f102e184c462440986961314204461389b6184c1f888da8c27136c2718349069e0d2c43e88d7085a14043d287a70f561e3c38786df1cb2113432186a51cda16b443a82250cf2184a118c23105b6218441584db10b120ae204886b05b6218427c85db027e213a118c1390461130e32a84c2904313e42ed423184620b6c47f476f8ede140240ac23f068920260ad8290846304dc27588090f221c3c11882db069204e448a88d10d8a20ac350423181c20b6c1188139026a137c419808b11e514fe1a4834f069a14fa3e7c4530f061e3c3e742db8f820b6a1f8c49508110b6e16d8cf511b60c841f844c385aa1a421f8c3f11196130c40a88ba8f9b1fc4385476789e2325a33ec5850d19102634c834f06960d342748655081108c634c84e904610fc669786d107e114fe26f852587e6149422743f189de14241f882db098622ec36688d7083a10ac41043f187e212c416d884f118a130c45d848f06920d3c1a5834d1e361b0c69188db11ae1a642768585076e1d9c418853487e313bc2824231869e0d2c11843b99ffe136216dc3f10cfa14fc41682db0112208c215822d11d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x263230ece670c3a0db419281a3060a034c08d81291d26021400d8709870e122221cc0ef0942136c59f845708720d6c384800a90d3136c27d86a709ca1b5470b86a30f4e16b4779480b842208cc0d180d90b8a3f04352427981d6006a108c13d042221a404786e104f2202c43b8421110704e449848779796139c5f68139126200643fa873b1c2e24aa434c139123d202e83c82788dc304e4494421181b209e409e808f09ce41e42a780d3010a006c0778883042225544a9894b0c8e385c3d3870f0dc10846047827920f2153c06980850036220c5e5813d09ce40544058967135226ac00c87f50e7614047fd879305c6401c108480b84f2034c042801b01de2f2c83c813d09ce023c80a880b134625bc43484a10c8e1e9c3878b3f08ae10e41ad800b09660e0c797480b811e09e483c854f01a6021400d8883027a139c43b880b12d9220e21484b30b2e21fe1c183d490ef09e40698085003603bc83c813d09ce023c3238e170f4a1e9c725870f15762684370c3870dc121d62108e170f521ebe16987ae90d3268c43489b690531f0c32b82c10ed5202e61580188f2712cc3c946e18942137459f845708720d6c3708f2e8f27006c2cb889884f33e4406c813f1f22023c09e9015130626144b084e70942191c2a780d3010a006c077827909ee1ffc4c584211c2e1e9c387845308a20d6c21c89810e1312cc1c1848484f303bc4a7831d1306263427a838704f2106c4c084b30b2e3b1203ec07d01de2f02348cc5b0d2109e62728e170c8e1e943d38e4b0e1e1ab46f48b3e8423139480a8977129a25f44ba84a10032108482e41e9877200ac10880d904f21a8c01a85ad0e123ee483c8f1b03d204f45848a8b1c7e2cd2384c27900563c6c286c13d03b109e610883b901a61c2419182e30f2609e441c80ed1a1234cc0af830304b218c4530427980560ee410880d90da21b3c13c870905c6054409e8ba316122a2c5cb8b8b05a6053c32385b10a191e4e10883b90e12047c13c87378d9e0912384c3b90d9e1b14368821101b200ac09e8ba316122e9459a8b970582161c2768fd48b2b024403c83050ab309d42ac86a50a36235213cc3b90d8a1b4410880d301b200ac042801b04f20c8c1718e67023e03b47c281c51ea207040dc8e470c722afc337882d0566011401f813d177e2b3a13cc3b90422034c042801b011e153c36286d101b200ac13c8325045e0db40d183050d723e0c09482750d4a11d405289110a5b0134291c3d90a5909e609e8b09159e2e9459a84ed200d08461dc82110d9e00ac09e8f1b04f108461dc802b0e12148c35186a10a922fbc7d182eb06460d1410881d90a16165439e8f8d078206e406586350f260ada384c3b90a4625441a2834706463e8c1754523877200ac368813d04f1077e0ef829288ff003c06d4015802a032c23f43b98e6e348c015813b00561c24414873716be04d450380d915ca2d543238cf516c20ee406984f10d8e3c6c1f084d900160d846aa81f3085616142e4869b0a46164471043b980561cdc3848135140e13b419080d314ce3bdc04880ff169a01ec21285b10f3a174427886c707721062384c02b0276023c39b8c5500562d7c5a68135140e03645728b550c8e202c212835b0946114c3c4870900b121ce366901c90e3192407b81e116e63ca47ae486d894621ae323869688ab11543524867801e09ca430ce871145216e0c985771dee024403d841890b3128454148578b0e31247f0868e90a31294478484f8b6206d2419c5cb0b7a007a414c833105121365d38657166d2126154863d1f5920ce110822516bd20a6533822d1519209e0d085d5012a217a411c04d1af11156321845490171b1c5a14737805604ec015813d16b918ce1f0805309f234ac26c461d845e3b322ecc58705a61a5a084c5d90e6e042430e455b821218ca226c75b03f90d3e3218f1e86930d642264279826a28b2108c13d005507a6108821d148100ae13c820506920d3c4c3813f062626b406c8969134a034c18382cf0c8e07a462a80a912a206ec4d786c3066a26c43a2874709da392c39186af19aa2aec44885d10c9e255c4bc8d33014a00aa0f4c349069e261c4d280d912d2191c167830701a604fc4d6831304f208144a1855b135e091c2978d51066a26c42d8874509da267472586af0ba207a22adc349069e261c4d280d912d2191c167813f135a09e410286cd0d4616b46a8434f84f208141a7823d045e26bc4ab855b135a023c5e5899d13621084365c5d50b0e18422adc279069e08f44d783490d963cc482189b112f2190c7d7434f9286156c4d686d1069d156e4a1834901b225a44d286470942156c4d7879b8b0e3c7c1698ed08f330ad4182434f869203644b48279040a0d3a2adc34901b225a413c82050d9e0d3e01a86a3203225e21a4c92d026e04e44c389ad0ac226c43688349069e25e21a4c2790da225444a190430c861e7c2d6820506460d244b48f1f1a920d421a6c26f2066007213cc79b135e156c3cc896904f2261c1a682cf101626c43618c9b0a5e04a468d8956901709e44c389a50f3225a4323880b12f2195c40bc8911cfa1c2a405c279130e1e644b483130f3626bc183880b0fee1d3c641480b8ab6034c3cd89af15762a6c4ab85d104011e6e691834c8f3303642adc279130e04dc4964279869a15841a689b10da2) (ReplayFast.packedGroup 6 0x44403648d585a23c4a465c6df06b9231e21087d4909f028c71c47d58b620d7610f87d484c71c8c743821f04c634b20ccc1990b760d72370c7cb07ab2f24005435d87aa1b841ae813913ad1b861ea813914450d761ea835d0ae304f4370435d833204e41ea831f09ca1a6404489c3034215c451080190baa08343fa885f0e76024c50d8e1706ba11fa2b8c089138608fc3678b6b068e1a8419182b91f46190c4fa89e7049e0c2c2ab435d86f6232c71c87b70dca0ccc1ae857111aa24b406b8f5487ab0f54427813913c1213e1ea8915121e0f544638421027202244dc85b1109e0c8427284dd09f623bc39689d10fea03ca463c13913bd0f56487813907aa28dc2108907033202244e685b1118e1f4c442872c918f08342d8893e87ab139409c890f07aa08444898919110f13ec778888287ab139426e808907aa108400c85d50fe61fd436f873b118e12a428043d580fe06640448139121e13744e583d51286106c00588870ba20ccc54d892d0fde27f448289ed087e028403088d492870c7c27284fb0a0223bc3d2848713f924fe4638bc90ba2221c005472d89ba1cec3968e3a925b0c8c458891b8f2e036a443c4f506f601fc04481111c72390c2a7843f0036001c05e83d7002a20b419185cf110d24662108af0922b04e409e891e922704f448e490f83321b3c48782111dee407435186a100f616fc2db84d389ea1dec75c84d901ee07841c284d2921f066436784fb03251a7e049820710bd072611f86cf0d3e171463e81c8921712844774909937a12a44774907827a2fb2354c4e520ba1aa229ec4210846256a0c9c6a109ea205411f819306460d1c260827b01b63bf47e8853c920b0c7c34c8fcc92070ccc0f544a9895212844e248ff8952213a47eca1906b628aa0c9c6cf032523ee7d28bae91e712a42538e8c919f10842118930909f12844ec4221844a213a02cc42b00b1085611080ab042915ce66f8572907f18244674669841a19a2075c0eb107d22c61918ed68cef0c6c33b47c587861f12331c03b0cc519de0718bda8c1f1714352447f941e109c5104199827e06621eac4a114510e0e108893e85331b0445980f68333183c0cc800b083623ca0ccc8fb1f2206640c9c37b09ea1a8435183830372118c0a38efd03260f520ccc37b0a9e13d403f81990142001c05e843f05560f5c2218621105a042c33b86a483330dec0448e39053240c430f81511dfa11fc43882ef03320612438c4f511610e0e35185b70b7e1efc350854f10e10a6603f843f0a9e0e0c0308299018903de07b86a091f7183c09c88f79406108450548f18c2e1a92473c2091395159636a86a30d4215242e785290b4a1592463c5b111ed0a062c382808c1f04fc30748778612231a3a7c74f16e1183e3078f91027235a447384e709f6280c4e98a0d09ba0c7428087a5090f392c079c4f50d5e1ab42e8864f02220aac079844310ee121a473c08909ea0cac76e847388e60ccc3e380da8c1f04e44788f911406274c50684dd0112139c4df86b70d82282c2d8820d11ce1e9c3d586db0dbe0fdc3078bc907be17447a78a008d6f01fc04486a30d42152435b85cf07c617ac231843f01422c8a35bcf190cc21ada47bc20d0c1d23c647884dd11e704e450148f1827223ae47589f091df139463a48eb89ca1f0c3fa873b11cf35a428048df8cae27c2110c221156e089451c42218432082c5354215845a08541108a44910f13d4352882d0ef6135c202888709191dee27a877a8d7f1afc46e48d381fe3a422b9cf030ae520ae192822f034620ac79788d31f0120160d1880490c70c8c43148d991b2000a46ec82d0b21232e1bd84f51c721edc46548db936e10844d145a18b421a8a30ac3810b25168600b88328ad316842b486150be923666bb8c7a86830c8c171834091af0b8c159480582be2014182452b9222057c295416182c2235a1c0c3810ad61222403c4f71db915c61bd88070ae123561bd87b714be13d446a459b8a36166a46bc66d05652356209854f119615a41eb480789ea104c20887b7091a201c33688ca8ae313d420987b71e8212321aec4f508260d7477e848d0ae23b8a422c84511aa06040c68cec91ab244c6a748d388162b72468cda1119e38743008e26919f17f43038e1e82fb015c0be4097800a3a9c64981671586025a0becc57106a05f45e848cb86ba17d2464cdb701b5231631f8304918710b42118ac88d6f22cc299801f0bbe1ada45fc4b311a50ea61da83a9182522ee2f78b40916b3e7c05248878ad63f6a31bc56d0911151622086a1110e1a8a03ec4b300f9100e201845e87ab18dc246429f87b60f542a2829e90df068c43748b18f6e1232077c0ef01d62232403c4f7100d16f62de88af88c61a9203ec37b00f922a6216842316a1229625084a91255227e12882b68ccb19b43328abe80e701cc1d288b11bd9094e221825b02161364246840304a5226641986a48217042c246489589a63cba447c4411e3909e60778278911b021400d48878b961932442c4a1095228aa30ec4db0c3921de799848c90d31a8435285c50da9202e2598e088c3b13745c444e18cae138221cc2c91f4d084610884391f22032e1b6832503460c1406581eb01b510e6108861d027a202c047813f09ce262c4c289830842385c3d380d90e1e034c04289610036191c21c886909ee)) (q (ReplayFast.packedGroup 6 0x77c2d685b106021a9450589ed10f2190c167800b145221dc1ad874c85e7272c4df89bb15760c1c167874e83bf06840ef82f3036a1bfc7438a0b13da1d1c1678876860316c450589ed145e0c2481c42c58dbe21e41ea41df863e1a640d0851306120c2c4f1409999ea28dc50689cd062616c41848d571d0e1d1c04c41c98396090a079c0f3039224bc2708fb90d9e41e477b89dd203a1a8c35089c9063a068404a807900f616fc2db820b03be27ec4698275060a0c9c51a865709a6341461c41df8d9e1a8c2d6907913920c8c6a988b1060a28d44f5824d0d32368a0e9c2c902b6202421c812f03a5072607984e1047e1b3c5b583470602072407984e1047e2724367834703be3e8c4f541df81e6138411f8b79146a2dac19189fb0cae3ee44ee86cf068e0ae41868905049e1cbc14781931a0903ce079808912f103ce4bc84e1143e03cc3e481df14120b1411c89c90d42224c10d8d9283bf28240ef8a35062a1a843218a2709be1b2a3e4c7c901e51fde19482ef11091f2650484e10d8228d418a8a1f0bd2028c28e8413009a24644f58a2709be191c365cc8d121e28b2079c9c909c20b6c51a89dd1412082418883091ef21ed443b8a2d0e8a392c0798ce913f503ce27680f289c3287c3fb826309c224bc0ec8a330d96032c4ee46cb925e109449782190d8a1b2c51a44e18112098a204c7f30e3e1fc439884e084c728cc50f89c90b621fdc131892f03b21b1451a84ed084a0894190879d0ba23bdc048807b175e312451687c91c9640da131c7f7130e102451a8a33143e028c11a8325067e0ae43a889c90b62267410f832109da1a64192879d0ba207fc0fe819f02b2098c4fd86571d421c2a131c65904c627aa4cec0a3139216c420e80c5142a018448c815113d60bac10f814f1d0217c45568cfa8813261c20487f6930f27244ee87f7104228d4276831f1466175410681a1143e16c440f87ef0fe63a1c38f86df12af38b407347f792ae25e23a7c74f0fed255e04489571412261c51a8ee5125e1b545198a1f139216c411180a3062a1a8c35086430a9228ec2e789eb0b4617b448c8a271646137c6468a2c930f25e44ab8a331392287c2d88a3314120c4c196822300a6028c2f9864f130e27ec7b387250e8a1d1c3598e87115634ec7da49879412088c7bc87250e8e3a1c7968fb513d6067c3e3495792ae25e6772892e92af287c4ee8a0913920c2451985b112ae28d44b4c4ed0dfd255e5198a0913ba0c444e483090b6201fc6ab8e870e8e1c9415c82c5059e0cac4f589190f8e3c042c181a892a719544ed4927834a024248cc0d705551ff634c843b0ff9077e36081de92173d1c3758d309213105420983e506fe10fa483c4951fad178604f85f30bc1230e7258aba90b71fc43f986dd0dbe215a242c485091211047748f8e875737e470c83ab184916462c884330b961a9234ec41d084a249a314c1a306523f1a2efc2d913a5167e461895281ef1b0445980f70a2e177c2cf45e78ffe22cc2f282db1e3213e442d44b980160d9c25c835b1975077e45985e70472077c2df869d0c5123f61038f9a892f3a0c24b46d78bd2080216dc6c10bca0b6c3518f190c6a051c2b585770c5a02fc2094215842a1b5a47bc8b30d82077c2df86a291e70dbc23348eb830e35122b2c1a50ac9238e7bf86d512ad232e183821b029e3edc17d82649147228c22348859dfa0ac406d429586460a5419f4841918200644a647e183520d8c45747d591961eaa30cc6190c3e1a8a3e9c001018912a611f888888ff3dfc28e85e3095106660508968802300440cc8139027e280a0ccc0110ae2004409c8199046a11fc5bc8a2288ff066448c81390022139c1928235067e0ae4510807f0fa61fc43fa86dd0e76286c2508e1708fe028c0628061087e161c43589e68fa713ec00881390642139c3e180f313e91cb61ac83d68d0f0c2418389368c2f0b2c185824f1fb112a607b86170a4d0fde16a830b1ce9004648c813f027200442dd8f9111ee02246b48a0b137e16c439687d30fa9004648c813f027213741fb8f91141a23dc0cc84fb002223aa1fbc919027a04e426e819907ee0844467890701220694452892d11de248a1fbc1991232139c09c84dd046a022425489cd146e10842d886870db60fdc1fa83df014613d47cf88fd12d20aaa343c7a7110a1402254c07f0112066411a89190272028c254841b0842031450b89cb00c2213c21f85d1145227b454d864711c512a60cc80a3123204e426e84a90d0e153c48585b110821cb43f087f50f8627da420c48f11e63cdc76280c91ea91f8627384dd0a021cb43d387f50db62a6c1fa85d106b6213c00546878272246425481990146022476d82350cb2054434385b10fc2123c253800b1e6e0a9442047e189ea139c26e85010e5a1e9c3fa86db15360fdc2e883df1f3e0802343d03b13d912a604484dd1212066411a808913963b6c15c84e709ba19644dd85870d0e1a942d684a90e5a1f8434b864713891a1e32184a90d0e14024add0531559242e4fe890b1451098e1ae82630f9524660cc891912b525a603080c48fab282c3ea89be92b73ee47c8456586523b5a0b1c16303f9027604e809f0035004619480a315ae00442b249578d46414c07b49438652094418281a502be10fa49fc5f3109d24660cc890f8472028c2f480c5109e) (ReplayFast.packedGroup 6 0x3cc188c0d9161e1e8c276820906120c4404c82d90f6a1d145848e4b10251536183854d152613b43d1820f059a0c443ee87450f6a392c4098a8a8a9b06841048307059e21dc2a6874684bb1b0427c8f1900ea104c2bb825c8a9b3a1c3e742998d8222ec14c441581b21a8c35083631d360d3e2df864c8407022410180f314fa2e445a7831301b22e1457e8415077a16b43a3872301b21a941a78afc89e7053c67e4203840603cc04484f28a6b1754204c4090d5514be34d854c89e71a9c06c84578daa2dfa1f9c65b059203942358e831011080e10180f301122d942798b6314d2115c58c85b101b22d5c5738fc30c8e0c2c12782690e421c9c359870d131e0fcc5ae893f1689115e56b8b5d00a60cb406c84571086030c0a88b57054e35e424a81291a7d13ce2798b648a2711ac5ab44f389e629a45b18ab50b622c6406c8b5715ce3f0c323830b049e352c6ab44f38656090c22b44e185721a5222bc4f914d22d8c06c81510f462b9c74081990d7d114602f801a8407022410143b78cb611ac24a878f1929080e079820317520edc029864f01b21e8c5868b9d0bc20b3c26f864716fa0d6c251869108ad10f6448872309c10ef6167872484070ef40798203152603642d88b0f173e1056111871884070cb427c820301b2153c3d18a51150a17841678a750d7e16141ad84a31b9204a46ff43f586120262101c5b10446014c2f980a3065a080c3d18e870bc21b82101c0d901a63ed40cf81ff060a080c153871287e710746ac43e3859e2dc21dec0f3076f1e8c02f80a104860312161cca9025e318a143c0d916fd09562f582c3050e14cc12a437987c61362179c4ef0f75077e2ea82190c21072660b818b1a3d03ce07987c100c3018469180f28133086c5ec406181e6018404c8cf5141a13b4190808903be280c4928425010a0bcc0058a050642212c26f84a306b6094c0e485ad0d4a190c22987831c962aec38589d30c9e237c0f887f685e713c45068ebb05e621e44f183b9140a10fc06b81d509be0dfc1ef845109b2103c053810999be07ca04cc08902120262129cd070fd6241a084c089027633d418981090b5a1a8c3528ee704a50c0681b865509361fc436e867c84a7190c278893303be3aec247892b09be32341dc887900161a742c2835b1bf2114c4168591097e1e241c2870d081e0f7c1f941c98b0a0d6c25183f50ee21dd472587070f0e1c2c54d83b7077a114c32986510ba600b432283790ab5042609d808903be33d449984ed1d76123c0e4800b0d3a0d9c2c287e7021212f42788509010a24ac1ad8df91bf620b42c890510d361ddc0648252839304ec0ef893309da0c4c43c83b9125640dc32a81d50fde1fc444d870f1d0a2484263846b0fce248c0f88108813304ec494406181e602640308a0313ae04ec4948a2119ea288c50183131386088c18481c90e4a1ed43a28a1d1c962a6c38585d10c9e195c08889f512321fda0e4c2d914050186079809900c207240efcf0b126107260e4809100f63bdc0ef89bf124a08942d8832109da10943ce85d109e210520efc1c9021204ec48e8ef703bd07260e48a0d0a5e274a0e4c1090a5e04ec49941098276247a030c0f303920264030810883ab137c3fe410989da282c18a89df1396219434c8ebb0146123c0ea800b060216b42d985af0d4a190c51484bd09be0d6c592845307be1e0c725853515361c2c21e865302110c06505831509da028c75d848f03aa0c044f68a291136193c32b87f713f90c0648c8a29097a2c9408883df0ba223343b08a9a83ab13c443c8a2f14521954683843b09be0c02030c0f3039202640ea806113a5114624784f110f2281c50286551a0e10ec180c7fd0fe20f7c74288f30821018607984f1064226fc03089e302a20bcc005841d2075018603f891901ae153c0308a0485e721e45038a05058b137c1c841d5839202640ea89b909da13c475d848f058a26ec4e2889b0c9e195c3fb89bc858b01fc48c80d7138a153c030c7770b0e0184005859918a10186051890900c20dfc2f683d71172149a0eac1c90132075405181df85b213c42d8822306120c543da83350e8a1d2c72586df15361c2c5e485d10c9e195c005887912121fdc4fc41d58bbe16c41118309062a1ed419a89db058a1d2a0e4c09903be072467a8a0c839307240ea41df99ea28da0eaccf51399072618984f119ea278405183090b62088c16c8587066a1d1c3a58e870e461b7c465860d179227bc2e88909001502660ef80991442280c4e1831303420c2467a8a230baa230c55d87110e8a1fcc0d788770e3e05cc0ea409981323bdc0e481cb048e077c1798a0b124a109404a8c6085e713b409d8931123a16c418486fe8393024403d8ef70396091c0ef82f3027624c4499891d09e639740d085b103910bce50689250d861c720e4c13b1f6a24cc38a88bd19361e1c321892b091e137c2284099839202620efc1df11ce282a0efc217041a26fa0e4c1c91d76123c18085ad05e6282c4e5820900fe1a940ef843f04f60bd40508199018a166401f818485e716b455d85b10fde1c3c17989190d4a27140cc864309be3f94005430183920c0450589cb11ca3a1c16c84e18e8e21da180cabb0fde1fcc743871f0dbe0c044df821705e62f24005843983322462180c5d5063e0684106895683bf3aec24784ed05e6))) (q (q (ReplayFast.packedGroup 6 0xa545c8819f03fa174454d87ef1d0e1c8c0db8fe11e3d07f6051820103fa032406682a3173a095432384df191a2e8a05bc64500aa1b2c5b1408180aa19144108b6280ab0204131823516f202dc5498055023e29746c08a510b0e3b6c15c8718826315ac55640b7826217440408263046a015408f80b6826307fc04082631db60ae411a8055023e36040518151040604c439f85988263161c10f8e8118c62b6c0988fdd0ef9080e2c3821f058507fe0408263046a2de402a811f1b0208d413b85d1161e2cec127814f0616087c19280a3040605440ff85ad1fea2ed40cf8e6e84ef2c3c13b8203961e053c10f81511d0233ec2cc85b104062e4a13bce3d050211d4740426384c6036402a426380aa020413182e304ee2de41bc808104ee2de402a826305c60ae41c48ad30b0e2aac1998aa28713020413b8b7900aa098c171820d07122b6c29a8b0e87130c2c040805504c60b8c13b8b790342083415c8389049e056c23785af012e2eda1c4c08100aa098c171827716f206840a7830b041a2cec55d87ef1d0e06ba13bc0810d22098e02a8081157a09dc08f826306f3290c549821306f1098e2048aa304c6053c7d883888813083424385d508e6102456d4487961e11ce169814f0713161c2d44379948614d452e433389da3f3a13bc08103620cec13b808b0e1a0152161c5ad050509de0408055157a022c154426395460b0455540b781462c7a02ac08105860c9411a80b70cb22de476d808b1232035c2ae826304ee09ec04f905320aa1fec2e7851b0ce20ccc2c38379043e297406f8657199e35347aa805510690de66d78db10cf636940cc84c086672a4c59d80df043e161c6548f5500aa315a161c0b701020b0c7d1855d067209c41b942c3866602dc48c82c3033214e42cc84c109563d9c6ec4333816e0204199833d1f450cce06180bf016e020448c882105863c5c1998f030d7a31e2199c41302223ccc1c4804b06fe34143fd85390956331a161c08104de02da00ec2df04a2402c2c985a70ad60072137c2df04a20c8c1a1852f157a196448c80bf125a1a9419982b50c92104c08885210cde012c13740b7811602da101c0a314be1f4a05bc08104c602dc11a8b790406294454982c310022972161c203010202dc11a82630b0e2de45498edb05720c842c48a8b09da294454282c3090e1f62161c4a510d5080e04080b71db6080c17542bf89da3a92142c7290aae1ce426788508407020405b82350406174405185f10402087c2c387fb01920b0a12ac84f09ea2072101c151010208d45bc80a30be21fec10182551d022bf212ac5b1043e0a12101ce81161d02de05b82630102080c03f869d04a9080e05b8379057e080c2398aa3158e16c47764473841a17545878f6b17250afe05b82bf04c50de63658080857f0afc54d87ef0fe61b7c3918e8708e60de45514473841a11cc57e85b119cd11ce3918e8706f30c2c16a85ea857f2b4c5878b93041a068418585870b6206d474387cb0c1909565288a431526297435586570fe21cc444b420395b62aac5968b3b061616c44b440b7a0f60206040810304050206322808b016e020415f8c3f20a62c645b28f670daa195c3508fa304a90afe5048b1915ce0afc5b286d505d2195c35086e504ab3f6c6f54081816e022c040832904aa09444714255816e0952140c21f09e5095604584568103191405b8b6509da29a40458b4f156a175412a8ae7123230fc05090531e1a1b5439286a116461924040425596ca16c418586fe816f1914534808b169e16c405b82550cfa28245ab84a51632037c5ae80fb0976196c6658cc9189a19d42e742558c8a02dc58c8a6901162d3c2d88ab5041a0de435b8473123204442e886b5066609540f5882d050111ce58c8a691c7e194a1bccb1916ba0fcc5ab40b78c8a0de456b864514120de45ae849d08e62824045854f09762d5c48c8b5d01c22d3c02985e110862d1425c80b71e7a2fea239c64506f229a40a88a090ca60b54029884305de1caa1bcc32b06f211cc403437989f201fc5ae858301ae1f1c0d4852903e60de22c1ca0909d60384534808b169e2ad418e832b0b62194c1858d570e221bec09980930b06005406d472795a6056c59d472596ba282436a849d097638ba38ec2dd0b0e162238cc4ed0efa191c542470d8ab201fc182870783520d8c72342a9817e20c43d180c30e0e0e1c0888871009e0ccc15447078a9e02fc41887a3018604b425b837f08261af41eb45a99b1616a467746e18a522042365c07f0d3b1f844964691867a06c233ec64514122d5c25284f71ece0cb42f9884f168a1afc260858505da3762329c82115cd194626c844105ad01761c6805c8bd73cb40a785ea8c8b04dc19882038116080a2f6c5c90a4d17ae7f0826c8b7f11ac7518640861319543b58f46852706e47ba40998b7e0a4c18783090cae0262149c0d9161e1b0435081b91166008c149454d81e6080c2e9854c8133026438545d384721e8c02f8c908a9b080c16d854d0ba62b4a2efcaab0bbe2b4a04cce490131177e32b80d915962a8c32388168ba703cc2d980d9154516ce18a8a4306122b2c32380991cd23c7a2c8c5910b7e0b6c2d980d91f86195c43b87451c961c2a2dfc0d915b516ce06c8b0e8b5f3eec3398bba8ab704443d1454d81e6080c16d854d0ab6164606c8a508ab7) (ReplayFast.packedGroup 6 0x384c1be856d00d200147158c33051227ca140c4f9082d095e2908f7481030a0412b829b027a0204015429b84ae0a0411c813d0056022409c813d0056036418e808b143a28bc4e3882103fa28c214cc08b03d104463e186570221095e06c82568523129c538425784ae004427382810472084414c8139027a247404381a1087e0a4449984f507c20e1c17b8f110ba21a7a14cc2110022139c2dd8139027a24c448e8933010e08340d085d5087e217c049826c852b001c0964291864e1b2427b8eb312060d0a146c13914390a2e2508a88850b022c8104281a04204fc131813901b2281a13bc5d507e109be09c8a0684db13d479a426381b2095e0458010847308e412b813f027a2a644a58a9f04da2a841318aa50c2608fc553811f206e2a5c3f88e8508d5098e12b813f153204f44a5808b153a10841368aa1153e139c70b87a51042392c131426d84ae04fc54c813d1296022c54e8239158a2a7c1368613047e2a9c08f84a1152e23bc20d800b06f612cc0328ec50b1e0f6a136c257027e2a6409e894b01162a74552842104722a7c27384fb1c2e1e942dd80891c962a9c3e18a9705c6099e154811e84c740dc553425d8a7a167a12bc0d9047308e409c89ce847308e412b8139122a08fc27d808b0c26196447f801113c227444ed8953097603ec33980e51995095e11c89150272277c273808b104223fc0088ac513ae27844ed842104ab417481b4239827e04e44e94213827227b2103c2131e95080e1648cd28403126480741fd841a07f20ffc643191907f627285d50b623b520f7c42d084628820f0c65d07161bac38b41d39d3607ca018c24f062e111c01841d1931e1cd47f5418181ca0a2c320417781d20ac20b2c1b702c905ce0bb8181031a05cc6be41819a8e060467241779bbe343c0bb8d6c836f06dc1d483aa836f0e8c1d783b1182d06a66128f89073a306a0b2cc151845058e02580f88293017c259887e81eb0c1c32b82671cfa335205bc4f504f2123204ccd1d10d90156044808b00a9018627484950876341c3fe87ef07be1c3c1a4840080ab026402a808100c206dc05b40618132018402a8081847e0d2a030c09900aa02040b28ab50472018435086a31232192c324809f028e05240b140b78132036407940618102059455a80b7163203d45b2865709da0c6404c80550d5a1fc43fa87310e0206a40308f6701be0a3c14888ad049a0564049851d05da14bc2ee85e30a4d06a606c809882cb020405b8b1901ea2d9432b870b02231fcc38f87f10e620c6410381d281eb026402a829916ba2d5c2df80930bca097205bc0810132094402a80d900c2246405b8ab50652250c04f847e816f026448c8b5700aa03dc5b281a916ba03d405b86a10d463e8c32586490b6e19940b28146816f026402a80b711e204420d4c4ed01c2195448540b78c96192405b408181320364040416f84ea0dca05bc1e10222246204cc0b7013229440b78a8500aa1b3c6f28a43047e2de45498b6b061a13b408f8a5d0cae41a415c815b049e0a3439887f10d6217441f9855b151505be04c80b70206022c2a68a6882d313d47cf8082813302dc02a81510f46017c04c823f0d9e184c3518de5023e1a842d6864303723f440b4816f15b62a8c587865702b6081c6b2416f82de2aac5698657029e38fc3768be082df0c2c78f8d4914e5026605b8055035205bc57380990b222a8a0b7c0b7035207fc0b781fd016e040c04581d1035234dc0f741ff816e174c02a41fd8bbe2ad20f7c54d163106a60a880b700aa174c0d481ef15ce0c4455141ef8206022c02a87a3035207442e9805f061607bc0d0814f05a6081c0d787150dea09b432190890d421a94677862106c60a6c62b41ef8b662ad20e8c54d16c906a62e981938d820cac20a40b780aa06a481f80f303a22a1425280b70d9e184c35080db15263f44064819283a307bc02a81a9016e40fc07986cf047e184c40a87510d423f441a3830d0c863bf415c81fd03fe074458141ff8616093c13487210d66195c44b41fd961e2b4c5cf8b930616093c0d0861709be0a120f7c055035202dc367903f0d4208fc5bc8b3b01e63f445988efd03a312940c9c19309763d6c6828cca81c713a433b865d01c6125a0d4c1a9139206de09b8a688353022c03080b705d23d9c0a881a9036e04dc58c80df029e322c74880c91eaa012440c41b7826e2b9a0d4c07f016e0ba40a8805504724224061827502de0cbc18281a906c6148435181690c4e35e20b7c0550d8221f42f340b780aa12a405b8a6915ce053c50482d102de0ca40a882ef01b63bf412b879719163c1c0f7812f188d05be05b8a6915ce053c55a820714120684185805502a20bbc5f890890c862c8205bc08b010304dc0304055816e036402a8081175228cc0b78b390cae0b1c06f870b0fe21be439886dd05222e74252811703061a520b7c64500aa2d8c05b82df1db609ba05bc055161a02045d48a91200602dc59c824f0cae0b4c185870b0fde1c8c13240b780aa2c3416990030c8a2d8c05b808105c6047c76d815102de02fc623416f95a22ea40978c8b01e22e8c32a8d150de205bc68881d119b102de02a8a91161a02045d4864516c628cc16a80b716720bac32b824f1db62b447d389050e5d02de02a9003161a02043228b63152202dc76d823506162ea405183210116)) (q (ReplayFast.packedGroup 6 0x5542478061013e090c027c0650116153c14380d300fe0aac15482e302360ce42ac83050e0e02741bf83d9009e15bc3fd42a981a60aac2a78065025a012c1ec87fb0b8206e435242439bba05520f0c09d09ea0e1c24241bf808a0c420aac061013e051c030882109ce01840aa809f011605440a48287037e166412182a909ba07841c48b750b16106c0a782d311de343417188c08553022c7a28b8701322db2121c61d04860d2c5d083171701090e5c4809916dd06fe04584e7048606fc5828aff062e2bd20dfc3df01162be457684db084e06fc47782391d6a2b62121cb0716020c5c57b419389ca06fc005415580c2027c0aa8147847e1b3c8349001025204940a3415580c2064c1f3809f09f62084273815507be0aa45cc8ba70c8e20a41218b368553018441084dd07ce13ec3c68ba1206e1fc4398898f04862cca0aac4dd07be2c2c58281551621078627383de8327018404f81510f46017c0c9823f0d9e41a4094814683270184410808b09f607840c98b83171e191c41482431655064e04582a9170e064c5c442a989b61e320f0c09f00c2208404584fb03c2090e08f82e3046a0aa20f0cad915f22bec0f08b0083270b4c2c382b1206d0476169830880c304fc0c9811d07d204fc0c98a6500c2298c2a787a3062e017c121800a87d3064c09f806114c629942738a6b0842385c3d3870f027e01840c98a6309ba027c523813d1276421418b8a670292002a1bdc4a10751064e030813f03263bdc048807b0752080418b800b013e0fa41bd88f887d30ea410084dd09f60ee41f4813d12c242140e887830fae392c81b898d11ee396a1f4d00d09ce0ee41d484dd027a25844c5908508421dba100c13d1305064e1008193027e018404f81510292002c18b841b20762b8a1efc4dd069508060c9813f00c2027c57081491696002c04cc64705a6162c04c8f1e8327064c1ef820083a3191c16081d087bf0194030854f0f46090e0cc837f0c460f5a100c09f0f46018427d8457033217841214193813e018409f83df00160fa427384dd0402106c28087a50d66392c18b8b5515c640dc4c78b5b162e23dc0c943e9827e139c04f806107be1374100841b0a021eac36f813f062e231c5ac43df95c22d346b1878d16950ea609e8984873b027c526831714910e2618b800a82931e8c2a78148862f137420d835b093e0c3c3d3850109961324292430f8db61c3c266429d8bb60a7215bc13b13510a76187903c80c3022c030813f023b04f449d40618116027c08e813f027a25841f085c308022614352887d1cee0d9426d86470ef626341dc832100c1047609f808b027a0e244a781a1063a091c10a80d31072261404f815112c20c2c4c584e709f604740a78093000e00ec02288fd176a39444018711053a0c5c4c6882d049a1f5c1958755056d0e260698839011604fc09e898509b6027c4b0898b09ce02941ce800b084e0e221cec98514be0ee4319898d0c8e2fe21c4c3891309047606988390496087c0a78c45025e3224075811b007a04741dc849117fd0e2627d849f1d6e1ea436e86470b0a21b434682b90582193c69987d6870b0c8418e8ab8862f093c15e87ec8063039401842cd950e108453d42b18caa404a147c0750ae61eda144c2cd21050a16112827680630c5c12784e30582126432d8031051e133c2454263863e0e4212bc70f2109027e04f84db09ba036412b808b027204f449542578272286a07bc4ff11d1027e09f813909ce027c12b828501b200444df8a031ad209bc07b834b1415078607281e0813f027c09f813909ce0a1406c8a03141a00445028d6904de05561908288813f04e412f84fb01b200147dc83251f7e055476d905f0116098c48c855d01f619cc4ad8a250976027c34082b11dd6332c0978c7e8563161c51741558562036406b825f000a3ee409c84e7027a24cc498892b114a0c842c3834b0ae20abc16183e1014a05541bc802b206e195464687f10c863a1436e846b14ae1a5449180dd05720ab43d9437989ea1944591434d825e295a1a5c5b108421f5428042b1827204f412f84fb01b2001448e905f04c603ec33989bd138e0ccc25d82b0869304f44a4433389322162148c4a105210c467a18f6f0ade0f6a174c2511ef6159428f42d186420c644ff42c787c202941c284f505ae1062161c5170a3217b2118c2a314bd07b652f81ed04610ab60af8838854713d41f088b485370e6c7084147828e36a20f7c4590ce63bac27d84bb144a38d20a3c8eb1865020612881e3055901a646781ef1251001604082390272051c14d845900d21b3c7df8fa306460d1c339823f000901a622c8a2509f612ec18e8139028e0a6c151808b011201a407d8673056227fc4fa89bd03fa27f2158c0e51ec10a8e09e831d09c6220c5f6892b0baa40dc32a84db0ffa094c35487f107d20d6474285711aaa11ac1b1892d12450a6e7c88459144a022c271831d027e28346b18a03140a0a2681b82530ffa1fd41f487bc828f051c12bc3270d8a3efa0a3c13f02723e440458d631406051c07bc45909f612ec24c84590d8203dc07d89f101ca33320a3ca0509c6282c2108e170f4a1e9c3c7870f08d639944f886430f8e0d8c352406985be094404488b11f660ad412b834c800b116407d84fb207e1b3c2a784bb144a1a843518ccd1c6a38043248465028e) (ReplayFast.packedGroup 6 0x4f44b042cd814a0b32140c0531c9a0a02166c0530be6064a15dc08f009d0806002813f10423e441bd83a9009e08443ff808f077208040df88a90842262a158c0530be621bc31480a50325033606680da855b08b4111894080230044108804e8557013c48942a993360fcc4ba419383260bfa14ac9a90b7e25f2137c2e31cc509b61198e7a82d306e479340a187c202840b4415b849e06840a7815b057a2ecc240416f865e05ba12ac6550cb62c72109c08b01120a1a0fec2bb087907be1ad800a80630b4c6704005811609bc410826f000a07bc148801102723b6c0188089013e05444f482eb014602244e38235145e17c43fd806080630a440f7808909ce04e40188a23146e273426e82ac80630a440f7826f000a08d4044809f02a204e401889e71442270c32a814f00c2087c0a4c8431a0100c626e8149013e0a4409c821313961e345144005800a0a4409c829505a207bc00889db04da28c4517808903fa271a002c295052200140f78139011200c44eb89e7144628844fa8759138500c609c8005055204e412a89ef139a00c44ff425589ba04e47a382550fe210843988213131e27f2154c4dd13c205244ef4295852200141378323055107be137823f0522004409c8fb9000a07bc14a89e883df09bc11f86cf068e0ae45b58323061a0a447dc8b79002204e40f789db146227e404486a10d32093c4e38643061606842ab41ef852209bc11f8b6b06462de4367813903dd09be1488139027e280c1378a0b0842022404f82aa84df0b6c13742ab93c6022415589be84df0a4409c813f141a0a4409c813f0112027c4f18321140613741378d070fde1c3c8428a04855b12641a542ab829e054400142958c260a4414a42a98112036c3cb8015802a1694457429596d61b3c19181ee841f0c1c1078ca28303093c15e818085230224027428d89ba0952009c49500250a2e17082e883030c640c0426f802209ba034c06901e509b6008828c84d713a452b41b7891e06da133c30707c508e618983848143028413641e184722a8a002c25f000901f627a807c821713d40854193860621220a4c42104a9051e6748657202502762cb8e53003501862c3814f1e8a353a027c09d028e013c09e8940809f02740a384e7013e2934030804f047e1b3c7dc8b79068228fc544900714b1013e04e8147150e139c030809f0116208453d82cd1512013c26e850111de09543d281e11c96207c51f4147828e064c273809d00c21b3c6f286a30d4200d413a8363060a0c9c135813d126a25248038938828f01840c9809d207e051c14881490665051e030809f028e064e133809d032604f44a3419389420a2c030826709ce136c04e88210c8e0d241908c8d03d2064c09e864710ea0e0a0c9c4db0c8e0c8464681e9105204f4030808701a620e449c811f05c608143c9893d0326109c2c289350c223dec0af85d1014a0bfa145c267013a09ae04f813d126d099e13580610116136c04e882104ce2a5453f83210c8e0c5c6468a7702922a32133c09f00c20274133804f891e013c148426785160c84030809f104209ac04584db013a13ec3238829191a078414a804f029204a41338a5a852b136c0c9800b062e28f20f0c7a301a6022c1438821046a3b6c08f811b0252078452d428b80c22084135808b013a2a041458421062e06fc53c8149151d09ae030808b09ce027404f8a531496108470b87a51042392c52a839d206e052452740f785a63f4a04ec13d00c203dc04e809f12ce09ac3678fb90d4600d44aa85ad155225da135c0f7013a01841358821135509ae04f815101ee02744b3826b09fa40ea135c06101a6027c0a880f7013a26a44b3830b09ce09ac21384211322266c14a89770582093c4508fc912aa07a40528a5e852b047c12282e301a60a52135c09d01ee01844d48321013e0544273896704aa07a41358ffb055225540d0820d03fa394429f899a855302747fd80d301ee26a40528a5f043e161c04886110ba20442135c9a90a0223bc3d289771c960b8c0788035003225540b087fb1e890956273849904a90736069863282230f945d740f7813a018404f80f70d9e40fc0a88de5006a3bdc07f8167027a1284367901d00f21a8401a8275060a0c9c6f281110d9e407403c86a1006a09d418283270c86379413582a9066e04a46d48d7b039a3202154c6cf068e188c422426b92ba20a44a641118472257c088896e835f06bc2d682fb04d61a9207bc13d01ed095e362901a81ef018407b809d013e054415482570c8e128418584db1042053c16989b70dde0c844be8c8d05c600ac2598d0a8553027c030809d01ee095c2508242852b20e441e82ad1a66210c6bc425789ce25b412b82390342083418e882112de2aec72881fd0fe2024c4b28e8514be0d340f44257894225b427380d309b60d2c4b28087107220f412b882112dd095e26d8321014a0dfc52f877703d21fec39682528487191c3cd41bf89b6138c0df40f7827a03da0dfc25720d503de07b800a816f0e1c05b40f780c2027404f831701ee40fc04c896481ef0c5c25084db104202644b68965084e139c28087a51c96034c41c896f01ee064c38588ef005608e4327895f01d6057c46b4155829e0b4c68b40f7a06e25ba04ec061013a08fc0aa848f013e090c032873f052a0b8c0df815101ed0a560328294813b)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4d340e58ffe22cc36080050d421a8c2a48643128a097c0fe864d056a25ec1958016802b006400a813b01ca33d4084c10909d2004c4aa410982762572072c0050276256200ac01901ca04ec084801509d6004c15b41098662047408486a10d4633d40b741098d86042208ec80f021326dc4d580d3059e099c32384950e8e1d2438786dd210a114c34b84df06b215f42c289a3133220f425a83dc81cb039400c40ed8c8e12542ec40e5800a04ec4d98005134e099c323849500b31ebc3a44019803203b402c86cf20f21a8c01a85ad01ca1e2c002895914862aac10e8e3e81cb1b3c01a86a104ea1a8c1b18305061a40fc83c80ff02ce1e2c06986cf006a116481f907901fe040436786a10c8640fc83c8ef704be054401a8109012a001435384591eb619cc6208c5901ca053c52e4109800a25144bd830b02b5016600c8059023a034c35384590211047602c8019000a023c08e8ad1159602c4521411d81a6023c274811d012a060418f8655092a191c1c89037098a1fbc3f8836f0e1e1b74229868d06b20e4c2be800b107a0f5a08ec00509d2269c4d98945103e0c2c10684950c8e1fbc450886106110166076811d04be1b4402c411d8032001409f811d158e264c5654181800a2e741428a84823b00140c08b85092a191c08e4181863e0b140028b9d084a161c0ef413f800a269c4ac8181133d03b600c84e908b203b409f8825000a116400c84e901da04fc047869913122ad453483211f3a082c5ab90370c86125418487ef1d0e228a09fc08f0d4e04fc0698108827f001410a8989156a29a44138b6281db00640768d23000a2d3c4c98b5681db006409f80ec8303137c131413f82660c8409e813f02731b1c09c413f955e0b14558413d96a20b145ac4139957617543f9800b0dbe10ac1034133930a264c4c140ed800a13a434c8b4f13122ad45b1832101da08642128b570fde1fd43f2843b09be1c3c28885ad07d61152076c00515762d8a00cc01901da04cc069808f08b240fc0848005173e0184122811e8267023c193903f04ad03b6002801908b203b45b2808701a621cc0028b6502130f8427884d902120bda076c00510fa023c67a8b5714d22d8c058c495048501a604a85be80b3034c35087d10e7a38944a88346809f00140d8403f9796016200cc019009e00fc36780910d4200d403c8275060a0c9c3c58005136a2b4c3938b3b012a060201fc04f2052024403c807b000a00fc6918b64807f16ac002803f16ad013e83c800518aa1ffc5b2401984be00640278069013f001402c8e25173d01a612f80591c4a00144da8ba917262b4c54984df0616068411087150f0e421202cc6c5050d013e00c8059000a2d5c0278b5a80b300640028247042a153c77b9029012201e403d8059131a2ae45b28b530d8e02545a4835b18bd016601f804f8d860a1a01fc45909f2013c26c832b03a5006600c803f000a2f2c0348b9e807f00145ab8cf516b5006600c803f00b22f2c03080698da21e82030c00503a22cea02cc005023e10ec5e58f311f0a2ea45c98643092a137c63685d8807f00fc275804f0d8e002c2498cf5163a2ae411c8b5316ce039404a84df084a0d6c099830f0df9013e00281d1163100fe01f86c70162002c5a98b67083e0d6c24984df061e1da402c403f800a2d3c5b184df092a191c842870f0fb6176200cc00500322f2c4da81d11e6225fa00cc0051312263405881d112e1005610b88e0800b04fc0024011823e0b8c15982931f09001609e81bf002a1a6427d8005003241e481f8fb90d9e027c027815102720044350891f124224740f4864309761bcc18f830b03420c246a28f4704c21d02018c4c30fb21f6c72587231a721ab200cc00507523e4419084db009e084430781ff03d100560df8019007e001444380310056084400a80610422027c09c892105560c2c491832500221394752819f118a0ba2030c005013e139409c82ab1242247c6ad8922802b0014018802b0422027c0a8803f002a221c108809f002204e4155892100c208c42cc4015800a00fc018802b04220052018c005007e01a4047809f08b2221c37985870caa04e481b892100621fc200ac09f0646036c00a892c80d304e4034828d125100fe02780d3111a0aec2a780d9007e03b419281a3045e0db418286b91f0604a424186a508ea02944888f430a4503b6002804f042207a424c80d3111a153c80a808509ca080407687f10fea1b7439d850104ba10a432a837f0b2e0f5c2be868d0c861a942b4841301260a5421082a881db0e2c420403f809e001410880d3111a0aec2a780d9040213ec1918e67023e0b8c0768f851ea206e412c87fb0cde0acc04d803f025a0f5c25b4019800a3e44002898b09ca013c0478211130a40544c181e90922108428087a51c9600641c5894f05b625c20dfc13d000a06fc100898d20f2013c5f641bf837e001417d41bf800a080417f8bed08b2080406c8b9b135606fc4b742fb840200ac17d801085ff080446d82fb85762fb2174c3e11df108b61168223129109b604285e90652201413642db809e02140d1820109f60ca431482d10036145c05385a10a561b52168c08503460ca43148e9b060a006c16b815f014e0bfa148c5c50c1e068c1198fc08403001410088212041080609f82d105220804410813913c50b461008821027e) (ReplayFast.packedGroup 6 0x7246044059800a2b9c32384ed156a3f040cf885f0ba201f400584a311ea316c07b403f800a00440f4808f156a00542a787ff16c6086401f8b19012e09241738f52807f1ffc00881e901a622341c380ef100e19ac2f784891016049c00588dd04920e5200ac00512b200144b589a70c8e2624047899f01a6223400881e9070e00544da820f000a1d143a38e4b0e1e1c2c47a864f1016265200ac005059e0c1c00881e901de1ffc4d9821704ce0a743a4897b0dba19ac00a84888033001406e4015800a123c25986970b0a2652008c0d90022005401f801780b2005400c808f104a04ec00a8cf5002e25bc4b68687126e088c5604059802e004400c8015011e116467a882515c62bac0698ae9092a195441c870b0fe23a1436e846b15aa0164125858709c202a200cc0610032005422c8ef70122034c07f807b09e213647ff84108033018400b801900d204ec4b7896512c6259c18a835b09be094a034cae115d62b7c571835b09be0c8412940618d8e005202cc3290d421a8c06985490c9a096474d81a50036142c1e08f7a802f005c0088015007f034c19286d12086222c1a1401780b20b3c0088015007e06b400b84eb00c220dc0764061802206b409d84eb013e07444d540598022005401f81ad002e095422c8673002206b40308c55104a1b3477b80ac802f004400a803f0652315441286cd124e005c350834f0d4500fe0348059007e0b3c08e81d1106e029a08ec4eb01db04ec04fc97f002625da034c03f00b2095400a80690582074441b8b5a80d3034c58e8b17118240dc1908647092a1fbc3f883910602131438786dd09be2c4c1b784530d1a2c5425a83590afa20f41ec4061931a01844b8405980d200fc2758059056e004c09d89b680b301a404f803f00b20ab447080a7827626aa02cc069013e0c4c27582cf060e00fc3238495002608b402c8334813f00fc00883290346029c79c809e814f04ec4d5822911c1027e18982cf060e191c13487230e8e05aa034c09f00d2029c5ac4069813e00fc00a806901da29945ad822502a21954125814f02923a02076c09f014f1254069815100220ca422c824b014e20e40af80ed1ef634cc05483030a621ae2076c129024a14ea054c3291ef634cc18182590c621ae2053c01501a600441948459124e024474d807b013b07cc831406989d626344c286550642191c24a80d3060239fc03489810572021c25a809c813f00fc00880a9011e01a404f8b67064204f204fc08f013e2d2c5ad84250caa40dc169885a813f12540af83290346027c05381f8813f11640af832903463a6c0e08f85037219bc3fd8d330252049469f40698266263201fccf5002900660088459015221bc00782cc802b005400c80111f7206c200cc005002a25ac0088019000a2c342c3822b1606125421d803f161e13a432a80d3206e1fc474286dd014a119c346836f0c861a942d68901050500fe00286c503b10066002815b002b004400a8fb9023a027c01f80ed000a01a400c8b31173e0186169883680330c2c22c801900c21c2c3f78e870e4608740a781af06a101a60028068807f004400a8459039a00fa08ec09f0022005419281a3011e0db41178305010a068c2a780d304ea04a409286b900361a9423a80a50a5a07e204fc01501a60b8c01a801108b2027c41c8f7b1a66096431880a70325027e00280150022399c01a82e3157a03b408f823702a2027c0a7811d170a2e747a282d30b621704687411d800a264c0588b90813f001404f80b1175103b600284eb15262a14323849505a6039632a83211cfd03763df81d8802b005406e80e5000a2c644c787330f2a144a06ec0dd01cb04ec07240dd800a03740a886a7002211644c48a690caa41bc5ab80d3092a1b5c84481b905a6053c7ba8d4302523452072c4e902390376002801109d21a9c148906f01c9005600280dd002a17340768011065a116474782810b2903b60a8813b002223dc029800514d22d8c12588431d01005600280dd0b9a0054008886f1d26014a06ec005131226d406e8069000a2514189801111ee26cc1de87490dba03b44d340dd800a0054034c97b03a2269a00ac01108b20ac2008c01101b2005403480dd0ac22a9c54f894b0da2410c7988fd1152e19542df80930159037600a80d900d22a6409d894a80d3037403440ad8a16049c05640dd8f820042034c0690022005406e813b01b22bac27580950272291c10581a11a463944574413981b2315409c8ae881bb004406c801512c225bc275831d12ce40dc3f787f10e1e3a1413580dd126e0684104812f1a4639444b640dd892a023c62a896512da075426f84c7042e094c1f587e480d333d4008c015002203640f04011802a004403481d2802305bc00a80d9000a04fc01a811f040a0c7422c896b161e2c0c32a8d0709d6025436787f10fe62c34742871f0baa34c433481d701ba29440ac801082df00540b781d3800a036458141bf800a269a0d8c00502b7056c5734181800a2c0a0b7c01502de01a606c800512d601a456d416f82de005409f811f04de1b04122416f9796005409fc13f01b2056e002813b12d504fe00280d915cd042601d883881cb04744c44019800a3ef200ac0150276006200ac00501ca005400c89590b560422072c0e51a460052072c0190276001400a801909d603944da811d800a)) (q (ReplayFast.packedGroup 6 0x1540e980d90376074c01a813f02be143411e815b03c205440a782bd03a2398c03e81e1027e04cc32386571a263f4468a41d18376057c286823d00a506ee0e8815b06763e140dd80fd0f2e003c06d41d39dea057a0e8c1ab0e6d07360ed835e82971e7c0a580eb0b62055a0e4c27508c61e62029d03f0d9e1a847738053039240a478a82eb0e7a0c8c5b58623008b0f7402240538d9e1a8c2db86a10a92072481f801100a607a20e4c6cf00aa2054629832302520baa0e0c1190382057c7dc8157039203ac00782eb06d9072618581650582093c10f8587029e38fc13285ad0e461a8c35287db0d8a190c0c9868e838304640e080eb03420c2c0b282bf104202120e0c11902ca003c5e580b7010a064c3e641b78432082c06e41b3907e2344301860b1c6d05ee671817b17b906c62c98ec71eb906be1d1800a835b0e9c28a40f386e61a92002c00501e5067e002859c8327001458d4033800a00ca0bfc005200505be0028f66816b001405a416b800a27220b2c00512f5057e002895882b700145214159800a10c20abc005136505360028988829700144cf4149800a10d209fc005155504f60028ada827300145134133800a2b2a090c005174504760028b62823300144b540ff800a27aa07bc005145903d600289fa81df001451a40ed800a28ca075c005128903760028a90819f001421740b7800a24ba056c00515a1029e0028b90813f00145ce4097800a2ea2042c005136901f60028ad280f700145be4017802e001478d8b0c802f001458686d1000a2c3403d8cf5002d01ee574813713d9005e5828017161600143f48b0c802f01ec5748137002e27b203dc00515d22c441908d07026e27b43f7870f092a10ec586808b15fe137c227835b0d8e2bd2035c04b007a0f5a034c0d9002901860028b3b05822c3a02cc40508bd01560028054807f001467a80548047001475d8054803f00146918054802b00440f487e90013005400f801103d2049c08c807d105a008c31080090d49008e416861500d1007e00a800f002207a4416801f00461a840dc846300b22372011c01f002a20b4007801103d212fc01186a50c421b5446e8e7909ee414c756890c804700540b4801f802a20b400881e90966007c35081b908c6008a00fc01103d212cc00a882d007e1b54310858d1c8e1a9400f84410c6a3c7201fc01103d212cc00a882d001e13dc01f86a500c2046c1c0806b0d4a0ff40a5406b8d4a3bdc7a688fa80c300440f484b301a604b43c980eb000e01ec7a68bae807f12cc231864d0a66223a00ac03f024a04a400a8361008b0184005403f802207a401f86a10d46152402281270232002202cce9d00a7407477b807b09a500fe00a800f02a2011408c80850daa00fc03582a100b203fc18980531f39021600781510d820212022c005002a0d8400881e9012e04b40788fc3008a002a04bc01103d2003c069801506c2054401f800b1812117c03d88230035005600881e90966005435086a30372118c2a480238046223c3264015802207a425980a7013e1b54069800f02a200440f4879300ee02b408c803f00b20c4c0299089012e089c00a4053807e190c09d8005128a014c3a383f480b3016457740ad81a61e4c03d84b3025a04841ed409f802207a425986c1013e029e0928fe6813f003c0a880858496021409d8097800a25ac1448944810b00145348ae71d022d8a03ec82d0d4200440f481b908c6008c0d9877a80a700144a2821b00a501a646e8e790c6d01860b281b700c20eac1d38dfe80c30ecc81140098c9a110431a800880b30014534814f15cd014e00287231d0e25ac0bf8944808b05940db8dd9075a371a01fc00505b2405a007c00f002207a401f81a3064a399c462808504f220ac007803f02520db201fc03f008a014c007801103d241e407785bd1086034c042801b00b23f44792859b1d261a947c286a102ae0d8c3fc405985c619b409690090bea010444a4045801e41e400881e909661664029800f025201147c286a5023e071c5618184808b003c2de801103d2014c069888d024e04a425985990b7611dc0dc80cf0bea104c0228d7880a700440f480ef01a62234384801103d2003c069888d101641e401f812901de014c2cc808509ea0e1c04b80b709ae103c781877b02ae3e140c24053802207a4159809b008a21c201fc00f002200662dd81e8802b31740598d86801f003c00887e903d1003e00c8005002a068c02c8015002207a407781a3065a1ffc4378ad700a6231433386610e2622fc44c864d001e10cc2a8806b05ce3dbc6bc4019800a00fc4b582cf002a006443489b50c8613b4030823b04da053407a897a80c3001400a8019136a13b44348643002207a407786d51366151435188bf0b96265416885850efa25ea00cc005002207a427a8015011e267c077832d0ffe21bc56b80530be626cc31f86670cc222fc41989950d7e107400c403f800a262400a81a3007e01668378869046617147e0403f800a00440f484f5002a023c5a7898901de068c19687ff10de2b5c02985f3118a2d8c31e8fc30cce22fc21288330d7e006617385f8802b005409d800516ae023c5a780150032153c00881e9007e41bc4348b650b8a01840028ab5012a3dc402c4061802207a4069888d070e03bc31181c10c3e01f42098bc100160dd4094835b0b16) (ReplayFast.packedGroup 6 0x1b640aa40dd82c2057a006c081001a025c06e8005207e3b9206ec081012e037407180d90156003a071c0d90266038c06c86cf00a60d1a071c0ab00223bdc0488619022207a206ec0970156020481f8068813f35340ca8be0812f003404b8055016e036402a81c0812f015400680b700aa01a2006c1030102025c04f8055207e04d46f290790d461a840e0901d1f46003417a834700ce059c1208d78815b021435081c104f62af204fc055013d025e081809700aa112a04fc1030895025e367808181da047402a804f0a1a038c0e186c5012e195c38587ef0e460204172801700aa003c04f8f2101b90206040850d015602b43628068823b0204084c0ab00d102b602a8109009e02b409d811d02c300747704109812e038c0e180550cae1c2c3f780d9001e005c48280dc81c7038c02a804f1de2042400a8323067e003c0a0cc9f0039042602a804f01b23bc2078c2d5002d038e071811d05c603b6778808081c7015402780e3028203b2071c05506620b8400a40df81be03c407181091839055e28d835282970b4c16e80fe828736ac2fd8dac827f0f84831413381560052090c1211aea05d46944121831e060c66e410981e20e6461740db804e117406d40fd800640b48028bea81e3037c07183af072e307a071c3b307620a6a06fc1a91f120ed41cf8e0c81b70e6c0ac40d590f239aa04cc3cb0b3101ce1eb800b013201cc1d2897281530e1c1bf84bc8027004c5cc40a78baa073204cc07301320e9c1c78c1e8133305c1cd8df0810301540274035810200d404c8f1b024102660408135009e34bc02a4081806a04d4027813700e2020408e8b5f16b2246426f86c316ce129443c8b4706b602643f786db0e1e0c3c47a84c70c8604cc4664099901a2a6a040c135009e1b4402a4035826a013c09b808100aa1b440708b59023a1b0c01a8b668103020478d809e810304dc0408f1b0239020609a804f10c61d444608f1b07e602b2038c07101022d42038c071010f04dc002407180e2021c09d804f0132004c5c640998fd2029a043c0a716a23c8c0538b51010e3cc45974087971a263c399879508d62e1a040c7c1014d004e0118137002601f400b4013859e015467a84eb0112022c002854f0f46034c0938129042612d404080990026021c5c04099859e0c1c22c8a8717421ed441b8205041223040548acc810f097c323835b1b96371460381b908660ecc6e44081970e004c5ca407d81b2018e0458004809f055c0318931009e0044791802a809f018c498804f04be005203dc44301b5018e03181371315018e031802b009e03840ab90430da21a8c2a486430ac226dc12f89a901c625f419183450c9a09ac31c8791060a1c8c0de83f7128d018e1798156809f005c02781571316410c4c581570da2262c03d8063136e13b400b88630e0a25f203dc07b0c86005c3f787f10e1e1be436e807d10c626a44be8063136e195c0ab84ef002e03642838931091e12bc06f82cb08a6265c34983ad022d01f6368815680f7055c3688063136e00ac32a801710c625f4744867300e224c407d82cb1f4632d2038c0d9002d018e031898b0ac2055a031c017009f04dc06c8930807b038401ad0370dd609aa00ec03500c601c400dc237009e01f411a822f064a01ec01e801d01aa00440f480f102c21fec04382d3002207a407880d50516005c0c0858700360a9c44e81270d02128c79b800a803700440f480f11a660acc00d81e70221007601e807b009e01f4169801d01fd00f603d82370a1a013c03e8235045e0c94040809902d6007407f8f451086221200ec237003a00f206ac87b054e05da04cc04f00fa08dc11a822f0022034c0f480f102c21fec2c38cb3010e04bc637408783ca3bdc0848d7881030374076828b02fe005c00880d3013e048404c80f10016322c3c9812f00ee311a03dc237009e08d41178325010203b406e80d90b2a00440698017010e027c0908793013201ea040c2370a1a1b1411a808101aa001407780f50cae1c2c3f887f30fea1b7436f870110ae02cc2158641001607b40f440d58b0e08bc11b804f010208d419280d90b2a0044069808705321e4c00585990856374a040c16f05a60b2406c813c80e304d4031403d8aca094421f808103c600f46bc4063806a08d4031807105ba02da038c063046a0742031c13f009e01f411a822f01d6018c08c814f1a1e0c941a180eb029e1a6c6898647037d018e02783250686013c03e806304fe08d403880b7046e04fc145816502ae0814362808503260c6c06a858705061c2c2e887f10e6222aa031c23500e202dc11b807d009e04fc19280fd034a077428f8a1117be05cc031859880e3013c1928343046a04fc027807d064a01c4693827f116209340b286c5010a064c18d80df1dde1c2a038c0fd03ba040c34d81bf17be05cc252807107a2376a09fc235045e03ac11b8157009e01f419285ad029604cc32186a30d8a02142c381bf037602dc16e84a5027e1a5c0a787d90232035c07e8e4b0586192481b8143058e00aa0ddc2350376074616982c902320a2c0b241bb846a08dc03e804f045e03ac2d6813302ae161c35186c50c860c9409f814f02320a2c042816509da1df209fc1570b0e34343d885431a2a164c7b981931d3206e2027c237067a0c947df804e826716b4352407d845e05444f2827c806b))) (q (q (ReplayFast.packedGroup 6 0x47a013c0ab0962004600881e880431a6c7e04007810206dc112815a8007196c32a8b3c8003009c0108003005e001c1e78cf9000233dc342867f19fe0a5c68040038006000467b811319dd000e0178007079e33e40008cf7033a00b4644802f000e0f0c67983cf19f2000c0008cf7024a04740028cd707ce00e40ac86851a0633fc33f8d01054a3bfa016c02f000e0f0c67983cf19f2000c0008cf7006e1a146818cff0d363b9c67d83e70c0a067a003c00119ee00bc00383c919f21a1467f868b19de049402083ed01e6019a003ccf1005a000c017800119ee33cc1e9805d034a1d74745800719fe19ec0ae8d011a0604c467d400799e6000401783d300ba00b4001803319fa06943af865f000e33bc09280650bf6340c34d8cfa80cb000c01781490cc602ea003c543000233dc3418d011a061ec43668006806733cc000802f07a60174678802d000633dc23a8cfb006633fc344867b02ba33bc68087530b6a3b0c66b8039035500ce000802f00660f4a02ec00119ee158c2af85671a0233f466b85b519de1a2467f80339d7a340a017c00119ee00bc6798183000500be001800119ee06bc07a8cf108fa33e2016c00119ee12740c98495004e008409c80650021009e0008eba80432f4c02a80190172000a003c635016e1932000c00719f2161c0008bd302be031c001800719f200b462280af004e00cc67983bf19e2008401781490f021ba41dd8c89020a0172017c00718ad00b601680cf19e500b60038cf90002315c012815f033615545e980c7016612d4001802d02b20f9c0d48005005e1d7a067c001000e315c5e9815f018e02cc25a800319f20efc1dd8cf11912008406d83e70a6e1d5c0674001818e02cc2578001096a198a0afc0c7016612bc25a815f0cc600020afccef000e33e40cb8bd282b3069c0cf40db820a0012059c0c7016633cc1e38bd30006001c67c8c57032e33bc06d8c45015e057a06dcf43122e026a059c0db000e0dbc03980b30002049c33140b381b6001c1b78073000605646228055016600620acc0c70966198a06dc0c7079a0efc679800719f2036c0ac8007004a315a0accbd30006311405780330c0a152c67d40db800e33e400181a70102152c31540c7800e33e40638bd30f5a000a063c00719f2000c579835519e233cc76480c719fe19e46804007800e2f4c1e881cd19e6000c2c0876d19e1001e003800280af3b3c0ac402f8cbe015c0a44007839a33cc3ef81c3096a05fc1e58cf10172073c082810f191233bc017800719ae31142b380db07de33ec2a081b0839f00843ef802d00ba001437383e70cbe05620e1c1cd19e61f7c1e58cf1004200b402880b9003203140e181cf00ba1354371417f839a33cc3ef83cb19e202e40bf41cf8abe159c67e802519ad05fe2fb817f03a633ec2af81ce83a717dc3ef81491d9e214a0e6c3c5039a010438141d188da0ba20e6c003078a2f4c476881b19e1070e5e980c5020a001c64441c1866201a40434079847e01e43c58018837f13444f28400837b04d4077413d826a03fa03cc23d0f1601e409e81668377004442e81e8836b161c16e86550e3a127417c8695036a1c6c3f141b399ea0062004c2e300aa0b8400441719b3a35d40b88d28835b35cc6cc81711a3d05661c6815882930e340a441ab871a0dda0d4c38d1db106961c68370819f0e34067400b883e002a0d0c42b0015064e24d800a83070e5c00541818726002a07ac3af0015037606e80f481b70e6c06d417f804206b20bbc10311a905d6787805482e713d441d416f841a088c559416d9b0e36343028d8a82cf17dc006416589be0c3a03cc0ab00f1057e0628018828706cc468814311a217fc3028db4829b01cc205862c823315b402c827281eb37846e986031b1503ce3b3805481bb03cc06e8d8681e7182c3008dd680eb0a3c16b807481d703845af401380262d62071c05f1dbd037e78d805481bb17fc6c740b780aa01e204bc0550031016e02d800a810b0f6c06f800a80631a94321803080f30064042800d01b2112c06b80b703960c9400e833f05721574138827b03d6397c03c8097087e0b0c1fe8135027203d42c383b7014a0de40f440b79dea00342fb850d0d8a02b40478135000902b610c8135012a05ac07781a109da3942042c0d904a2112c191865910c600743678f51193d006600c80d90109025e49380f2810b112c0428323003219641288f51010a006416f80dd03960c8c32c8f99048902160b280ad010a025c00c80d9016e064c38587f10dba06fc2528202815b1a9c07186c50159038e00c80e301b202da071c1370299006600c8015802a112a029c64309d2195424e8e7e80330464075801901021b3c350864300a6038a08cc01920f2020200cc119038206fc3238019010a059c05b84a50f3603ac0af8abb0f5e1fc20afc15f034624b20b3c019010a13b40e083230232003c08f80eb003a0c2c0e588a1049a0c1407984630569006600c8119037e191c22c8011092a12ec05b82d501c2039404286c51dfa3332072c4eb01c904f619180531f31006e06c82d301da040c05586cf059204f408f801b048900c616a849d0caa13a401841618aca3fc20aac7c100a904ee2528984823b0dac08e857b0af215d41b4411d877600bc0b683db001600bc1c684ad01bd03b602a80d9001d038e0d5811905a6) (ReplayFast.packedGroup 6 0x5aa004c6d10d9e02040558067004208640e586a5016e1b140768e47037202542fa800903920cec19c8c6518ba175403040098da203b4367800880cf1b4405b86c50d9e02ac02e801101da01d4033807e80eb1724174844100e901fe82980910b2a04441928f0c80cf03b405580098646002403f405d8da202dc09a805d00ce0012032c0ab001e023c002405789ea004402e405580ae06a2029c1fb0016013a015c01f00c9006600c80551305006600c8965026e03640024019803207044c1401980320bcc00c8085000a15844d1832105aa00ac0299042810b006436881ba80ff050419f4015816e005203ec8350f0901563e08018807f00fc02a406b9b0a2fdc1d08d8a80b7016c0358e150b023872035caf30302383a02dce031be60d546fd400b8342002c03840559bf6383c4178c26809733140828c26807f00fc2c087df183100fe6f988ed184100c60d6858102e100be0aa802f012633d401f8b6109da02245338031014605bc13b8ab2805f00fc0188cf516c2007c75d80c5005e17442ea841315660f1c226402f99ea00fc5b084ed064200c40458b4d0112299c2d8801f0d5e1fcc36f835d03f6066448c8151005e2b9201fc08b010e00d600f80e30f4500c66918031026e1f045af4031806201fc0698451006a2e6404580710a9e01f400b80891c4a2d7c32382cf1d7612d409481ef00d6154c6e5403580fa00d401f86c70d9a05a4350403f80fe00fc00f80c50d9a053201fc0d308a100d604586c706cd00c651788250009007e02d8031003e040c0aa808900aa008c247803514ce12f406f86cd16be00fc2e8804b15ca02bc3cd403f806200d40aa805b040a01540458b4d007e2d8419084ed01be1b345af808914ce16c434c808516aa137c061854f0046123c00f810315360a0c3ce87ef0afa1b6c3878073098e02a428783f91232112469e8ae480b7015402d8eba810b0b7400f405b8116007c16e80c300aa12bc044805b016216e40528073010a0272058c05b00aa1894697405b8162016a04ec09d00b502c600f810302aa157417740a580aa12bc1b3409d803e040c0aa82ee80b70154257836700b501ae03580b111da2bcc606406b9b8a302c42a8dd280b701ac02a84af09de007c02d80c30139016e061801f00b60292058cc070f5a372202dc05b180e2bcc1f78c0d116e303a052c01f00aa01c4284862700b630345798c06813b302c6e28105105e32c423c8dcc80d7007c16e85f700aa12bc2cc801f00b63d8c081815500d60d9c06180a500e602161c3891880d7015427780bf1e22100c22d404b80aa13c405f8908806301546918030806b04dc00f4031803e12740aa8055040a03840258137006a0b54185806b19ea2d9c1908d070b1200c43f787f10b5a3a1c37c80e7031e045a035c035003e012c09b805502aa33d403580b116b501ae190871c806b01ac01a8017040a007c025813700aa05540458cf5010a06d4575406b82aa00d400f8137002e01541788cf50e3a2baa025c035003e0554044804b026e291a025c01f05aa04dc2758055093a05540448cf514da19541908e7f0c8e299201ac01f0116012c01a83210e3a007a025c01f00aa04dc67a815516b6022c5a984df08762d9c2a780e109d6012c06180bf1232127422c8089040a01ac35280c7089e07bc75f808900aa022c06b89c10a52168c04e40c796a608143c187890f1e1b7c23483d506de0f5c27885d7138101ae5ad84df08762d9c321864b1cca1e0c3c4878f0dbe11a41ea836f03620f5a025c05501862464045801f02aa02242d68137006a33d42a786a50c86012c0638a6c8097038424e832101ca012c087857d1ec618140358bcc818f16c45a9401f8116007a05dcb5f16ce2d6424a80e4803f007c0114085802e16c4570401f800a01f400f80df00aa12c409180c3096a022469a808500e61d6c817851702a635e2042c055096a0d9a00fc005003e030c02a84b50176037c69a80848177015425884b50eb6022467a8129056615dc7ba81570cde348c370408398ee04bc04140b99c3a23b461a40b395e6215461340af95ca191c5aa404b8caa341c3b2868c8093284c7038c3711da388a00fc01f02aa01f4173401f800a007c02a81271d75007e00f800500aa012425a804b0b3202161b3807280970014057804900aa12d43ad804900aa001425a801f0b32022403e81511af101260578055000a04b4064810100960124285862701090126002812d015e032408080490096022403e8151053e16646bc40af800a1fa402a400380062132052c2ef0b323032041ce1b1c1e3e4c662407b9ba637140c08dcc80f301e4444406780f60ba2010c06700421a8c35280b700320074041813d01021a9435180a5016e054401740a58106006409a816a81070c9436280b7023e004419f8fd10b2a04a408d80d30e1220e2033c0b70042054435181e102b6020c0408067003a00ba033c019016e019a041c0b700321b3c033c1331de9008605b8021001e112a010c0b7001e006477a86a30d4a068c05b801d0041019603c814080bb1f0407b8139092a02dc41080ff01de191c0a580e48087011c08c4039818a010c04184f107c2034201bc063009e3c2c3e080808067068c19481f1123500be10f814f000100b6052813f0d76111416b4027804e00b41158080805b009c0b38109040a)) (q (ReplayFast.packedGroup 6 0x58401980908043032401080c280130bbc0044015800612f2008c06b0022005401283bf00750096001801107c201ac74a803a802b004403580150082017c1e3803a802b00a400883e1008a000c74a801106fa022c0088029008a000c0548025006a35e46aa809707c201ac0168c57002a02dc013805d0b8e051417682ef1b7a3ae431d825b0652012444f402d838a1de2014cd55002201ac2b68541021a00ea008c0a7000600446aa8475009900462a58010802b03f462b88350c1605ea008c097014e005401680a50006198c01283e107ce0044055801f014202340238039037e02dc01480fd007e315c3b18055106a158c04f402d8c360262008c0a5000600543318025006e39ac008804b208e35e2008c0a7012e02dc01b80af0ec607a4052802d00ee000c33180250efe030401f8c57005e11945948010806f029400180150cc6029c04b802506ca02ec25e8d7901fa00fc151877f006e0d540218c56809b029433180728097000c0128d550cc60f2c0bc402798ae013c0be8026804b01ac0298057004a01340258003055e0bba025c0250096206c02580250af635542a0810d0029012e025805b000200940268003086e005202fc00300d9012e012847b0069000602581910002062c0c68c0080b7009404d806b114d012e0258bd5000206546864025814a0094053404b809630340c48bf68097061c7e2403593ca3552001c03500050046102807c800701a405f80b1013a004406c801f0116049c08f8002809311c407c4047897a008a021c83517b900fe09082fd17ad00de3ef8120801b003401f8037196d00fe5798581198100de063800c806300c4735851b06ae02dc1b340319e5601cc23c875b006e007c25e812302f1007646c801d00622bcc1aa8d18806f01bc0398479007e00dc00880fa807f01cc23c801102c500de23c80e90979005e00b807a8057007c3a180c4804316045798d9c803b06240184017802e16045798dce802f37241aa8dc2801f022c1b34003803e019c1b380c500f216640398047081609cc042802b0aee003c0018048801f001c2fb800f002e166401086050c12007c0a18c010fbe3df46ce4017801e007c00e8143018a102c039800708c2007c00e8143001e031401288e8801f005c0078007003e007402d81430082100c3dc401d8bee001c2cc400f801e005e003836701420072007c0070126003c03c85f7003e166401b400f811217dc003801f097a04ac02f859902a2050c3dc8a13001e182406485811b39003e00f8880800f007c0338007001e0f4400b8093006f0bbc423816d0c0e18246e94017801e0f4400f801700ca18ba00bc48f00ce01d40078051007e024c009c8470026005c26f808b00e1005e00b8013026e2d7c07581170dee4212007c067013a001c03a801f018a003c0458043011205440258063003e024c352803705de211c0dc86051d3e362a025c6092049003e00f80c500ce0274003808b001e010e03086a4801f007c02186090bf630140078c028087007c5fe85fd185a30a4007c07f080e003a01bc2ef108e3c140828cb0800f019c01b803f00ea1a8c04586a500ca001c030403f80ce018a01bc067003e0f1c1e8809305de211c6ea8dd11b1a377c05a80bd18e1001e00f80c500fe3bf4003804b01c232ac0078603080e3342010c0370042349401f4037804200dc6108c2706aa30d201bc0370f5a1f7c70a40379c3a0e847074027806e009c02740218086008405980b88087005408a804301062f3c0978bc481070054021802111da123c2b6836f0105008606580cf01a235540668d25004103360668d5481a30d9c0658e03013a1662010c0211c39033e0658c191a4a30d2065c0cb1832033c61880f5184d032e065840d019e11840c78d40819f0d9c066c1d106ce02dc735851b0a2e219c0f940cb8f5a37ea061c0c31b3d02ee230854700e50186321806700ea001404986a301e2018409b80ba8193365c6cc83551b29031e1aa8cbc8187366c0c08d96805f315c376883517c1001e0178006805b00b400340398072001a05fc767000d02de09f800681633c8c00340af81aa001a056c7bb000d029e35d8006814b1dcc00340a390f2001a04ecd23000d025e78d8006812b33d400340938f3e001a047cf0f000d02161fd8006810313bc003407f8a06001a03cc4b1000d01d6257800680d713c40034067896a001a032c6cd000d0186361800680bb1b4c00340578da2001a029c509000d00ee28280068057022482940218afe38a200ec0070f8a02f43b9401b8142001200acebb000d003e06684d8801b32e465f81811985002e0058053003100260e38184800f025c00480070bee01e400640078012001c286400981560052003c0ab000e002436880b7001e032a004c0ab000e002477b805d05460042003c01d0da21b3c04080ab000e1a6c0108219016e00ac00480930d8a04d40308ef700ae004408f81731df60f8475c8fd10392193401d880b0672150c00d806a80571b4405580650011001e36880ab00121a9403286cf0da2001c2d680ab001202043628ef71df60f841ff8047007601cc2be8569191e07a400881bd014e3bd200ec6d10056002436880ab003a072c032c0b7001e2322004c6d1016e002409a80648013002405586d10d9e019c01080810d8a02b2030c219037a04d427685d507e2) (q (ReplayFast.packedGroup 3 0xb2c0a3400180d6023c007809501be0044035800d0006007c02b803b01120024009800705de05442e0800080130034035803b003e0664004869b1232001a004c6a5001a01ac02b803b07a20f1c24780890022414c2eb85cf02ae0024009c00d003e10e2004c00d00a2000c0088005003e06640bb82ef0026002406e90451ede07d4442400f81460036006802902ea1662006c023002a000c00d8023005a00c400a800f0006005c00e800c802f008c00a8003002e007602c802a802f041c007801f0042005c827808903ee0072016c00f004600c400a807308ee11b400f810b018900a60018081008d009e0088004804b) (ReplayFast.packedGroup 2 0x6009c09a806b015a027400080090022000c002813b001e0ee4006804f01463d8c0038971013a000400480110032261400783b9014607bc0058003001a013c0b287ef157600944a7400f800200240088003000a003401e8984801b01ac05680010012263400081b28013000c0088086800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30680 : (runProg 6 (evenMask 217) (s30680,get4 s30680 0) p30680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h78 h79 h80 h84 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s30680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3991,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1199,Z5002,Z1199,Z1199⟩,⟨(R (R Z1971 u104 104) u110 110),Z6823,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2847,(R Z7753 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u70 Z276 70),Z4352,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1360,Z5480,Z1360,Z1360⟩,⟨Z2235,(R Z7157 u64 64),Z2235,Z2235⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z564 u79 79),(R Z4656 u106 106),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1490 93),Z5624,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2456 u64 64),Z7510,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3465⟩,⟨⟨(R u20 Z998 20),Z4849,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1799,Z5785,Z1799,Z1799⟩,⟨(R u60 Z2639 60),Z7625,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1215,Z5025,Z1215,Z1215⟩,⟨Z2044,Z6851,Z2044,Z2044⟩,⟨Z2877,(R Z7805 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u103 Z333 103),Z4452,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1394,Z5515,Z1394,Z1394⟩,⟨(R u60 Z2254 60),Z7320,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z600,Z4738,Z600,Z600⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5665 u106 106),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2511 113),Z7528,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3563⟩,⟨⟨(R u29 Z1044 29),Z4872,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,(R Z5849 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R Z7662 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1248 u84 84),Z5425,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 Z2121 109),Z7066,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2942 u125 125),(R Z7852 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z385,Z4520,Z385,Z385⟩,⟨(R u60 Z1417 60),Z5547,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7364,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u16 Z794 16),(R Z4806 u106 106),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1654 u94 94),(R Z5710 u106 106),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u113 Z2549 113),Z7547,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3596⟩,⟨⟨(R u70 Z1133 70),Z4956,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1847,Z6737,Z1847,Z1847⟩,⟨Z2772,(R Z7687 u64 64),Z2772,Z2772⟩,Z3821⟩⟩,⟨⟨⟨Z174,Z4103,Z174,Z174⟩,⟨Z1309,Z5454,Z1309,Z1309⟩,⟨Z2198,(R Z7110 u104 104),Z2198,Z2198⟩,Z3037⟩,⟨⟨(R u15 Z519 15),Z4566,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1442,Z5599,Z1442,Z1442⟩,⟨Z2382,Z7494,Z2382,Z2382⟩,Z3339⟩,⟨⟨Z980,Z4827,Z980,Z980⟩,⟨Z1735,Z5742,Z1735,Z1735⟩,⟨(R u49 Z2588 49),Z7571,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3647⟩,⟨⟨Z1178,Z4978,Z1178,Z1178⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6804,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2819 103),Z7719,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3996,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1203,Z5007,Z1203,Z1203⟩,⟨(R u103 Z2021 103),Z6830,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2856,Z7761,Z2856,Z2856⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4370,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1380,(R Z5493 u106 106),Z1380,Z1380⟩,⟨Z2239,Z7308,Z2239,Z2239⟩,(R u60 Z3068 60)⟩,⟨⟨(R u16 Z572 16),Z4679,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1502 29),Z5638,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R Z7514 u104 104),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,Z3506⟩,⟨⟨(R u20 Z1002 20),Z4854,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u103 Z1810 103),(R Z5801 u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u20 Z2647 20),Z7636,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4023 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1219 20),(R Z5038 u106 106),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2048,(R Z6859 u104 104),Z2048,Z2048⟩,⟨Z2888,Z7818,Z2888,Z2888⟩⟩,⟨⟨(R Z347 u79 79),Z4470,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1404,Z5522,Z1404,Z1404⟩,⟨(R u60 Z2261 60),Z7337,(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u74 Z607 74),Z4742,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u93 Z1590 93),Z5671,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z7533,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3569⟩,⟨⟨Z1091,(R Z4885 u106 106),Z1091,Z1091⟩,⟨Z1832,Z5865,Z1832,Z1832⟩,⟨(R u113 Z2720 113),(R Z7672 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4075,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1252 u84 84),Z5433,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2144,Z7085,Z2144,Z2144⟩,(R u126 Z2979 126)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4530,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5555,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2302 45),Z7378,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3299⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4812,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5716,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),Z7553,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3616⟩,⟨⟨(R Z1143 u94 94),Z4961,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1854,Z6766,Z1854,Z1854⟩,⟨(R u126 Z2777 126),Z7691,(R u126 Z2777 126),(R u126 Z2777 126)⟩,Z3826⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4118,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1330 u10 10),Z5459,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2211,Z7116,Z2211,Z2211⟩,Z3043⟩,⟨⟨Z541,Z4572,Z541,Z541⟩,⟨(R Z1462 u124 124),Z5604,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2394 45),Z7498,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3359⟩,⟨⟨(R Z984 u84 84),Z4832,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1761 u66 66),(R Z5754 u106 106),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2602 113),Z7581,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3653⟩,⟨⟨Z1182,Z4985,Z1182,Z1182⟩,⟨Z1925,Z6809,Z1925,Z1925⟩,⟨(R u103 Z2823 103),(R Z7731 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1207 20),(R Z5014 u106 106),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6839,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2865 u64 64),Z7776,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u70 (R Z296 u66 66) 70),Z4418,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1384,Z5499,Z1384,Z1384⟩,⟨Z2243,(R Z7312 u104 104),Z2243,Z2243⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u16 Z583 16),Z4696,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1555 29),Z5649,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),Z7518,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3527⟩,⟨⟨(R u20 Z1006 20),(R Z4861 u106 106),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1820,Z5807,Z1820,Z1820⟩,⟨(R Z2675 u124 124),Z7641,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4030,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1230,Z5046,Z1230,Z1230⟩,⟨(R Z2052 u39 39),Z6864,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2893,Z7830,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z361 16),Z4496,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1409,(R Z5535 u106 106),Z1409,Z1409⟩,⟨Z2275,(R Z7345 u104 104),Z2275,Z2275⟩,Z3237⟩,⟨⟨(R u16 (R u15 Z733 15) 16),Z4747,(R u16 (R u15 Z733 15) 16),(R u16 (R u15 Z733 15) 16)⟩,⟨Z1606,(R Z5688 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2519 113),(R Z7539 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3575⟩,⟨⟨Z1117,Z4893,Z1117,Z1117⟩,⟨Z1836,Z6255,Z1836,Z1836⟩,⟨Z2750,Z7676,Z2750,Z2750⟩,Z3765⟩⟩,⟨⟨⟨Z141,Z4080,Z141,Z141⟩,⟨(R u93 Z1281 93),Z5438,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2159 u10 10),Z7089,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u60 Z3000 60)⟩,⟨⟨(R u65 Z447 65),Z4535,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1427 20),Z5577,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7388,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u126 Z3306 126)⟩,⟨⟨(R (R Z930 u66 66) u84 84),Z4816,(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5721,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z7557,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩,⟨⟨Z1167,Z4967,Z1167,Z1167⟩,⟨Z1864,Z6793,Z1864,Z1864⟩,⟨Z2787,Z7700,Z2787,Z2787⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4322,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,⟨(R u74 Z1336 74),(R Z5466 u106 106),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2219,Z7123,Z2219,Z2219⟩,(R Z3047 u124 124)⟩,⟨⟨Z548,Z4602,Z548,Z548⟩,⟨(R u29 Z1468 29),Z5611,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7502,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3422⟩,⟨⟨(R u20 Z990 20),Z4838,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1786 u39 39),(R Z5768 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),(R Z7587 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3671⟩,⟨⟨Z1187,Z4991,Z1187,Z1187⟩,⟨Z1945,Z6813,Z1945,Z1945⟩,⟨(R u103 Z2832 103),Z7735,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4008,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1211,Z5020,Z1211,Z1211⟩,⟨(R u103 Z2029 103),Z6843,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2870,(R Z7797 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z317 15),Z4430,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1390,Z5510,Z1390,Z1390⟩,⟨(R u60 Z2248 60),Z7316,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u74 Z593 74),Z4718,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5658,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2507 113),Z7522,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3533⟩,⟨⟨(R u20 Z1010 20),Z4867,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1824,(R Z5839 u106 106),Z1824,Z1824⟩,⟨(R (R Z2679 u84 84) u124 124),Z7646,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4035,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1237,Z5420,Z1237,Z1237⟩,⟨Z2083,(R Z6873 u64 64),Z2083,Z2083⟩,⟨(R u113 Z2928 113),Z7835,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z371 16),Z4514,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1413,Z5541,Z1413,Z1413⟩,⟨(R Z2290 u106 106),(R Z7354 u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4801,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1639,Z5698,Z1639,Z1639⟩,⟨(R u49 Z2527 49),(R Z7543 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3591⟩,⟨⟨(R Z1121 u6 6),Z4952,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1842,Z6451,Z1842,Z1842⟩,⟨Z2763,Z7682,Z2763,Z2763⟩,Z3774⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4095 u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1293 93),(R Z5447 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z7093,Z2189,Z2189⟩,(R u60 Z3007 60)⟩,⟨⟨(R u78 (R u74 Z497 74) 78),Z4550,(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5589,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z7490,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,Z3326⟩,⟨⟨Z936,Z4821,Z936,Z936⟩,⟨Z1712,(R Z5734 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2578 49),Z7564,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3639⟩,⟨⟨Z1172,(R Z4972 u106 106),Z1172,Z1172⟩,⟨Z1868,(R Z6798 u104 104),Z1868,Z1868⟩,⟨(R Z2810 u39 39),Z7712,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3858⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4342 u106 106),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1348,Z5472,Z1348,Z1348⟩,⟨Z2224,(R Z7150 u104 104),Z2224,Z2224⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z560 u79 79),Z4608,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1474 29),(R Z5618 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7506,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3434⟩,⟨⟨(R u20 Z994 20),Z4843,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1791 u39 39),Z5774,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),Z7612,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3677⟩,⟨⟨Z1195,Z4996,Z1195,Z1195⟩,⟨(R Z1949 u6 6),Z6819,(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨Z2841,(R Z7742 u104 104),Z2841,Z2841⟩,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3992,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1200,Z5003,Z1200,Z1200⟩,⟨(R u103 Z2015 103),Z6825,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2850,Z7754,Z2850,Z2850⟩⟩,⟨⟨(R u70 Z277 70),Z4354,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1368,(R Z5488 u106 106),Z1368,Z1368⟩,⟨Z2236,Z7165,Z2236,Z2236⟩,(R u60 Z3062 60)⟩,⟨⟨Z565,(R Z4659 u106 106),Z565,Z565⟩,⟨(R u93 Z1493 93),(R Z5633 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2467,(R Z7511 u64 64),Z2467,Z2467⟩,Z3500⟩,⟨⟨(R u20 Z999 20),Z4850,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1800,(R Z5796 u106 106),Z1800,Z1800⟩,⟨(R u60 (R u20 Z2643 20) 60),Z7633,(R u60 (R u20 Z2643 20) 60),(R u60 (R u20 Z2643 20) 60)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4015,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1216,Z5028,Z1216,Z1216⟩,⟨Z2045,(R Z6856 u104 104),Z2045,Z2045⟩,⟨Z2879,(R Z7806 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u103 Z336 103),Z4454,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1395,Z5516,Z1395,Z1395⟩,⟨(R u60 Z2256 60),Z7323,(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z601,Z4739,Z601,Z601⟩,⟨(R u93 Z1580 93),Z5666,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z7529,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩,⟨⟨(R u93 Z1070 93),Z4875,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,Z5853,Z1829,Z1829⟩,⟨(R u113 Z2713 113),(R Z7663 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1249 u84 84),Z5426,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u109 Z2122 109),Z7082,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2946⟩,⟨⟨(R u70 Z391 70),(R Z4526 u106 106),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u20 Z1418 20),Z5550,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2297 45),(R Z7371 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4807,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5711,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u113 Z2550 113),Z7550,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3613⟩,⟨⟨Z1134,Z4957,Z1134,Z1134⟩,⟨Z1848,Z6742,Z1848,Z1848⟩,⟨(R u126 Z2774 126),Z7688,(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z3823⟩⟩,⟨⟨⟨Z176,Z4104,Z176,Z176⟩,⟨Z1316,Z5455,Z1316,Z1316⟩,⟨Z2199,Z7112,Z2199,Z2199⟩,Z3038⟩,⟨⟨Z522,Z4568,Z522,Z522⟩,⟨Z1445,(R Z5601 u106 106),Z1445,Z1445⟩,⟨(R u45 Z2383 45),Z7495,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3351⟩,⟨⟨Z981,Z4828,Z981,Z981⟩,⟨Z1736,Z5743,Z1736,Z1736⟩,⟨(R u49 Z2589 49),Z7572,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3649⟩,⟨⟨Z1179,Z4980,Z1179,Z1179⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6805 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2820,(R Z7722 u64 64),Z2820,Z2820⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3998,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1204,Z5008,Z1204,Z1204⟩,⟨(R u103 Z2022 103),(R Z6831 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2859,(R Z7769 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z4374,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1381,Z5494,Z1381,Z1381⟩,⟨Z2240,Z7309,Z2240,Z2240⟩,(R u60 Z3072 60)⟩,⟨⟨Z574,Z4691,Z574,Z574⟩,⟨(R u29 Z1505 29),Z5639,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),Z7515,(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,Z3508⟩,⟨⟨(R u20 Z1003 20),Z4855,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1815,Z5802,Z1815,Z1815⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7637,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4024 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1220 20),(R Z5041 u106 106),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2049,(R Z6861 u104 104),Z2049,Z2049⟩,⟨(R Z2889 u104 104),(R Z7822 u64 64),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z353,Z4490,Z353,Z353⟩,⟨Z1406,Z5527,Z1406,Z1406⟩,⟨(R u60 Z2262 60),Z7338,(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R Z3233 u64 64)⟩,⟨⟨Z611,(R Z4744 u106 106),Z611,Z611⟩,⟨(R u93 Z1592 93),Z5674,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),Z7536,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3570⟩,⟨⟨Z1095,(R Z4888 u106 106),Z1095,Z1095⟩,⟨Z1833,Z6115,Z1833,Z1833⟩,⟨(R Z2731 u125 125),Z7673,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4077,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1253 u84 84),Z5434,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2150,Z7086,Z2150,Z2150⟩,(R u126 Z2990 126)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4531,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u60 Z1423 60),(R Z5567 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2303 45),Z7381,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3300⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4813,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5718 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),Z7554,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3617⟩,⟨⟨Z1148,Z4962,Z1148,Z1148⟩,⟨Z1858,Z6770,Z1858,Z1858⟩,⟨(R u126 Z2778 126),Z7694,(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4119,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R Z1332 u10 10),Z5460,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨Z2212,(R Z7117 u64 64),Z2212,Z2212⟩,Z3044⟩,⟨⟨Z542,(R Z4595 u106 106),Z542,Z542⟩,⟨(R (R Z1463 u84 84) u124 124),Z5607,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z7499,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3382⟩,⟨⟨(R Z985 u84 84),Z4833,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1762 u66 66) u106 106),Z5756,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R u113 Z2603 113),Z7582,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3654⟩,⟨⟨Z1183,Z4986,Z1183,Z1183⟩,⟨Z1930,(R Z6810 u104 104),Z1930,Z1930⟩,⟨(R u103 Z2827 103),(R Z7732 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4003,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1208 20),Z5015,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6840 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2866 u64 64),(R Z7781 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z300,Z4422,Z300,Z300⟩,⟨Z1385,Z5502,Z1385,Z1385⟩,⟨Z2244,Z7313,Z2244,Z2244⟩,(R u60 Z3076 60)⟩,⟨⟨(R u16 Z584 16),Z4706,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5653,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2493 49),Z7519,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3528⟩,⟨⟨(R u20 Z1007 20),Z4862,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1821,Z5810,Z1821,Z1821⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7642 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4031,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1231,Z5047,Z1231,Z1231⟩,⟨(R Z2053 u39 39),(R Z6868 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u49 Z2895 49),(R Z7831 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z362 16),Z4498,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1410,Z5536,Z1410,Z1410⟩,⟨Z2277,Z7347,Z2277,Z2277⟩,Z3242⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4750,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u16 Z1623 16),(R Z5689 u106 106),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2521 113),(R Z7540 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3578⟩,⟨⟨(R Z1118 u6 6),Z4894,(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1837,Z6351,Z1837,Z1837⟩,⟨Z2753,(R Z7677 u64 64),Z2753,Z2753⟩,Z3767⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4082,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u93 Z1286 93),Z5439,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2160 u10 10),Z7090,(R Z2160 u10 10),(R Z2160 u10 10)⟩,(R u60 Z3004 60)⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z4536,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5580,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2318 109),Z7390,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3310⟩,⟨⟨(R Z931 u84 84),Z4817,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5724,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z7558,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩,⟨⟨Z1169,Z4968,Z1169,Z1169⟩,⟨(R Z1865 u104 104),Z6794,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2789,(R Z7706 u104 104),Z2789,Z2789⟩,Z3831⟩⟩,⟨⟨⟨Z194,Z4326,Z194,Z194⟩,⟨Z1337,Z5467,Z1337,Z1337⟩,⟨Z2220,Z7125,Z2220,Z2220⟩,(R Z3048 u124 124)⟩,⟨⟨Z554,Z4603,Z554,Z554⟩,⟨(R u29 Z1469 29),Z5612,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2411 109),Z7503,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3425⟩,⟨⟨(R u20 Z991 20),Z4839,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1787 u39 39),(R Z5769 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2613 113),Z7591,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3672⟩,⟨⟨Z1191,Z4992,Z1191,Z1191⟩,⟨(R Z1946 u6 6),Z6816,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u103 Z2833 103),Z7736,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1212 20),(R Z5022 u106 106),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2041,(R Z6848 u104 104),Z2041,Z2041⟩,⟨Z2871,(R Z7798 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z323 u39 39),Z4432,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1391,Z5511,Z1391,Z1391⟩,⟨(R u60 Z2250 60),Z7317,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u74 Z594 74),Z4719,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u29 Z1566 29),Z5659,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),(R Z7523 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3534⟩,⟨⟨(R u20 Z1013 20),(R Z4869 u106 106),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1825,(R Z5842 u106 106),Z1825,Z1825⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7652 u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1241,Z5421,Z1241,Z1241⟩,⟨(R u45 Z2084 45),Z6876,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),Z7844,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z373 16),Z4515,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1414,Z5542,Z1414,Z1414⟩,⟨(R (R Z2291 u106 106) u124 124),Z7355,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4802,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨Z1641,Z5701,Z1641,Z1641⟩,⟨(R u49 Z2528 49),(R Z7544 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3593⟩,⟨⟨(R u70 Z1124 70),Z4953,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1843,Z6487,Z1843,Z1843⟩,⟨(R u126 Z2768 126),Z7683,(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z3806⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4099,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u93 Z1299 93),Z5448,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2191,(R Z7094 u64 64),Z2191,Z2191⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u106 106),Z4551,(R (R u74 (R Z509 u66 66) 74) u106 106),(R (R u74 (R Z509 u66 66) 74) u106 106)⟩,⟨(R u60 Z1432 60),Z5593,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2330 45),Z7491,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3327⟩,⟨⟨(R u20 Z941 20),Z4822,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1723,(R Z5737 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2579 49),(R Z7566 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3642⟩,⟨⟨Z1173,Z4973,Z1173,Z1173⟩,⟨(R Z1869 u104 104),Z6799,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u103 Z2816 103),Z7713,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3859⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4346,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u74 Z1349 74),(R Z5474 u106 106),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2225,Z7152,Z2225,Z2225⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z561 u79 79),Z4619,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1477 29),Z5619,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,Z7507,Z2435,Z2435⟩,Z3460⟩,⟨⟨(R u20 Z995 20),Z4844,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u103 Z1796 103),Z5778,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2617 113),(R Z7617 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3689⟩,⟨⟨Z1196,Z4997,Z1196,Z1196⟩,⟨(R Z1950 u6 6),Z6820,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2843,(R Z7743 u104 104),Z2843,Z2843⟩,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3994,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1201,(R Z5005 u106 106),Z1201,Z1201⟩,⟨(R u103 Z2016 103),(R Z6828 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2852,Z7756,Z2852,Z2852⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4355,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1369,(R Z5489 u106 106),Z1369,Z1369⟩,⟨Z2237,Z7167,Z2237,Z2237⟩,(R u60 Z3066 60)⟩,⟨⟨(R u16 Z570 16),(R Z4671 u106 106),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R Z5634 u106 106),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),Z7512,(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,Z3501⟩,⟨⟨(R u20 Z1000 20),(R Z4852 u106 106),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u103 Z1808 103),(R Z5797 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2645 60),Z7634,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3708⟩⟩,⟨⟨⟨Z88,Z4016,Z88,Z88⟩,⟨Z1217,(R Z5036 u106 106),Z1217,Z1217⟩,⟨Z2046,(R Z6857 u104 104),Z2046,Z2046⟩,⟨Z2881,(R (R Z7807 u64 64) u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u103 Z342 103),Z4455,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1396,Z5517,Z1396,Z1396⟩,⟨(R u60 Z2258 60),Z7330,(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u74 Z605 74),Z4740,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u93 Z1581 93),Z5667,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R Z7531 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3566⟩,⟨⟨(R u93 Z1082 93),(R Z4883 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,Z5856,Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z7667,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4066,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1250 u84 84),Z5427,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u109 Z2128 109),Z7083,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z2960 60)⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z4527 u106 106),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u60 Z1420 60),(R Z5552 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2298 45),(R Z7372 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4808,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5712,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u113 Z2551 113),(R Z7551 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3614⟩,⟨⟨(R u70 Z1137 70),(R Z4959 u106 106),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1852,Z6743,Z1852,Z1852⟩,⟨(R u126 Z2775 126),(R Z7689 u104 104),(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z3824⟩⟩,⟨⟨⟨Z185,Z4105,Z185,Z185⟩,⟨(R Z1328 u10 10),(R Z5457 u106 106),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2209,Z7114,Z2209,Z2209⟩,Z3041⟩,⟨⟨(R u15 Z531 15),Z4570,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1451,Z5602,Z1451,Z1451⟩,⟨(R u45 Z2385 45),Z7496,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3352⟩,⟨⟨Z982,Z4829,Z982,Z982⟩,⟨Z1750,Z5746,Z1750,Z1750⟩,⟨(R u49 Z2590 49),Z7576,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3651⟩,⟨⟨Z1180,Z4981,Z1180,Z1180⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6806,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2821 103),Z7725,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3999,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1205,Z5011,Z1205,Z1205⟩,⟨(R u103 Z2023 103),Z6833,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2862 u64 64),(R Z7770 u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u70 Z289 70),Z4378,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1382,Z5495,Z1382,Z1382⟩,⟨Z2241,Z7310,Z2241,Z2241⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z575,Z4694,Z575,Z575⟩,⟨Z1553,Z5643,Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z7516,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3510⟩,⟨⟨(R u20 Z1004 20),Z4858,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1818,Z5803,Z1818,Z1818⟩,⟨Z2660,Z7638,Z2660,Z2660⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4027,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1221,Z5042,Z1221,Z1221⟩,⟨Z2050,(R (R Z6862 u64 64) u104 104),Z2050,Z2050⟩,⟨(R Z2891 u104 104),Z7825,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u16 Z358 16),Z4494,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1407,Z5532,Z1407,Z1407⟩,⟨Z2264,Z7341,Z2264,Z2264⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z616 u80 80),Z4745,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1594 93),Z5675,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),Z7537,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩,⟨⟨Z1096,Z4889,Z1096,Z1096⟩,⟨Z1834,Z6131,Z1834,Z1834⟩,⟨Z2734,Z7674,Z2734,Z2734⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4078,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R Z5436 u106 106),Z1254,Z1254⟩,⟨Z2157,(R Z7087 u104 104),Z2157,Z2157⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4532,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u20 Z1424 20),(R Z5568 u106 106),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2306 45),(R Z7382 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u126 Z3304 126)⟩,⟨⟨Z883,Z4814,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5719,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z7555,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3618⟩,⟨⟨Z1154,Z4965,Z1154,Z1154⟩,⟨Z1859,(R Z6771 u104 104),Z1859,Z1859⟩,⟨(R u126 Z2780 126),(R Z7697 u104 104),(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4314,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R Z1333 u10 10),Z5463,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2217,Z7121,Z2217,Z2217⟩,Z3045⟩,⟨⟨Z546,(R Z4596 u106 106),Z546,Z546⟩,⟨(R (R Z1464 u84 84) u124 124),Z5608,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z7500 u64 64),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3385⟩,⟨⟨(R Z986 u84 84),Z4834,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1763 u66 66) u106 106),Z5757,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u113 Z2604 113),Z7583,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3656⟩,⟨⟨Z1184,Z4987,Z1184,Z1184⟩,⟨Z1935,Z6811,Z1935,Z1935⟩,⟨(R u103 Z2829 103),(R Z7733 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4006,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1209,Z5016,Z1209,Z1209⟩,⟨(R (R u103 Z2027 103) u104 104),Z6841,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2867,Z7782,Z2867,Z2867⟩⟩,⟨⟨(R u15 Z308 15),Z4426,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1388,Z5505,Z1388,Z1388⟩,⟨(R u60 Z2245 60),Z7314,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z585,Z4707,Z585,Z585⟩,⟨(R u29 Z1557 29),Z5654,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),Z7520,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3530⟩,⟨⟨(R u20 Z1008 20),Z4863,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1822,Z5813,Z1822,Z1822⟩,⟨(R Z2677 u84 84),Z7643,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1235,Z5050,Z1235,Z1235⟩,⟨(R Z2055 u39 39),Z6869,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u113 Z2921 113),(R Z7832 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z363,Z4510,Z363,Z363⟩,⟨Z1411,Z5537,Z1411,Z1411⟩,⟨Z2286,Z7351,Z2286,Z2286⟩,Z3246⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4799,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R Z1628 u64 64),Z5693,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2522,(R Z7541 u104 104),Z2522,Z2522⟩,Z3579⟩,⟨⟨(R Z1119 u6 6),Z4897,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1838,Z6355,Z1838,Z1838⟩,⟨(R Z2756 u62 62),Z7678,(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3769⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4084,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u93 Z1287 93),Z5442,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2161 u10 10),Z7091,(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R u60 Z3005 60)⟩,⟨⟨(R u74 Z488 74),Z4538,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u60 Z1429 60),Z5587,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2319 109),(R Z7397 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R (R Z932 u66 66) u84 84),(R Z4819 u106 106),(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5732 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),Z7559,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3633⟩,⟨⟨Z1170,Z4969,Z1170,Z1170⟩,⟨(R Z1866 u104 104),Z6795,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2796,(R Z7707 u104 104),Z2796,Z2796⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4327,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u74 Z1343 74),Z5468,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2221,Z7126,Z2221,Z2221⟩,(R Z3049 u124 124)⟩,⟨⟨Z558,Z4604,Z558,Z558⟩,⟨(R u29 Z1470 29),Z5613,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7504 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3427⟩,⟨⟨(R u20 Z992 20),Z4840,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1788 u39 39),(R Z5770 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),Z7599,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3674⟩,⟨⟨Z1192,Z4993,Z1192,Z1192⟩,⟨(R Z1947 u6 6),(R Z6817 u64 64),(R Z1947 u6 6),(R Z1947 u6 6)⟩,⟨Z2835,Z7738,Z2835,Z2835⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1213 20),Z5023,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2042,Z6849,Z2042,Z2042⟩,⟨Z2873,(R Z7803 u104 104),Z2873,Z2873⟩⟩,⟨⟨Z329,Z4450,Z329,Z329⟩,⟨Z1392,Z5512,Z1392,Z1392⟩,⟨(R u60 Z2252 60),Z7318,(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨(R u74 Z595 74),Z4736,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5662,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2509 113),Z7524,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3536⟩,⟨⟨(R u20 Z1015 20),Z4870,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1826,(R Z5843 u106 106),Z1826,Z1826⟩,⟨(R u49 Z2682 49),Z7654,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4046,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1242,Z5422,Z1242,Z1242⟩,⟨(R u45 Z2089 45),(R Z6883 u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2934 113),Z7846,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u70 Z380 70),Z4516,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u20 Z1415 20),(R Z5544 u106 106),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7356,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4803,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨Z1650,Z5704,Z1650,Z1650⟩,⟨(R u49 Z2530 49),(R (R Z7545 u64 64) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3594⟩,⟨⟨Z1125,Z4954,Z1125,Z1125⟩,⟨Z1844,Z6535,Z1844,Z1844⟩,⟨(R u126 Z2769 126),(R Z7684 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z3811⟩⟩,⟨⟨⟨Z163,Z4100,Z163,Z163⟩,⟨Z1304,Z5449,Z1304,Z1304⟩,⟨Z2194,Z7107,Z2194,Z2194⟩,Z3018⟩,⟨⟨Z512,Z4552,Z512,Z512⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5594,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2331 45),Z7492,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3333⟩,⟨⟨Z962,Z4825,Z962,Z962⟩,⟨Z1730,Z5738,Z1730,Z1730⟩,⟨(R u49 Z2586 49),Z7567,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3644⟩,⟨⟨Z1175,Z4974,Z1175,Z1175⟩,⟨(R Z1870 u104 104),Z6800,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2817,Z7714,Z2817,Z2817⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4350,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u74 Z1353 74),Z5476,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2230,Z7155,Z2230,Z2230⟩,(R u60 Z3056 60)⟩,⟨⟨Z562,(R Z4651 u106 106),Z562,Z562⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5620,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u16 Z2450 16),Z7508,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3462⟩,⟨⟨(R u20 Z996 20),Z4845,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u103 Z1797 103),Z5779,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2628,Z7618,Z2628,Z2628⟩,Z3690⟩,⟨⟨Z1197,Z4998,Z1197,Z1197⟩,⟨(R u70 Z1960 70),(R Z6821 u104 104),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2844,(R (R Z7747 u64 64) u104 104),Z2844,Z2844⟩,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3995,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z1202 20),Z5006,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2019 103),Z6829,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2853,Z7757,Z2853,Z2853⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4366,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1370,(R Z5490 u106 106),Z1370,Z1370⟩,⟨Z2238,Z7307,Z2238,Z2238⟩,(R u60 Z3067 60)⟩,⟨⟨(R u16 Z571 16),Z4675,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1501 29),(R Z5637 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2484 u80 80) u110 110),Z7513,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3505⟩,⟨⟨(R u20 Z1001 20),Z4853,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u103 Z1809 103),(R Z5798 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7635 u104 104),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4022 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1218 20),(R Z5037 u106 106),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2047,(R Z6858 u104 104),Z2047,Z2047⟩,⟨Z2884,(R Z7808 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u103 Z345 103),Z4466,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1401,Z5520,Z1401,Z1401⟩,⟨(R u60 Z2259 60),Z7332,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3211⟩,⟨⟨(R u74 Z606 74),Z4741,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u93 Z1583 93),Z5668,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2514 113),Z7532,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3568⟩,⟨⟨(R u93 Z1083 93),(R Z4884 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z5859,Z1831,Z1831⟩,⟨(R u113 Z2719 113),Z7671,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4074,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1251,Z5432,Z1251,Z1251⟩,⟨(R Z2133 u106 106),Z7084,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z2962 60)⟩,⟨⟨Z406,(R Z4528 u106 106),Z406,Z406⟩,⟨(R u20 Z1421 20),Z5554,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2299 45),Z7377,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3298⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4809,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5713,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u113 Z2552 113),Z7552,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3615⟩,⟨⟨(R u70 Z1140 70),Z4960,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1853,Z6746,Z1853,Z1853⟩,⟨Z2776,Z7690,Z2776,Z2776⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4107,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1329,Z5458,Z1329,Z1329⟩,⟨Z2210,Z7115,Z2210,Z2210⟩,Z3042⟩,⟨⟨Z536,Z4571,Z536,Z536⟩,⟨(R (R Z1461 u84 84) u124 124),Z5603,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z7497,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3353⟩,⟨⟨(R Z983 u84 84),(R Z4831 u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1760 u66 66) u106 106),Z5749,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨(R u49 Z2591 49),(R Z7577 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3652⟩,⟨⟨Z1181,Z4982,Z1181,Z1181⟩,⟨Z1924,Z6807,Z1924,Z1924⟩,⟨Z2822,Z7730,Z2822,Z2822⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1206 20),Z5012,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6834,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2864 u64 64),(R Z7771 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4402,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1383,Z5498,Z1383,Z1383⟩,⟨Z2242,Z7311,Z2242,Z2242⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u16 Z582 16),Z4695,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1554 29),Z5646,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),Z7517,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3515⟩,⟨⟨(R u20 Z1005 20),Z4859,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1819,Z5806,Z1819,Z1819⟩,⟨Z2666,Z7639,Z2666,Z2666⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4028,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1229,Z5043,Z1229,Z1229⟩,⟨(R Z2051 u39 39),Z6863,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2892 u104 104),(R Z7829 u64 64),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z360,Z4495,Z360,Z360⟩,⟨Z1408,Z5533,Z1408,Z1408⟩,⟨Z2273,(R Z7342 u64 64),Z2273,Z2273⟩,(R Z3235 u64 64)⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4746,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R Z1604 u79 79),Z5676,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2518 113),(R Z7538 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3574⟩,⟨⟨(R Z1116 u6 6),Z4890,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1835,Z6239,Z1835,Z1835⟩,⟨Z2744,Z7675,Z2744,Z2744⟩,Z3763⟩⟩,⟨⟨⟨Z139,Z4079,Z139,Z139⟩,⟨(R u29 Z1255 29),Z5437,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2158 u10 10),Z7088,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z2999⟩,⟨⟨(R u65 Z446 65),Z4534,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1426 60),Z5572,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2307 45),Z7386,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u20 Z894 20),Z4815,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5720,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7556 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩,⟨⟨Z1155,Z4966,Z1155,Z1155⟩,⟨Z1860,Z6774,Z1860,Z1860⟩,⟨Z2783,Z7699,Z2783,Z2783⟩,Z3829⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4318,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1335,Z5464,Z1335,Z1335⟩,⟨Z2218,Z7122,Z2218,Z2218⟩,(R Z3046 u124 124)⟩,⟨⟨Z547,Z4599,Z547,Z547⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5610 u106 106),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2409 109),Z7501,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3390⟩,⟨⟨Z988,Z4837,Z988,Z988⟩,⟨Z1765,Z5760,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z7586,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3660⟩,⟨⟨Z1186,Z4990,Z1186,Z1186⟩,⟨Z1936,Z6812,Z1936,Z1936⟩,⟨(R u103 Z2830 103),Z7734,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4007,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1210,Z5017,Z1210,Z1210⟩,⟨(R (R u103 Z2028 103) u104 104),Z6842,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2868,Z7789,Z2868,Z2868⟩⟩,⟨⟨(R u15 Z314 15),Z4428,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1389,Z5509,Z1389,Z1389⟩,⟨Z2246,Z7315,Z2246,Z2246⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z589 u10 10),Z4708,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R u29 Z1564 29),(R Z5656 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),(R Z7521 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3531⟩,⟨⟨(R u20 Z1009 20),Z4864,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1823,(R Z5838 u106 106),Z1823,Z1823⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7644 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4034,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1236,Z5053,Z1236,Z1236⟩,⟨Z2056,Z6872,Z2056,Z2056⟩,⟨(R u113 Z2927 113),Z7833,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z370 16),Z4513,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1412,Z5538,Z1412,Z1412⟩,⟨(R (R Z2289 u106 106) u124 124),Z7353,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4800,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨Z1637,Z5694,Z1637,Z1637⟩,⟨(R u49 Z2525 49),(R Z7542 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3589⟩,⟨⟨(R Z1120 u6 6),Z4900,(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z1839,Z6403,Z1839,Z1839⟩,⟨(R u126 Z2762 126),Z7680,(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3773⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4087,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u93 Z1292 93),Z5444,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2162 u10 10),Z7092,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u60 Z3006 60)⟩,⟨⟨(R u78 (R u74 Z491 74) 78),Z4539,(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,⟨(R u20 Z1430 20),Z5588,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2322 109),Z7489,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3318⟩,⟨⟨(R (R Z933 u66 66) u84 84),Z4820,(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5733 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R Z7560 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3635⟩,⟨⟨Z1171,Z4970,Z1171,Z1171⟩,⟨(R Z1867 u104 104),Z6797,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2808 u39 39),(R Z7708 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3856⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4335,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u74 Z1347 74),Z5469,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2223,(R Z7147 u104 104),Z2223,Z2223⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z559 u79 79),Z4607,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1473 29),Z5616,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2420 109),Z7505,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3433⟩,⟨⟨(R u20 Z993 20),(R Z4842 u106 106),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1789,(R Z5773 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R Z7606 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3675⟩,⟨⟨Z1193,(R Z4995 u106 106),Z1193,Z1193⟩,⟨(R Z1948 u6 6),Z6818,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2840,(R Z7741 u104 104),Z2840,Z2840⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4012,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u20 Z1214 20),Z5024,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2043,Z6850,Z2043,Z2043⟩,⟨Z2875,(R Z7804 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z332,Z4451,Z332,Z332⟩,⟨Z1393,(R Z5514 u106 106),Z1393,Z1393⟩,⟨Z2253,(R Z7319 u64 64),Z2253,Z2253⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨Z599,Z4737,Z599,Z599⟩,⟨(R u29 Z1568 29),Z5663,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),Z7525,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3540⟩,⟨⟨Z1042,Z4871,Z1042,Z1042⟩,⟨Z1827,(R Z5846 u106 106),Z1827,Z1827⟩,⟨Z2705,(R Z7661 u104 104),Z2705,Z2705⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1247,(R Z5424 u106 106),Z1247,Z1247⟩,⟨(R u45 Z2090 45),Z7054,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2939 113),(R Z7851 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u70 Z382 70),Z4519,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1416,Z5546,Z1416,Z1416⟩,⟨(R Z2293 u124 124),(R Z7362 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4804,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5708,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u49 Z2532 49),Z7546,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3595⟩,⟨⟨(R u70 Z1131 70),Z4955,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1846,Z6734,Z1846,Z1846⟩,⟨(R u126 Z2771 126),(R Z7686 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z3820⟩⟩,⟨⟨⟨Z172,Z4102,Z172,Z172⟩,⟨Z1307,Z5450,Z1307,Z1307⟩,⟨Z2197,Z7108,Z2197,Z2197⟩,Z3025⟩,⟨⟨(R u15 Z518 15),(R Z4563 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1440,Z5598,Z1440,Z1440⟩,⟨(R u45 Z2334 45),(R Z7493 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3335⟩,⟨⟨Z979,Z4826,Z979,Z979⟩,⟨Z1733,Z5739,Z1733,Z1733⟩,⟨(R u49 Z2587 49),(R Z7570 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3645⟩,⟨⟨Z1177,Z4975,Z1177,Z1177⟩,⟨Z1871,Z6801,Z1871,Z1871⟩,⟨Z2818,Z7718,Z2818,Z2818⟩,Z3861⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),Z4351,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1355 u94 94),Z5477,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2233,Z7156,Z2233,Z2233⟩,(R u60 Z3060 60)⟩,⟨⟨(R Z563 u79 79),(R Z4655 u106 106),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1489 93),Z5621,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u16 Z2453 16),Z7509,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3463⟩,⟨⟨(R u20 Z997 20),Z4848,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u103 Z1798 103),Z5782,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u60 Z2633 60),(R Z7622 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3691⟩,⟨⟨Z1198,Z5001,Z1198,Z1198⟩,⟨(R u70 Z1969 70),Z6822,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2846,Z7748,Z2846,Z2846⟩,Z3990⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30680 ok30680)
