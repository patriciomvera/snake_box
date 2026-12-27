import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s35773 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 135253084520516) (lf 57349)) (node (lf 10920940896786378424328) (lf 1135012667535679552) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 117111478853765) (lf 8265042160611307880494) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 1130538762373087342) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490004101) (lf 3375445) (lf 13490004101) (lf 13490004101)) (node (lf 12953444521) (lf 7379472335485979164702) (lf 12953444521) (lf 12953444521)) (node (lf 100344827939107644646129676) (lf 9298167919530025418806) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639725) (lf 78074720927756) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 878297595452440606) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 7895981175048344272936) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510330671253) (lf 936833943771676680) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852433461) (lf 7674674275065304383502) (lf 7852433461) (lf 7852433461))) (node (node (lf 14966579343) (lf 1144008874291871788) (lf 14966579343) (lf 14966579343)) (node (lf 499765) (lf 7896017206044386557996) (lf 499765) (lf 499765)) (node (lf 16980386013) (lf 1130512369261789222) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 134151425392676) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3326251) (lf 130855843250256) (lf 1335443)) (node (lf 8560118005452542083208) (lf 954875276826345539) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575462789314) (lf 7084369478396991160372) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 8559928836122088685576) (lf 7449927751) (lf 7449927751))) (node (node (lf 368653) (lf 3473761) (lf 368653) (lf 368653)) (node (lf 16308953267) (lf 7084360459103108497438) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 9371900858127027437632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 91268860657676) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256632915856606773254) (lf 963857187447791646) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3825655861) (lf 8264952085320225423400) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856248573974) (lf 1130512367516958732) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023543) (lf 17181032462) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 1144009973803499566) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 9298023798844391161900) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 1130537659237564472) (lf 15101321431) (lf 15101321431)) (node (lf 17249067233) (lf 107763280150566) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10000375941) (lf 3473719) (lf 17181769832) (lf 10000375941)) (node (lf 59926403964941) (lf 1135023665269669972) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101532530700077023300) (lf 8265042163909842763828) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047258185) (lf 9002758780282980319240) (lf 7047258185) (lf 7047258185))) (node (node (lf 2080497671) (lf 3309933) (lf 2080497671) (lf 2080497671)) (node (lf 99517816152213) (lf 7822284265248361283614) (lf 99517816152213) (lf 99517816152213)) (node (lf 663625) (lf 9371954905720602493000) (lf 663625) (lf 663625)) (node (lf 17248936169) (lf 108861046964236) (lf 17248936169) (lf 17248936169))) (node (node (lf 118209782145171) (lf 900812295390167080) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992488) (lf 7527172394363048755240) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778323) (lf 936833944174329870) (lf 778323) (lf 778323)) (node (lf 1144050111280365782) (lf 1153055654958497812) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1368103) (lf 1144013269854871604) (lf 1368103) (lf 1368103)) (node (lf 9371810785588483047582) (lf 8265105209906579554348) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17248821469) (lf 13288824902) (lf 17248821469) (lf 17248821469)) (node (lf 3416479) (lf 7674737348549831868472) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810471) (lf 1144052852273938499) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044949476249731208) (lf 7527136373262611120182) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726059) (lf 9076734907762302648328) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739465) (lf 3506557) (lf 1006739465) (lf 1006739465)) (node (lf 31339772796967) (lf 7896161313535881281566) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916691) (lf 9298167937122211463254) (lf 14295916691) (lf 14295916691)) (node (lf 1153052362330144976) (lf 1153055654421626892) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1269907) (lf 810742501865848876) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 9371954888128416448552) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 1130494776941264932) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 91270471270436) (lf 1040507) (lf 1040507))) (node (node (lf 8486322021408760414342) (lf 900825483422752832) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 614467) (lf 7379517380278345973806) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 15838961772) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 9003056044246666379320) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 114362497499206) (lf 1106053)) (node (lf 11342766217) (lf 1144019866924638272) (lf 11342766217) (lf 11342766217)) (node (lf 125908377182341) (lf 7896125293534955274286) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 6124949611188743929864) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 3359063) (lf 1006739467) (lf 1006739467)) (node (lf 1417385) (lf 8264916051025648255006) (lf 1417385) (lf 1417385)) (node (lf 130305886871693) (lf 7896107289032050409536) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676909) (lf 9002677717688710758412) (lf 15906676909) (lf 15906676909))) (node (node (lf 5704687637) (lf 819741998096760862) (lf 5704687637) (lf 5704687637)) (node (lf 135801968418967) (lf 6715398561528040243240) (lf 135801968418967) (lf 135801968418967)) (node (lf 990909030104334484) (lf 1044920334828765192) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664576181) (lf 107761669537806) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15101075615) (lf 819750800632234030) (lf 15101075615) (lf 15101075615)) (node (lf 1024061) (lf 7084369473998944649260) (lf 1024061) (lf 1024061)) (node (lf 1135030266232471756) (lf 1130531060959739942) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 14093884496544902529086) (lf 9003056033251550101540) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1409359877) (lf 3506477) (lf 8707908152260916215888) (lf 1409359877)) (node (lf 7181033515) (lf 1008918473160097859) (lf 7181033515) (lf 7181033515)) (node (lf 1035945575395639430) (lf 8264961099116549947444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 6125057697579801018376) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167751181) (lf 3162467) (lf 5167751181) (lf 5167751181)) (node (lf 29140480991253) (lf 7896017198347805163550) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449747471) (lf 9298167925027583557696) (lf 7449747471) (lf 7449747471)) (node (lf 13503584176538450182190) (lf 7674674273965792755724) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10256777044239291965446) (lf 1134993975838007326) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35737953542185) (lf 7822239234749645635624) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804653068487) (lf 16845471756) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 7674674278363839266836) (lf 7986798679) (lf 7986798679))) (node (node (lf 88255274414894044026257412) (lf 918833290969448500) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 8265042159511796252716) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 936856485035114564) (lf 14967038111) (lf 14967038111)) (node (lf 17249050817) (lf 1153035864956862502) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 134156391448686) (lf 13221666949)) (node (lf 11068532865973856059404) (lf 1008923975214694486) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 110514274869385) (lf 9298077846437966217268) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 8560117987306438590472) (lf 15638257865) (lf 15638257865))) (node (node (lf 253967) (lf 3342703) (lf 253967) (lf 253967)) (node (lf 101716973625493) (lf 9371810767442782191646) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223433) (lf 9371900864724097204300) (lf 6510223433) (lf 6510223433)) (node (lf 2105583) (lf 8707800028486463782924) (lf 2105583) (lf 2105583))) (node (node (lf 118209782145159) (lf 954870334661230632) (lf 118209782145159) (lf 118209782145159)) (node (lf 1007677) (lf 9298059825442386935848) (lf 1007677) (lf 1007677)) (node (lf 1827037) (lf 1071941932995690510) (lf 1827037) (lf 1827037)) (node (lf 1144050110474928310) (lf 101165136543766) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 88859811120685952419553314) (lf 954863187500105782) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702584) (lf 9371954890327439704108) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843811) (lf 1130534361642156102) (lf 843811) (lf 843811)) (node (lf 3547567) (lf 1153030368606601272) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 6641584558137745408030) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772262603) (lf 9371810780636921724982) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 17180983304) (lf 1941613) (lf 1941613))) (node (node (lf 149534520999944) (lf 3408255) (lf 149534520999944) (lf 149534520999944)) (node (lf 30239992635415) (lf 8265105202209998159902) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929188018558074372242) (lf 698134917183275016) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 9076473702282449567758) (lf 16443662547) (lf 16443662547))) (node (node (lf 156136825651220) (lf 878307491996762156) (lf 156136825651220) (lf 156136825651220)) (node (lf 1466523) (lf 7379481350381815316524) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 1130512369127571492) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 101166076067876) (lf 2056427) (lf 2056427))) (node (node (lf 22542605918217) (lf 954868679756480547) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 8264961095818015064110) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 16510050422) (lf 1597603) (lf 1597603)) (node (lf 3162391) (lf 1153055657374416952) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 127556637229126) (lf 1597573)) (node (lf 11342749833) (lf 918844288233209928) (lf 11342749833) (lf 11342749833)) (node (lf 8412670170696942895236) (lf 9298113871936450363438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 7674476113383164837896) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3391835) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 6715398556030482104350) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 7822338327135587500096) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 6789140486433576091660) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12147925125) (lf 900806791725080606) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 8264925063722461151272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 1130538755527983112) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664330421) (lf 9002947934765865107470) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 303139) (lf 878307492130979886) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 8264961094718503436332) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 140754334040102) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106334) (lf 7674674288259443916838) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483134469) (lf 3506479) (lf 1153051260938453072) (lf 2483134469)) (node (lf 15772000427) (lf 1144026466477916236) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 7822284277342989189172) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 8560027915313891016712) (lf 16577847527) (lf 16577847527))) (node (node (lf 112159649513604) (lf 3342691) (lf 112159649513604) (lf 112159649513604)) (node (lf 64325255864341) (lf 7084369466302363254814) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407054862) (lf 8265060189303468556360) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16040911023) (lf 8781478918390379118604) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671546503) (lf 1144021518340046878) (lf 10671546503) (lf 10671546503)) (node (lf 11511056563710617616424) (lf 9371765736944066543656) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1108007568553951382) (lf 1130537656284774412) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975031351) (lf 114359142055956) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413499013) (lf 963869287243235380) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 7896125292435443646508) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 1130531062973005892) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162371) (lf 134151559610406) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 17181884534) (lf 2617319431)) (node (lf 12684992677) (lf 1144031966183538774) (lf 12684992677) (lf 12684992677)) (node (lf 114912455598217) (lf 9371900851529957670964) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638012073) (lf 7674728314962298044424) (lf 15638012073) (lf 15638012073))) (node (node (lf 96217938911371) (lf 3449251) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322458773) (lf 8265042151815214858270) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 9298167931624653324364) (lf 15101206729) (lf 15101206729)) (node (lf 1941737) (lf 129751768203276) (lf 1941737) (lf 1941737))) (node (node (lf 1515671) (lf 1008898681950724136) (lf 1515671) (lf 1515671)) (node (lf 417835) (lf 8265060171711282511912) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 1130493676355878932) (lf 1810587) (lf 1810587)) (node (lf 7986815033) (lf 114359276273686) (lf 7986815033) (lf 7986815033))) (node (node (lf 100617059377319) (lf 1008906378532118582) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581247) (lf 7379508373079091216430) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 13959913552) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 9002947957855609290808) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 13356032135) (lf 13356032135)) (node (lf 12819226791) (lf 7822176178857304195102) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 8265060179407863906358) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 8781713103371979554824) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 149538950184968) (lf 3539327) (lf 149538950184968) (lf 149538950184968)) (node (lf 65424633159703) (lf 9371954882630858309662) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 1130485978969063432) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9224480056519836713138) (lf 1153011674090078222) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1288063580368977934) (lf 954857684640227372) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 2056347) (lf 8264925065921484406828) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 1130531060825522212) (lf 6241820749) (lf 6241820749)) (node (lf 114852565098911132447113276) (lf 9076626836764408348708) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 57727112241161) (lf 963875884313002048) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943860034904130) (lf 7527136368864564609070) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 2097403) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 114362363281476) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 135253218738246) (lf 1597575)) (node (lf 128104447385737) (lf 1135017070347386952) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821732469624815622) (lf 9371909855430677545006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 1152998479547695112) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 7895990176750040891422) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 9371864829330008408128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 9002749775282748817420) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 918821190502998046) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 7084360464600666636328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 1130494775330652172) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513849524) (lf 129751902421006) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1351843) (lf 1008901980485607470) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 7527136367765052981292) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 16845832248) (lf 6376054815) (lf 6376054815)) (node (lf 9408965512754617893054) (lf 8781478932684030279718) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630814725) (lf 3522869) (lf 129757942218856) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 1008922871206674467) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 9371810779537410097204) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 6789149491433807593480) (lf 16577781927) (lf 16577781927))) (node (node (lf 112161729912964) (lf 3178861) (lf 112161729912964) (lf 112161729912964)) (node (lf 93091568025198314593337364) (lf 9297978755151535980574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448841) (lf 9298113886230101524552) (lf 5436448841) (lf 5436448841)) (node (lf 1144045712696983726) (lf 107761535320076) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429642887) (lf 878297596123529256) (lf 14429642887) (lf 14429642887)) (node (lf 12953526455) (lf 7896071247040891846696) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 1130494775464869902) (lf 778333) (lf 778333)) (node (lf 140204310323415) (lf 130851816718356) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526040113757855906) (lf 1008913530995081268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325175) (lf 7896161321232462676012) (lf 17114325175) (lf 17114325175)) (node (lf 193520556802128) (lf 1130538759554515012) (lf 193520556802128) (lf 193520556802128)) (node (lf 3260675) (lf 1153049059096592422) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 15906218125) (lf 1144037461594194016) (lf 15906218125) (lf 15906218125)) (node (lf 936859236700815496) (lf 9298167918430513791028) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742763) (lf 108860778528776) (lf 7315742763) (lf 7315742763))) (node (node (lf 95667109314694) (lf 3391869) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 7896125284738862252062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7718232147) (lf 9371909876321398472788) (lf 7718232147) (lf 7718232147)) (node (lf 17248886993) (lf 17181016076) (lf 17248886993) (lf 17248886993))) (node (node (lf 12416360585) (lf 1144006675268616232) (lf 12416360585) (lf 12416360585)) (node (lf 1548459) (lf 9298113868637915480104) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 1130494776001740822) (lf 1826971) (lf 1826971)) (node (lf 206716105818168) (lf 134150485868566) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 127005875364007) (lf 1144014371850010678) (lf 127005875364007) (lf 127005875364007)) (node (lf 17248559289) (lf 8264952088618760306734) (lf 17248559289) (lf 17248559289)) (node (lf 1990887) (lf 1130534362313244752) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 134152767569976) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9740205152082650513412) (lf 3408207) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403384938639) (lf 6420241643651337650206) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 9298113876334496874550) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484331) (lf 6051171644292049518604) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161191059) (lf 774706001822973982) (lf 14161191059) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 7084324435803647606824) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470319301) (lf 1130494775062216712) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329415221) (lf 8560036925811680657422) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551960982613777367054) (lf 1008900880973979692) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575917) (lf 7084360466799689891884) (lf 4362575917) (lf 4362575917)) (node (lf 761933) (lf 1130538757407031332) (lf 761933) (lf 761933)) (node (lf 9445872513900345131228) (lf 114360215797796) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57728185999369) (lf 1008911876090257472) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747322053) (lf 9298023799943902789678) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 140754334580840) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 127556503011396) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155655) (lf 3473695) (lf 17181474884) (lf 155655)) (node (lf 11342766245) (lf 1135014321366990912) (lf 11342766245) (lf 11342766245)) (node (lf 125907571875973) (lf 9298059828740921819182) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 140754334629998) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490266249) (lf 3391829) (lf 13490266249) (lf 13490266249)) (node (lf 1433769) (lf 7527046288075924013086) (lf 1433769) (lf 1433769)) (node (lf 114912724082885) (lf 9371954895824997842998) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 1152999579327774732) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3556941843) (lf 810737553727979550) (lf 3556941843) (lf 3556941843)) (node (lf 135802102669479) (lf 8264916056523206393896) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206549) (lf 1130517864806744072) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329300533) (lf 101164599672846) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 8191210140077751713934) (lf 1144021519279570988) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 8264952087519248678956) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 11141341222) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 17181212708) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3375405) (lf 134154378182736) (lf 1597587)) (node (lf 1400875) (lf 954875284275494988) (lf 1400875) (lf 1400875)) (node (lf 963880284776317062) (lf 7379517383576880857140) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 8707502788712033533960) (lf 7449927719) (lf 7449927719))) (node (node (lf 630797) (lf 3490145) (lf 630797) (lf 630797)) (node (lf 8929043885775664726162) (lf 7379508364282998194206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747531) (lf 8265105220901695832128) (lf 7449747531) (lf 7449747531)) (node (lf 69826438291503) (lf 8560036924712169029644) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10256777031044682629126) (lf 1008893184392585246) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35737953558569) (lf 9297969753449839362088) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116164807) (lf 936833944040112140) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896951) (lf 1153049057485979662) (lf 7986896951) (lf 7986896951))) (node (node (lf 29140078370853) (lf 819754099167117364) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 9371810775139363586092) (lf 4228309023) (lf 4228309023)) (node (lf 17114603743) (lf 1107986671658254392) (lf 17114603743) (lf 17114603743)) (node (lf 17249067201) (lf 108862791794726) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11074117765) (lf 3277113) (lf 130857722298476) (lf 11074117765)) (node (lf 59926403915789) (lf 1135023667417153620) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532530700077023240) (lf 9298059832039456702516) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047258153) (lf 1153012773199069192) (lf 7047258153) (lf 7047258153))) (node (node (lf 3154239495) (lf 3342701) (lf 3154239495) (lf 3154239495)) (node (lf 134702322573477) (lf 7896071241543333707806) (lf 134702322573477) (lf 134702322573477)) (node (lf 794705) (lf 9372081006510169096264) (lf 794705) (lf 794705)) (node (lf 16040927441) (lf 9076689873965052117004) (lf 16040927441) (lf 16040927441))) (node (node (lf 100615985488007) (lf 900827139132686376) (lf 100615985488007) (lf 100615985488007)) (node (lf 516157) (lf 7822320299542938452008) (lf 516157) (lf 516157)) (node (lf 1007711) (lf 1130517865209397262) (lf 1007711) (lf 1007711)) (node (lf 1144050111280365750) (lf 90170020102166) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 30239724216359) (lf 864791194952532022) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 9298122878036193493036) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 16845946950) (lf 17248821457) (lf 17248821457)) (node (lf 3449251) (lf 108863999754296) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 1144052856904466556) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1153035862943596552) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435940877) (lf 3539325) (lf 5435940877) (lf 5435940877)) (node (lf 31339772698647) (lf 8265096195010743402526) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 9371954913417183887446) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 81373390077966) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269899) (lf 819749701120606252) (lf 1269899) (lf 1269899)) (node (lf 1564827) (lf 6641611587432091074604) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 828752501791981604) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 8560036937906308562980) (lf 2072827) (lf 2072827))) (node (node (lf 8486322024707295297670) (lf 918839888039215168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 7527091332868290822190) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 16846258284) (lf 1925283) (lf 1925283)) (node (lf 3195157) (lf 1153049060304551992) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 8560226107782356140102) (lf 1138821)) (node (lf 15637749927) (lf 1144021520621748288) (lf 15637749927) (lf 15637749927)) (node (lf 8412670172896167502018) (lf 8265060175009817395246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 6789032397843495747592) (lf 15906676933) (lf 15906676933))) (node (node (lf 9814001136676590682123) (lf 3424599) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 1581229) (lf 9297933719155262193694) (lf 1581229) (lf 1581229)) (node (lf 130306155323589) (lf 8265042170506912530496) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 7674521151578461880332) (lf 16980484301) (lf 16980484301))) (node (node (lf 10182981059645083369476) (lf 864780749256523806) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505322663) (lf 7084333443002902364200) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364884) (lf 1130531058946473992) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134706483601589) (lf 108861181181966) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1843393) (lf 864786790262095907) (lf 1843393) (lf 1843393)) (node (lf 12953559221) (lf 7379517379178834346028) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 1130533259983028262) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 1153049058962374692) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 9003056057440805912656) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1008918479804039244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 9297978767246163886132) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 6789140484234552836104) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3195235) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412501) (lf 8264952079822667284510) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449698319) (lf 9371954901322555981888) (lf 7449698319) (lf 7449698319)) (node (lf 17114718443) (lf 101164465455116) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671546515) (lf 1135014319085289502) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 7896026211044618059816) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 1130531059214909452) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 101165002326036) (lf 7986798647) (lf 7986798647))) (node (node (lf 99517413531813) (lf 918833285130903604) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 9298059827641410191404) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 1130517868833275972) (lf 17114587295) (lf 17114587295)) (node (lf 141304224555201) (lf 127554489745446) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 135255903092846) (lf 13221798021)) (node (lf 11068532865973856010252) (lf 1008923970718318659) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035271) (lf 9371864822732938641460) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257833) (lf 8707691939896383438856) (lf 15638257833) (lf 15638257833))) (node (node (lf 385039) (lf 3482023) (lf 385039) (lf 385039)) (node (lf 134702591025317) (lf 7527172388865490616350) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 8265105227498765598796) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958097) (lf 9076734909961325903884) (lf 1958097) (lf 1958097))) (node (node (lf 1237141) (lf 963862690173468712) (lf 1237141) (lf 1237141)) (node (lf 516147) (lf 9371846801737359360040) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 1130534357884059662) (lf 1810643) (lf 1810643)) (node (lf 9372058511608756486326) (lf 1153022669743390742) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88859811084653856798556166) (lf 963870386754863158) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223028284) (lf 9372080991117006307372) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 1130537660177088582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 114361557975096) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 6715371534432717832222) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980235) (lf 8265042165009354391606) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478765) (lf 8707908112678497615880) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1225023080049508360) (lf 3441023) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 65424633258023) (lf 9298122870339612098590) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 1130480481410842632) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 6125057700878335901710) (lf 16577880275) (lf 16577880275))) (node (node (lf 156136825651212) (lf 900827139401121836) (lf 156136825651212) (lf 156136825651212)) (node (lf 2056371) (lf 7527055302971760164908) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 11007123492) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 8560118002699601379364) (lf 2072701) (lf 2072701))) (node (node (lf 57727112241189) (lf 954868685058244672) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728707) (lf 9297978763947629002798) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 16846340214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211543) (lf 1153056756886061112) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 129755660517446) (lf 1138823)) (node (lf 15637749925) (lf 954873085252239432) (lf 15637749925) (lf 15637749925)) (node (lf 8412670172895966150788) (lf 9371900848231422787630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 76974940848136) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3440987) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 7084333437505344225310) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 7896125303430559924288) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 7305649320498383061004) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295408773) (lf 900827138461597726) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 9297942731852075089960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 140747891343368) (lf 1761367) (lf 1761367)) (node (lf 134705544077493) (lf 9076734911060837531662) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 319523) (lf 918829992434565166) (lf 319523) (lf 319523)) (node (lf 16980091053) (lf 9297978762848117375020) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 1130511270958104632) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099734106302) (lf 101166210285606) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630618117) (lf 3522863) (lf 1153052360450097232) (lf 4630618117)) (node (lf 11745452171) (lf 1144026463994478659) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 7896071253637961613364) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 8707601867903835865096) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 3178857) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 7379517371482252951582) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407022094) (lf 9298077857433082495048) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 17114718383) (lf 9002839847275296391180) (lf 17114718383) (lf 17114718383))) (node (node (lf 12282224791) (lf 774711505823563816) (lf 12282224791) (lf 12282224791)) (node (lf 106115288719541) (lf 7379562412976084877352) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108003719927611542) (lf 1130538755796418572) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310421719) (lf 9002947938064399990804) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229502117) (lf 1008905279020367907) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 8265060173910305767468) (lf 17114341567) (lf 17114341567)) (node (lf 193520556818524) (lf 1130533261996294212) (lf 193520556818524) (lf 193520556818524)) (node (lf 3187075) (lf 135251071254566) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 9003083092232709718120) (lf 4764803079)) (node (lf 11611185293) (lf 1135030262339436640) (lf 11611185293) (lf 11611185293)) (node (lf 128106595131529) (lf 8265105214304626065460) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 107761266884616) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938911367) (lf 3187075) (lf 96217938911367) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 9298059819944828796958) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 9371954907919625748556) (lf 123159329734856) (lf 123159329734856)) (node (lf 17248919761) (lf 130851279847436) (lf 17248919761) (lf 17248919761))) (node (node (lf 12416376969) (lf 1008913530189774888) (lf 12416376969) (lf 12416376969)) (node (lf 11585104751533025017898) (lf 9298077839840896450600) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827027) (lf 1130504671472320532) (lf 1827027) (lf 1827027)) (node (lf 7852597305) (lf 127553416003606) (lf 7852597305) (lf 7852597305))) (node (node (lf 100616656707719) (lf 1008913531129298998) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581245) (lf 7527082325669036064814) (lf 1581245) (lf 1581245)) (node (lf 1876163) (lf 13959651408) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 1153035866164822072) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419407) (lf 8264898036627138740254) (lf 11745419407) (lf 11745419407)) (node (lf 59928551710789) (lf 9298077847537477845046) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429720636300764741676) (lf 9003074032256896827400) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1543675923) (lf 98966985793588) (lf 1543675923) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 9372080983420424912926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544200348022960848916) (lf 738675560167014408) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007157) (lf 6789149494732342476814) (lf 2007157) (lf 2007157))) (node (node (lf 1288081172555022350) (lf 954870334929666092) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 9224227824150015983770) (lf 9297942734051098345516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 1130533259848810532) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 1153022670682914852) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31338833158153) (lf 963875879145463872) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 7822284274044454305838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 1130533264412213352) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 8560226106682844512324) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 17181491270) (lf 1204363)) (node (lf 12416524425) (lf 1144024267454660680) (lf 12416524425) (lf 12416524425)) (node (lf 127008023060679) (lf 9298167915131978907694) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 6051171642093026263048) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 8264925058224903012382) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 7896161332227578953792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735147) (lf 9076536751577721241612) (lf 8523735147) (lf 8523735147))) (node (node (lf 1237015) (lf 918841536971112478) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 7379508369780556333096) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672326) (lf 1130504670935449612) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1103514964915290292) (lf 130851414065166) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1368227) (lf 1008913530592428078) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 7822284272944942678060) (lf 4362592303) (lf 4362592303)) (node (lf 1040479) (lf 1044936279022436408) (lf 1040479) (lf 1040479)) (node (lf 17249067261) (lf 9002839861568947552294) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 130857453863016) (lf 9463472261)) (node (lf 1417261) (lf 1008922875703066708) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 7527172400960118521908) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 7674593206973476683784) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 9371765731446508404766) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223437) (lf 8265105225299742343240) (lf 6510223437) (lf 6510223437)) (node (lf 16040960233) (lf 9002893890470824935436) (lf 16040960233) (lf 16040960233))) (node (node (lf 14429905047) (lf 810740302842593320) (lf 14429905047) (lf 14429905047)) (node (lf 12416639145) (lf 8265006128515753967656) (lf 12416639145) (lf 12416639145)) (node (lf 761939) (lf 1130504671069667342) (lf 761939) (lf 761939)) (node (lf 140204310323383) (lf 134150351650836) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412490009117514285188) (lf 1135006073083625524) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 8265096202707324796972) (lf 12819226783) (lf 12819226783)) (node (lf 15101321425) (lf 140750642962500) (lf 15101321425) (lf 15101321425)) (node (lf 3293443) (lf 1153056755678101542) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 1144037459110920259) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 9371954894725486215220) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 114358336749576) (lf 7449960491) (lf 7449960491))) (node (node (lf 95668115988618) (lf 3416479) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857884217955877012) (lf 8265060166213724373022) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102158438002440724053245970) (lf 9298167936022699835476) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2105577) (lf 9003056020057410568204) (lf 2105577) (lf 2105577))) (node (node (lf 1515657) (lf 1144021519011135528) (lf 1515657) (lf 1515657)) (node (lf 1548443) (lf 8265105207707556298792) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1130512368188047382) (lf 1728715) (lf 1728715)) (node (lf 206715971502136) (lf 135249997512726) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 6715398561535624495238) (lf 1144014369366499382) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 2105537) (lf 9297969756748374245422) (lf 2105537) (lf 2105537)) (node (lf 1892547) (lf 1130537660848177232) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 135252279214136) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11342520455) (lf 3457359) (lf 11342520455) (lf 11342520455)) (node (lf 8781505959233624260750) (lf 6641602572536254922782) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 9371900852629469298742) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 6124958620587021942796) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013723795) (lf 878296495940796446) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 7379472340983537303592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117112149942421) (lf 828747552714588168) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566565) (lf 9002758783581515202574) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546511) (lf 1008913530458210348) (lf 10671546511) (lf 10671546511)) (node (lf 532541) (lf 7379508371979579588652) (lf 532541) (lf 532541)) (node (lf 1024093) (lf 828753601303609382) (lf 1024093) (lf 1024093)) (node (lf 9445872513900345131196) (lf 127554355527716) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10920724715757726105608) (lf 1008913531800387648) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 125907840344261) (lf 9371810776238875213870) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 1130534364192292972) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 129755526299716) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 548871) (lf 3490079) (lf 8707908145663846449220) (lf 548871)) (node (lf 92919941079177) (lf 1144019866924613667) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377247941) (lf 9371846805035894243374) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 140754334695542) (lf 15638241477) (lf 15638241477))) (node (node (lf 900812293645844612) (lf 3424597) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1581231) (lf 7822194193255813709854) (lf 1581231) (lf 1581231)) (node (lf 130305886871749) (lf 7527172407557188288576) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484325) (lf 7674512144379207122956) (lf 16980484325) (lf 16980484325))) (node (node (lf 5704425491) (lf 810734798842003486) (lf 5704425491) (lf 5704425491)) (node (lf 135802102669463) (lf 9371720700947792756776) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 10402988040) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 8560117990604973473806) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1581215) (lf 810743601377476654) (lf 1581215) (lf 1581215)) (node (lf 499757) (lf 9297969755648862617644) (lf 499757) (lf 499757)) (node (lf 16980353237) (lf 16845684774) (lf 16980353237) (lf 16980353237)) (node (lf 69826975227967) (lf 8707908128071660404772) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 135253889826896) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 963882476215304259) (lf 3154485291) (lf 3154485291)) (node (lf 1035937878814244998) (lf 7527091336166825705524) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798631) (lf 9076437670186895654920) (lf 7986798631) (lf 7986798631))) (node (node (lf 5167751181) (lf 3514795) (lf 5167751181) (lf 5167751181)) (node (lf 1482805) (lf 7527082316872943042590) (lf 1482805) (lf 1482805)) (node (lf 7449747527) (lf 9298122889031309770816) (lf 7449747527) (lf 7449747527)) (node (lf 7449927727) (lf 7231952416195958210572) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777044239291965458) (lf 1008913529518686238) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362543159) (lf 7084369471799921393704) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 1130517865075179532) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 82473304375316) (lf 8523800663) (lf 8523800663))) (node (node (lf 88255274378863047984037892) (lf 864790088797028387) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 7527172396562072010796) (lf 8523341879) (lf 8523341879)) (node (lf 15101321375) (lf 140754334187576) (lf 15101321375) (lf 15101321375)) (node (lf 141304358772929) (lf 114360350015526) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 135255768875116) (lf 13221601413)) (node (lf 11068316684945203691532) (lf 1144030864524427348) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614661) (lf 7822338320538517733428) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047028777) (lf 7305739390291907379208) (lf 7047028777) (lf 7047028777))) (node (node (lf 122887) (lf 3162479) (lf 122887) (lf 122887)) (node (lf 103916265447589) (lf 8265006123018195828766) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448841) (lf 8265096220299510841420) (lf 5436448841) (lf 5436448841)) (node (lf 1958121) (lf 114358605185036) (lf 1958121) (lf 1958121))) (node (node (lf 118208171532423) (lf 918826693899681832) (lf 118208171532423) (lf 118208171532423)) (node (lf 499763) (lf 7896107275837910876200) (lf 499763) (lf 499763)) (node (lf 680011) (lf 10403037198) (lf 680011) (lf 680011)) (node (lf 1144050111280234678) (lf 6789149499130388987926) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 30239724199943) (lf 864791188510081078) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047702584) (lf 9371909854331165917228) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942032) (lf 1130531063107223622) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3482023) (lf 8560181064089500958776) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 13355786375) (lf 13355786375)) (node (lf 11142112669538808283150) (lf 6346436652957855711262) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 630859) (lf 8265006136212335362102) (lf 630859) (lf 630859)) (node (lf 15772246187) (lf 127552476479496) (lf 15772246187) (lf 15772246187))) (node (node (lf 5435940873) (lf 3359103) (lf 5435940873) (lf 5435940873)) (node (lf 65424767508519) (lf 9298113863140357341214) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 9372081014206750490710) (lf 14430134419) (lf 14430134419)) (node (lf 7986896947) (lf 6124994650483552600078) (lf 7986896947) (lf 7986896947))) (node (node (lf 156134677839884) (lf 864785690750451747) (lf 156134677839884) (lf 156134677839884)) (node (lf 2056383) (lf 6715398563727063498796) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 1130504672546062372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 9002758795676143108132) (lf 2089211) (lf 2089211))) (node (node (lf 1384489) (lf 918839882200670272) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 7822239238048180518958) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 16846274670) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 1153051259327840312) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 8707800060372300988486) (lf 1204357)) (node (lf 128104447402121) (lf 918844280247222307) (lf 128104447402121) (lf 128104447402121)) (node (lf 7822338331541218279556) (lf 9371864819434403758126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 7231754255613330292744) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3490135) (lf 9597722763) (lf 9597722763)) (node (lf 1581225) (lf 9371720695450234617886) (lf 1581225) (lf 1581225)) (node (lf 114912724033677) (lf 9298059838636526469184) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 82472767504396) (lf 16980484269) (lf 16980484269))) (node (node (lf 12147925139) (lf 864777994370547742) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 7379481348182792060968) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098995421161226388) (lf 1130533257969762312) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664461525) (lf 114358739402766) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15033958558) (lf 864786796906020910) (lf 15033958558) (lf 15033958558)) (node (lf 16980123837) (lf 7527091331768779194412) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 1130534359494672422) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544365527102) (lf 9003083054849314373668) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630585349) (lf 3408175) (lf 1153049061915164752) (lf 4630585349)) (node (lf 11745468587) (lf 1135019267223158860) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 7379562419573154644020) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 7305649318299359805448) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 3228003) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 9297969747952281223198) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449665551) (lf 9372081002112122585152) (lf 7449665551) (lf 7449665551)) (node (lf 16040943791) (lf 8560117989505461846028) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159251) (lf 1144003926154002462) (lf 12282159251) (lf 12282159251)) (node (lf 3825639465) (lf 8264961092519480180776) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553951430) (lf 1130533258238197772) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986667575) (lf 107762072190996) (lf 7986667575) (lf 7986667575))) (node (node (lf 99517145063557) (lf 954862087988478004) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 9371846803936382615596) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 13154607172) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 129753513033766) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 135256305746036) (lf 7231862348606289805445)) (node (lf 11611234469) (lf 1135024764781297750) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614601) (lf 8265096207105371308084) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 9076626821371245559816) (lf 15638241481) (lf 15638241481))) (node (node (lf 2080497671) (lf 3252619) (lf 2080497671) (lf 2080497671)) (node (lf 134702859460773) (lf 7822320294045380313118) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432137) (lf 9298122895628379537484) (lf 14027432137) (lf 14027432137)) (node (lf 17248919785) (lf 1153035863212032012) (lf 17248919785) (lf 17248919785))) (node (node (lf 10134659209) (lf 1008898681950502947) (lf 10134659209) (lf 10134659209)) (node (lf 516139) (lf 7822338313941447966760) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 140747891392526) (lf 1810635) (lf 1810635)) (node (lf 7986913385) (lf 107762206408726) (lf 7986913385) (lf 7986913385))) (node (node (lf 88859811120682653817520134) (lf 963877534855512118) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028280) (lf 6715425586424339398702) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892581) (lf 1130538759688732742) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 8560226100085774745656) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 11208417415) (lf 11208417415)) (node (lf 11745452199) (lf 7084306415907579953182) (lf 11745452199) (lf 11745452199)) (node (lf 15772246155) (lf 9371846809433940754486) (lf 15772246155) (lf 15772246155)) (node (lf 68726792429613) (lf 9003056017858387312648) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 149538950201356) (lf 3473791) (lf 149538950201356) (lf 149538950201356)) (node (lf 65424633258007) (lf 9371909846634584522782) (lf 65424633258007) (lf 65424633258007)) (node (lf 46734814781461) (lf 698136016694919176) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 90169483231246) (lf 16577880243) (lf 16577880243))) (node (node (lf 1279072875734794252) (lf 918828892922937388) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1400987) (lf 7822203208151649861676) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 16845668388) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675216444) (lf 8707691955289546227748) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31338833174537) (lf 954868679756505152) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 9371765740242601426990) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 2097307) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 7674737355146901635140) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 130855172161606) (lf 1204359)) (node (lf 101716168319113) (lf 1008916278633300040) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 8559919828922833928200) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624270987) (lf 3473755) (lf 13624270987) (lf 13624270987)) (node (lf 3691405331) (lf 7527055295275178770462) (lf 3691405331) (lf 3691405331)) (node (lf 130306960629901) (lf 8265060184905422045248) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 90169349013516) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295670933) (lf 918821190502735902) (lf 14295670933) (lf 14295670933)) (node (lf 9076626847213796245654) (lf 9371729708147047514152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003847) (lf 140754333794312) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041812513980628) (lf 1153035863346249742) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 352291) (lf 918841538044854318) (lf 352291) (lf 352291)) (node (lf 1135012671898681516) (lf 9371765739143089799212) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 778327) (lf 1130512370469748792) (lf 778327) (lf 778327)) (node (lf 9445881521099733975230) (lf 8560118003799113007142) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 9076897076931306881104) (lf 2483200005)) (node (lf 15772016811) (lf 1144026468625399884) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 8265006135112823734324) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 9002749773083725561864) (lf 16040911015) (lf 16040911015))) (node (node (lf 112161729912970) (lf 3211625) (lf 112161729912970) (lf 112161729912970)) (node (lf 93089501971846011145191444) (lf 7527091324072197799966) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879004368910) (lf 9371864833728054919240) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 140203773485231) (lf 9076626823570268815372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429708439) (lf 878296496611885096) (lf 14429708439) (lf 14429708439)) (node (lf 101717107974313) (lf 7527136365566029725736) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108007568553853078) (lf 140747891376140) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310421687) (lf 127553281785876) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125906229436549) (lf 1008905283517022260) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292335) (lf 9298077842039919706156) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 1130534361507938372) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195139) (lf 17181229094) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3506497) (lf 1153056760107286632) (lf 1543626759)) (node (lf 15906218149) (lf 1135030259721961539) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035209) (lf 9298122882434240004148) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 8707745983091911983112) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206178758790) (lf 3219847) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 9371846796239801221150) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 9372081008709192351820) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 134149814779916) (lf 2105581) (lf 2105581))) (node (node (lf 1220745) (lf 1134999476013858856) (lf 1220745) (lf 1220745)) (node (lf 1564861) (lf 9371864816135868874792) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 16845537300) (lf 1827019) (lf 1827019)) (node (lf 206716105818216) (lf 129752439291926) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 127005875314855) (lf 1135007172595253302) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581241) (lf 7822230230848925761582) (lf 1581241) (lf 1581241)) (node (lf 1876131) (lf 16846028880) (lf 1876131) (lf 1876131)) (node (lf 3358987) (lf 127555697705016) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1122313) (lf 3539277) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 9297915704756752678942) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162629) (lf 9371864823832450269238) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845393964) (lf 1153055654153191432) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 5570207763) (lf 756691603313459230) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 6641602578033813061672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879316) (lf 1130493675550572552) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566579) (lf 7674593210272011567118) (lf 8389566579) (lf 8389566579))) (node (node (lf 1288081174635470870) (lf 963864889196724268) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1548349) (lf 9371729710346070769708) (lf 1548349) (lf 1548349)) (node (lf 761941) (lf 1130534359360454692) (lf 761941) (lf 761941)) (node (lf 141304224719069) (lf 107763145932836) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 57728185999397) (lf 1008911876090232867) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 7896071250339426730030) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1130534363923857512) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 8707800059272789360708) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335435) (lf 3457321) (lf 127557308317776) (lf 1335435)) (node (lf 15637881001) (lf 1144024264971190339) (lf 15637881001) (lf 15637881001)) (node (lf 118210990497927) (lf 9371954891426951331886) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 6124958618387998687240) (lf 7047274535) (lf 7047274535))) (node (node (lf 106507) (lf 3408225) (lf 106507) (lf 106507)) (node (lf 16308936883) (lf 9297942726354516951070) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 8265096213702441074752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324271) (lf 6789149493632830849036) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47830836371463) (lf 954852741804097566) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558581) (lf 7527082322370501181480) (lf 35737953558581) (lf 35737953558581)) (node (lf 12617996332616565440534) (lf 882790748511567884) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298262528114529304756) (lf 134149948997646) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1400995) (lf 1135002774548742190) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 7896071249239915102252) (lf 4362592287) (lf 4362592287)) (node (lf 778271) (lf 1130533261190987832) (lf 778271) (lf 778271)) (node (lf 141304359002337) (lf 9076626837863919976486) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 134155988795496) (lf 11074084997)) (node (lf 24741897609229) (lf 1008922871206674499) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 7822320306140008218676) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 91268592222216) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080497675) (lf 3244397) (lf 2080497675) (lf 2080497675)) (node (lf 101716973740197) (lf 7379562407478526738462) (lf 101716973740197) (lf 101716973740197)) (node (lf 663629) (lf 9371909869724328706120) (lf 663629) (lf 663629)) (node (lf 17248936173) (lf 1153029266142167052) (lf 17248936173) (lf 17248936173))) (node (node (lf 100615985488019) (lf 819747502097350696) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 9298023796645367906344) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 1130511268139532302) (lf 761931) (lf 761931)) (node (lf 140204310192311) (lf 135249863294996) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8412526037914533249156) (lf 1135014320561684532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 9298113870836938735660) (lf 17114325167) (lf 17114325167)) (node (lf 17248821471) (lf 140754334285892) (lf 17248821471) (lf 17248821471)) (node (lf 3326211) (lf 107764488110136) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 1144037463741677664) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044945627757707400) (lf 9372080995515052818484) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 8560226073697495678984) (lf 16040960235) (lf 16040960235))) (node (node (lf 95668115988614) (lf 3441021) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857885867424645268) (lf 9298077834343338311710) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 9371954912317672259668) (lf 14430150867) (lf 14430150867)) (node (lf 1908945) (lf 1153049057351761932) (lf 1908945) (lf 1908945))) (node (node (lf 101165137297544) (lf 783720904101576748) (lf 101165137297544) (lf 101165137297544)) (node (lf 2056381) (lf 9371909852132142661672) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 10403102742) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 17181098006) (lf 2056315) (lf 2056315))) (node (node (lf 8486322024707362447522) (lf 1144021519950659638) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 565315) (lf 9371756733043346669614) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 15570526312) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 17181376568) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13490004103) (lf 3539279) (lf 13490004103) (lf 13490004103)) (node (lf 11745468585) (lf 6715389548831227346974) (lf 11745468585) (lf 11745468585)) (node (lf 100344237589254090412032012) (lf 8265105215404137693238) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726061) (lf 6789041407241773760524) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161436819) (lf 783715955963707422) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 7527046293573482151976) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319253) (lf 1130511267736879112) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389566549) (lf 1153012773601722382) (lf 8389566549) (lf 8389566549))) (node (node (lf 12819095703) (lf 1135001675037114412) (lf 12819095703) (lf 12819095703)) (node (lf 8389140541) (lf 7527082324569524437036) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 1130504672680280102) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345000124) (lf 129753378816036) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10920940896786378440740) (lf 1135012667535654947) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 112713432342661) (lf 7527172397661583638574) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 1130537662727225452) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 130855037943876) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 1153051260133146692) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1144019869408149568) (lf 12416524455) (lf 12416524455)) (node (lf 117111747289221) (lf 7822338317239982850094) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 5239505895649074839560) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 3539285) (lf 1138699) (lf 1138699)) (node (lf 12953428137) (lf 7895981169550786134046) (lf 12953428137) (lf 12953428137)) (node (lf 112713566560397) (lf 7822320312737077985344) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 81373255860236) (lf 15906676941) (lf 15906676941))) (node (node (lf 3556941829) (lf 819744752982736926) (lf 3556941829) (lf 3556941829)) (node (lf 135801968418983) (lf 6641611585233067819048) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364932) (lf 16845438984) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576213) (lf 1153022669206519822) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1843359) (lf 819750793317302307) (lf 1843359) (lf 1843359)) (node (lf 8389107757) (lf 9371756731943835041836) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1044926383417786406) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529118) (lf 8781695104366632828964) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3457325) (lf 17181573200) (lf 1089541)) (node (lf 7181017131) (lf 1008918477656555596) (lf 7181017131) (lf 7181017131)) (node (lf 8486466154191170060422) (lf 7822239241346715402292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 1152999579059339272) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167489029) (lf 3539297) (lf 5167489029) (lf 5167489029)) (node (lf 31339638579237) (lf 7822230222052832739358) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436399631) (lf 9371909865326282195008) (lf 5436399631) (lf 5436399631)) (node (lf 8523735087) (lf 7305739392490930634764) (lf 8523735087) (lf 8523735087))) (node (node (lf 10256777044238822162438) (lf 1134996726899245086) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3825655849) (lf 7527091329569755938856) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164759) (lf 10403020812) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523800631) (lf 91269397528596) (lf 8523800631) (lf 8523800631))) (node (node (lf 88255274414891845003001860) (lf 864790095440904244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 7896107278036934131756) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 1130512371275055172) (lf 17114587351) (lf 17114587351)) (node (lf 17249050849) (lf 8560226090190170095654) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 17181802604) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 1144030862041055299) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147973) (lf 8265060178308352278580) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 7674674271766769500168) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3154370575) (lf 3285391) (lf 3154370575) (lf 3154370575)) (node (lf 134702859493557) (lf 9298023791147809767454) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223437) (lf 9298113888429124780108) (lf 6510223437) (lf 6510223437)) (node (lf 17248936145) (lf 8560226075896518934540) (lf 17248936145) (lf 17248936145))) (node (node (lf 118209782210711) (lf 918841537642201128) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 8265042157312772997160) (lf 499755) (lf 499755)) (node (lf 12765696389844770111562) (lf 1130531059349127182) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1112522164304265398) (lf 91269531746326) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 56628540203047) (lf 900819991971561526) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047702584) (lf 9298167914032467279916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876645) (lf 1130533262130511942) (lf 876645) (lf 876645)) (node (lf 3514795) (lf 8781541992974418231352) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3260743) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567594852390) (lf 6420223629252828135454) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 876619) (lf 9298023804341949300790) (lf 876619) (lf 876619)) (node (lf 9224444023324234301610) (lf 129751499767816) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435924489) (lf 3383707) (lf 5435924489) (lf 5435924489)) (node (lf 65424767508503) (lf 9371900839435329765406) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 9372081019704308629600) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 82472901722126) (lf 16577896691) (lf 16577896691))) (node (node (lf 156136825323532) (lf 864785697394393132) (lf 156136825323532) (lf 156136825323532)) (node (lf 1466539) (lf 7084333445201925619756) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 891802896575283236) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 1153012775078117412) (lf 2056435) (lf 2056435))) (node (node (lf 31338833174565) (lf 918841539252813888) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 7896026214343152943150) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 16846323828) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 1153052358839484472) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 1153035867104346182) (lf 1335429)) (node (lf 12416524453) (lf 918844286085726280) (lf 12416524453) (lf 12416524453)) (node (lf 8412634141899923931268) (lf 8265096203806836424750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 7305541231908302716936) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3359067) (lf 11476770955) (lf 11476770955)) (node (lf 105564794618024) (lf 6641611579735509680158) (lf 105564794618024) (lf 105564794618024)) (node (lf 130306960629957) (lf 9371846814931498893376) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906480301) (lf 6125057699778824273932) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408787) (lf 878307491057238046) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 7822203205952626606120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 1130534357481406472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461493) (lf 8560226076996030562318) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1335331) (lf 864786790463569966) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 7822239236948668891180) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 1130538757541249062) (lf 794719) (lf 794719)) (node (lf 141304358953199) (lf 7305739406784581795878) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 9003074071839315427408) (lf 1409392645)) (node (lf 11611234443) (lf 1135019269370642508) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 7527136372163099492404) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 90169080578056) (lf 15638257831) (lf 15638257831))) (node (node (lf 94567463469188) (lf 3309923) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325255864357) (lf 9371756724247253647390) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322848423588385046542) (lf 7822338331533634011208) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17114718439) (lf 8707691942095406694412) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429642899) (lf 1144001175226966046) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 9297978760649094119464) (lf 4362543145) (lf 4362543145)) (node (lf 999917328870719638) (lf 1130534357749841932) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975260727) (lf 108861583835156) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125906229469349) (lf 954870335466537012) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 7822338316140471222316) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 16845930564) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1157564759124213952) (lf 130853024677926) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 17181868148) (lf 1543577607)) (node (lf 11611234445) (lf 1135024766928781398) (lf 11611234445) (lf 11611234445)) (node (lf 128106595147913) (lf 9298113875234985246772) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241449) (lf 1153022668803866632) (lf 15638241449) (lf 15638241449))) (node (node (lf 3154370575) (lf 3424633) (lf 3154370575) (lf 3154370575)) (node (lf 134702859460757) (lf 7896107270340352737310) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101206733) (lf 9371909871923351961676) (lf 15101206733) (lf 15101206733)) (node (lf 15906709713) (lf 127552744914956) (lf 15906709713) (lf 15906709713))) (node (node (lf 1237129) (lf 1008898686447255592) (lf 1237129) (lf 1237129)) (node (lf 1007679) (lf 7896125290236420390952) (lf 1007679) (lf 1007679)) (node (lf 2056413) (lf 140754333843470) (lf 2056413) (lf 2056413)) (node (lf 7986913337) (lf 108861718052886) (lf 7986913337) (lf 7986913337))) (node (node (lf 88859811120685952352403462) (lf 1008906383028650038) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 175926223011896) (lf 7084360467899201519662) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925349) (lf 140754334302278) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 8781587028970692018232) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3375437) (lf 13355901063) (lf 13355901063)) (node (lf 11745452175) (lf 7527028273677414498334) (lf 11745452175) (lf 11745452175)) (node (lf 1053954476615417994) (lf 7822338321638029361206) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 1153049057083326472) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 149538950201352) (lf 3506559) (lf 149538950201352) (lf 149538950201352)) (node (lf 65425170161703) (lf 9298167906335885885470) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135043605) (lf 1130481580922486792) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 8560027918612425900046) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302559) (lf 954857689941966892) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 7895990184446622285868) (lf 2056363) (lf 2056363)) (node (lf 794717) (lf 1044925283906158628) (lf 794717) (lf 794717)) (node (lf 14020088513050138345532) (lf 9002839860469435924516) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57728185999399) (lf 954870336271843392) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412161093) (lf 7379562416274619760686) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 2097275) (lf 7315726437) (lf 7315726437)) (node (lf 3293463) (lf 108864805060676) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 134153707094086) (lf 1335431)) (node (lf 128105521160357) (lf 1008916280780783688) (lf 128105521160357) (lf 128105521160357)) (node (lf 5839069255) (lf 9298122879135705120814) (lf 5839069255) (lf 5839069255)) (node (lf 1892455) (lf 8707493781512778776584) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3539291) (lf 13624500363) (lf 13624500363)) (node (lf 7717969971) (lf 7822203200455068467230) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898132676) (lf 9298077853035035983936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298226494919463764140) (lf 8707601870102859120652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136283269) (lf 918823944785068062) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 6715425583125804515368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 698136016963354636) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041812513980596) (lf 127552879132686) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 417827) (lf 1008901984982138926) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 7379562415175108132908) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 12349300792) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099197104318) (lf 8707691956389057855526) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 1153055658985029712) (lf 4630683653)) (node (lf 15771984011) (lf 963886879429279828) (lf 15771984011) (lf 15771984011)) (node (lf 57729259986953) (lf 9298023803242437673012) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1153011673687425032) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891447050372) (lf 3309929) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 8264961087021922041886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 8265096218100487585864) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 1153022669072302092) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12282159239) (lf 783718705078321192) (lf 12282159239) (lf 12282159239)) (node (lf 12416639157) (lf 7822284270745919422504) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 140754333827084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 129752305074196) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6641602578041397330052) (lf 1008905279020490804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292319) (lf 9371864818334892130348) (lf 12819292319) (lf 12819292319)) (node (lf 193520556818512) (lf 1130537660042870852) (lf 193520556818512) (lf 193520556818512)) (node (lf 3219847) (lf 9003056034351061729318) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 2617368583) (lf 2617368583)) (node (lf 12684992653) (lf 1135030264486920288) (lf 12684992653) (lf 12684992653)) (node (lf 1044949476249747652) (lf 9371909858729212428340) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742795) (lf 7674737322161552801800) (lf 7315742795) (lf 7315742795))) (node (node (lf 86871016292486) (lf 3375485) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424759956) (lf 7822338308443889827870) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 8265105231896812109908) (lf 5839167571) (lf 5839167571)) (node (lf 1941713) (lf 135249326424076) (lf 1941713) (lf 1941713))) (node (node (lf 1515669) (lf 1135014319756378152) (lf 1515669) (lf 1515669)) (node (lf 1548467) (lf 8265096200508301541416) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 1130537656821645332) (lf 2056415) (lf 2056415)) (node (lf 1693418338862825528) (lf 130851950936086) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 100617059360903) (lf 1135014320695902262) (lf 100617059360903) (lf 100617059360903)) (node (lf 17248559289) (lf 7896017207143898185774) (lf 17248559289) (lf 17248559289)) (node (lf 1925351) (lf 1130531063778312272) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 130854232637496) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4899282953) (lf 3359055) (lf 4899282953) (lf 4899282953)) (node (lf 16040452239) (lf 9371702681051725103134) (lf 16040452239) (lf 16040452239)) (node (lf 44535388872717) (lf 8265096208204882935862) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944442740780) (lf 1153056753664835592) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 3422740499) (lf 774708756708950046) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 6715389554328785485864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726246480931749908) (lf 747682759421771784) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329415253) (lf 91268994875406) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1288081174635470862) (lf 1008900885470511148) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362575925) (lf 6715425585324827770924) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 1130537657895387172) (lf 8389369933) (lf 8389369933)) (node (lf 139104664527037) (lf 108862657576996) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727112224777) (lf 1008911880586788928) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 8265006131814288850990) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 1130537662458789992) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 1153035866970128452) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597579) (lf 3162411) (lf 129756331606096) (lf 1597579)) (node (lf 15637749897) (lf 954875276826345507) (lf 15637749897) (lf 15637749897)) (node (lf 127008023044231) (lf 9372080992216517935150) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986864231) (lf 6789041405042750504968) (lf 7986864231) (lf 7986864231))) (node (node (lf 3020005387) (lf 3440993) (lf 3020005387) (lf 3020005387)) (node (lf 12282388627) (lf 9371729702649489375262) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 9298113881832055013440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960495) (lf 7674593209172499939340) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832447049751) (lf 954849988058832926) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813353) (lf 7822230227550390878248) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104422856248672278) (lf 1130511268005314572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041811574325428) (lf 135249460641806) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1466531) (lf 1135014320159031342) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 8265006130714777223212) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 1130534360702631992) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002305) (lf 1153022670817132582) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 135255500439656) (lf 13221568645)) (node (lf 59926403964965) (lf 1008922877850550356) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 7896107282434980642868) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841))) (node (node (lf 122891) (lf 3260781) (lf 122891) (lf 122891)) (node (lf 134702591025331) (lf 7527136360068471586846) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223433) (lf 9298167929425630068808) (lf 6510223433) (lf 6510223433)) (node (lf 1958125) (lf 7674737324360576057356) (lf 1958125) (lf 1958125))) (node (node (lf 118208171532435) (lf 864783498371137576) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622761) (lf 9371810772940340330536) (lf 12416622761) (lf 12416622761)) (node (lf 1007709) (lf 1130512367651176462) (lf 1007709) (lf 1007709)) (node (lf 135805189939383) (lf 17181081620) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8412526040113556504708) (lf 1144013272338382900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 9371900847131911159852) (lf 17114325151) (lf 17114325151)) (node (lf 15101305041) (lf 1130517868967493702) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 1153029269094957112) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 1144052854756982908) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747592) (lf 7379562420672666271798) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726091) (lf 8707800026287440527368) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206178758790) (lf 3473789) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1499191) (lf 9371864810638310735902) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 9372081013107238862932) (lf 16309199059) (lf 16309199059)) (node (lf 2105553) (lf 9003074034455920082956) (lf 2105553) (lf 2105553))) (node (node (lf 1302683) (lf 878297596391964716) (lf 1302683) (lf 1302683)) (node (lf 1564851) (lf 9298167911833444024360) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 16845553686) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 6789149506826970382372) (lf 1024123) (lf 1024123))) (node (node (lf 8486285992611741450374) (lf 900825489529700416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 7084369475098456277038) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 16846225512) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 8707908139066776682552) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11342520453) (lf 3342675) (lf 11342520453) (lf 11342520453)) (node (lf 1433773) (lf 7084324430306089467934) (lf 1433773) (lf 1433773)) (node (lf 100344827939109294114947084) (lf 9298122883533751631926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 7674485122781442850828) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 783713201077731358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 7822194198753371848744) (lf 105015777091751) (lf 105015777091751)) (node (lf 134705007206597) (lf 1130512367248523272) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566517) (lf 7231952417295469838350) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819095695) (lf 1135014320024813612) (lf 12819095695) (lf 12819095695)) (node (lf 4094074925) (lf 7822230229749414133804) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 1130511269750145062) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513899808129212) (lf 130852890460196) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10920940896786378440712) (lf 1135012670153392192) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 125908377215173) (lf 7896107279136445759534) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1130537662861443182) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 134153572876356) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p35773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdca8dec1930c4a0bc40e651bb8326189c0e651b980920572127c257049e0dca8dbc899103146d62aa84968e9718c43a585358bbe1ae2299c5330aa614d287fc07121fd46ce26e8530a3631b9c30785eaa35f46bc093508f87ca423a8d4c2f1235146be8d188668fa722dc03c831791321f4a18ac31506be0c5a8d6c6030ca5453e0c8914ea3571c5414e8718a353064c30e8059039910861f38420a34f064c07982e3039a049c8d2c8172347231c3f642dd80d6109216cc2dd06ae0b628d0d06d02e9437603890dca33f04d42d48530a33b467461b838716f146761be837706f22e128cdc54f0a920ee43ca51998332010c0db5197873a164c89b471f8192032c53347198e3e174438c519586ba0d543ce879691bf1d7c2bb80a5227a19bc12488df104f232c41351938dfe1c0464f51918c2606fa27dc4fb0ac9463e04680aea31b1b9c38b518b8dce183c38b430186020bf41b94ec9814a3b228c4c3b5061d461e2f38024a30346047815185a2fe40728c1c1a51d55460678b87531e39421613487612109069676a87531d9d00c60c88031048606928bfd0230ea63f2a8bec08d01a945ee04680b28e931d943b187ae8e8b1d142ec874883c718e40f1517981b208bc046825ca2ef0f942be857f082520fe468883ea2eb18c43c78742a2e71d0c3a0830d0a5d45c604680b0a2df137c378516d811a035a8b5c19d045e00928b4c2e50399459e00b85eaa2cb41343a98fdaa2c70f7c02e8418a2c30a641b9515f8e9e3f528aec19b0c6a17aa405c35b0ac91f3e40588d50f9d456e06e88b291cb239447388809b4310fc2198cfe9aaf36841568d56a2b313c446e888591a222128abc5eb0ece1bac2b248d987360f1a3e0c8d90f8222742d9515586f60f22467c8dd0eb21f0e3e188ce87e70f741f9486391a6218a8a9c19103491ba63b386e8a2a30f742f8843907e51ba63748564a29f0ab42f98035034d4536388877ca29711942b5847ca29304d42d48182817316ac1df8796816b02d400580b8a26f44dc2d951478b060fe424c51458eca169c39e8794a2870e9c8a0c0cf02ed44661cd9118a27f1c3438385eaa27b0e1c337876ea2770df42b6858d227316d489bc3cb226b228c45288548f4b168c3b287a522670ecc3cb50d78a3e435c400477f8b0e1dfa898c7630efa1dfc37386090bd508560cc803d0c220b2c10a81bc8f6f012420647b5800e1edc3da442980de10a2897c5b50f1a44b6835889a88530f9c2958637085144ae1de8798a253181420551278be60692892c3b90f25448e18985310532137408c44ff89f213fc2b251218b5a0632105c19b0c5e082c0ef511f84060944147511d8b06127288dc7cb02e544661be83caa22f3f2c80e875120491e663b287989087231c421511587ca06640258024a2270a140c6511189ba1592887c2c3059a0dca886c60b091e104a3f1c8d50fc5231646988c49a93352c6a48564a217184c025840e90c32264430510991aa202a3f3c6e70e8d112e22587bf8c5a4412138c7bf0fcd02660b1809884db09c41368372a20f025406b442387ce108a882c3e7084943fe1f390fea1f315ec2b78bc68ffb43e43fe5103895e420e3e288028f971f2c3fe487ba10621ea880c76503c618d431c8798a1ff18ec21250fd8c72078287dc19b03c521de43b90f991ce226a87bc10f0226009287ac5830a1143ce2c7856f095e1f2c43b50f187ce10a2877c3e70c7610a2876c19b0c76078a875c79b0f4632a2874c68b21a9439e3d0879b19a1233647388768fcb231c3f248bd919a22f2872c6e70e2920e6345868f178d1f263e48838a1c71604870c39121bf1d8c3bf485d91aa217286ec63b03c122264738888a1b742ac44e47c58f8a21ea412c8db10491f2e3e5889b0b69436683e889c911b229444650d78f86222a86ac587093d434e41b88d10fe9434644e87f38f821fcc0b447938eca1e4a867c85d11aa22d2866c15f02c6035a834c6fb0dea19cc2e590691171432e37f83830ed9432641b88d111b9431e2e68742a18b1fe447050c3822e101c28850c1a0d6235a859c381216542fe18c90bd86ce09ea85dc19d033e0dca409c81311a6216a85cc46b0ac942de3b183930d2a1e02848c75f212142d602f80850016035a859c75f0af61bfc3b650b18732424a857c7c50fb603b2856c84f2157236c3f9481fa12a0f1a3eec85501da1f1e3e387dc8f671ecc40f822aa1530df41bc8baa906b236c41a50a787d20fac2b250a589ae13d2851c4d70a3d428605681b104b9427e08086f30a15427614c822ca137032484cc59d20f108b6116838f06e5425e2bd8168a12b41f44274be187360e645f0509385260bda848c57b0ed9423e3078410a11b202406ec8d31025036e06d801301b9422e42683c6a11323c4843c3c710af1f2442b48338f9220ca454c7b31152172a842d0810f19420e46588eca10323b4417c8cb105d20ae473882aa0ff1374285507d91b6236283dc05f01ad41e61ce9077879641d60bb9073909a41c647387fca0df05dc836c8ef100b2294402506b91ce2392834c8d31151419e1e5906591ca239c4265063873641861bd83cb014221540b587f98f8e1fe282fc0a102d64176076905b8fe6236c3ec43cf8b1e16d21e6c3cf06860f3282cc56f06f605a282bc593073a05d22dcc469092d16de2dc85390b6d) (ReplayFast.packedGroup 6 0x385e054866f1c2e3a5c0f98eaea54b1f1425752a38c0e06e2950c1b9036e173400481dea53f01bc211529d8fb6200a94dc607253300f40dd52978c4e072a8f5c71b0e2a0a648f550fb80d243ea94ac7b9105a09a2949c06b23ed443e0058093221e06f2861c06921854a463f6882304914a3e02181baa51b21341e552798c2649e210bc047042d4a2e309804b249d4a260ef909d03c14a1e023861105a206f2942c04508194a0e309804b08254a0642783c8a4ff00ac03c527d8bbe173c38d527b841e0b2c0de5279809610428e3c273238d128613184a0a36301248d848cb808a232a93bc873108d49963029264842f085c3039275859206f2937c2af24dd49ce03787bea4e317fc1f9526f8bfa069a936c11505ad49ae2348666a4d30a6418952678c5a111c8d65265888e103a931c63b03bd49861268372a4bf0fcc8678646a4bb18440de525b85320ed418952598a9214c292bc5cd2209495608a907ea4a704bc07f52518c0e06ea927c1e103be06f484e81baa49b184c0de524b8c2606ea924c253037510960328424a48f22d43235245807a06da921c065089e0212250c61d03e2072a24dc49b0a9a128287dc2790c6a43ea861c27921854906012813d01a948fe1db831289cf139c37680fea47b0f6c0c6523b8ff605aa91cc5b30faa227291bc29905a548d631c81dea4670a848b75231846a17aa917c5050825023e0478238a45b18ac3f3515188ea4542915c3b906e548a62c08778a44f182c20952258c6643c28eec05923b9488e41087f0a44315f4284521f8afe125a880c033220148761aa8318a43700fc90cc605081d485e3158652a42b18ac8f352138b064846284920f8ab61262865c20900c6432a906c8070a8d481e04487b4a3631414847517380ca108a8afc7470e820edc8a6c5ab0305452e23580989acf359c6b48564a17f0ed485f513d8f7620621fad1270be200dc45a885d07e9449e2f88646a20311dc8a850eb8c16103a865c275218718d40ef50b18fca001a82fc63b084d239e2b785b291bf18e48b948db870a417a469c38711bd23460cd910091970f9490348b180d24802457c3e5236122b63a6915e914b064489348a38ebe44f244cc7632299225e25d914a912b1e8487548938b06430a3b8c75f0ee106a60c881a8834f06440d343f187ba0fc21fbc3dd07ed224618e90b0839f064c0e7441987be10620e5c193039507260c981c88f131d843c4478b8ec21e2a3c3c7610f0d21663af90ca8edb1d7c3b6476f8ebe1dba3c6c7610f19201e42c88068ff721643fd47df90b21f7a425c8a5114508ae425822a8f7b212c3de47bb91321eea434c89910d11fbe44c87ee90e7232c439486d919621b240ec8cb10391f6e46587da906f234441b47d591b61f523dcc8db0f7121c646d88709043239c410408b91ce022a41dc8e710751ec646987b08b9722c42e5488f915e172a43fc8ad0b95151e44b85469093224c2a34847912a151a410c88f0a8d1f56448854689b721fc26d435390920d4a3dcc84706a508ae410822a81171f5404540078f72001a3d8c7b1000d1eee3dd80068f7b1ef4003520b8c6610828ddc05d23750b761f382dca32306648c8516f8ece45ba018c5f9006146562d19194a293057c8a4477f8ec61dfa904c59d2285453e0fa914e8f6f0f943db51338eca44ca886c3e5221944a61f2912881ff058407f46f18ece1bc211cc19d04711e463b287908f2b1d943ca47978eca1e5a0efc19b03bd07760cd81dc88df0fa423741bf833206fa0dec199037906e60cc81b8837706640dd41db8336076a206c3e50819104e1f284128ccf1da4333477d8ec61df23bdc7630ef51de63b18778884f0f9c21342a3833e0a8a274c3eb09d106de0cc81b68307057c0c147818ec61e02848c3892121103e1f2840e88170f94205430d80da0c32897c637225d45161dc914481731d9405c50ed80e243b2885c3e5221542de2c390b6a40f12342075205804a176c0ef520382560092900c209010947fe031819b041209cc0ef51fd889244128fdc637220947e60329104a3ef18cc88251d58c16475284ec3b52139206e425881aa3bb07bc8ee51f588d612728e8c00b01b1456e31891d0a1fb456c323430d83360c3487e51f383360c0c31c81dca38b066c8e251f1913a220e46d8882a3df05bc0c64501a15a0f1207cc0f90ac913ee28084faa3db064c13181ca87eb0f741fa41cd832607328eec1930c3a47728f5c39106e547463c7874083c701b40cd830d03c5470e30491c29117146c2a3888b11a2224a8e2c639238943be03890eea34f14a48e8512f87ce01bc295842691ab01648d348c78b06142a45dc591225d211646a88ba8fdb239c42283528fa31fb446387d0a3d30e3c16d51e78dce1d028f2c2b109de042a86ec39105a5189602c8625234d10961f3862d089e1092288c19b21b91436286854b0a2110461f28410a3c7156c2aa852ca3c317443a051df824e216c3f4c8d30fd1477617181cca3ab0f9402291d4a3b7195433951d98a261d128ebc0f3024d46de8db8868a3ab124c20751d3809e01e2248c491090e15928e8c5230ac9473e02080b0a39b0c1c18583729157235445585ca83c3066c0f051cb8c5a111c8e4c6050ca5471e04680d8a2d3064c028862522d1471618181e0a3871b9c3b98714a38342ac3ff51bf846a)) (q (ReplayFast.packedGroup 6 0xee43ca53e78afe133c2e253e586f20f129f1c57526a94ea62bc93a8a7c316442d94d298f4644ca473c58d11cd349e6948d270ac9435e86b8174a7bf0c8c1e650b182ee4a740774089811200bc85853dd8b664f6e896878aa7b316ac1df8794a7af04cc1db830ea7ab0df496153d18af605aa9e6c3bf07660ef45f78abd27a2322c90487ff21564f542b3857f0b024f329eac3b3077e2af41de8bef2412200c3ed93d11916168c3d093d5018e171425b80eca7ab0ecc9e88c8b0f42168c2e283b3099e4f4e0518c84a7a30efc1d99120a79f1a543bf53cd991a32141c493a9814605aa945c3bd0d661e4a8a6c59d0f2a1e441cb8699210605da1a9c3bf22990b861cc8225078a0d4c1708264a403018c900448f807a08449e342fb890a123c2b242f985f60d2c17c522f8b3a440c0b95167809248ba8a9c0630c724a2a87ec2b3034d366e00491048373083c0dc4d8387f211820e5d0fd039535ee06489129adf37046d6842d1ba135ae0a785309ac700e42ff91529a8b00648b34d138ab20d8c3ce87969a131cf429b425b8086096a06fcde10da2037a67dc04b278d037e6f093a901be34146ee81f11b05037e6f08cfb03ca4f1c02193a901be34146a280e11a4d33ee67d93a90daa344a67dcddd03ee35aa679ccf31ade358a679ccfb19e6342267bcd7b1a1233dc0f78cfa9b0f1cf418c4d7b9b0e35ea6b1cd9b03ee358a6b7c1f91add35ee6cd81f11af5361e0fc81ed1b0d33ce0fa81f919e535be68481f31add096e306825b03754ea636893a91bb94f2e22b8084a75307949e58d6b03ea4ea29e5c03d278d4f2634780aea78f0954993527b8c2249ea9e2c03b01094f0e0b08163033601c401253c184ee036a9dfc045092d4ef6035845e81bf09cc06f53bba4f606f49dcc2c90a154ede2cf8176a5f317bc0f8864681bf058c0af806901bd498e36b86d50ab215440af85c5031935062bd83890edd345e03892629a0315ec3b74ced8af64be2674cced19d203840718d0099d333a40728d2299db33b468b80e71a814ed60af818ca7671fec471876ea7630dec1ce908ba41241c484550b1a162042a9d7c62711a94eb60658a98a757175401253a982b6365a9d3c16102c60f9401f8024a74b04ec0ae53a38bbe1a5a9d0c05308314e7e1f283e708b9461e0b081630bca461a9cec1f300f14e6e1728b16a733028c5d253578b264d5a9cbc04f23ad4e561ce83c8913316141c88898a72718ec038928a83730b2c0dc5391815205aa9c7c115067e05729c6c67b0d0e17aa9c5c60b0c12141a179c39905e64e261e4883f907e21429c3c769270b198c2b24145899a0ff4230413f827e05140125383899a1a2c2c384dd07f24d7428385b9227d4e0626e8508a6ff0f941f48496a6fb15ac989537b8d0a19e42f553798e121c3c2f553778b224ad489685b2a10b08940659084a6eb17642e6871aa6e7118422c862d21e142161d486a721094dc62b79354a56b0e9495a536f8ade4d549b6d0db0b654dae261858f26d315bc9b3d35526cb436c2da53638192130c0bb87fd0b6d4d862db80ed0fbf1f7c453535f80ee03c29aec64926b7106c22b53598ab61554298535782ee092e3fe85b2848f092c1a38246a6ab0e14050816aa6a716442c98ac89fe73fcc72e84312015228e2b592d711454d463458496a69f135c410534d83a20c529a5c7a126931acc9a3532f8e7a4cba611c32b064a308a9a3c3bd0f2d4d1683e92bea6871a9c1345341878e4cfe832878a82f30a4c06481788f5716043d5533d9056099299dc63903b94ce611288d281ff139407f5337871a437a99ac54b0a614cce03481daa663070c133532f82760c4a996c3ab0b3e1e32995c5a722654ca61bf81a3065a0aea993c60d037520ce134883309614b7e08092de8f571eac86f53258dd613a2467c8cf21214c869908268a64718340dc5321900a20c298fc1c304c90ade1a882b6a63b20a43fc816ca63720ac13453198ad216ba95ac59125694c5e2bb88a2a62b215c43a50c98e0a4322989c46508fd4c46390831883af075c8c4488f8f76223a987c6890cfa17aa972c59725c94c363799090a6170e7c3c5530986522362983c8e3257d4c161c187050ed9239626b872509ea23943c552b18b320eac39292b1257d4b9e1c992e6a6070fb4283530185320b5a97fc5550939221e30584108f930ae43e48886a5fb1c8408d8314a5f7167c95b52f9878e42543b752f78a164bd62ad849ca1930e0c864876c82f30e8c2cc811f0e5a05e417b8801907e2002973c58125cd4bce307840ea5e318d40ee52efa0d61e32976c4e101fd4bae44387c905754ba63fd8886a5cf1e9c96c52e58e4a1e2a971c1ab05a94b8626e852ea5bf1bcc16b52dd83860bd261ec6fd0dfe30f296dc82f10814b6634690dea5af238496ac84b0b5d420e84184b0a5a70eac837878aa5a318dc21052cf8d4e1e32864d0c905714b3647492cba0fa2162964c78d10f612c2963c54109e14b1626e8506a58715cc37e876ca583166c95b52bf8dfa4242860d0c10ed94af63ac88eb8f8623aa95dc88509e1148620b8520a5731cc43c552b7874a4ad6393878aa55f4abc23e52b3821205b2958d0c10f1520ce419887ca55f21cc3fb488d911a23ba956c63723f14aae390878aa55318440dc52a788de1592757c047036d3a5e08d87210625) (q (ReplayFast.packedGroup 6 0x535ca688bb30d0e0fec266849b0506026c581832f28c60f32a6bc37d29ae23843fc93a8a9af15dc14c837d27aa1db45dd86f327ae04540e882d924961432a13d42715115356359946aa89315dc3379448a9a7032446d54d1877a1d944bb897b176652fc9c694c92855533e1cd839d1535524e03e9493296d23460f188d1299b01a41a954cba0e2482287dd0fb11a201b40c15425844a509284cc0c72131504e1349413105953261b3835906da48c2a63c0d100495316a0987fea9870a7437854c187320f2aa5fc97712f617aaa5ec76f297750b447154b985360092a5bc5ab0262060aa5ac5ab0296060a895d43927d63c3c89594aea967160c1fc941f0a0d4c8690483a7264105c613282e902e14ece1c3857b2766503aa58c873262552be5cf8387272232542bd940f0ff6238c3b692c30de6507464e5405a0e205da9c8c3870aee19bc3b788e10ff24e42895d405225552b604a808d093152ae37982daa87b1ceca1e54a9a1e2117a3e3c7c710a944ae9f594391e1e44aca52c33f051d528e234846b047144ae18d94a50dbe0f3442790ab066e528ca4d858307f20454a0f85088dd71d9489585650c6e1bac2918746a94f08cc13d54a58d660df418d9347017215242aa8337293e0f1442790ab29461334a1d849ca9470c6ca3b5231a17648c41b954a181922adaa4fc39d07322adaa4ec04324a1526ea079494a933032c5f4548d87365232a4bc37d17222ecc1cc9434a92b0df45c88bbb0732207c9ea5427873a509aa49c06b08b9471603491c4a92301a40f0548fa87e2c0aa3cd0ad079951de1be83cd109e42aca18940f176551d658188d316a13c3ea3c94750d1e325435f82550dae1b54368827f051202e459d8ac517ee031c1d380db097a167478790b103ee3de2a3ad47928ee063405c86db28e951de13f8bf701960a2459d869928ee2b141d39209100620bc13581c3066e3192a3bc6cb0d8a09fca3b5479a8f21afc36a946aa91b0e645f4548b9a8a17ac00f80d8a91305441a95487853a0dcaa42c3e507ce115aa41c3ff0e261852a40d3a9198951fe2e885cd0e8d51eea0082daa8f351e4144827f063651ec36d86490dba02e406d946f079a3c54426815b20e20cdc713947d03ba039c77e8e8303d2094c778480d917a2032a3ecb11241229caa3dd479031a51d613f838f0eca057c2d583bf0172498436f9474a8f309fc36286cb031a51de1c7876502be16ac1df926128eb0544a39d3bd030551c61b990bb046217aaa37c0cb01922a6aa36d3a916a151ae05c818ca8d3032c4cd5467845e0362a31c84f215649c29ded17928c64ef2a32c465019612f42ca84b0a8c7017c8bc5261871e0af49305461808a104aa2fc6eb0bd5517602f8352a8b7018c0ed54058cd25012a2cc35104cd515e1fc8496a8ab024c11c5453819216740bb5451857a0dcaa27c699289b16ac1df87988d6f1adc2f5543998b230d4a1c944d1706513c5ec9415a82a4462a27cc35289e238c42b83cd065e0a0c590544f8cd230d41be8d00a89b19a41be868f188e15dc3b788e310ae09fc88c8bd8a87b1cd42f5543998b230d41be944d17b24464427907d25863134855943d186a0df4a1c944d84fe2e0c1418b2128970cbca1f5449814a4c4e25e9312a88f02940765445846249aaa02c31b06fa50141e654438732207aa20d09102021bcc286543fa82a0f32a1ecc47099a0fe424d943b813649c2a1ccbd928664462a1bc59902ed50d61e49433909e50c685593a8a85f032483c542b8d6a49aaa13c0c902ed508e34c80b8a7d732ac6738c5b06fa4faca11942b109e509a469c37d262e234c471834d285b215c1e5542399560df4a11884f285742ac83e941b0b064afc66e5429876e0dcaa01c2310ccd1ac612e82230d614fae6738cab27d6500c4279423284d500e3348cab06fa500aa11c31b07994fae655837d28464faca13524980864922a13c37d079a44641e5832f064a30741ce8b6119060744578829927ad50960658268a84732ac1be831b079a4fae42790ab20fa4b0c66e909127521bcc66984cd07f24faaa10c11f0b3205d2a0fc55b092d50761fc81150a19506e9d48cd2a8330e64a0bc3cb282b213ca09d0ab281d50465e4940f8af64d52a06c1330625502e1fd8614a8130fe428654078af643149aa5405909e500e83e8d00a8030d9c12e53ff858209729fec101212d4fee0d08246a7f309a49fbc82b10994d8e14c923e8d63032c13246ad8d5a1ac42f5510f82c6443a45dc7611175202e2c3880aa2a708148a952f98c3a4be287ec58f26c5428e2c690a28bfb17f487e532f87724cba9bec4bb26f942162cd9084a5a7167c96952e3871e4b8a250c0510941136e1f184da8457065411547b3832a1eca9f8c38527214f462cf93f0a5730e9495c527187124f428e3c069238d06e630881b8807300e4938529780ba4a5a982c573260945968b2874d0ea23f628b3c60f22cd4f0e1f393c2a497012c92547ab871a1eaa94dc2192535486e229921aa0bf01c482f519180964642405c7630916120c40590dea7eb0eac838906b0b3e4fc40ba8721023614c215bc2b704894e462bc9390a7e715e41e490ad27214fc61d5878aa5bf0e242bd90ab20fa05a496f9090a7df0e4408a871105ad4fb60e89188a573165c95c53eb892e126c2ad809b0a1e04040b253e98b46) (ReplayFast.packedGroup 6 0x17c042541799762d6c1919416a96f320c6608b610646070ca0bc07703f53f9e1c786fb0ed60a941608289223252341be876b0f5e537478393331f3e3f9c13094f69fcf213c83e884d20d61e347f387890a721b143b6874d1fc54a361be950b07951bee37d876b054a1e0c1608699251a505c0c6829927ae04cc0e083530176543ca5ac39b04d64fdc88c5417a91a4a341be94b50196505c5b854b5a51a1dac15287830582543c37d948d251a1a64834c37d22322134427882b215641f4a18826b04d254040c981c7044a08a44bc857b212241a43b7528d871e4a3414c9406a51b0634a4686fb296a4a345f4857b06fa0c941e4822b909e08aca6254b5877e1d940af86fb0b5602eca348183229252d4a5b812b29ea0e3c1b982d3036245aa946c3bf0eca057ca4686af0d561a641be928d22920f2ca41c38f21762134427882b215609a41118373053a522ca1d9482a51b52341be928d077e0e3c3b2815f291a1a644158269044653d41b9550993a63f3c4a954f5853a1abc3a394cf8d924f6237dc76b054a1e0c16086fb29ea0a649979511299e0df41e5884f2a1242aca825509909a213c83890ab2a11544614c944d27ae04cc39d87350382066c1a994cd017606bca87cb71180254362bd94e38982236a0d7c37d0736457488c884d109e15ec41590ab20fa4b7ca18826502d21db43b7835917660404379866924d60b640d794e2a9eb53d437d550ba5be213aa4dc177098242be85788028df71dac152878305821beca4d818caa13541ca1b940f1781541ea078a88a93752341be83cb109e42aca4d80cb2a09526ea46837d0796213c855949b2a015416a078b70aa03503c5c8549ba91a0df405c83cb10a61f6c42790ab289a0c94a4d81152a01540e09592ecaa0353f426080ef00ea5404897815caa031b7c36d8fc11f9b10dc7e654ff8982105c25754fda81e2ea2a7dc4c1216153c61e2907302e93f3e41d882b03860c8ca784d0194e650dc5ad46fb8ed60a943c182c10df60632461c0770c8a080237dd44d01721c84a46837d0796213c83e86fb019608ac68046fba91a0df41e5884f20fa3404a46837d0796214c3ed822b1f9e53e2115c84f20fa42ac1c7823b212249c49d494f70df6027432c822b118619caa7ccc6b098203bc03b828916593f3e1be83cb109a53e47e7828929b93f3e1a8883b298e4b7414486df168e13047e754f986fa0f2c1c794f7909e21343af92df05221fb2a63c35104c20bd2a62d07d0edd52be0b0829b045950e62bd83891f2205a2895c0d3298d3e3e0d8811105b119b606383a70b3219b234fc2c11f1e52bca1c466da98a05da251c1a105a5022e06583a1044a0e1c3af857b0142236ca0787f10fee20ac3f687db104e09941348295052e03a412482450c46071434f84a30cda00ac045888e9f1f44aca1c93eb1f1e09fca7a5437818e0e9ca1b54cda7ae04cca6681dea9eb0a641c79407831a3e661dc876502be4f5c099837306a608bc03480d89f1f0b0489594391f1e4faa7cbd3a91f2343148484f8f831a09fc1df85ab18ca0a2459d832713f227d45fb81c309d243ec3648f9e89d3032c1df85ab071e08ec3b280b9289a23447798f990daa1b7c36d86a50d3e3e5c7c88f950bde12f425286731f1e22e403588a922f2036437a81b3221e3e6a160d12b28724faca0384e905820632a77c8270fed53b634786e0a92b02ec1a942c1858252341be83cb109e42aca07949485830a24a7786c90daa1b6c36f82c129bb0cbca6e42c1a89a1c84a46837d0796213c83e90ab109a20ec1c782c129d653b431b845707f24b7c14894f325ba4f5463b54f3a7aa2d5aa76d44d077e057c3b2838f21764b7c1b3829d24d653b2a78d2dd06a20992a75d3d52122303c379941c85830efc2d5944d11a251b41608637292652a40e18f991f2212947c754a9a75231c2a49d3a918150b06a2683bf02be1d941c790bb0b5652a41a994930e8e53ac1188667277a0dcc2ad846d058214bc06c806502b952a609a8131029e52a2a77c3bf02be1d941c790bb01724f6435586af0d8a1afc36594ed053a1b9c1b9824d05a953b63a3914929d70e3ca4581b3277953a63a3948b2291539e0049178a9270e3c1df815f0eca0a74373837305ae0b5411781152506524c06c54e58106117aa71d4bf0bd608944cd54e18daa0972a6fc4bd01d9520e1c7868903660972274c4e903194cf696f87fea2bb0e6c88c8225267a2132274c29927ae0ee409983130e760d4c03481df05121cd40cd85ab02be4cbc06c90f10036007c0498095011a13a48ae88d3290613349c6849b24d6537aa41c57b20c6302a8aec37d16e24464427907d28624f545d98bbb099a451a274c6510eca1aac8ae81af0d7e1b2ca41845709d20fec2c48564a9bf0feca1e54a18e2a0b5aa0cc0d906a5504e1129412a80f501ca0c9438a92f2adc2ce8ab7294205daa0cc37d04fe5254a0c940f2156213c14183cd065e2cb2a4ac37d17220e6419283cb292e5254427941d20fa4c32a6ec32516593f1e2148fc6a80f4fac89594072871536e1ce9416a9a342b41e554758b06515aa03d407031941de064859d20ed512e838928ca80f5344a0394d104fe0a649ea93d703a251d4986941d28962d5aa6cc32f28f151de42783cca8eb51dc1979474a9af0fe424d54d18d66513439a873b04fe)))) (q (q (ReplayFast.packedGroup 6 0xf24426884f10a641c485587db275209fc9fe879b21ce2f1c05093e326aa059466d856702023f1ca41d45315dd3f1e3cd86b302be16ac7e380750dd632fc03b828316bd1bae35983f9099a43d422c855b0dd53f1ea2680f101d202ec25484a71f8e0d4aa34c11105a5203e4078ce7284b0e4444c93f72835203e0c6915501721a64407839111324fdc42790ab28370deca4093a927c62eca9fbc68b0efd203e5e3880f27ee4f927e7d41b06f6140245fc765071e52340af83bf01724f6485d86ab0d5e1c8445f868d0ef61c2438794e8917f306c1bd80cb078a21347e7828916bd0bcea4681af05e6320464183910f360dec44c83cb18ee213c2ba90ab26aa52a49e78b9085e752340d7832505e60f34426884f105642ac41287e5276a063445f93fd26630dec9d448bf9b4a02e41df86990d561abc35f880f07221dfc3bd90bb016a4de475b80a31455203e60d9425178d1f9641582a506f64ea49fe879b18362f1c112906327c60284122853f02ca09242fc87ed006a0a5408587e5117e203c33881a70caa4cc29fecce71792334c1c8868b27c6161c66e87110f010bce19281af05e64ed40c6838f079a2134427828921564ff4a0dcce70d1a1dfc1bd941aa7fb3694a4683bf0b5602e49ec90bb0d561abc87d86bf0e423e7c9f5877b26f2266ca349508a7d72d7c0e18c1a85e706bc0c68289064a0f34426882b291a4f7c6738b61183a070c06582651f9e0d44390872d19c60dec5b08c1d03861a3442790ab2752334c85b85870e220bcc66e811b0aea05ac04d86df26b212729efc82b0f362d7c60d81c3019609ac7e786990e425132967c39f24c30f24426906b25810ba65f482c18b364b3a0d7c1af05821dac3c187af05d20c6c1be839f0792213c855884d20d60cdc13f951085d30c6c19b833f05d20df41cf83c910a61f6c42790ab109a41ac930948327d64ff49ef9500a9074b04a4c53dfa0d649841be93eb27fa53e2930d2c116590ba619f831b06fa0e7c1e4884f215641f49308337261a0ba49ef94a92926032c9fe53df867e0c6c1be839f0792213c855907d24c2213419b930d05d21334a75940924e24f7c07080e302b6398a9fec1c30d4e52d29efc39f27aa31dc7f3c7271f9d0ba61be946d281253ca160c76b054a0b040d78337067e3f9c9ef831b079a213c855948f29b2543417480bb29114986855837d27f93f9e13f876b054a0b040d78337067e0df47f3926103193f9ea468c1d1982320c3d78fe716c14986a4180b902ae4982a41c3bf0eca057c1be831b066e523419f83c50d321aac357815106a602eca4193eaa4c30efc0af833724c14faea468b1117d24fac60052618eca0e3c1be831b291a0f1442790ab2a1e41f4930930d05b5543e1c78367057a50eca7054fd873a514a834d069172153ee09c841d0a6552e65818ba9151201dc06494faa84f21349afd07128a54576260935e9d2f2a242ce942685d3527c1be950129fa541c064950e835f0ba40d7837d29720e7ca89829907960ed4426884f20e241ac855915d2a0e167c9e88e9702e94576426906b076a04cc8ae55178a96156c24f551587764522a89d4b905d20e7c1be83cb109e42ac426906b2a234b04a80550fa9ea4fae26093eaaa07045414d9502a97306bc14194b8a9ef0914a6dc1a105b153661be8c6b29fa0e64a6854b98ed60a9416082e9035e52e4a6c8cc116c250445e480770fee02843ed84c101e15366a8794db29ee5364a6d950701925432a6dc37d1606536c539550f82660d4c05d94f529ee543603b84c101de1f6c429950b865e0f32a7bd4d929f953d6581950d168d52e6a5c93df96c2320ca0890ad27bd52e60c6837d255653741e6948f109e42aca7e950109821b7ca5c54ed829e0d4aa5cc07707320c8c9f58e47017652de0a783530319505e0cf94b8a5571acc05c515d8626166c9554f8f8ede431493846fb8a924bfa174c27f035d08ae9da909c835f1bec174822b06fa3e3c1cf83cb109e42aca82839f06fa0f2c42690711e96213c855950706fa0e7c1e5884d20d60a641db93d7026607040cd83130e4218e43c587890b16165c34c8183017601a48ae81df17821cdc0d74f8f983a446442790ab282108ae37d837d1f1e30741cf822a9f1f3e3c174528d8ed208c41b94f8f87360e3c14c928c82e341c441581710fd90ba67c7948d06fa0f2c42790ab05d254128a0d46f276d41a697d8a8885d352347c7837d0796213c855884d20e21beca0882e92a0e3d2e2cf914085d3032c7c786fb291a0df41e5884f21565044a80884d107620ac3b5875f0f5e0c9483487271e0e531c0bd87ed04ca0ba47a553eb864601dc1e287c78f8e03ba7f3c0cb0646070c03b83c5109a213c429882b21561f6c40e826b275203bc0ff869919a612dc31f94ec9f1f06347c78fe6a40704c49014fe7a91a0df41154f8fa232213c855837d27fa4464427907d1f1e02ec1c786fb05123f9c98682d705b20d7c0d0914929324464429881d109e42ac426906b25722d6c9388323038603840fd4fe7a232214c40e884f20fa1dac15293eb296e42440d086f305b13e3ea46837d1f1e08ae1e5857b04553e3e1be9119109e42ac9fe911910a620743ed884f20fa2134835838f0df63f9c144930d1f1e0b5c16c835f034252dca7a94f925722d6c0e19416a9eb452409a815d298b) (ReplayFast.packedGroup 6 0x1c441e5884d109e41ac8558643076a0a641cf83910796213c855884d20d61a2c2c387810e221d8411193ed03a204cc18882e90e424f42111c39105320f2c42790ab21ce0b4c1da884d20e21a2c2c387810e1e1c243b181bb2496004402190e90ac60dcc918822303b2128c9eb8e968c87523c84541fb81860dec0d782f3073e0f2c42781fb045742ac1bd90e711a107ee061837b05e60e7c1e581af0722161c34587810e2207ec11582990b0e213c41290ab109a41c41c890e71f320b4c7a582e902664f5c102815c85d32a249f18ae284570e4434585870f021c44379837b073e0f2c42887c3109e42ac84583250e4e1d620fdc0c3051d03de03b80a11751030e11581af05e64a2413f868d066e0cfc18d8391073e0ba41e6884d109e214c428907120d620ec855881d0f860deca54946d29264ae439381c31fce3d2c96e878905f2030c148819701ee0a5c34e86a302461fac0fd82db0de61d5c32188ab275228a20fdc31b0722068416581fb0f0203842c28fc6a51306bc346822b066e0e4417993cf0b0e42dc16587110e1e09fc18d83cd109e42ac426906b073e0dec944809b1f8f3f1c0b55289831a1fce36f849d0aaa126ca70836102a21fcc20894e703053f1e29c85750f161c9c63b47f3899a538424e83610aaa1b6ca3946758fe6213a115c27f05120bcc0d7822b296a0a64346810107221d8ca758fc70cea057c09993d7076e0c4c0cd83730c7208c4944801900d24de40c185490f013f1e1cf83cd109a213c83890ab06f60a641c8876329263d2ca8687090e1e3f1c9d48adaaa1b0e443c0856702d153ae17981af045652d414c83910ec653ac85b54dd81360592a5ac28905d3537408a8101073e0f34426884f20d642ac1bd82e90e4e1e2c29c816885d331dc2ba8168845706bc3b182e9045606bc1c882e905320b4c0d582d70e1e1c243b194b48ceb0cbc33a4677a3823d2a33ac39f162229cc5a8837b27f63d2a2e3c6770b8e19d2174c27f05d154261bd94a885d30a2417454f9a15a2362a79d4c70f1153a61bd943485d30bcca6e83cd109a41ac1cf82e929b30f34426906b073e523e393948e9fcf213c855884d073e3f9ca36467b8cf649aaa6ac11505b1128e050884d109e1fb485588250522439c2518244a47f0e3ca0082d2835f06bc1bd82f3073e48fc5e383cb109a213c83590ab25ca4d549f18ce10a72336c3c584dd0e42467c0c6523f85e61e0c3d781af276a0dec91f8c1b293e320414c8337213a3694197818d29e62d7aa4fc39f24c30c949305497a0d6523a91fc37b073e0f2c426907120d63d2c9728aef19c204d4a4787210e4e320414c8337247d523e2cd878aa90753440b45433844a02841bd83cb20c6213c2b388250f0219a41245425a8a603248574543a0e2031c0b8854302ed506ea6893e2a80f0dec1cd93fda9a24ea29fdd1c1275141e62cc90789a03340458853f3a14e44c29f7d1c128a543ee0d682d89f9f18e4a2648d1a1563f3c1bd93a9104a0e44a0d8bb30e22028446850e7820204540b481650aea02845dd508b97224f8c63b4fcf8b0e1614a0d4f9987222dc405093e302ca303c080871111a31e0416c866927f522fe46890fb2899203e38894088dd70efc2d592f111a25132358d43307990bce0d7940705e60a6419b8f9927de53546738391031a057c13693d685e706bc179831b0d6209fc3758c8317920e641bd93f327ca42b49fe46eb867e09fc18d86eb2556527c8aa884d109e41c48559497284a523a375c31b0f360f341bd8c81178e2d7c426884f10a60e6405093f320e242ac3ed90e702d605949f185670202336ca4185ab02be05440ad83530dd602ec65f87e580ee03a2358c2f3063606bca4686b122aa213442790ab104a203ca4687e519021e6c64146b185e60cfca46831b035e0e3c3588fcf035e0bcc19f86b10636501c84588bf0319274e1b0825c917f0e3c34690df0aa21dec1df80b9117e42ec35586af13a64de2845d48d1902306c45f837b21162bba9efd4cb10991ac61c7948d06360f341bd884d109e20ac85593a927be339c6418c1d19a62d8434690b703861c441658cdd0aea05ac04d86b0a7bf52343cd8c8127be0632a03c7650ec6339a9f7cf9905e60a64a0394d90ec60e449f794e9031a0ee40af813301720dcc1a986ab28a95366a0381af05e60a641bd94d8a80f3e641798299071e501c3b1868d0ef60a24a75c7090e1e52d2a03c38f035e0bcc14c940719cd3e661798299035e1d241bd8f99045653ac9f7879b179233749f190ab109e0f2c1e6839d065e2bc45b094f383a24f5aa75c37b19ce53ac84d8aeea9d704cc9eb827306a53e660d7837b05323e64a6c93ef0f3653a660e8bc919ba15d483154d999ce306c5e3932f0736089467083cb109a41c4415943715de04cc9eb8353038202ec1324f99835e0dec14c838f1f324fbc3cd8c1d19ba0e6c2ba83cb109e42ac9d4816919a6040485b82d30e121c3c0d594b5831a3f1e0af813327ae0edc1b983130c7208c46a281de9f330e3c14c8ce718364cbc1cd8ce10796213483894371f322bba179c1af05e63f1c6408c8307220dec359879b01724fdca4f94a92382525a7e3c2f3035e0e647e3827f291e0e449fb94d51792334c192949986f64fcaa47c39919ce2f1c955832527ca509c5774fc787320bcc0d7837b064a)) (q (ReplayFast.packedGroup 6 0xe8c9f74e1f811651bc036809b0f26524c1d0894d01d23bfc005800901aa387a77fc09b00da1e4ca4983a1129a03a48c780af0026387e0ed90811a03070c77981f31dd525363eb9071129a2344673494d8fb242ac3eb90712a0e3d2ca08479397d230741d28c1b183a2a6ca8291c1276d022e0c2806d0c220b440dd800907a20044161924b0332022c4a687a31a02077c31a873b0f2534063d183110e6a50f438a86ab2266154c2a48508929b022c308806d0376002c00480d505a200f41e882c3249606841c582f3259225340ef85d90bae1c5411c8cf706e6157c2a8850899ef15742a78508929b01b4a8c831102761b9c3a092150bae08e46808cf7129a34ec1b94d019a022d7a4a6ccf7129a34e41b9494d83de07b471042f3983a2a6c1d5905a8117184403681bb0016002406a803d00860f4492581a103b6435ca3791f3245a4b8c4a68f051c3e3bfc77981f107ba064c04582f2a5c73204a808ab70fe20e9c2ce9404929b4b8c5af894d12a2022e0458b02a45b1e8c36291330f26169c91651f396222fa45b880a1064e39f286bd08121ae4b24a4981c31de647cc36e92e2aa3f039c70f5493990254046418ab70fe20ea48388f4a82e305c43f852e383863be40fc8e1ca593031c577950715120e243fb80a1044a209c12251f39cf63bd40738e1ca1af2fa460e83a520b542065b08b2d14e61c7c774505b9836307454d95212a093c3e2d590a69dcb18a47874ea3897a1baa704c66926251fce39684d70f13166486b406d851201b2375c0cb01d9075e82d80f080db0a2c061827f00d905f60f48e9e80db0a2c0be868d00da1d8c1c7833702b606340af87890e221c3c16582bf0dd6075c12780a3192a4f3c2c387f28f132cec5fb8c6503860e84346838f1dc91bae0af8b3b17ee31940e189f713f61d8c1c782cb057e075c12786eb251a3824747937900ee07dc64586491d45075e59d8bf718ca070c1d081d6845b166c96441a9901a06a2036c28b02fa1d8c061878921020a640c6815f27ae08b4036508184fe0a2c0618c6502fa2cec1c78bf70d1a070c1d090811dcb1dec3cd8ee4a1030a2c061817d0f1227dc4fd818d21021e6c9ec85ab0f2e18c43559378a103319459d8bf7074242023c4c18d076e0eec5fb8397167631940e1818d03af0efc65587270f1104de09b81d69d2f1d8c9ec80b90b5618c49f941afa752028c1a381ae89d30e3c38786930ef50ebe051816682fb13a40be83af0776063217fc389275105f6274817d07660efc0c6417d89d24bdca8f817d1d2e0bfc19f8c6523e632ac3d7872720a13a5e274835f29260e3c74b81ab25c6548e169930daa4a1fec471930c9d2f547c97b8bf702fa070465584e92926548c1db8c6528b63a5a239c47309e1549e39292d2aa4b04040bfc389212d05f60be833f2a3e4bdc274817d02fe0edc6328bf7072e2cec840c1c31dcb4204655417f866e0f020bec28925ee547c6558bf709d20e5c59d9523076e05fc0be8c650386032c3c48ef305ce3b92a91d51f031954863f890712281547e1e884e8aa3b155c0c144e984fe13a2a8dc72518f9395e2178e56aa330a64187545d80c2517245fc389117d52ae04d94aa9f1f0e242bd8f8eaa27238c3b8540d91ae41ac95c406d85322fdc0e0940d00d201b41a9831319561c84398540d8532077c31c940c9a031c8414c8d010e3e29cc39e92d316c1544638a82d4a21f443c06a4d01a67a3402787c62b0f313ba639392d289d34bdc2748f0f040e0f5419b86eb97ee47cc0ed933318ca01b47e38ca30e5a1bac56280c7023e3ba2375cbf718ca0e840e086eb0f1232aa787c4e9066e3c3a7cccf991c853c3e274949325ee0a94a89951107aa2fdc63283a10386056c7878e4300ee322c840869e9e1f4bdc3d78f0f191601dc71e5513867e13a2a88c4e925ee0f5459d44e9851613a2a87c63900d2077a783ce271e4607e478353078712425c3fd9306aa1b49c482d80e8a34316641d592b9023e4682a84c3a925c953ae41d87f0a9cf053c18954dd80ee322a274c18d25ee2fdc14484e9053204cc9eb831303821c8431c94cd19561cc61d4878889d34bdc1448b3b17ee31940e183a109d21bac9998cab2292328c39887889d2f0e241d08e970f1220b439890ab1946425c09a810102b952d67cf8e4303e63d9a274d2f705122fdc27494b48f131a9c3c454b5a5ee32ac63283a11676070c840ce9721020b02a55c7f924e113a697b8b3b17ee31940e189f913ea524c15287830d3e322c19386451f2a1b1427447898f1223b44178e96a9531a643cb5493a5ee0a2c654548fa5e24cec3c9547380c648d2a36c06303c14fae39380c925a54bde1e180c29d2f1a9c74b5289828e0c4a8aac3cb109a41ac1604fe78aee11e43b74fc7a67643b40ed806d0a653e6671b81eb1cdd3a5e065826a91a33d2c57748bfa12e424408094aa8eb30404a6e47578b064bda321c58320fd128e2d583bf117d0bce9f58c8085d30df43b6422b8e7a1e620fdca891e962dc20d7c0e903da0992061c0c306f60bcc1cf81fb06360cdc8aa884d109e41ac85581af2a121c9c3c5853904474ea49aa8bb2835f06bc06182f303f60c6c19b8587073e455442790ab109a41ac1c8868b0f021c4432141fb81860bcc0d781fb04460dec1cf83cb0456213a111c37b07220e7c2c3868b0f02) (q (ReplayFast.packedGroup 6 0x143aa0dc03f093550468a0803d05a5501685693e4a687057c1da813327ae09cca8e826c9c8707bc721533d8fe2503a97bc0f1095203a2971c41b08bd4b261cc83c4a51f022c036928f2512030c5cf8ca92766253433786f30dfa0a0c64a8c9d16765074a6e529d8c0e180c16c528fa512030c654806d173e2534050940f27661bcc37e87f70cde32743ed8c95283a03c42608c8aa5130a14045522d8bbe175c3a3521589ba47ce1fc90f4a37f06d416c5167a72232528aed0890f1941be99683ab0b3e41ba8a0c2d304d606ea888c05f22d9443e8ae8c8aa1f71da48df414389ba160c1fc8506827b050c09e8024a1f341c4873c3a328a5435e3b39486a117160c888480f80da030c5cf93e327e232744078c94a0b71bd44544f058dce431c38a408b811601b419e94a49df713942b248d186f20f2a34fca2714560092170c26b251e0b4a135c2d30c220b5a111c299285107ee25e9446835f528c1b941a1a53a03a2045c223011607ec17088d107221e6c34f83850142089413581a105220a640d794330fda1d84655488f8b0e223a468c2e103f6088c1c8808b11321dec3be86690b0e234434f42e183f60b82447c68b0f0107ee111839101161ea444c877b0efa4fdc3348549111e23440fd86bf1a5123461c280a1044a3404124d4ef049107ee447808b04460e443d4877d0ace1dec33493f700da2f241d488d10ffe06140fd48d180da2ecc05188712625223e045822307221ea43be85670ef619a49fb889900da2dc460580a11a0252c43fb47e5822243ea111d2f704450a5e1cf83ca838f071c0e2888e84d70e143f8882302ca09ac12241a1870a0b5416b81a102020a5a160c3a905811a8e1d0906b107653cc3f6454381420bce1128244852f19dc0b2426b8202536a134c5a90305088e045806d044632a45fb8b9f070e503c05082250fee1fec41388e3048a068416c8115257e3272111c38b011601b413483b30f460a340c280db28de09ac111822505e60a5c14c907125c6523c82d4223a8de01b45e390f915122c0c2ce8389074e4824a5c87ff2156439c11182d7283a0a645dd908b291e1bf40e18efa84d7022c0368c1b16e254147828a9b0fe20a6483882f3069a514a134c38b04d20614135429781420e1403687f11046439ca7b426b811601b470b826b070a0894179829105320a5c11283850ec21fb43dc87f10ffe503c46842f381420e1403682d505ae068433b90e684d701b413582990fc90a5e673941115e2150c3f8426980da0614179408b852e1c441c8808b04d21e6c9fb82e10d3e0e1405082251a021fdc41382490cd2030c3cd839121be159c9fb8c9501963bca170c0c317ed09a614b8711011601b4170869f01420e1438882a5018632ac64e93e3019609a234fc06d01862e7a170cbf716e23074607837b073e506a14bc08b0d3d09a61d48761044a1fc43fb90ab0ff220ac3f687db104e213c1348265032e03a412482450d461a7402881e90bf200ac0d3880901ba073414b82e113f222a2840d09521211a7e03682a5018632a45fb8b9f0af6503c3f8882b21021a7c64580cb29c542065cf8bf7044a41a61d480cb26853e4614c9288807311d401c4e3f8b06125a71cc5a9028e060a417c6370e85022e0c2808a835f0e841d48c828117022c388838b035e20bc71c879f1c7d3c1e1d39071105605dc134858b295138fe9fb946f1c7e2b8c56d85751de712f446d4e3f9a02532c3f84e39835e20bc388838b0f520a349fb8e17044a0e140508d010fe21fdc838882b0fb6209c1228e3914e651bc13281e901d138e60638f4b04ca03a40f48b608a8741c42a18f4b190534061c293e3290120be0d787110716303c05093e30fee1f6c417879f27ee51bca6f8c0a905f4f8c3f89071153630741d59140835f01b45b88a8907161ea49fb80b517660a3490487ff21564ea41a38803105e1f6c051806d16e22a241d380c70e1e1d8c58180e904ca06bc0e081c303d239f45c88e9107a25464033910e99e70a64997408b851a022a4a6cf91281d1f965e481fb20da41a23c9c5430fe119dea77824484d701b45e38bc9267a07ea0b8c7fb2a25022e0c2808a81ef0284a86408b81ee022c1c5817105320b4c08a83ad00da1d940aa814b28de54641898d170e761cd40ef87150026173c3078603047211741b98cf329ea2d7a07bc06d1a0205c41d687930cee385c4a6946f01160e2c14c82d3022a05540a595190626070468b86e707b603dc71c91b10fca09ac71487149c73117c301871481ef12dc36e80f708ba13348b346779c2e2d7c5818b6114e619dca074e17874e0ea4578479380da0bca0b8c06d0f260ecc3d1948f28de036c78292e307423bcc0b8479381b61e4a418d45506e509ae34c86bf04d6126c70b88311c7220147a54e179512385c56d40f781da03dc0774e3999a6385c5e44e298c12180c37047e5997e1f940508bc69c3f38e471481f51c7d1e4e036946f0f26524c1d081711de60774317945b07b63c1a0b8cb5f160629cc3af8387044a05c4a074d01830a01b4045838b07a2340414c82d3022202bc009814b2a3248d41894d0187a2026c045806d28de387c3d1948f01b63c14971908128fa3404904950d15dd42063ff880321561f6c0748d0124e22d7a82dd47d1de7070c1938ef28cf71aac33d4f0598362fa454d95051dff) (ReplayFast.packedGroup 6 0x161c24b53a38ba24e8aae4c6850d16104a929c1990336088288dc59322350a6e14d92528497164c1258172ab8f0e741e555c5807e103a8b7c35f22dd570e2638c84a8e30e3ca3855c189c61ccc29855bf864e31829d5d3ab082556f685593f0ab47402480e84371cb55186305840aa8a3182ca30522b86be0d5416d5075ab460cbc1928a6a9f2b019401e80849ed7164c12581749ec70e7483a4f5f807a5312718c2c528a138ae3b282992455387e7188f5f1c5607ac0fb8e1e9ebf38c40fc81ef1c3d38ae71581f11ebd38c67188f6303ce07cc70f4f639f2a07a47244e319ed63d8c0f68e309c7b05ec0ae4e2fab7a38bc0f581f71c7938be71781f11ec156f67bd8e6503d23eaaaddc60f0e2956e61c78045009251eaadbc36706b20b6aadac1350a5d01a603380692a3156ce2b6856b15b956c61bc837d12f956be2b6856b192d56b62648cb28887191422155aba12a0f32ad4c5d90b9a1c52a88c199033e5442ad3c06700be0572a5dc37d29760ba2ad2c6450eb554462f385d52a21207e9ea837d103d4d5e1d39356ab4729b41938ab0ab430c9453e559f873644644688a8aab3b13242638bfca5bb0e8496e559b85ae1b9ca50c26b2941566642585b68f8f1f1c1e655978b1a146aacac5e50bb61d1aac9d1c12841564600a80090231563e9f890ad11a154b61cf908925c9521e0af94870305099e1128266a647492c99191990935037e2a8952d01bd528e08494a329515636380928eab170c1c136557f8c221c5aab0d57f2ac23162abfc6ff2afd0356ab580d50bd5521e07d83728613521c5968b21063a2cea07dc30901f522461cc8890aa43002ca90545f8016002406b4d45a14e517c2b240d59a8a007c06a558985460dca9a3c5a7268d03ee07d95878dda0a8a400c3a3100155be2cd80cb2add4ace1c092b2ab0b068c59d52b38aea4acaa2cc1c3064e516496e558382a246caac0c39f27f946968d281ce9cbb07ac72e4f4b87523d2a757d2a9264646648c88eaf285155fe37e8c4caafb4aa4991877aaaf70a4c947557986ee0de45c1557786fa1dbaabac4e30ac9455e31b9156aae70e8c1d58c82aae308941bf87b8aadf1a9caa345358bb214d215cc7ff106a0ae2a5cc37b21354f3e1c993ce85eb0a4c1cc92c9107e0bd29fdd3fb28a507460e8833b27ad425ea5c909691230c74448528f87024a3a8f5c60f23d54a3e94794a8aadb4704a1b556b803a005c06a5569812a11baab2c3bf0eca057c85d956521bd559e00d801501b13bfe77f93a8aacb1a0474b5563a316142aab0c70119b5557e304849eaabb1cf48d95427873a509c1e4555b8dde13941515559aab230d41928c28aab30cac1908c64aaaf0a84188515d873e4572aaac01b001a02c2aa9c3772a8155461bd83caaa9f1a64aa3554da6be235a3b8c6690de61dc2094c2930d45049645c87e9000704a40018124aa9704cc2c3815f0b5213748d9873f0aca11a489f53fd86f64ff2a8ed09721220404a8e554986f64552a4bd0ab29514316a5490c52609421ea4b9086aa8f119425e84b0a51f0424947554581b2060aaa1c03b01611a8e3b087270d45536ea6d884caa830e7ca9fc32b079154f63458778a27b0f7c89e553b8e4e4c2aa9cc5a9236554ce1cc839f19054cb6838906b276e4cb405d9532aa6f020c0ae549582665252120c2410fd954d61f283e928fa43a2a99c69904f554c60998352aa5f1b9c3a153138af24c4aa96c669266d08ae1dc822aaa57042438082b8aa5318b42f54d838ca2360aa90c00901b138e61db8e38a52f1b9c9ba874285530aa4122513d80ba44f494b551d8de641faa8dd07129c5544e4169068aa1b16a40a391b2a92f0e24a4b550787364f92a82c4e109be0a8aa80c39927c90a9e1a882a7048953de2a2851aa9eb040c08387bca9e71e8c95554e38756514aa6fc607037953760aa8460a9b741c49db54d7899a535a9c4c7fb11c642ca2a1c1a30a8522469c48890a9730acc84854b18d8a02e2a54c3810aea04240b450c98af60424864542187465082a52c6ff12994bee2e68716a59b15ec96692faa49b012c92654a38fea20dc15a5497a15641f484b82b12121200608f859905ee20040ba54938c061c5aa47c37d210342041e25487a90e30a41948c64a90f0c7c1918c34a687028c0b8528fa1a60ae2944c09b02e315ec1c4817124e1443e00e800f01613c061f583e50a0d3406021804105a5203e3cd92aa8d6f1adca8d8c828d6f1c9c3968ce283f73aa472380e11e01030e35a86b681171c9c95e406d81160a0c94480c3031a2cec0fd833702ae319440780c300da2e7c04583bb251e0e443b5910f11324fdc9558c9d192a3404655857508ca12f43fd87610b36236c2a380bb09ae4524651510f912a4b04655480f80da030c5cf80a1251e23a447690ab0fb6203c88741fba51206349478391011607ec14c934283f7030c0368b9f251e1dac63281fb112a1b5465594550e4e0e9464e93e3292e1fc20fdc0c318ca2cec0368b9f0142022c1dd928f072222649fb92ab192a02d46808cab0fee1f6c19387271d6a1d148a480bb03f5520616b804705a906060c090a722553fae3a28feaa8fb007c00880aea8d306b4a34546f8b3e0eac0ba545587221c442c28780a88f47049f15201807648029dbc3ab276d50ce203811721e950a62c1849f0ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d3c35d8df6842f00a42a7855d1aaa4a1c28382169b3b186c8934d31805237f412d8d30842f085c382cdb11ba90b26019966a842f355410b847508ee1c141644d2d8c0e00a49248d2c8e0b011c0148607249200a49e38d2c859311dc23a8029250e0b243828d1b1a621d4c695470580524a1c12d8d9d1be61d4c6fe42c980524a1c6d88415041e1d8c6d082c90c1a1c146fe42179aaa36c45978029042e2d325a7c4a51bfd085e0148db1165e1d8c5a985730eca2d544a3820f168210543b487670aae0d941b5855d0332115c30382170bd618bc31583110a5a2c9c37e8b4f074a2392382c4570e0945a63089287059633dc38e42158c220852181c7670eca18e418187429a2b3454323470596922d0c3828b1a9b631b7c6f84d918e5e22aa68acd1503e236426d0c04724e9356e3a682151bcd27760f69168842b00a43b38763250e33dc38a420f8856083c10a89dd22165992597c0290ac2153c24c825b092d27764ee8029165e094ca4e4b2f805215842a78b2f24961264367849e965f15842a7868f0dba12724eecb2f042a083c4ee8dc4965f08541078d07086e370a535cda11a0610dc6df4215841e00a401e821529be493453596631b8929ae1078029042a493401e94df14d610bc6ef4a6bacc636c210ac20f08560854b34833199f6442a10ac20f0662085436e8dc4842b59cc030820f1ab6018c6c0805f1a7e00a42ab836506d608540c1831b03de0b8c1878843819229aa198d673054a0d9402f855700c2060c03180290ec61d941b59675042a0c6c1878d851abe0b8c0f791dd165e2cc453588170ea20eac42193d1066223c41be942c842b083c215854f0aba598c6cc9279042a4ee2b3ad67300be1b743658d47095a37d2b39c029007a10ac042513d832644f2b34cdaf1b8610b46ea420face659bc215820f1b62442cb348cfb805215842a78cfb2c961272b34c20f2cde59a2107d6731b5e59d43a69661041e379ab3ac55707ce06642a787690ac20dc43098db7a2ae37aa6c9c7510e9a364c1078db6ace759cc21e842b1a0e00a47ca56739bbe59be0cc860722f559b60169150ac171da43b383e72c1500a61018028accf1d4c6cc482f8ece1d94417420f8ece1d8c107552980d60362107c2cb2afd00a610780292ccd308e6118c5f064230b28ecc5c31ba945ee3b4876707ce54a2168c04304a645ea014c0291b321d9c3b187531bce184438a957f05a233da6dcc7690ac20dc42ab854f1b72369c1f3915680533664b36966f005246ee3a98de6805300a428296728f9b045493c40299b0a10dc029965f0c2e07943b287511aaa37ac01480790f9a037443191bb08320b7c8ec5673882a184c025863f0422104c93c9671899a117ab37c2111a0d59b66cc8dc30aae184c0cc83e50a9e1da42b0837122ae1d446f5566b88f60fcab34c6df1bf1599e1098dde93bb377c21b8d06939b277439289ccaccb341c6e184311b5d38166d287511c09598e6e1842f1b5d59863a88d98acbf1da43b3819907ca184c2f5565da4f2132c9414d63a11a358ab2dc063007a081404256598c1e41fab2bc655048619ca907c583241e143a0e5c61d039558ce1cf856d2c6559562b493e0aca70e742c99138ac9f593c80d47cf8f9e49ba1b4c36906c60c3ab28c2e3134552d6734901b086a409a71bd4b503da079c71b564dac9a406a7a0c2ad055e3d02b27ce690862400ab26d003085a409a49ec93d127e0c7449d50339e2a12b4819564b84a6492a8b1c62722c5204e40981ce9fa33de47e88f2985663ca2b24d4d120b14cfe1cf8597267e5782b23d0ab02fd59162c892d52615590e2be8506ac83156c2a68506ac7f1684970563d8aa617129e2d60d278958ee2c18506ac7315fc8da85c4a0ff15f483f5637871e06aca3d56358af616bc86c9090a9b7536c1e6563386fa4f849ee889d114e41f442b82e90e9e0f22936c299066e49b2b18c68b0f361de2b17c38d0f524fdab16c725204958ae3168420a6830e7c9a0562986ee0caca96526b8cfe49aab13c3ab25c9420e0679082ac4b16342d95623870205a2af8c3a927b90ebe2bc83aea8570decaf847e5867e1f92920c235285517f601a85fc856f0dfc15b48e58b2e2392033c067248158861d28bdeac270decb0952ef8b224bbc2d9561f967e2c948d08a6cac3b0e7c1cd839917d9586eaf295a32c33394c21c8e64ac2f0b548d882d2ac2b0e1c3b653ab870a05aa9cfd39f27561182af8c3852be148160cd9204ac2714040b5429b821a0a6ab08c60f08254d5e0639356ac1f0a64a50560d80260024057560b8c7617aaa28c49328a15826186852c9f4f07dc0f48fa6ac0f08dc33355b9ab721032b02d5e52bcd580e2c89138ac030dec89c55e79ca6579c73255ff8ab6153428552d5a5aa23ba977d2ef113557f62c8930aabf70d7c1aa82d4abf316441cf9138abef44d41e655f5873e22eaaf9d10b0a1957c61c48ba0abdf10f47f8422382be088aaf6c68d28a957ae2b788daabd30dec0b555e5abca3fe42189010abcf10bc72c55e5886e10f47f755e38ad615a464855e186fa0a5a14dc4e505351f463e88122abbf04eca8c55dd83f24072aedc6030c0e0b52aecc56926ed575e3028410abab41cc46855d381463262ae8c39f2975573e7a48fdb05e23e4aadcc04b2b7157361c893790f014f762c893dcab97) (ReplayFast.packedGroup 6 0x2d0a67bc57b0ed6174c2f283e5169e01b486288590e2e28fc470850d0ff2549231ec4cb0c7918363068616943f163c2d9460d896e0f9c1f28457143e1832597c39f0791287e3828a1f0bca1dac2e987150dfa1b6c8274a1f8022007c25b863d01620f9451180a313ba3af468e85bd165d183625b83e5143e1dac2e98023003200442f2801f19da28fc306869f13ba2d3c05880a300da1bfc38b8eba99db43145a7463d8afe18f25a7c06d13712cbe1f28ebd1a3e2cba5a1c5bd165f17048534a1f896e0f942c78a17113a42ac83e8a0d142649c48488d41013619a424d86fd1445285e2bd85b294270e24855907d1fce49c2506d0ab20fa51040bf48618b5256d230bc617142e130c30b8a170b6e0e241f2889d215641f40bf909102021bcc286886093bb11dc23a8f8e918342ac83e817f09de4242382c3e507d615f4382930d0a11185e4608a110afe18f42e1857f0c7a37b46f8861691830e249d487fb11c64244379870510c34b0c509470587ca0facb2146bb8eca168c853463d87d20f949bf84990cd218d604d8f8e8c530f946dd8dbd0c2f16ec853460d87d20f941f585830a0e38fc24c86f30cd24a22250c55b1c7d0fde27783f687eb013c1fa445b8be6191a1fac02b27390dc636f8f8286631c4493642d18c121dcc8c6425b8a124bcc28542178c6e22ba014c0290e09083eb308dea80bf0e24676402d894e12946a54029841e12dc016965f066200a4229966f0c5233fc2528d0e805300a4016924b04fe085c25b8cfb25060cc4b2f836506d6017c22f825b0c72539ca2d425b896e00b4198821708be33ec941805f04b6155c1b2876506d615740a7830f059314bc3a2425b805a12dc67d928300be085cb2f863d0d9238146fc4217805a12dc198820f0892341a107c4b7005a597c014861307ca1da42b083710aae153c0cc80750662592c67d86492506117c02f915701ce083a10ac32729b1083e6958d330ea2346a02fc02d0c26012c014854f0aba4eea016c02d041e59bc02f80750e0a12dc23090fe841f083c016966f00be1c1425b8b2f01ca039c6a382d11a55083e10a805f0e0a12dc597820f00521da43b285ef042e35fc0f892f9060622cc12f80dd04b611e468f924905a2173469e84a10d7236d212dc02d2cde017c03a8705096e2cbc10780290c2d085e382821500be083cb36885d116a4be46c242159bc61c1425b8b42805b1c1425b8b2f042e00b435d8dc6805b085c6d3802d1b8a17c438284b700be01d422d83dd165e083c01487690ec61d9423a966d196628345a0885b03f207c46ca8d8104b618d46e58dc90caa186482d402d80be085c6d3802d00ea1c1425b8b2f041e1da43b381990c0e08546e385f708ea0fcc42f88bd059208ec8ed8dc90c5217ac22c8a108593085c6d38705042a371c23a805f005a083c2fb83f310b6037430383dd00521da43b381992546494400885eb0c5618bc1fa8dcd1b02372c4ee82cb1b29085610b966f0d9a373a02fc05f042e59bc67f929b0476369c3038705096e2cbc10780290d7649246e38d210bee11d4164885f117a476c3628dc880bf1c1425b82170052085467f803d2796085c02f8d3f0e0a085c2548dc90d92373a1f8c4a91a7d08561f88861042a0f9c3b4856106e2155c2a781991bc6379c306874d1b6d21861f88705096e2cbc35d8df287e30fc46f286c91be1185e2308b4087e3341c6d786170c22377c2ae854f0a0e1c1423a83dd0c3217bc32a84b7165e083c3b18de710c20fc450f8cc720b6216a430c4ef1aaa0564b3346179bbe00f401481bb04a6085c0cc86171b2636e230bc03d005206ec11d855707ce06642a787690ac20dc48ab85ef0e0a11d48ed88c110c244046ad8d3287eb185c314862b0c5e37246e68d810caa1b8c0c988a8860707c402881ca84b700a43b3876322d1085e38283030d8a0c0c364825b0606085c6d88b2f082a00a43b487650c6a37e42538b4f05a234640f883f519d52d3e69c81f103de33bc0ad8d3a84b70c0c3648df90eca1da4181863504b6129c880885d116a2d3a31ac2750c6a1ae25a7c25b0be2186c6d88415041e00a46a783f51a292d0e59786ba860736c459784a506061aec6fd4303894a36c412d8217165e083c2fb84751686343c01683f310b6218c18186db1c050c0e68784150eca37d422d861b03f207c465a93a11b3e363439283031c012d0e25285610aae153c2ae8b4f1686129c6a44b43968637d25a7c0290ed21d9c0cc86072536129c6a5827f291619247af4b438c7e36c420a802907e91aee3b487630c1a095434b43f5807a017c9e54217842e096e6d88dab1b7a1b242528db4842f36c4597820f00521da43b3819904b6085c303870508ea2d044a38b4e842f096c10b8037020236c4597820f0052153c2ae86bb0c22143c5a1861b19ee376c27783f499ef45448678d9c9687375c6fb847509de2d3235dc25b0bee085c01b8db1041e1aec30d8647116a21748a88dd48d77096c2fb8217006e36c45978415041e00a46eb8df908ea2d041f9845b10be00f445e81bb0476476c3648df484b736c46ea8215042e040467b8db1082a083c014825b0c7e115c5a184ef1bcd096e10b810119ee36c45978415041e00a435d8d3109de2d0c4a484571a5a00a43b487670332096c3068d2b169f19242f546bb805211dc5a684ef1bfa)) (q (ReplayFast.packedGroup 6 0x24ae287892a94bb00a492749fb8eca3c3a4cdc3e707d621824a4c5750e024292492c3930d1a1dea314c39325b1150e4a480230032004400f854313f60dec5a7832b0c521a7c9d490ab109e550452e8d1907360e744cd880f124918a65a7854313f60dec4a4862907d20f94874953501364f3c0b2879b2156297442795409a3f161c68f4d5ba952352e97484f49a33150c1e289fa99ef213c9f24a57844a033c9904a2b8e4249a24dcc32b079925ee2c289538f521a3499b454399ee295c142899b1a3226e41c08629051a0a2cb17895312f628ac2a180a10af24c726a4c7a9113134f684a93949a630e2c6984a3f87220b5a314c63d147e18a452b4a3f820234f451f8109169d34f61f283eb1a77161428449af8dfa1bfc4d74d339fee11ec7664d3185320ccc16b4d2d942202a44b54d2587524bba5a1c6cb017127beaa388cd0fe1244e06383a721611dd644e907d2609183619192c88bd3131c2da43cf830227ec31e83cf140616144f7858713ce00441f2801f0162131c05185b71db23ae444e877521563b5427783ae83030604268801107d20f9400f85e90afe125c9e484988bd306042f4818b09a2004400f80b113ce028c25e8ec48bd3060426889130f42168c9f388c10bd2194431e860d06f6255c5178b43065e50d25a1c39707361e5c359899e922706041f383e509a211642f4865112262d0c2c085c10a1e255c197815b1fb92d0e0c0839f0bd219441f383eb0a1e0dec5a189570b360cbc1e4884d20d64c2c97287211a72293a0ffc853103a07fa5a1c7a703020f9c1f284d108b217a42e985e50da2437c3bc815507222d0c38d4d1f87d20f949a8491387d20f942878a630b024b9c489898312620e74ac793511469244e2c0876307d20fac68f48c18b02168c3ce85c48bd334940c0c63d122606042f488c10ec634ca2f4c15f1af5060631e89130302170c6a681810b86353c46041818b7e17a401180190022007c06c90cd01ae06043b18d2c922718f4698860d14324b9c3d385c50b4a244c4b58019003e035ca3e80c901423a0a69cc5a10a5934ce3068a189a631604696c50f1431347e0af8d1e9a4b0f9c1f284d108ad34762d0852e9a2b143c5014b4387ca0fac91049498a1e295a31ec63d07ca2d0c68a8d1d043e2522691c5811a4316842e24d1d968618f410f86df2082345421783e51a3a3c2436584ad1ff9347e2d285649a3b00645a1801f1a370a0c06c4d1587ce18f45a18d1504123e8a68ac3e70c7a34540ad8fc29a2b0f9c68a8f77168618f410f9011029e05547a78f2f23ba42348a74d159686084431e4b438022006421580850c7925264a48ff1085e40724a4c433085a3fe231ec3e507ce2524af28b430c7913ce8f884f296871b64b2749498c7a2d0c36c894896870f941f3964e9427169c2b24a0d94861c044de494987ce0f94af348c187d20fac4a4463d87ce0f9431e8e531cb210b472d463d87ce0f9450983e707ca3fc421890088a1f18a428783e707ca18f450688c11add18f61f383e52cd212dc31e4a0d87ce0fa41f283eb168659344a4c5bf0b761592287ca0d0c52143c21c842d087625241f38e59043e4042287ca0d1292143c31483e7201210c42178e5b043e4072676c43d1cad28361f2850f1fe20f9c1f28fef129218a4219843507ca394c10f8ff8929318a421580190022021428786291292396c1f38a0d085a3962506c3e51ca52526287862907ce0f945068949113a16dc509c43b086a3fba4a4c62907ca42ac83e894924e2350404d8669093601dc4a34a0d8c5201dc4a9494987ca284c68a8ff08a1f25246768d1b12a6143c0088023003e006434f862907ce0f9405880a300ee383c70c8e0d085e1b6470a450f929228342878a3e9a3728344a48a3f1a36143c5154d1b929217842ed85d30bca346c98b8289297d346e47087f905fd34661528b4e99db28344a48a3f0712008c00c801107ca007c0aa850f0a1a1a7c3798f9692e70cdcaef4949896e283467685b7113a42ac938809b20fa3504334817f02020f9484886f32852503c4b986290856176c2e9801900220a24042894900ee194c3228e6499db18a421584d2944706540cb87b8941b12dc67687058b6e4d1444e4629879e18a43068ced147d185e27688208c1b183430b85bf0b82409a30bc7050c2d23062e18dec8c7b47646f846178022007c30b863d016218a43068a23014613446918ecd1a4a16f485347058bca1dac31485d30e2a183437e904f0b86408a314c705079e33da287c3e507d643d49868628879f18342bd83cf0a1e230430b83e5113a42ac83e92711a82026c33484cd0935143e2878a0d113a3456855907d24e211ec6a04a0d8c1a15ec1e748c18c1a16dc28783e5113a23045064cfb81464aba314c5831e01143e30686290af633dc67d860d0c5233dc287809b01460f941c4857b0b1e16d444e907d1a824b0c334849b141b2834511450f8a1e18343148cf70af633ee93890ab19f5162637e96348a1f026c306862919ee1624051850e8b1318342bd86691a82238442583ce8a1f185c266860d0c5233dc287876b07ca16242db8a0d1139143e1f483e5093e143c080930702fe288c3fd88e321221bcc780450f8a1e5664470450f87120f941f5909125861bcc2878a2299f722741e7462999f6170c2df862899f70f947fb8dab1b52) (q (ReplayFast.packedGroup 6 0x1d8c3b28b3316922d2caf080e728c50fc64af83f11bbd12b60ad8d0a87e3056c103cd07087e3752016cdf10d92257c87f802d1bae37d42528dc4805b257c87f820712d600a40168f791b7e37641f881f71a0622c44ab43f18eca2d2c35384ad161a09cc6a1402d92be43fc103896b07e225fc4c191c70059260e2528d0f01ce34ba4bfc0290ac2155c2a787650aba33fc6b38dc903ee2d2c35384a9161a09cc69f43f1916200b41f88dc89163018c458827323a125ae87f815b14d6375c68584351b8925a62bd961292bf1b6c6f8495b8c561d024a3c28321d9250e58b8325163124d62e68740926353440b5492b8ec61ea406f837292370d9c1ac82d2848f068c12348fb9c8a39242198e468ba732546698c472c52332a23bc4770ba63b1423a8eb88ba711e423d8ff088ef407c76884771ff5150e1bd9136879f0b04836920883030cdc92d401183020f3c008818c87d30dec2b79136879f061c2e9899b079e150c2b783e927c2229c42b88e5873e55421e7c5430ade29442a183cf21b6239a1e7c54307d20dec1e7816a8d77215c6b745d3830e174a31ec3b702660cdc934450f8e4a4c2a1f4c0110a1e282c1f481810a8615bc2c8863d0b6a226c44e906b21564dc44b482c104fe264231ec011096e131c68f89e68a1f174c28783e88bcb1bf42b988e487d3004468a43e58ada267a1e7c09b07d20f941e78a2f21d224aa2f0c56f27c244d41f345db86360f9a2e9c3cf0a85143e48d8d130d750fae2d1879087cf0dec597433387721e5a059c3ad016500461458010841716442f44153820205a205bc79f226502ce1999268803f3e640f481f71f7100460c585430ade00440c58543030a4dac47d4011830a004425b818b0a86007c1e780b2803f004425b818b0a86164c2da889d2156226c8388f4b050a007a059c9831262164c9b34023a25a4c6200fd35512bd006696b88588023062c2a1858f26de0044b17850f12fd00460c5854302a6280c0a985db0ba600643298019043e0f9410580111fea0f9c80681531cbe10c42f040118032054c366863d0022007c05b8d2d1d9900660a980230032004400f85e5051a0a149e380b3010a48147bc83eb128634b44a345e58416054c1f383e5201a3fd4814842f0bc328444b58011003e02cc764420b923619a410585e10f521b822f0c20b02a60064008895b051a02141f5420b82a6176c2e9828d0ca505662c8936e82a70a140a987a9141a007c00c80d912360f9c819900e82a7062c2a183cf141a17842e980190d2e2864a42865125363de40a982850db6082c8188fa91fa6079c49a41538bb6174c1f385e507ca054c19c833d02b21d0c38b850d0a6626bc4e6903494330f9c1f28458941b062c2618542845b0ea435380cb0459256e508896b0cde28624abc4ad1a85251e74f81eb1d8d24d64a389570cde24d2495c0a31469246e48d81810a85246e34c895b098615bcafa86991256256c261891b0ade279c2c888bb0b6a0d0c6cf491b8986256c49586991235280e25d84bf1421256e1e7895b141624ac51a86cb0022007c364828b130602cc26380a51d99256e36483cf125628d425d858f079e24ac51a856b0b6a229c42b889d21561b2c1f38023003200441f2801f0d7e1b141e6903114060c6c699827f0512094c4ad9205279638da501ca3527e2260a48dc185123524ae4958d1f0d8e3652495c3cf09861a64517856f0a1e22ec50183ab030a24aa4d7c9af14191aee2c086ba94871e7c9e749cd939a1c9c3968a50945f143c5314a03940657d453149fba15e05da48dc56f0b2222ec2da834307562274a18891a93af0e74aa8499f86fa44da11cc2392b11243e2b7890e932b0a648a0490f86f6594a1f5c3e707ca0fac7f9842f086e39421f5c3e707ca3fb4676900a879f0f3c684856f06f60fac4cf879b1b2a275c2a49349132a4824487891a93af1e6c6ca89d713f6437a4ebc35b13ad27ee3cd89d706c6156435f879693af163c1e789fb12360e7489b49bda26a0f224cfc3eb079e0dec287856f07d20f945178939113a42ac0b5809b133e127c347937112fd267e28783cf06f60fac5178939114e215ca6089d7113a42ac82c81010eca176c2e98019002217942a885830e2a290c52794a907924e544de839b12560a6419b899f27ae0b640e8924e949f143c1e7832b137a0dec1f58a2f1272229c42b94c113ae22748559059020234242a885831b3a290c9f1897e927315bc50f43eb879e0dec287856f1b4224e41f594c110aa212c5274da787360f2a6d0c3cf06f615bcb128d9fa86222726cec7650bb60e3c14c8337213a0b4c4cf81ab241253344954d95a79e54d26b7c32507993426838889b109a0f3c2b7850f06f65894a6083eb12731e6c49c4a4f8b1e17a21f5c3e707d6293c4eb85a70276342249cc3cf078616b40c6890fa7b235bc09a81332b292406965889c879f130c48783cf1b2a24e4145828511f624046c9c0cb2bd524e62c7801f0032035c2ed85d300220a2c14281bb03be367449c8d9312693676142828b0192367407790b10fb20e9c855937112bd367603a8d9d1dea0f5436e8e1e9b3b07a40f88f790dba3bba6cad121079f06141e7490f851a0a0c144899112d2364c48783cf82be0f3c4fd4d93a41235fe3ff8d7ba1564dc26b7c019003e34662d583bf101e55125a7c1eb1e45) (ReplayFast.packedGroup 6 0x247269fc3cd1a6735ec4274d2f90aa212c50f4305802e00749ec8305283134b629c87849a571b647ee4d27909a2342518d4991461347e37f89029a2b1334a2b4d1385a60454a884d118e4e2752687d52305a9342e68589bb0e022902685c6ff0dfa26b2684c43924bd341e0cd81991ef23a7c7548e8b1d0a0ab4b284d03936a1bfc52943b18762340a675c19b0332494c6754d03871a42ea46cc2c120ca236267fc39d078a43e44264cfd863a0f3267cc5490aaa16eca2993fb0ffe278c8559271281e026c4b3868f093924b60c3892c99eb177400b84d1220933c61ce839f125933be14990c899db213c9ca4ceb9c3e24ea661c4cb0b8931b6007801d015e4f3c8874b4b8b024f9c267868b25fd2d26503831d13b12d0618f832913852cbea5489ea9637061c4814b178bba066c2f3819f061e0c541dc874095eb133c24d4a6b9ec60f32531c355061d294633c8a510f2e15242aa90df06b2199a528c35506c2437c2a68666949f109c8924a358e7222aa517c31d2af51e663598798943b1c4492a4a19802600240584a11823e0c8439683a32125283608a907e94170a6419b82d694071d7c2b987d493df0e6cac749e7873a512c8a149cd93de4ea24d7c5950982105c259499f873a0dec8334235846a49aa4cdc60321c92646a7187fd143d1f7e3ef80ee930719743ca497f8e721ccc107496ba5ca257e83283e692af164c8a148df86fa52f233ac37b0cea0f9a462d0ab20fa5472459c1012c8d22c606494da9157169c3c848a5a15641f40bf909f0ed9218e6a58168905f168c2c087950cba1e5a404d08324111f4e2ba81091ab51f46040807d00491e16a3c93548cbb18c486f865d04511d7603584228c671974319820e8e471ba427f871c8dcb0df4ae346d38ad216ca356c8d711c241c43fc8177011305fc04492708d3b032423284bd245d004600894708cb70044ae645f38022505a09ec011027917ae008954a8aaf004490140c38022030a256c0112255125e008923088b70044a644427802250f21f8c011261d0f6600886ac827f004409f43d7802243da1e3c01126f50c4e008938285df00449c642eb80224de2164c01122d50ac6008913e84530044898420f802217aa012c0110049081e88285d708dd001602780f30fa20012101c2031e36129c80a4203894a12a4785406780ca47f2029c20327250106020918e80a300fc2064039a46a0c4c0ed40058056474a000c00500a6000401c87670aae1d942ae88df041d00e687f800580a618fc0008df10052019c1148221000a081c6c28d990072341c014836f0ac20d742ab854f06d6157421e8d6d1bce36bc30791b10da6232c1698d551bc6097469382ad04862bd201cc0290c7e0884683802906d60d7437982d500ce10dc6b68dc3005601449378039101244bc06e91dd1abd00b68dd8d98800b014c31f8001005208a411080671be2001436a86df1b32378c2b0854f237646c46ea8daf092e00b2002c00100a6019c31f8029045208841b5835d05a62c6c0e5800484fb00ec8c74067805209f40338d6484fb00a40fa81ef1ac1098630e88d484530004029814f06ca0dac187820f044f155c3b2855d105e0b220e5c7670a9e1d8c2ae87170e32183c28441a78e32462c284406783ea07ac6be40539be21b6c6ef40519b320abc6f3403986d60d941888d991b0a37ac0f3939a805b11d45a04005805200146b28d7705623542002cd57055e0acc6a94001800237c41ec85c30e9100066f88029095a00042f985ef039500060008df1005a1b241f884ad00ce00e4002805105be00a402981a7116622dc4318317044e49fc6bc422780a200a43b2882f0e8a144c8b1927f1ad1069e30e864680a712b46f8802d0d920fc400080670072001430e9247044e069c2568df1005a1b241f8800100ce00e4002861d0326014c4554227805a0fc4256800100ce00e43b287271439071683582c0834f00b4256800100ce1c8c01c40539be200b436483f1095a00040338039000a0bac177831b0eba1d8c3b2872719862d2c1eb8c8f06fa0f1c4268053175a09f460282290fd9014e11387ec800b0b7c03380291ac236340c885f3034e186422d800500a622d46c0882f1b1e1c8c45586550daa362a033c02903e207dc6b04039800212b41f88df1005a1b2401480671aea363430e80510071019e00084ad07e237c4014861900ce07120e5c6d51ae50716256800107e200b40d3804f02a235620d3c0291ac200ac30c87d308b5019e02881cd01ba22cc03386d525f235ca033c6190073073406e88b308b50006008815b095a0fc46f8802d0d920c6c014875d1a0633e46878cf507ae064c30e85f303d6116c25288b5116633fc42e910901ba23144588cef00d6255c04d808d039600140008059034e2294678837f225e34440e281c904c2196c12f917d028e1b542138d0d0bba00e4033804519f9196e3ae876518da317c3c2869d078e22ac42686e50fd907161bf80050326071417782930cb63644354465b8cb6195494841cb805233d40f5861d08b622d4884895700d622cc06e85f30396073412f82df105e45f468891a902f633c24abc02919ea33ac01886d51a1922c61318057039512b64af84ad12be375c6f8802d005235c46c481e907e203946a383d70daa22c4144895701ce34aa4abc5610a9e463c9df80b49163)))) (q (q (ReplayFast.packedGroup 6 0x1e9c6368917169624b418885d5001e00842f389a7124e1c6c08c89eb02121c047444927924e0d6c18887a718da245c5a589e325ce259c9f887f70fb6269c49685810ec6178c2ee85e7003a11bc4a08cf509a216ec36589df0aca465426e8a070e8227c43928d78928312f40cc8f79034624fc75182831319249e18887a718da2d2c4f192e712ce4fc43fb88730af224b42c08e0921bd245e97383110f4e16043b1839121be4fdc0c5818712ce249c4f1890b070a42ec1cb93fa86231e9c63692e70622245c14183cd109e42ac0c389411aaa2d2cab5892d275225d4741491786221e9c7ee87a718da4b9c18883c3051e36041e6884f215621340cd819d030e25046aa8341135a2d2c1da932d2752245a188c7a7062225044ec431186361e9c0cd819f12960d5418889c9061d252e4a085810ec6437c36886d7124e348485d8b170772053c4a54941872225024e4c5dd0bce04ec3a085a3138f1e5c4ddc6cb118126c61cf839b134126b697387a718da26040c38cf1169628c24a5c19b0332387c9298ceb12b258a44a549418b02437c36b86d127ee177400780170042007444c95c912820c6c19b815b11824e7c882961b143653644e349418bba066c00780170042067c0cc801d05a605549cf8e1f24a64414b0d8940924f156436b85c4923b3624a294903873a4ff21d8c15f0ec60ec2479c56d11bd1c764598a528bb70c8c1e4418f916626d42b7871d06f60f0c2ea85e70e2e176c4d1818f073235bc426884f10aa5924835907d1096040495a9625137e356c2d58d4b072a23cc2ee813502ba143403392e091e70a241a045db916626d40cd819f031e0edc479813306321c8448185db1aca21344df906b2bf9240e4d895f711cd23ce0cd819f06364f5a0c7c8b3136a1c7427589bb031e347c356c56f06f6465a0c7c56f11e60dec0c794391ace235c47088e320e2212c42b9625298226c44d185db12060e742c9817720ae015407986ac8bb7066c0cf8d65076e051c4df85db061d1c76459837b1a161c744da89bb135a15bc6b388e111c658cc4258857137e589436994c11362164c4d18d6512051c76010800f023222cc38e892714a51c7668585d50bce1c74516832b0ade0dec52090b31a7a4204470891d073e0e644258a45139258946b28a36945b042479d4927a18a28ea483c6f31aad23de99a85c4916723dc2ee85e711660c6c4938337120e2c6c50686f31a221d0c1bd90811ae228b2688c5a12b052c6e47b88b3124e0cdc483831b06f617542f38715163629042bd83c9109e42ac0b4810119da41844b74b1b8baa179c38a88f71166249c19b890706360dec2ba83c9109e42ac0b4810119da2c6c830897c963723dc459892706360cdc40f8907830e241a516c37b0a0235ca493c31b0baa179c38b8d771a160dec4938a4121020e746a1492786f6249c4dd94a913ab5634855834b2501249e1bd9081218a0e7458d48b3916623dc0cf8187124e2754678932f120d249e1bd89bb124e0caca1349d986560c944d149d58af617542f3871706f60f2ca5d884f1a1642ac6ac48b391ee0dec0cd89d906aa0e3caef8187120e22cc49389d512fa0c941e29499109a28b48358d7114be34449e848b3833623dc4ec83552bbe061c48381990af60dec1e588b32975344e36b825c93df24b40eb816a925b0284051896c91ef27bc49688f7030e36046be857b1b12344ca2988fc9a274824a5d86f30dfa347c689891c9b130deca2549759326031c48b48f7925a27bc6c08d7d0af623dc830895c91ef24b44f7818711ee0deca0a89751b0f16644f348f79b0215ec47b906311f935f61ce839b030e23f2689c11519db067c0cc91e893df24b46b889ee949b135c3e949ef93de26ec5268187124d2936195837b19da35ca4f7ca4d125a27bc1c78d4b124e0e742cc8d131ae61fc4838942102ea275408d8d749ae74cc45164d139ae224b24f7c92d12fa344c51689ef1b022672689c92d12fa1e842d1837b1a26061c29c942f124d344e2bf81870b8a249c25b94d293971ae437048b38de6213c45982d892d70e64a02940e847b213442787ed215608f49d5492d939624b41cf85e70bba1d040cd819f12d60c6c19583150622046c1aa83b713b2240c4d892e520da51ba4ecc19f0332344a4b5c92d073e27644b58a4c93b324b41cf837b033215ec6b990810cea1bcc37f810113b226c26b9c39f12d524b62f385dd0e82297c496819b033e066418d832b062235cc4df492d8af606740cc943f130224b4855907d24e2350442c809b0cd235f44df492d86f6213c9ca892c93b30cdc16c49cb86f6067c0cc89cb14be27646c283991ade420442786f30dfe42ac4df817f02020b6c1c7940f1301272e1cf8d8707ce213483592e52582272a6c3c32513aa272c392933e9b0b0c944ec4d718b4635c26c0c5a3269535f61c7825c9af70df4a21876c9af3105c7614d7782ae41fa6bac19b033e066419b95191ae70d546894d3d8ada0df41958d3d10b135c63d093e69adb4364b124d6990ae57826b3c56d05d1352e0af8d4a8fe7047c3f94d65876e066c0cf81471b0d35862c39630920f0e741cc89069ab729244d88a4d0ada1bfc1744d5982fe355e080907e99db42ac6764d5586ee0de44b04d539e4a3d641598f429aa302840b24d4b8eca0efc85d4d47a9524f8c4b04d43830e) (q (ReplayFast.packedGroup 6 0x535c462808513be44144f883d380ee105c716418f804226c40c788b314a60aae2c883e8831f5784427907d21562134835837d004205f44d8876104764ff4938817f2122350404e81010de617d4676818f05561fb432c867311720b043d941c5838a21320c4c57d09a217120bec1890bce17542f185dd01aa25741ed83d107a605f46a68d4f217525760c480210bce17542f185dd01aa003c00e818d015e22cc48589ff12ce2634063940f01423a0c3f887a120e23d2c5034189801e005c00e895d163606244b3898d13ee02bc05080d90196421474187a1140d06260af800f003a0f6c1e883d3031242ec0578977014234da58dc95d030a24aa4aec02116822c6c2b7895d20c625f25a0cb1b004225744ce4b1b804222cc4cb897700da0f0c8428a59072a352a58bc2431ef125762b680212b62163c261913907364dac4ae49858ada29242c784c3113a44e483e839b1ace1bfc4c24a5d8736294637f94ba949315b450f4a37a0d641c42cf8a3702e929162b692d72609290e838895694834304b134a3b86fa0f2c427907d27a928de97e93d09463492c023850c945b4ea49b88bb4944f1444b044a1b8b0e1e023c8d2f126761e422f9c1b10be51846031803d0c2229723d8c0f300aa1ec23e7c29f01fd0fd61fa81f30f9d1d662aa8553228e1d648f946018c0618043bc480d8f4217122fcc4790bf200c44069656942b0cac47e49eb8b4e27aa17ac37705e9264e6a58992941f130c6c949ef8b0634524a4c7a716951fce1d187f280a700a4029450f8b22143a49ec10912910fde01b83f686470c8c49e49eb827655724ecc02922a5273e2be8d2093931e6c5284799877a1e624dfc57d25890cc61c88330937b180c8c6445b86c2116a4dac19b2c151a0e3419444838f064c0e349ad8ec64fca4d4c3a128b117ae3b185ea85eb0c7417a49a38702425a4c9c15f1d2d2626a3095b891230ddc4484983864a5362153c345054d26062ca94fe92eb0e84a63496f805238c24b6c3932ac9258619f946888b70dbc22d49598b4e25fc3ca494b8b4e25161c683b3126524de15086f092671e7c4c180b6922f1e6c9fb44b1873614e429e84b1106621f41a3942c91fb26f42d948ed853e04b48c4482f8f3a20ba34fc0a31f1d0ec62ce94f0862315e4b0942878ade08561bd95f882fb032c06488fc80430c443b18021072605f485d828b276905f61e883970d3e0eec1db83b1050e00841c9819d03321a3412e8289013623b40be898d1312085449b417d82fa0b02476ca071b0a15bcb09417d91da1f6c0be43b18622273c1438a5900da26d44fb8377063a0f14426906b07610a1e01083930ec6245c1d98a430f3e0a1c85d910f01be34d40518944922f00841c98d4b0d3d0086007801d015e00821d8c2c1132d05f626186ea804305f448b83b10042161c18885dd002e24cc0368977136a1a2c3bc80a112960caca6b8a15220a13044ac84f91d6e05444b0880b25c23afc20b8a4892c316a42d58a492c5229624acc49b2a2e253c7538ea50dba10bc756494f82ae14224a5c5d50bce1c6a499c4c302fa4dac1d8891706f615bc00b801d2bf226046a593d907221c844b08d19023604cc448896282fb05f44994917876205f401083110336067c345879b122e51544998d55129625dc4da8a590b364214aa09629065653644cb884d1492273c1dd906b028e4c44985494b82fa1e6c4998927127716441cf83e892670c4449649178042161c345879b062205f49da8763033a067c48b806d07220dcc1cb89270b220fa44954917862217542f3871b0f020dd448b892d93ee24ae9b58966922f245c493839f0796213c85593711a8e25ba493d36b1301245e4da8a3b14b215d4084832b0ce90ec634f817dac5e00863b1892700420f6c1c683b107a242ec2a893370dae0a14ab58ce88043005c00e817d0d3e00841df85ab122e054468d8182922f1a7c01085ab077e05f449392530f361b143cb469f86220632010c15f02fa00844938763033a067c496869f07220cfc1b99253077624ac36e84c71d891a7e141892b0d3e0e1448b492b92da278c4c9856f20c5245e263869f122e364c4c649178ad6066c0cf89b12c0626fca4c831b27ae2d2234fc96713624ff20bec021124e0c443b1828f031a057c1dd880f21760e440be8961126625b44b3898106520e7ca74417d925a05f44a289e313520ca469f417d851e0eec0cd819d0ad6131c34f817d0d9609ec05d88da82fb066c0cc8e1102fa3de234fc93f122e0e7c4ac40218622003c00b8021003a01b44bb869f136a029449589f70336067c0c6893b129e252ca4c831b063a4f5c4e7494b833e0e641cd89cf03a2265a49dd3f10fee209c1bf81a3065209141a6949892570c440ce819f071a0f44146892b129d249e0aa893b02b601d41888927125a252c0788975144e13240418a0e92eb131c26280831429252e49683110fb242ac4ba894b136a4dc44b04975944e25b42b793aa92971f64855894187024ea249dc15b00ea0c440aa8927125a25044a78945127615bc1c084c713dd25060ad8155124e053c3b1894107b60e341e880df217525060cd800f033e0664147918906463a7474881eb1d5a1b7492186c51a0e3a9c2528eb086472d044d383231345249e0cf819921b9245e4a7893f126625144ac83790ad6580a188c18b25ce) (ReplayFast.packedGroup 6 0x342e2d091b29a0f0f5c01284070a11340e022908e969313045a44cfb8f4e4f9a67cc74d0a3533d621084230b9a00242074cf1881e26fa510c7a108424b445104ced8f4e1712675c63705b933a6206840b0012495a4b8c0c912e1330e390851a94431abc1f549ab8b9e11ba4d3c59f104123e60678970901b1344406487da1660cacad5480d901a21f41f183e1030e24a42c088c1125e1d844d589190f4e17149e785530aaa162c2d088f91442269c48f49ab94a626aa636c40127012cbe0a3873d2a711f4e38087d294a712f4597499785320cdc997480d94a626ac43e8187125e31b42d1857d101918d61fc89970de652ccb2086690c6a451a529c57b0b36294a636ca57123d2d3e192881e94a7294c4d5c18b10fa26860c3890c90fb13444d0887d135623045a749ab934226ac46084b7169303241ce8970965f0f741f093310af233ea4b8c3df07c216744b849ab873a16744d5887d13420324a2987ff100642ac3e28b2f14661e9c9f393f70d1625242aa839128ea026c4e092b3148d26ae1ef83e1096e16740648971a206514a43ec9a10f4e167c1ef83e112e212dc43e49a78aea488c9f1497192e2167c1d5876128a61ffc2ba89a692e326844d593cf0b0217142d085550aa60eac0c58a2112e227b4512d5d528a528861fc91f3228e0554b069372935726845a485810b8a16845128a21031622644f2962913552d26064859f0ec24edc3ff8579134d2cbe1ef83e1097a12ba43ec0c9095e21f440393b694b349dc23e49a193422cbc5a48a58969715fc6614b498ae61d7c1f183e1257e235c2ce882094b329642be8b49169613442e285a3169f062c5044b4b83161e845044b498756167c3af83e307c215ec906945296831cf429949a18b3a2682597c57b07c60f843af859d0a8e215c3724b1b831627ca535c46b07ad297e3af83e307c227cc2bd8547100e538c8738a0913d62712423d2a5108d29660c589ec94af0f741f186fd0ae645649ea4a538ebe0f8c1f08d690a8d1e2639683a3023e1e224d0c18b14020deca17488d93422234b1348498ae60f741f183e10ebe1bf495d8848896316a497040678c6e019a1a3c0cb0736130c2c784b12272287c1a3931b1135293e71c915e947f1c2c1074a07895a060a4ffcfe31cde07b47dc49f7ab5a33424f8ccdd19ce431462d49e3853228fa4efc8bb0a7a08b24e1c20b1363436c4a049ad87424c7a4d3c3e107c61f524d0c53b0a721c9428d499d8a0205924cbc5832872424408088e12956484233fc67f041d2636afd95188917122ca3048bb8752130c35388ba930b0e6c89c420b8ad6082a4bfc3792bf1003e1d9838d0b0e003a4bec06d188125de119809892cf011ca6f496386be42f24aec20928d924ce304865f041d003e0078932928b003c4a2494b801e252a4acc00f12b125560078a4e8fa3003c3e84633801e18ca49fc00f12fd1976007865c905f003c4174217801e085a496c00f22f5196e007865a9257003c6a2413d801e04f22f5c00f0bd5155e00785568187003c06144ad801e12b2213c00f084d249e00789ac87e3003c1f843d9801e0f62485c00f274d04fe007813e87af003c1eb43c7801e0f1a189c00f06250bbe00782ee85d7003c17548af801e22ba158c00f056108a60078228841f003c1074025801e0092462c059237922ce4f7855b23e51c760d182b68bcf1a9c52b45e38b0e54f22eec56d0b1e12fc00c45d5873a237a2acc6db29610c8e2548e70860b0e4438d419fa7be44620cec3630ab21e5a0cdc3292931066675b8fd308f23f920c7ce371f3e3dcc0f48e4e8043079c7dc401f9fc63e7c0f58f72803b3ed47c181e91cd1005e00f8f991ece07c47c5400f803a005c0c7800f04fe0084459857b033257841cf885520c2212c52489768333249c52c401d801e0a1400e89f7002e281c13f8967031e503c3f8907129c6061c485401d801e0a1413f892a802f003c13f82851b0224b40078d81050a06740cd86b3077a09ec00e801701ae05ec010827f276a067c2ee87650baa179c24b83951aea0dd40c781990ada0c144b183990cb10c16010800f050a09fc6c093b5033e17743b285d50bce0ef424b936b033301b41ca418f801e09fc1418285004227fc4aa897d031e3604529832f1a7d063e0108a5f001e0a1401089ff0e3a003c142802113fe0e7c13f897d1a6623420becd2f07990356064859d14d5003e007876502fa0a2414580210bba17542f3819f031e263449f80d502be0efc00881991386070c19189a713fe17540cd85e70e2e0d0437f8f9a833305f4145818f001e03540cf8289127e066c0cc93d702b60c1436d8e2e81ab05f4144828b031e24fc4c6802113fe003c2f185dd0baa179c0cc80d512160e9c06388c50386270c1dc818d071233e43d087971de21b145a748c58516066c77e87a10319063e007817d05160084459818d06f6352c1c7818f133a1c741cd87b38ade196669783ca831f15ec459818f132e0e6c68194ba831f0dec4c2400f82fa0a2c010800f140e268452f911910aa212c4598a4914b1003e0be828b031e2634145802113fe003c1c4857b033a06644f1910f2752028c3fd8f8f11c619a412e838f10b2269a007c28b004227fc1c48289127e1774007801703321a3c16088e9215641f4938817f2122026c08086f319da269c59789a30b06))) (q (ReplayFast.packedGroup 6 0xf84448c75f0b1e48e2424c65d09022442423c87111f1201e1a791369003169c1aa835b0f2e4e1c4ac470d8b4e13742c287630ef2437c386835506b625649c287968f93183c20546818de6278a33cc4811412276ca9f83311381197605b856f0986211a27bc79f1bdd120605b85910ade0f8c1f0876124710c4e2c282b10ef108b6878842900d60d4a05bc22d016e296c2cd822d090227e405b8a5b06f60e7c27b831b0cba53c41f3915d0236213434c907120d6269c9db930b25ca15d42bd857901761c843938a4b147a295451489d10a6648244cc90bf062643fa32ec4f7063608b424089f9016e19e452d44f7845a12044fc80b714b613dc4a8832f0cba19e633c884d07cd19e61168923090227e405b8a5b073e1d841f183e120d6208498592e50aea1c843938a4b147a54344e8465d845a12044fc84f712a20cbc05b8a5b06f60e7ca7883e722ba046c426869920d6269c98592e50aea15ec2bc87210e4e292c51e8a551452274451b853321fe345c31d8143046a0ac227bc22d09ee27441418999045a12044fc80b714b60dec1cf876107c60f8403689e7079626dc491884d2c5204cc835882114964c2c2ba85a90e4246cc51e44f7845a12044fc80b714b60c94393895f261512d61f183e114a5120611684810af629542bc962f1451120611683e107c602dc52d87610902151c403818529c6248a240c22d016e166c52d43b187c61f4a05bc22d016e28f41f1806d0fa626da05bc22d14b229542c283b113f20e343cf877d11321c1c4db822d14b229544a285ab12461e7c1c6877d266e182433480b714960f741f0962f12a619e41e38a2912f21abc2bc80a912aa12044e8886f107628421d8c22d14b229542c280b714960ec425a89d10e5a1e6c44c89b70526200449193d9017248b431882b10d7e1de225ac22d14b229541d88585045a02dc525859514b229541ef83e10f3613dc83888cd29fa248c09980b906a61a6405d84b489ef21341bd822d09ee4e5449144f7845a296452a879b255625b44cc950712f113a62ca83e307be0f8446688890a3a046c1a9851b01761c84a2784b4876308b41958325136e0cc44e840b7816e08b452c879b14a902de11680b70b4e1e541d989f927b2248c1de899913da4ec20a9c65f21bd02de116873d13a21c8432e811b016e26dc52c8a550b4e13dc51e8849112227e205bc65d0a4e169c1168a5914aa1d9405b8153147a1614a2a938b19e624fc491865f02be159205bc22d14b229542d3837b070a27e44bc879f016e13a4355893e82a715d41168a5914aa0e4432e852b0e7a274439c83b1127e0bac340877b14361e7c51489f913da0e64b0992c92932026c42789792156054c68a43b18cba046c116873d13a2169c52c8a550d5602dc4fc89ed0f920e641d847c9826a248a340c3dd07be182c7f7465d845a1cf44e887330e72296452a83dd07c22d2451e85750d0245d4355893f09ee26dc1c884e905d619744bc877b0b0e0e143348a290152120491d887489ef15d41c082930e020c8408487c909ed272614983212b191a061168b49147a15d439e89d10b4e296452a80b713f20dec4f68399139215342c38a291ade584ca4c884f013625e485594a902d226dc0808d1504621a043334d1587261ce449f82eb0d2606cca3d49c9845a169c52c8a55016e27e44f68b49147a1cf44e88739139224fc1cc822d1ade213c85594a9136e196c34886931a2927261168a591392295268ac979293228a267fc6ab13912d261168b49124633ce11685a70e7a274452c8a55109227e44f6837b19fd2d261168a5914aa169c42489f90e7a27441cc89ed0b0a137439c876502be0d4c2b294e9145212c4234806b220a0ac40a14b1b89ba16ac2984a5f8e7a1e6252cc22d14b227e4036887d136d29661168a59149615ec3af83e307c2061449185991042235c0368859136d13de1ee83e3021213da52cc22d14b228f44f589d1030a248c1d1806d136e55348594a59845a431403689b6934f0f8c1f08761134d04fe2d4813f030528d6118822f254d28ae304871a8cbb1e3c32e4a0186a612c40358095095a0362279c3dd07c615a427986d293db08b418d83250656274467989b693cb1abc51a49e1877e1cf47c849c5877e45224d0c58f095d222e1f183e10b66222c44d83491041263e18d8a2a92e315b46b68858911b1bcc85b488b87c60f8447e834f247121262c28944901b114c80844b9845a12ec491422d845a062c4d0822d031612e4504880d13c213044248d81131d12e611684b90316222c4d083df111912e625c822d1635222e25c822d13e61d841f183df07c2165c392888a91f30f741f080a30af211f2424c3a711f112e60c5822d1092282425c8187121a27144f68575108f0f8c1ef83e112e203242ce834f108d27164f58b49138912e60c5822d1092282425c8d7113c912e60c5822d101a12e44f04849831608b442489e50ec208b440689e1030e2434262859f0af22962424c22d0316166c2d093e70f4e2804289884913da061c52f890c94b30f741f183e101462962688c469041d2d261d1897094a705fc2bd922292230614497422d901a08b40c394b91221241e83e90ab02fe241c84848ff8f4e2262116c187045923d6b068422845b13045a48a531232133c1f08d71204e24bc36d901d0c8a23d4116828311fd) (q (ReplayFast.packedGroup 6 0x1e0c4bf8286921b2614468480789da24ec27680ef100e24343fe8a11901e0632486c9c1016a03bc4868a110f3602e426186cb1d99284666787c12b1e2f12403c27f098628442b78c0906f6201a508ca290b6d28268559330921b24342638ad914223022276c0ef09da324c5048a3d194e19e413f8bf4947b1e6c9e78a08855320941bb839b044a0aa4ab84a37a9fa2ba2276c0ef0ade287c44d889d215621c4276490f81e6267a276c58f0ade028c9d48941075e4df444b8465069230cc334882128aa13b464d490d921a243c9fe8ad8934f0de484d499f824e001e8d18006850f0a1c5e2491f933e4f422f3cb2b0e4e2d72077ca3d031628f4077891f178632945218aeb146e33942f389a7182d28de0778a43147a28dc6b88ccc9487061c51ec0ef1467247c670936b1785247e48f818b146528de0778aeb194a0dec6c08c1707364fea519c0ef194a03bc51994b915d528ce0c3891f8516247a4bcc38102d5247e0778ce1194a25e448f86ad15d5247e261891e9453436c998497981de25e46524a118b26276e1bd89e692f303bc1bd8ce10ade305c4a2c39b0cb1247e0af856f06f657e467287650b1e287c89c88a70732215c63f83cd213a0cac62a417da156227450f40ef81de062c0be48478cd2545a398c1c30e6105f6077817d1b02211c1be857b030e24a483083cb109a41c413f89089233101c28649058656536a423c0ef02fa360465381871586538c3ff90ab281e09fc5ce417d81de05f448c87c1108e2134838906b030e27e4482894505822a6248cc37d030e24346b8891f280e246248fc91f181105f60be8ca717ea03bc0c383cf158505f60778d7117ea25e464940ef82fa0f0c077471d865a1c720bec17d01de01b443e8c528ffb4dac5e2417d93b615b43fe827f05062844197817c94234dac58047fd8ffa03bc60a839b0af601b45288c528f830e7c3e047fd81de0df4508890d0ff928465148a1107364dac5b74a2994220e5c1cf839b073230645f38a2902660d4c3b2838f066e088c034946690ff21fc8ed4a2990fa2f5a508c37d0ffb0f2c3fe885481df03bc14289db9946276c504d36b1739276e13f80ee9203240450f49d18ada278a4dbc9d10bd11ff64258a488a3b287c3fe90e68417274410540ef81de061428e806d18a61bfc145894d17811476145851d15322dbc445c59326dd14762b6851d0986222a28ec5930a39222e2da93691136290c54340ef99462fd44db8a09194615b434784c30196287c4ed8891113a228404d90ab20fa1f6ca6b817f10b242440778c89020230cc3798077111528265078b9c93f303249d649f39afe450a4f6c1f91c85276e3828c9a936f26dc0c289db182a332c57483a707124fea4edc28b13b5278e4e88a1e93b7270428e80c9098622424e8c89d21560bfa4e0c0a301422ec24dbc9b719251f2e2c987cb12ad26de6518bf5098e028c0658890934f3604672839f1239220e25e80c9110526661ce837d07962616a8d884c92f3032c25e895f814622424a8c4cb296524264848a86928b514c576492f8b364572494c39f073a2bb2491c67310ff22f443f47b1884e4f62007c00f0f61022600780889243003ca7a41c7801e071a003c00f000d1ef600787bc90ff003c43f45cb801e172a454c00f11511eee00787ba8f6b003c3da491fa7f62a6248cc19f15b12446200850c921b0e741cd8a989213538c5e24905a76e482460c48f988c61272448d05d24e1222eb1b8b38910742bc9db487b8b86400a424c68f29ad211e88c95e11831201e2c789848f830e6c60c4757873608949fc93e48dcb0a4c96e46bbaade21ec1604681a9d64b7233cc4c313bd147654c8a0f150d023e047837289e70e3c0d582991a1d13c63e0885889d34b0c86c86d2896b525c44e4481909e1b921f1c6f3118d0f860db92a914610f7e1be92b720ca53021eec16f2225041e00786ff00aa42cca1c88e101e6041c3fc812724e2481c3f543b18ffe23a49e8946f0e42046c05942e78f3618a2116c3fd26e502de31b822c801f0b9c1d883bf001e02dc2b783df07c21aec2d9889b07ba13a44f9914901761d5a1eec6bb100d0ec605b858f090212d40078a09148e295c53083b1138202dc2b783dd07c61b4c279888b113a040418d83251106276c34084f0896b120435d84b5001e28241bd80b70ade0f8c1f092390b66222c453834f064a215c33c44b5801e1204504837b016e15bc1f183e114c21d7c25a8a330d76147225ac481096a2982403c37b016e15bc1f183e1100e48e23abc4c321e51aee2c780b68cbb02ec879451d904212e63f8889b11ae49c47f385b4896b02dc2c783890ebe02dc2b783e307c2208425a87f11136235c08092710b6a42443b7809b096e1bcc334875685cf197405b856f07c60f8417389210972224449442e78cba003c486837b090224bc05b856f07c60f7c1f0858d11ce48e4445889b114e0d3c18d888910ae1474acb811b0e420b9c48483b924d254fc48244b9816e15bc25c8a1f0cba003c4868481125e229c42b8d6f13d6242225cc65d090224bc3cd865d123e02dc25c84f78b1e1b4a25cc65d001e2434240892f228a242435d88a6801f197405b884911f2061449484f70b4e003c48c84b90b6e211c44e44f7909223e432e8185125202dc2b783e307c224842c684f7247123e605b856f07c6) (ReplayFast.packedGroup 6 0x1c6449392bf0f96178451e904e924f3144b198c4e85d315bc50f889d21564cc44538857113623342c785a9138a02ec17483931ade04d4259891718490ba64e280bb0ade287c44e88a710ae41f444d88cd0b1e16a409a82e909671cf4259822a85d30ba44fb415382a6249a512c73d062923c620a89a0908b050c98692148d271c84afe8c4a896714cc34c84150965171e2d38a5e8a832b04a548aa0800716b4001818c85eb264456040038986000c26e85a902be00042d685c7026a24a48cf84b1138a38e48a487210c6e4ab43d783bb2a5e150414482f48b8f057c3468585072618a43c0879b026a09fc51245418b0658ec2b2849109062752001c4c3000504964ef8a42800723c42db889d2156000c09a868d02de1a4c2a08aa908e21dac11d85131ea2407c42285c705be04922a0c54116a923c613f85ad000623c42698aa98dbe4f3a478c0030d2604d41c9868d11e238e449495210a96156c3c0908f2b960852478c845042b15bc10a4845a16e161c94b93592b96340c24e4693938a1e6c34989288f973174a548cde80071c642d680030d12413c811897f0f5d000e09a87190ade05bc11d85130b5a1f2c26984710d1e09fc4bf87af0b6e411c8278f5d113a229c2fa90ab20fa215c47882df00061fac42285c723b64f5488c95f5182525fe36f8b428f9709fc09a815f00022aa433e89c5077e25fc494955b0a96156c3e5824f09392aa62d687af204d25fe39e8ae88d270e4c2a584e30efa1a4c86f4929826a16a48cf8ceb0a5d16e620885b88a8325fc2db88a10fb62274855856f178a24a210ac2150ade2ce45eb8aa90b6615043e94bc59282588c0848c90925325fc6168929185e38e40a380a3075e02ec075810100ea01dc0ae833b16312d5664c894118712aa644e90ab167252a45eb4a3d8e9e57f23e5c56f0f9613242db889d114e42ac83e885711e323c49ea94a913ef35bc61548f185d235bc63c42e995520ba23e5cc2306f62f841e4884f215641f45e28c3d05d11a0626387ca85eb15bc17a897f0d02164451e4681993230e46348bfb167e2504149831f0d010bd62b782f50b224c2c47788f11096215c4fb85b485eb58745eb82f529d2501c1948b1485eb303463a82f516a92f5e625940717b90bd60e182f4978b32cc4a08c42947b16d451e93da9787328461c90c5195927de2d684c713ee4464ace4bc1880211725dcc03f21d52e764e28e390e852d760b08efa96b70c746774b49a39e057259cccc91942501c6094985930a02ac0124b2b87e2083c0d9923e96033e941718fca95db533ca264aeb9d9639840708f1295d314cca26929306a52b3e3319568829305240a080249587032454e4aa990b20df437e94c1184d29ae2c784e894c3430c18c4689a32630dc37e8c308cfb0efc33e8689127e256435e944c94b71aac3334a598892057252bc54b24b129561b393fe86330a6418c4985930a00924f6c9ed13fd294e14c873f002129460658bfa94971f7c2db44f58dfa13d2523c4132506181430593bc94874ad45ef4a3d8752588251bcc1327aa307a503c3bb140d28a6926925d0a0d28963b185a909ba54e425887070aca18dc3a182b11c7211b4a944a09840e15924eace631e2a0384766499da70e1a0a4c2c2c9229525fe26495c2920b0a7c18746f189c61bc20c0c13b03011c6e09c89048d271a4c38d493188de177c2eb8742925330c4aec8c20921b15a42b58ad692130c9c96e4905825e0092011c4bb00460b02441c06b0049201e14582348f670e049fd46eb830a08d22c5c0ef0f5208d2143c427251508d6077823525ce1e9c375868b099e4fdc1ba8391050e162c4a48d712c72026c1fc8883120a24a43d9890d100d24164848b8117721ffc85592b291072e745618c9b194e511ca71480795520d1c570458b81de08d43d386eb0d16133cb1c8949008a4b9cb06842327ce162c04d8d71050e4fdc1c888071252220c498897f296a2b3c61f80c9120925fe04d8075010a03a414189f892631f5c3ed907110a6514caa98aa891072bb465e80c92935201e5618ca7191203241d5949a8f6724c45e246eb850e201c077823525ce270444189290dd61ecc9fe8a2515b1220e6498ac31106329a498cc57068e3362403c0ef046a23043d385810d961b5c8ca90de8f672ec44418a868dd7333c5768bc509db029425e9424868f0cac4ea93e2856f28244274287830e08d61438ca301de01b46298347046a2ba41ce945320e2213415b955319c50ade0368c530f364f3c5e0832b27c908d60368c5306ee13b460a827f101e2f04671839f0b360284195955313061e144ce915d109a213c4298c7d0aea040434c906b104a20d43ed8cd7026608d498592f70e421bac37982b1056e07640d1831506762d6a375c88f28120d5c65d81d100ee2d6a276c06d18a60ddc1cd80cb09da2f0411280a10dd6338c3b086a720d24a543ab882d104a0a9a375c06d18a61e6c05c869906561d5a276c39b0726245c8aa8ce2868f0a1c65180ef199612f405193310fe21fdc83887db0dd630541a38ce3101e28da1a3d3312156213c036955318a50a1e0c687b309da0a1c1a347fda9ae27bc459960d14d50a1e2b784c3050d0d1e3d984ed01de1ff43cd880f01721a649b5834716dd1ece077880709da09fc3d947c186f624c23d9c393122e1f041bd87b2850f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a2523d1652079290e79a81ef1e4d1f2e39b955684c307bc13040ff829e055407f89848f771f2c29940c18c9e083a05ec0c1017a1eea51bd0df0ef616149ba42af855e3ca2509c70115c927fe68b8fc702762d024f6c7651425278e26e8d3a9373106c3158532931315248da422b8b4e08aa49bc4e305f522ee2e890c68f9f1cfc18a47cb89c61d0a33ec6372a5d185e117809880c3018403292e08be74b4c66a45b98e6e083a1f7c4e307dd078e0f1852e80e710740394445933614ca20fd0ff255a0c520a0c1410f9d0fbe39b8936827f069c28540218192032c54f400d80360034ab3813e80070a2c001401f803e00840f781f51ecd0d864ff89ed1c9e07c47cf42179f96079c7d2402180423e2a0d4d2730a5904961fd8456819f2c3c5899305160d01a667f893f041e1abc455403988ca033c8a640038072000c2d682170b5a063413f8445007316b40c681a906c24f3c3478617000609fc20f8039098615bc1f7859125aa049201cc38f0532051c1db8e39066e25cc0348039035645e220fc1a9098625fc81343618b5a063413f8617098615bc0d4841f06c218a42db854b113622748558871146e28f4af88721233d107e0d485ad1312409a1f7cca10e0a32b21b0c56f148632b44f18c98835309fc0d442c98b5204d450341a9800606a4af685ad0f5e000c0d485ad059206320d4c5ad03521ebc346874900060fbc2c390b70e121c3c20f818d099a0a6c0af83610b7254bc31b892710c21f442ad80ab0939107e30b84c30b6e227c3e1889b20d616b40d487af00060fbc85b870f0e121bcc3a4818d276a107c39085b9024a323c3aa864509470a2459f441f826a1ebc85b87090b0e14cc9ac841e87df06a430b856f098616dc44d889d215621c451b88bb14790ebe1c48a6a8353130c1f7868f00060e3c2d6818d138a26e43c783af0bda06cc8bc945d0d1e11c4152823b0dbe407c7bc90211cb61954339802b03510fbe1f785ad0e92000c4c485f287df000c4cb8617098616dc44d889d215621c451b85ad09a6000c3e586171fe206341f7867d138a128ca9091711f4a0a2423b81c31669290e261856f0b2216d444d889d215621c445d8a36947b32841a48c98946f2fcc1a48bf0943b161450e43ef98c631841f78c5e93ef03240658a9293bf115c01f845e933b169c9a4467b8a96507a2dcc3b714a5107e20f87ae86c304d452b93590d1e1334a7d849d133a0d8220fd0b70e1e1a3c2dc841f06c2548406c8411015643521b0c29b071e45244c28361214116e6347820f220a1a0c00486c70b7108c6118867a937319f409a8ae914ae4d64a7d84cd093a267605580d8931f2bb40c6498992fe0632493c6370c56117a2f9c18d276a0e3c4e283bf0cfa54848b88a4726ba2bb439989270be6173c32694dd165517ce399878f071e24fc008823114aa538433395a7012a17ca493c15b0db611823e5c40b0c1e262230bc0030b5a185c10b87ca91e324fc45543af8f1e0eba44bc4dd0a5a01bc8d942178b06137410b818c8f9716b40c6827f0c2e111600195ed09ba16b408a8135233e12c43698d1705921ebc3e5844505320cdc9eb44458c6e0e3c3a1952f0bbe0a7416d850d0d7206c4932844504aa1b823e5d19f0c6e16b426984c3125244149568a1913a90b2626e919f026a12c431b829b071e271433e87332a4201ac8bc82c9140206cc52d820e842f057c2d4899d09ba045409a919f21ea231c10b84b08da74e3c04192ac8c2f16b430b818c8d27265c55a465b873e0e6455d461784fe0dec2b78a1f114e215c6d3889d2156416408095e901364cc444d906b00061a4c30b868f0da61d8c85b870f0e12057c1e583cd0cb60e5c18d814714a649a2369c37b0ade287c45388571b4e227483e84c32bf228da30bc37b181a185c1f395fd076e051c4c746938cfa265c32dcda707960f341cc831b247e542c0d58b088c2f53045f145418e422bb2259c5870cb50ebe341893e85eb163c10ad4a9215622743694003800608541d782f5096615bc50f889b113a41c485589412c46040490a8abf1322439c64c89eb18c112ce00182f509ba0ebc10a815f0b52130c2b78a1f113a42ac83e89412c46040490a8861233e105431b90b3192e1d8c2c285650a16118c38390f301762e7217ac3af042a185c2c784c30ade287c44d889d20e2233485594a90a820bd406490e71942446c63185a7023612ca30bc3af042a000c2b78381143e2274855907d29522f140b5809b216604d43e58c9e875f085400184c30b1e15bc2da889b113a41c483588cd2156225c30b8c370ec616143498aa10192439c0b994e31842046c1d78c388d2713740af85a90aca118c3498c39256a308471c8147017623c4258469389ba271405d8692912f085461882150986225c61c89df04fe2f3a44bc21509861c1461b83930ade163c2da889b113a42ac4388349122e30ba349c9a1082a218230bc84505fe30ba1d7c5a709650d262b7858f2752028c23283af0692185c44b4215898616b40c6856f143e229c42b889b20d622748559331042a000c82c8101242a26e42d48d6f184a051c59786932365085610a85e18ade287c174c8a710ae26e210ac56f143e227485595e9013641f444d906b00060ba42f081350f9609fc10a47cb8d2a161c85b937524fa133424e849b115e4d622f0c5ad0f5e) (ReplayFast.packedGroup 6 0x26a463483b705320cdc09993632a324a3496f8639195a57b434684b3147926a639684a312eb20ec4158327135225d44d64b018cf22c02589c56f26ed2c269b78b889603283c5d1471196023d4212ac71128aa0954a6a47df8986032c3ef8a1e8ac3163c25f85ae835f15840d74a49898e4da24f0c4cd0c69248e2fa89228f0f1c943c344c9864a3092117c391045d0c6609e923681170c94045422b877e38e411589e10e7a051c18c8335218511061bd856f0f82237c23c9138835734cc0d5936b16c617ec220839309922f741bd88e7113a42ac9d4891717a5132669981ab073e13244688b630bf6143c477884b909624e2264cd3303560f0c426885520d6212c28795fd256a595411a8721179a54345ea44419a6606ac5ed856d06fa58cc5ee936b16c617ec2c6962509d2226c44e88a1114e2f544668889215641f443688571886359ca6086690de62f34099835301764ea482c95e917a6040404d940928522f441f684c9082e2604220854519f108be388888e835734cc0d5822f0bf62494473889b114e41ac42b850f2a160a2458a4a178e4a5912117cd37098634820d5cd33149217ec5f6858d03560df450b889d114e215ca8594c120fa359c3798c430cd242ac2b6822f20b257a45848101013658da0d5c38f06f6239c44e88a72156215c82c950b298204045898beb03560cd491b4a499a3e0dec9b584c30b1e292444e870516da41f46b386f30ada0f0c89c839916ca0a6419b93d725be447ca6a4bed871e239c44d889d114e41ac42b850f2a1635bc60f8b1517da06ac6104d37872233fc3cd8d3701710fa61cd83e89a771c949ee4d378d5e0bac681877a9a6b137409a84b10da6467a699c56f0cb30e6c1bd86589a5f1ebc7f54d278b1a4da2690c56f06f657e49b58b749a3f4dac5b94d1ba6e22f2a68cc4c3227521de50f8877135d21fe32a887e9a2b1cec39a82ef1a2109062bd875f1a4e017c12096129a0f160c68341f183e23baa688c49b223a10146884cf799ee38d47c481f11ec9343e1ab921c9a130e541b94d038d7e1b5405c4cf799ee07ac0fb8e4099ef3edc0f48e6c99e733cc67b81f303ea39aa67bce4b03ee3f7a679cf6d1f0a07e47194cefac32396a675c049081d267e4cf8a88973b2a244cf8aaa929f055cab1894e94c71d1449ed52f0c6e12c247cc35714c50a7e14f810f25d920f61c28b9c8f731ee441e8908910315d466a893d09ae026c44088f9104130f6714895486271e6c67f93d9017218c41894b0f8f3633fc61e8b0e99cb2c841498b2c99c7042438092eb1279218e2ba8299246e0b5408086f310c5338638081092952434c9944c5798ae0ac24cfc1a314e514fe24d849d080e11ac01242a9a1564eac0b2853f05510416082899e832f0cac0cb4ccda1120b0265ec725257a5422615ccff25164d242a48228901b00941eb880c8e1b119465e470783462cb2034ccff0f361c340348959127e1c1c8b74b0f99fe1e6c18982b10d0a33341e349e5985648223bec79b13ca2c3a07accff0f361df48cd873b01e933661bd909899930dec66447c18af21f02636c37b18d9335e1c0952a99ab4acc974893c88ff4c5423f410d821a0444012470d89ba1c32667d4f92951333621392328fa7135c3e94197865e2c820cac195032e1fb2520c6ff0706290227ac4d709e9332e0d880249407135c5014cc9865e54b265ec595269d20be1c8882e994b47048a14c9b8afa142a2edc39b0bb522961c488a499271a641994c7f884e4fa263ec57b20c131e61238329104a33da63ac3c721bd31b6a5483290a0119de054867727e13176207800b0012081a62bc4610c5a1162044c0f30111315637f832b291d314e08d8d0a84cf4b6c1334c4f97c6283c5c64c4b873223f2621c56d2aed1df63cd8cff0efa30f62e68c3c81eb1cd421383c701e930f63578954845f0a6409e838f045d30ce0508b8c985741cca834c27a7e22e5a611c3352a3117a62c791350bd1308614c822e94c30e3c111495386864ea2492c79b124a33fc9ec80b90c620baa45fc92512a633fc17585490d5e34a2117d07d215622fa09ec1ab0eca0e3c111822f07720a640af928d036606c4213813d289a29841a94bc584662f1260cc36706b20b5a15ac35105690a9e1539570982f4fc45b74c15a57254245484be78e4a57c25f0c399073a2ad2083d0b311ae41c4a378107276d1c362c2938b0e192f5e1f68458978b0ed48b044b9871215ac25c42678742070c133408b81164ad23c3c59125aa1e1a5ced3f1015209225aaca0f15152d0e1c384e896831e8c8a247138196553a332c66508dd045e3898117237d078e0f1852c8ccb19941b9480d8b0a31b2403c58f0bd315ac2f44611806e4792034c79b00d10fd6224880c805700ac1fa4205840a184232dc39d0cb517ee001880687ef17ec1fb423d870a08f2391c60f0e4517c62f88d0896730e74a784b2f8ade16c23c0c3930d1a1e02595c39b073e0e7454f4b0f8f3633fc1c8877d05d6152c3bd8685078e24fca6148fd8ade0dec47e477d87220bac3be4b07a7e22e8a337c39b0cdd23ce16d8669280119be33788f295d30e6c46844db814a3a8a138ca0f173503d61c8870f0ef5029e84880a701ea042c37a827109b52aee200804c91472fe45b38bf10b1e228a554c46d2c0d297e1c0919c94ab50ac0b54a538712)) (q (ReplayFast.packedGroup 6 0xc05a80a31db1029e1178271014d06ae0f788d4821702240ba40a7801e08bc00880030356071c085856f0006163c05385b3070e2274274907d0902585426e811507c5071e3d180db01963c82085d62f021506ae5078a828217000c9b58a8a814f19e4546400f801e08d204fcaf327222a32011c56b0d01003e007802319b208ba02fd0ed03c5008e1558023143a56bc007822f00be1a04117405f8b26000c4f98b9880470aac117800f2bc64d5a007c011045e0aac01182f7001e17ec337837d2c662a344cb81ab14f9003e1558011045e008c1db84eb05ee029cad9839b122a58cc56f8997156a0c94b09800f0bf62a0a007c37d2982213c855817f005e0e6c192948f0dea017c2fa884d107620ac11282410cd6027c14a810b038e1f84132800f11521cac17c43b785ee0e6c1db839b0b1e11021dbcad72c66207c56f83250d250bde0538add2b660e6c1db40a7943a243432c402380220aac55f822f00462b1c17b84eb158e0e243af856b0b1e119440384b910422274855907d02d6029c0b442f7957e2b0495f88dd110a1bf41c4856b0e0a13a44ee92c680472afc3be8a1d15924d4c0118ac085570aac138822e855708bc008823505560bdc001959f1096215217bc2ab158e15b417b84dd108a160c4528abd113a158217bc38914d62b02155c4430ade1df41cd800305560bda240c67915cd110e34594550efa2b0456485691a4a1df43538ac8876f12ec2c7960085ef418c54642718ade4d5a135cc27190908be059822f16c609ac1458bce84d702cc00886ad151d08be059801111162a3a0eac11102b904162559238816709c41458011016609c40ea833d071608bc1358389022a164c2b685b31136227483890ab20fa4b7c9d4876d05322dac3798643020909ae44581d4845f164c9b58a5316d907569b5822e835717a4a604159a1561202044c055011205a2059c01103aa0564059828b11162dca059cd492c5e09ac2b785930b662274855889b20d602cc14585930356589c17b426b8ade164c2d9889b20e21ea407a877d117e04162c9936f16de50845b240b38ade164c2d9889d2156226c8388513000606ac1d5937727ba4edca37872100aa046c0598be5130e04145b24159953a056454c858d2c5e2a542638b2f113a42ac9b8822f851629e20acc77d00062a7c0ac8a7883ab00440ea822f04d61ab45fc43458ade34ea135c6ad04d50bde60b8c0884d72fd4135889b11cd09ae838906b2842589c5ef80f517f508be5498a9d15321634135822f0b6634ec4538a9f10ae03d46b78a90845f15ac2b48a95045e2a5a135c399165603d454841d580220754356859304d504161c293ab013e05a4017810484d7000c9b78b6683ab0a6c5498a9d072228743be8a97153e2cac2b4859126ee59549ee92ef15222274390869905320cdc09d90ab062a23f482c832f0202299c505826b12c2074c0ea8709004a0f1c554820e84e300448904255866e04ec39f83150c7614ca115c3f929ae1dc490741aba6de2dd20b3c39127ed004611581ab002206145e74011830a059c5fd859100222fc4263856b04aa000c11a85af1136227483590ab12a64b9212ac16717f616440088bf1098e4da45b3416780222fc405184c70ad60edc2fd858d165e226c44e883b111242ac17f816b02ce2fe41a18345020209c45ef872d26c202ec1a9811b21460bdc5f9832704aa2c2a1dbcbf1098e34dc4514011830a00445fc83890ade4dac5b385fb0b1a5894274889d11422fcc855907d10da045493890911a82026c3798669283a58dc2618bef161601dc20b8442802315bc0af87630b122fec2c8936f26ee2d9c5ef90b7076e0a6419b863d27ae1c3c3848639002116261c889168967176497d422b830a08ac37784b30bf606ac2b79625113623342c6823b0b1230dc3cd93cf01721c4c61745898986032c2b79625113a41f4855889b119a26942c6858905fe58d40bf8d41186230bc37985f50dea0404a048c2d135e1a9443f44b3845606ac0c284b28ddf08ac0d5818510910a8e37782a2924b028c0508b7c9093283c5bc47df882e40222d8c18f25460d82259c67918710c6605b9225289908ae0c2822a84ab0cfc12a4271871e0cdc18c422b835612cc115823504e20e3c2d88a3d051224942b7858d0b66226c26180cb13a21f7c9b080770136028c4ba8c611092317a4bac72d12e927462b7858d0b66227483e90ab113622244668b3d164a27449388d410e5a2cd404d866929ae2ccc20b94f7130126a620b89af13021a642a289a8947b0e3c2d8822b046a15bc492858d0b66226c44e907d0986032c580872d12ea0a2451e4b0198ce4afc6314a3d966e1c1459e49a999865132138c18504e116c60af8299066e04cc31e8e2b27ae0d4c049950f03a60362258c79b113109c60d584b3045608d41388aed1a0625fc05b9455019612c4a90918f098650ac2b7858d0b62226c44e88cd215657ac9d48b9929ae44745cb8463130112c64bf8f211e163c3436484a51e3509c669b8270845706144e280bb045604d414d80030b561d940af877d2a4209c48d98d350e4212c45008415234e422c2b384c30b1e43cc2da846511362cd44ba8c4e84e350ac138858f09d226a2423d2711a82026c42349a9941e2e82259c1ab030a19e458085fb0ade589444e88712156226c1c7815f14a2) (q (ReplayFast.packedGroup 6 0x2e8417f8b9883c3163489b41d98ada15a45de41d5875634ea002c2850009074654283af151506ee8738b92836b4dbc5d041ad85aa00a4061418381460284541411f8746047c3c4853b1ed5048e28881e10c5e117a08bc51105d60782061c299026e0074086408babb6194a00ec163178900162d6818d000a00740c285ad011652da04fc21105b1022e00e80bb00ea130c525401d800a203c002801d2912007419f8185000a00ac04583bb01a2034c8e2810d022e540c25681230186027c26e80b5157624a2061c31b0b5651fc05b80c31dca485c3f38910818738bc5e085ad0ade130c06196052b46101c2694123859628c208bc0050ab200143b2801d022e06b40c2802b0e661ce4091856f01a60344086833f238a02ec18d808b0306441471784c3018625fcad1418380561ce439986b32556051405a804d080624fc22d86d512fe199c22f8463082a38bc261856f0306236c2204183909a23344d041238776057c16282bd036a125a08bc0050ab20614002802b003a02dc2b7833f238a0c6c08b897f08be048c26195a2824738bc0614117830a001401582350b1a007405b833f0636492cb02845d098615bc2da88a710ae0f346468705190d030e599878515f50076141800502460d4c0a58185003a08d42c6802b011648b4a3f85ab07760c340c1836706b2246c60c91412b360b8492586f30dce045c0618ee50c6e02e4b02845d0dbe15bc909936d0ade09ac01e8d6d1acd060e359827a82470344069810d1c79022e14c8133066e04dc1a98e3d01a2043201ec26b266232ca015c5ab0f310016002802b0532074419b8155026646240ec863d01160b6401e9299035a4782045c299066e04cc8c481d90c7a1b9c8ff8a4e8057001414c8337026646240ec81d10c7a022c0c285ad0f5e00740ae90ef0e82479c08a81110ba206ec7ee8e691eba413c7c1802b08561044b2740058506001200ec13503aa06b2002c1850246060c0a8815b02ae085c05a83bb229206b40fc804d000a13742008928800b06b405a85ad011606143d783bb229207e4026800509a644a4a3082770dc100162d6808b030a1ebc1dd914903f2144c0b7842b1cd23d7479f8f83003a00120fcc3bb02be09bc4b74183824606140c181f9035a085e2c7823509860b0c10b85b683f315bc08882d9007a057409a82350b1e130c1114183811606142d687af0306048c0fc81ad030a08d42c7826c83f3022c0c285ad0f5e048c1dd811103f208d42c78183030a09b62b784b7044716d410b82c283f316a409a9149038e24a426e95a90445060e26190268247048c045818503061f940d68745067e16b43d7904f20a21d3c7ee41ad85360b220c1c08b0246060c2c78745030a08d437985ad0f5e15bc2d9889d215641f482887252122346a0c1c33f077616a409a9149053634d41648f052b52044403f81ad038e0b7429b854b0ab6138c38a86090c1e4a7424f91c70441048e26181f90246540c08a8893118e14342a9924b140e0544a6a4123811606142d687af0ade048c11a87450b1e16d444e90ab20a21c9439683191a35048e04581f9030a16b43d78471077605bc289813522920a6c164811104da056c0c18f3f1eba39a482780f3009e048c3f5885d07ee400c925801d84e600720c1c1830b6d09b6088815d038e3d7c16c41f98986022c0c285ad0f5e057c2c782c303f2056c15f82cb058e409c266800104da1b7400b41f9830a022c2c782c30b5a1ebc1c390271fba1b7482081f903de07d47348fb52cb60dc21c3c4cd204d0b0e2b781830b69027ea81809f0591088e0e382dd014d071e040815c81171d8c1c8808b053204cc19b81370446462411981d9021a071a045c2830986022c1c38185046a16dc0c18217914e215c44e90ab113641ac2c682172572542c5844217aa162c1c64c4183914e215c44e90ab26e21102045c4c3030a0e1c3458391111e1bcc0b38745046a0eec045821702a2056c16586df1cb640947a88f79076e07dc28c8183203a40249338988842f0f8c0a7815528220b0c36f90251ea23de428c821721de40221f1c6df1f96396c36d95dc870f0e1c22184c306360f8c0c280b51d8a16dc4538857079a0d8458995d288870e1c1f183bb2292034c068810d05360b2409a818502ba00f416c86f309863de40458273042d110657c8d6f15ed0f8e14d83bb2292034c068810d026a0e442d684d30fa205741db86df0dae1dea1dbc3910ec60eec0af83b6870f0eec8a483910ec6057c4478387076f0afc13783728117022c2db43878d160eec8a480d301a2043414d82c9026a0e1c0ae803b2835022e44e90ab26e2022a1c3c6df02cd022e57c8b0501162bda1b0c0a3186504162d9889b20e20eac97793dd276e51bc28b8104863331ec5a18b9485f34d545464249870a09249d542f78a2251b4175c6390a650aae3928b30852b10d480842798a964bd2120cf510a324022105c36124a2063a08bd481022e28fa0e3c3bb02be43ec17582d6833309e47e79490814f1eec297406f80de0c6204fc4dd2865008e3cf8898801f17ec011800f002203bc3d4962f016a270406d89f91d05008e00780a7002208bc01181c70006066404f85911492082c54541998006071c238833d0b4e265c69487a3051a1e445aa86cb0d8a1afc05a84bb272206648168fa903de29920e3c4710f52) (ReplayFast.packedGroup 6 0x6d62639364824306d409041f9870207e2148d36b05210a7e19695a48523003400282f514f509de2c78a4483f315a408481f884db12d4473424b9f423fe48ee8f4c842b3ef47ec84ef1e5507e62c990d10b650746ad78abf185e325c2c984f0834f182438b417d856a09120bdc58d142904b60d1832d118504763ba88e682070bd464f40fb87560e9c5fd40f9825a0a7a06cc593019b131c08140b3801a4482049c0cd023a092a047c1630165017e195826c807b04640b080f8801b061401e805f077e16ac3b2817d02be001404789c5026a27ac26e852f001a548458d806b1402561c06c89ed01261614684408f8986023c37580fb0ade001452f858d007a00442da889d215641f451686ff0ed903ee047805f0b561d940be815f0b0a33fc3cd831301724f644c987770d0a1abc4958acf2bfe052c1a9403d898600f405d80fb00ea292a095d18d2b8a143207dc08f00be16ac3cc803d01a605f406883d7025600141ca80b5077e1d940af8e3d02f603ec14f873b0e6a0bf4256849708121434abf804c81f700141418340807b023c0958005072a017c1df85ab0eca05f44e283530dd604cc0a5806f0f32521ca3f918d046614342ab91910802130c2d684d30b1a15bc00285b51ef22274855907d0fbe00f44d180fa8257203c02f40fba6e22dea047c18502fa017c04781d11389023e02f83bf0eca05f40af800503f20e5410a84b7025603ec04783532ace54840d3408f800a05f402f83bf0b561d94099922d1a06023a0d3c2b1231e345207dc00502fa017c0fc8215025612dc1ca8583077e16ac3b292ab01f60d4c06880d307ae09dc8c582d10942069a095caed00bd023e2c1815f026604c409580b30a7e54140474215800a07e41ca856f00be1bac1df876502fa057c10a8291057a0d4cab39521231e0ac44bf8d14857f545c87a42bd8e42163402f85ab0eca05f40af811b026204ac05984d50b6a226c444851e856348b4ac388308523017c10a800503f20e542b786eb0b1a05f42c183bf0b561d9495580fb06a6034406983d70b6a22748558a55013609dc0d3918b05a2545a13bc5830a1614342708407140d03ee0af8133026203eca3f8373231a08cc1eb89190aad08562b7805f0dd616340be85830b561d940af93d9289a1abc35586bd0d8e1ff42108dd30b5e4024812889d0a2a1f5423185651c7e137c202820e83f3017c0be81138d160c4a059c5830aca11ac683405f830a05f405982350b5204d48d982150226017c261856f0e4216442da9645113a42ac9b481f880bf05f40598235042a001402f41d183a213742d481350a5e160c494806b01b20fe426694ac83a313742d481350a5e0eec8a4892900d603440e8426989ba16a409a852f236618dc0af8763211611a415881432c7624a417d826906aa286a089c21509864dac13b405f8b5204d48d984dd0a5e057c3b18585234e017c71c829f125201ac04a880c80bf16a409a91b309ba14bc2c28a630a16141c089810f2322019c503926500be055c110828e84ef163c0904215830a05f40598583000a08d42d4813509ba14bc8d982151c720a7c494806b07f247cc0a18d07008217ac8c6846b2abd08560be80b3046a16a409a91b309ba14bc2c1815f0b5a298c11381432c76469c49484c3255a1244241826913aa0d5444787ae8167130c05941b5898e2eda059c1851a4e02cc2c68005024206d4b148214836b15bc50b8b78824315bc0028bb7170e040e4d885b48167130c0c280b28033163400c8bca816715bc2c685b5114e215c44e90ab11362224466906b016605f40b7800504ee588c4bc8103005e027414892b90e4a58a40908971036904864b2858d0d161ff45cb8521082e565c2a289a1018a0482148c3811746542c6d38b0505062dd213bcb870a1e2de2090c007024108560028b9913862de20e8c3d723e505f60be821503a209ae2f0801083a305f40e88215a6d606145cd41d182fa0854002826b026a15bc9b58b7f143e229c42b8cfd2a162e3c0e88afe84d705f410a80050dd64dac5bf8971101e2ef20bec17d05ea0a420bec17d05ea00420bec2150ad209ac0be94a884d70dec002880f26d629ac5c241d18e7a074210ac185042a09ac49d936b173509ae9b58bbe842b09dc1358591042a0a46002818526d62de213bc93b04d7001411190ab113a13da111d4a927c62e1a0e8c33b269903d622d86668047011437d4005854a00140078023016716349b74023854a0014008802304ee15bc007858d01662a2cb12889d20fa424437981d104ee0a940028011001e5894059889b107603d408a838b067a34c416b8a7d05221cb4484828d14c9008e2b7822301ea0a941988277000a003c2c68011016616cc44d88a720d6215c60a802315d212c45644223854a03d41988277000a003c289801104d6088a011c2a5000a004413b80f50662003c2c685b3113641ac60a889d2156008c17c41af8ac606ba0e8c3e914fd03d61528005001e163407a827726de0a94002801103a103d62b782a5000a003c00880b3057a03d413b88e7113a42ac5f382f8857b0e442b782a5000a003c008827711ce226c44e906b215621c460a82f9122e4dc45428349150509de152800504e202ca136d5f72c4909ae54395a114fa16346254223866229fc53e802326ee2a3210bd0710ebe05dc0ca808883f3)))) (q (q (ReplayFast.packedGroup 6 0x1402f8003001e004408e856f143e1a3c44d889d113e233444490ab0f8625e4b118093013a03144b88bf8818b105c2b7811d0986262c2c690b70de61c943c387550a361a8434d86410a8a13642e58981018a2482002c00f000a2fec135800280bf000c00780110ade017c006813702d6040c136839f18220af450f416b80be003c0018011216e1bccb1482fa826f017c007856f0006004408e839f000600441bb81e0823b270c5f8410389862fe413b8bf280bf003c0018011000a09b4609400f8cf2000c0c280030022017c007839b001a17ec15e88e6801f000c008805f001a17ec08e858d26d6003c23883830ada1d7c0028a051942160c3478a51143e227483e88a50eda1dbc26a855b0df21c0c3ea89ef0cae323c339887711721a94454405f801e017c00180110ade0ddc4a2405f8006017c0c2800d0bf6000c0088005195a15bc34a90b70de6239c44e889f21561f0c4bc809b29ae323c14f84a280bf000c008805f001a17ec0028cad111a0be2007c003002215bc00685fb001e0ddc0bd405f830a000a007c00d0bf616340018011030a0014ae98c990ade06d44bc4003801e017c0818a9d000608ba081c00d00be003c0028a9f045e17ecb148a9312f658bc4e182d6801f040c00783a90ada003469d85fa801f040c02f8005001a17ec3b589710516003a081c00d026e0ea408141378bf6163402f800515e615bc09b8adf2c5e2b245958542826f15bc2c68005098e501c2da8ac9113622744bd90ab10e20d24573405f80be00342fd8271026e0eac1a24137845e00144b88c1e80bf017c1388331026e25ec0064137800a03ec1a280050d5a2fea081c3450bf5030eb17818c80bf15bc00685fb04e20754117800503f2304a002c05f01860014081827f0021030e02f80c30022041e13f800c8187003413f800d018617ec02f822f020e0e6c3568d191559041e02f83190ade4d5c55040c38bf6163402f82e7020e159c11785b3113641c41f4805f0632255c550401d871e0cdc00e80c3053248dc09b8cca81272fbc2b7962312f20fe4080809b057d017e02f80930b0a0b9c00640938662239c17484c300be0c642db889d215600341c989170125040e18c912081270bd44a08c9080bf017c001c319001a000c4b8823480bf0034049856f0632000c02f823481270c640018235054a15bcb12889b113a2224855833d17f2024c01587210986040c4a08c970562323420b81bb2b2e046c2a2865d06a5024e18c8003158e0cf411a856f2c4a227485582a5070205ac0818941013a07441588c8d2c4a227485596230632226c44488cd13fa16343c180c90126105c4d789811242151423388c90a361ca4354433d863215bc001823506324d5c5639625113a42ac44d8889119a163415281031282325c1588c8d019626a2198c5fb00190c7e0658ac286330a2c006430d81462e6217ed0e729fa31a217dca4d17e50be65268ca085d7032c54b42e1a0ba25e2168c4932295099e13382d085af1f4c60341258c9a133409242d1863e1b920cdc377259106660cd81a3069a0662165c22503310b1e1dc8cff0f2e30f44aa85490d0a1de2162c0b727b10b0e9a386b512b10af61c0889d210e229a0bdc39b02f50ae620a8bd6856b27ac644410787261a343cd8a37020d003e55782b50b1a003a15acac915e62cac1f242a386ee4c22047c08f1a0d030e19b80c28523160c29f42878702338a0ecc381294506ee2ca852083330e1433b41538ae613d2090c59d101102ce2aa80b2823f066499941078f3630aa07dc39d01f503f61178bd8801f0a9400740d981fa0a8a066c37b068d02ce2a68152803310a4369400da6d600342b780b30032033406c8593136d0366002810714f503360028a8b01b22e1200cd36b016600642b78005176a24045be40b3819a161400c80b326d60014090894b023e2ec40838b80823f02cc066812103764dac2b78b0f050a047c9ab8b64824306ec2c9936b003204841d590fc83770064006936b000a29ec54181078702367c4034019857206ec07781d9003215bc066936b000a041c4f58287108a050c90a8b8517261bcc080838105210a1e28e8b8a83770ae42b780cd0b064dac00281bb07f224e444e90ab20fa0ac41438b8485630fe4b1189790202026c15a94090c120afa0ddc2b900324dac0028b7b12e22eaa083c1d9057200642b780cd26d606ec1fc856f143e160c44d889d20e242ac83e8287020d076615c8019019a00349b58a8b13c22a020ddc991175900662b780cd0b0600349b58019057203bc26e81d90562164c4f585b31136227483888a503750ac62b7858f0b66226c44e9071114a041a0ecc00514f61774545401991ce227483e90ab1136222446690710ade0334059800d26d6001415c82bd28420064161838924e205fc3b7876d0136040433486f3285210143d18859000a0ac40ec8b7685871634a1b80c9082e1e8c68f89812516151466142bd94f625c454542b9ac5e02ca083d4e31795041696681068033239c44d906b0b2615bc15c875f020a12fc00c42b9ac4e2f2a00cc00500322e1a15ad40923e6137c38b429186420a4c15c90e6850f211c45241d9a4820a1a066d36b052203340ec8bbd000a24045bf40cda6d600341488a850b2600145bf80b32c5e2ebc2b580cc85230a442b481f901660a14158d357045d) (ReplayFast.packedGroup 6 0x16b214ad5a3052a1ad472c4769821229a23b3c5d112691cce25991e68e6313c498b84ee8b8f50e4233417d831a05f413f84c282fb01b4270850f00060f3442790ab2952150c426906b02661e1429c817d075e58a498582350e4254e20bec00300da143c3c2853d0476138442790ab2952150c99885b3109a233401585c72a621cec39a823501760bbc4c087fd07c904b6334881d0ffa04b41f2416d800605b40be84e882db000c0b6817d8af21e120b6c23b000602940da857902da04242ab83e1047611c405a81b5014a3a520b6c37f02fa05b2255c4ab01fa0ca41fb472b85124642394c70f19e11c4e31191ec861b0284186470f937e012483f41b19a0206c491f40c18c960302384c70907ee0ea41f14709873e0e6c1c547078ec21d7c1d7454581fa52a42a2470582d215d42b5470386f60e2c26c8ccf0a7d1be699883b68deb13a42c689c90aad1bc629c906082d30dec998816909de04242b54691aa862d2233fc6910cfd1bbe2748557218a143a375c03f23711b963db840d007e0572349c37b0d251b4e240849709621104a54819ba15a066a363c59318da158235ed3310b21176e1bb85db107e1b920f8c38f2976237c37988f283d707ac7108ef903d23bba0f5c1f11c3a07ac70d41f183ee07c235bd5a922091ad62198e648d5f3de47d38e5d1c750a5621f8294879f29b458583cf167d1ab621a8fcc8d533e6c0f583188d4f0d544e9466fa5060b6c305866e85571cb41554685866e4e921b6c36d14690c76443840d211e286a11eca6f15b2332456f413d8eca04f4adb8a6083b30c7414981d90aea08f467e410b8b32042a33cc527126215920d6c299035a4c022d8c285051a12ac145806d07aa0f6c33c92a1248a16c233cc28b0b960a3425581850b6e032403680fd0346036c1ed8ef082fb1fdc3fa8827106e05f2339cb3d1632431459b436b86d600a416941378e4e14fa002c3b7070e4e441d7400380da001409b8003050619cc1bd8da7109a213c342879b0d2a19e414480028d2b42ac1bd80a1281e0aa42704685800a19dc8a28235026e000c1418673280e1a5483888cd286e1a14a9893d901720b1405d86990d56109c09289af02391a5619584ee8d270e6ca4146858656146a33cc32b09e104de002867700da13a409b86790a6e1f4c2ab86930d4e1a1443c8b0f2156143ca0786948d4f001403684e9031a04dc05c85e10d4b1bfc4a68695851212e2342c0050cee01b40c695310cf214dc34280bb09d20e0434c878f0d5602dc3d889af139a0474092850a8d27263c00246858cee001403685950cf208d2340d4a5097119e627489eb228a155c86285e08cef01b42fa4005800a01b433b8003050619cc1cd95488cef0cac26c4673865603f2002c00500da04da002c28307c601b4274828907ee0ea43b084b90142089400295128cdf0124209466b8af629020acc15902fd197690483f688a7114c01f8410832f18ec8ff40038006065a32cc00319c9195e001899e8c87000c4f84641800625f22e9c0030ba50c2600183088c7b000cab0462f800655ca2fdc0032a6517d600195588bd7000c70b45e9800652322f0c0031129177600188388b97000c5b845b780062a6a2dac003183516ce0018cd08b5f000c51c45ad80062fa22c9c003185116460018c708b1f000c635458d800631922c4c003190115be0018c828adb000c65b456b800633122b4c00315c515860018c768aaf000c64e45458006303a2a1c00319b514fe0018cdc8a77000c65d45378006328a290c00315a1147e0018ada8a3b000c55b451b80062aaa28bc0031589145600189f48a1f000c654450b8006325227bc003191513d600189b289e3000c5c144ef8006311a275c003189913a60018c3489c3000c62c44d98006316a263c0031721130e0018bc6897f000c54444bb80062eca25cc003173d12d60018bba8963000c59044ab80062c42251c003160512860018a72892f000c596448180062cea233c00316bd110e0018b608883000c5ab442980062d42204c003168d100e0018c0a87ef000c5fb43e980062bba1f2c003197d0f8e0018caa877f000c57843b78006334a1d7c00319cd0e2e0018c1c870f000c5e44371800633021acc00319610d260018c00868f000c5d44345870a354219ec3ab0b3e241c47487ff27a205d43908c528663028c64b432d83ea07bc7b243199f6e3e240f38fe085f7170c23042f98e321bc2046c08d2a850bd61cf896885d3254ca2942d78f42451215ec52f23f614c2153c7670ed2083a14fd59305fd09de05080a315f909c60018ce71906316c5ad8cdc84db0fe4a3a87730a0d027604e8ac684d709ac55386fd155909ae37f8a12845f291c37988ad22ca40fa0fcc003173e32a464a933917ed07860018b9f22ce32a20eac48d2509074667781d1203a10ec7fc41d1887e57ba0ddc003186a1c0464e41b580062e7cac28c3482f7000c5ce416b800655e209bc003032e30d41968b3a8253000c6458cc111622b4208ec00319160cac6204107820e2d6437f8b1e820f1bf43808b228207000c5fb8c6519561cc459d40c5a806083a04ecabf272229fa049c0c92a4d01e6a06876c80db000c036405f864204a2008c42b00f10036001800c801f000c35b400d8e0e2e42002c825054d000e083833100060614002800d000658a4008400d801a)) (q (ReplayFast.packedGroup 6 0x240c5f74079815200041da8079120630b400e8b9680f30a0403c83a18b3e0eac838906b28de1e2cb13811b0e42342c11a42818152167c1a38641051613dc1bb89e7048f09fc1a440a98b3e56f43ff884f01521904aa991430b6213da054d3f10fee209c05495bd0ffe51bc08d88e90b3e0eacb13878b0e421c9c685823901de08d41d887ab228630fc3348bff048e0a045a2401da95e00721c5d33115964cc40c3835886e741c41ac94fd030e2b2a189c70d0fe1085e1be839f079221342cf8b39109e42ac40f857b18aa085a14fcc85053e2af2011c40b0822008c9f343098a9658f217cc5a111ed0bb605180a1175d08261aa83570412053c18742a181424e62133ccd917f9036606c8d08847f49e4b0b412188ca048211cc23918be062c2c74239847252e45594239830e163a111c40f2cb210320eed08f0c1e22bc27f8469081d05de3a48da480f31fc44a0405f80be01e40c2806d0b2616342fd8c55001901e603681770006070c00680790dfe136496784e880f305dc006876b0f5e01b40e1800300be077411c8223046a15ec6bd807907c5088e2d48135044508e63b5806d0c861dcc1ef85391af5088e8d984dd1176253c8c68fe883bb1dac2b38d7b0b0505de0c2805e828716a48d9893d0285017e03681770a360efc28e800d074a0e048598c5511ae145c02f85b082ef01b431781770b260774a29417781923ba403684d90c5e16740bb81dd8ffe41f4859800c820b19ac08241dbaa62203c01541d98e424d0209bc4b10f6610a2096c7a71a45030e09d8737054246cc17c400d825a099c061800d051601b409b81c387020dec274419b8a160ddc277413784ce04b4061806d001a044c09b85910a1613bc1cc8c6d0ad616141738372826f099c061806d022604dc2c984e9266242b43064137825a099c061800d00da044c13f81370b1a1af42d690ab109e0a8a09bc0a327521fdc85587db109e183475183f682270c242588497085212040cd93a8801b01b400684b1094610a40b685b109460894214837f092e06141d084a10f264ea2006c00d051e284403680df0b120c24154811302da164428583b70bf60f14426884f20d642ac4bc85392a75044e25c84bb0bf650d206fc4ef02da13c2006c06d0ec61ea41c682850b6255f406f83d507a200340ed81dd002600542ec85d70471003615480b5001a3a3c0e185910596131a006c00d03860c9c74e400d801a164a061c12d04ce03440614103a9fa1282068c5870206203c17380d0820701b4b178341047e040c18485fb022604d409b827f216e1b4c94b9375079a1b1c0ee884d109e42ac2a281c31f3a3d14176837b0d461c0a09bc5fb061216242a183c5109a213c83590ab044604dc2b741138bf658bc1a08309046a003c3a281131b4616242a18313096211040ec8496862758bc1a0830906263dc495493230dbe178a189c1a32a5a136211fc1032c5e01b4184868b062609a41a085fb046a003c3a290451b46044c2c487fd1d5e0f147b8884d0a861504121823f1d6a1fb49e2865900ee3932089d62f061209fc1e6884d20d6044c95c84d90716176c2214103ac5e01b4184868b0b1a1384189834107c61c9c134874507d209fc08144e1ac5e1bd21f4c1b51d5e3dc2133c12d04ce13841f44137a7c604dc2b044e1850613822c4c16b070213a22b7c6f10f15150e00184b9098e4b3c1c3454186e213dc967858e89c30a2406841138d6a15ba068d62f000601b4068879b022602e49ec89171ac21bd49ba86990dce0dd437985e9078a1d1c42789c5215602ec2a28757098e13c451784b4895b0e2c0f0838681a3000c3b7806d079a05ac42784ad09b20e2c0688386895b0f34426906b0d690fa609680c304cd0ade06480cb0b6d099e133828d0319099e096818504ce0adc2c6850b0ef6028c3c387f10fee41ac43993130cd20c4c96083e2856f000c15b85fb07d20ddca7492cf076d0fa62fd94e90b210dce2fd800329d216444c183b6856f000c3cd880f01721a6415b859108062724065856b0eae16144b684ba856f203c05182b70b5a15e425e80cb05c10ade15b8cfc84cf0614001806d0b2613bc274839929d104b6096826706e60ece03684e086e7162428782a519fa213c14484c30d2a0a0c2da4293899a020c6c14267851a04b20bcc18507d104b6036812d051616242708179075e1c9c1d287070526119c261837f04ce16d411287b884cf0a1409641798b120a4c0968467064e0a2c261837f0346099c519872d01420dcc2da94f302f20fa21b9c90905e6209c420426787661e8c2d3899d26561e542da86990e42099a096c4670b120c9c287812d098601b427083770c1a21341b9818d08ce09fc2c485b50a82176a1b9c50f06ee0ebc02f827f0b6904b62c4806d0476119c2878399064e13840b685b319c20284a80854318f204b44294097812e0dca15fc0cb07ed0aa605180a10975088e111853e83c30ddc06841c5838a369a068c0a1055100ae0c2806d01a60344015817d0e761cd43c486ef09d2078407c83d70dfe0bbc256894d080e12e405682be8f1305f4001806d10fa15ec3c2827f09e11e1e036894109d1078613f81e08ef701b437a47778dfa233a3bac465097a11f22c1c50f0ee6160c3b8850a8ee701b43774771871201b49d4938909d11dbe25c83f7210a0f8a35ac2c11306) (q (ReplayFast.packedGroup 6 0x16ac3cc84cd02be09fc2ac87fd08ae0ff424880af00364c92133c00302c9091e037802b099a091c1fe867b10c1091e43084e5059108e6037802b2ce216a401d814f140e139443041f1854e55d20cfc06f0056133432894e481b324dc17740d3830e061433b40798ed60032037c18700de09bc141828504fe034c21583bb02be0344000807900da0364494407981a219dc2158423033e340c4bf855903e201e447d94c504fa506a03cc6ad00f23f020f8c15b052901bea8a8187001a1dac14282830cee01bc0cfc16500da0d02037c97f0ab20d4c03794b7052905960078d2e827b03940718e0a82530e443d393f6823b117c14a802a815301b427482350e4a08ec66a8557015202d4b06868b0ffa0a0c01593c50846466424081b507a502a611a806d050608ec0b681b50a161a2ca6b8eaf00563a6c20b92d11d250296b02802a812b02544414079887e10d47e2402b814a00ac0548c89023a323403c8c8f025208e409e8c87218a265c616413d80560294094823900f2323c05482b482530294015811d191a13dc1c48187157a439c3ff907d02524b0c6434129814a00ac0548c89023a323448384f68153029401584f700f2323c2d181290f42324c05480a500560474646838927521fc44668079191e13dc6c0946517dd04a611c80a908e20294015811d191a04a414f40a9805602940548c84823b00ac05284f700f2323c3ce85a311824f340cf40a989ee01e46b88c8e80f300ac0528079185a07c437984f7023a23fc64680a9048e4f9c2a98115118d02a6052802b09ee170c01580a509ee047403c8c2d11fe3234123802b014a13dc08e8079185a23fc64680a9013649c43f883a1027902a601580a500f230b40f886f3023a02a427b857d093a0454aff40a9814a00ac27b811d00f230b447f8c8d0cd24ecc34f8b970d1e321203cc129014a00ac1338c8d03e21bcc08e8abd00f2321485b8b9701420e0427b80a90ffe42ac0b28101118e154c67d42678dfe07c2123c59b0af607c4379802b014a13dc08e857d0ec232149e982ff08ca1fdc3fd854710e61354981877483e304a401580a503e2323427b87a70056029408e81f1191a2af403c8c85075613dc9e78b97070a028405487ff100a42ac47781650202085c9728c88842f168426e89cf1016278a0f8c0a52122235c838812901510476052802b09ee047409ec187157904a601580a5030e13da08ec0a50056321c27b859f023a32242d0813d191a1bf400092bf218a253446b8c2d172e41c483593f51e964adc2af812917dd04f6052802b023a322427b813d02d3168467d413d8056029427b8581075632143d3862909da2e5a08ec0a502de04743ff80a8823b02940158c870aea42ac9aa8b970e4a4b4c063827f17dd02e60519312814b062c05280a1070a02e43ff90ab24e24ea41f2962f06b102e60c580b908120614290920905060d2205cc18b014a19040d180a1070a061429085b107a248f41798225018e208c8388f071e960dc2054c02b29c62af2052c28b068d00ae01580a91ae202e411c811d027a4cc43fb90ab0ff621cc42788e3014a501c60190b32a162f44586816928922da2052d3310fee1f6c051811d014a07c47518c0483e300ac2d183b90f3a271a0cfc6cb0f2d04f605c8239014a00ac65a85a307721e843cb8699027a26ec659413d823a2ff4065839b014a32d443e857b282652ec349819f18762e943798101027a2b2a05cc37b07320c941e2884f21564cc405c8cb3147621f42bd896b24e205fca478caf18762e9404d81010de657cc0f840b9814a0dec1cc8325078a213c8559331196a00ac3d0811d1182099c36580b91595042e1e5884d0ebe06542bd887d109e42ac838810b20f10716a4c834d107904760158d810153029408e94b915a9029608e80a501520e7c2bd906113322a02052c0a5015242a41cf802b07862eac1e5884d109e41c483590ab25ca08d42cd94fd13064c2c56982390e42051c68593e3197102a605280a904fe0dec0e28c02815302a411c837d293d02a61be839f00560f0c054838f05320a5c426884f20d642ac83e92df25ca49c40bf8d4121220c6c11a809b020219a43798217120e0b6c1c5927915e902a6054839f005624740c38aa282d30cd427940a9873e315405280a9023a2b4a054c0a506ee167c4f3827f180502961bd802b0f4e4b9c054811d0b0205a41c8889921be19a41cf824715962a045668465097a0294468857108fd091e1cf907682d300ac97380a9023a0e7c1508169073e0cacaa9831106e621320b4caa327f630ea054c11d00564b9c3d38167099e04b41e18235015258a44d38aa28253427411c411d830e00ae3208169023a00ac1f2800d161e03342b6411d82d20dc41cf811d18fa0f9208ec1690c820dc41cf806d07860474b1480cd29d214ec2b6835904d204a20b4c641068e05a41b89553109a41ac160824682d300ac1f2834707620f0c1c9864106ee01b41738917023a159c2c2850102d10ec601583e507360e741a4880f0a4100ae3b583b107320e7c1cd839d04720dc41a48521005654c21d8cc550c810a0682790410e9a4142054cb9716f658a45d34079850211c43c1807904721c9c8d093d1046a23bc2d084dd100a51bc08d8d0b0a5e22ec31b952f0e5101e61408079018e4b4c3908725046a04ec685407980f2) (ReplayFast.packedGroup 6 0xfc406243bf8d760f8a1d9c4ff2b750906120902487630ab479940ff810201f407f438394da2cf45928b3507123bfa17aca7705ea29d21bfcf0d1e160bfc78b42f39e123c2c1738f1685d73b3c165ceb905ce3b0214bc7d30aad0a3663f86ab066506b61c781ac812b15f426e92e1012a1592145c593218a1582143c5a121150a161848d1c84cb002420841d983b208ae43e806d09dd07660f6819b8b6600341e1822b076e01b4277819b0006174caa9884d109e41c48558705028e147c7a5827f0805051e2d481472366166c0ec422b80da13bc3cd8b0f228a08d43e9856a83db12ec115884f20fa07b45db83c306f60994192832b171a2df40c383b9132e2a0c14b8235073a2ed4961810a84cb099406a8a8284cb061c25d422b8976061c1bd95c7150507b647284bb109a07b40c38a8283db41c41cf9452838b068c143417b89a204b20bcc18b01d104de07180e71c3503a609b81790b6207b41c1817b051606140e280e9097d07160c2828d0516128c09b81c5094107b6146813703da0a2c2518179030a195c0e2c5b1018e08941ed83d1038a4cf20f6c185051a0a2c0bc8657034603a60bc81370b6203a4145859d22861ffc855907d03d25494a1d83830af652a411584b483d301dc19a8912838b41c478393b7088505ee05082f329de503a0bcc1370b620a2c03684f1281e1fc48389209030a146a09bc0e92c5e0ecc14580e92c5e130c1bf828d08ce068c2d880a105e620a43fc882320e24eac29c914302f103a60c2818b051a0a2c0e280e90b6204dc05180b5050a036c15b8e79056e036c05a806d254249141ea8e7b1c0e07b473e41378596128a074c28b016a0714142828d01d205ec06d81e90f4a16c403684a1074e04da0f4c71f01461b2c25e8e7e82f703a4146818b0b6201b425085eb026d03a60c5828b038a0a342d8806d02f60e9c06380e903d209943d984f084cb089413295bd105903a62d8828b051a01b40bd80c7038a028c07494cb0fad07160e280cb0516062c25d806d09de0dfc14684290346089415482f3104620a4838882b0ff226b483492b30b220edc2b58185161e2d0428f943701dd07160c585b082d3059c1e48ac082cf059c56b81692b022b9a0b4c56902ce2b5c99887f70fb60ec457292e703060baa0b3c56907622b949738a850f4e059c0b48aa715c20cac10d81c4876315a43b583bf07622b5a1dfd3310fee1f6c051876b0ad20efc57382eb9b023a8c54b419987962b5c1e98ae7097a15a46c082eb0332257c57243d383320f241df8ac0879715a40cc83c915820ec61df81c59ae22b9a0ccc3c9158229c42b492e70f4e2a14197819915ae059c2678aa7264605a40d18ae11ef2086c19a83b115cd066653883c915820cbc2b492e7150a1e9c2c081c5033219a48708aa68793062c2b443bf95ca15ec1be839f20c20f2c542884d20d60b0413f8a96803b0ed400e426d8b6a0b041d7408f87f21d8c136808f0a0e11a403e8c5687631e742d18b4a874329a40758b1c87271bcc83f81068717028c55f437982c605843e84377866651fa1b9c54b14ae4ab468e40eb8146032425e80eb0fae1f6483890ab05d10dc601f825b08190dbe80b902305b63ffa12dc57d04b508e62d0823925c10db60be85b486d7542c426884f20e242ac99894fd0a3d0d66215864686a710ac1f9434988561062015c43d005501de03b802a868f13140154335898200aa189c43b00550c4621c802a860b10dc0154303886a00aa17fc43300550bf6218802a85cf10bc01542db885a00aa168c43f00550b26322802a858f538c17e419f833e404209ac0a30269086e1bc952c8413086c10441b1871e06c215ad3310f0d0ac61b7836c835b0cdc0d642a58f360b1a059c5630165015e02b8712825304a403642a186ba0daa14fc60508a50a5e417806c852b0a94158408987120222115c4cd0455082e0f2820a84fb0a9c495426f8f420faa133d1732c560342123c60519d508e62be85a11a16137483f86370a12441400481dc845b15eca5d41a9a36613740d441fba1be0c143bc41f18b1608d499b80ee83a3137444b91b3025e023a0cfcf530a3240fa0bbc6650ac905962f281530dfa15cc1a1888511ba1db20afc75f0af60c4c93841498a1e145c93891c10cb9014e02593c300a5050e8bb90f10286083c2348b5d004a08dc1688aa882870fbc39b86e926b211ac0a4413d84f21bec24e853108d216e209ac0a1176d04c60fd813d2a3e39f208fc4dd23c61592069c9b926b503460e88461005501e62c0806c80df156c272861700490106014910b24f2120c845401b882e00aa00ac6fd0dfe3142007c09b001e19a400a85a51f1e003200ac1870036061400784930d1e01bc01584cd002a4dcc0ad827d29da01e200dc00f09121254037802b02be16a400d8649083608e200dc68703e20bba007c09b00de00ac1dd800f2292034c0c28187026a0034036801b0d660a0c08f827f068204c402081c680371dac0a1864305ea1bd2007c01b00de00ac266825f21de03443a281650b4a2624006800f0892111c3b59045030a1ebc73b8fbb20aa17bc1814165803643bc037802b099a0054912827f026200ec116407980f2099a098c3bb015e463ca534015802a00240988a0681a316ac05b8798803701bc015819f048e061c0c2806d0bea03441a0816502ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4ea43fb87db01460a0c06684bd01e21202054c17d04d208d42c28003015212e43c0827f0de632f41fb40a98142421405483f6826704cc0ca8003073e53a403681c302fa051c2e94195800601b40e1817d04d254b411a413380da0e7c3b0800303860f9ca74884d109e41ac0ca90ab20fa04cca47859b125e08049a0422586f62362078c07701e107f625684d88377165c1cf9067261505f60c280fc826705f413640fd81fa00343b58773051601b407e81330bf606ea099c00d09b213d42748593073e04ccaf041bb81fa00343b5806d051609c486295e10b5e1584099d3fd044903f603681c3051604cc00180fd03fa155c1f183f7037652a494787f106a220ac83441fd851601b40e1813300061c241e28703109a213c83590ab0582151207ec0030e1213642748ccd01f904ce036828b05060aec09984d90a7e110ca548c6d06521fd41a5883719ad04ce15d818d050604cc03681c3073e0edc00183c5109a213c429906b2156209441a881d26621c1413f868b068a52a415984b503fa34b4985434589d64f8c27842b3a952110425a80a10e3907f639086f31436343c0e083b927c60d1427584410e9a0acc0fe43b9896a1c0427843b7873e1d840be857b2ba257849fe884d109e166c8358195215641f4985878d04031b8c10042bb850601b4274855729521fd441b855700da13a408481c3000606ec15d827f03690a2e0bc806d016e00342bd876b000618f43bd8d7b05150e1e3548f6e83c7345c0f14177812e05da0d1c3870886068c26c439b8afe47d21b6d01f1ff60b6c809436b9e3e1d3c78e4243848607b20b3c31f13ee207c0648166860b0b8c7ae42e19cd221ec17e901a858b45b4883849e857f3fc472d82fd20110ade1898e6683db07b45cc42b599d613ec154c5cd0206004c88242a59ba20b446ee42a38b86034214bce670606404a0e2cc39194e2e8c0e28ca084ab058c01242318e4a4b94475875483c32bcc9308ab883b716842888a271a3905b67fd802b2071025e04b856482930c4c7fd41258556179a081c5cf080a11ba076c0ed0a9615f4045818c81db44a4065d003204e0c4c734408b925238e203cc54b0276152403685310afe0cdc2be86e50a5e095403c85bf019603444cd813b066e0a6487f8973131a0d54109808a819701b409d8372816f076c05b80030292040c06f833501da08ec0b68112816f000c0a49477029201b400181db016e03b425b80cb066a42aca548125096a21f42ee87fc824b42ac036814903c2503c2a28b0f06d9032e27880fd0196541c3ab884f0d320a9434a40ed829201b400180ed09e203f405080cb0fba541a076c00302920f340a4884d109e214c83890ab0fb653f4a5480ed096a21f458784c281db052405081e101da52542db40b783b60634a989521024a0a242ac897f15da531439e80b7023904961188aed0e7a109c05b812484b352a4ac687f106964d7a0a4c06d09d2000c0a4879b0bc21b7c85986ef0ee21bfc34088dd0a160a243e186350902095e164875a829351ac36586c50d7e1aac34c83b903b60afc8a285370b2a01b427481c3052e2734587850b04ae1e549ec86fb0136052212bcb0f0a1e0afc8a284271a2a101404d814911220b1422b833483b7076c0c6422b823a170c734901b060a4102112c59b073e2134427906b215641f4985878d0e5e080630f869b03f342446a0940f1245076603b82c90401066e65293548207001426940df81be033404182b50fee21cc2bc80a30ca200143ba83ed01a1037e001850b019a01b41418403073613bc1bd83c5109e078408940cd82f201b406f80cd0336040c240419b80da05e406f80cd000600140b6c06d038608949d480a31d52063485580b51432095c12c8253109e09fc8bc82a307890336002850b09de10a4089822b019a066c0d1856b07c23de206fc06d0386000c06f816d001a076425e850b0852174c1db8113019a15ac0a3836a83b3037c0b684bd001a142c2d98113019a2c3c2b5416d897a08ac28540df897a13ba002c179000a133426880df063605b41e684d1099a001415b81d902da01b425b884d109e214c83890ab0fb653f4382851f077607e493880ed001a05f405d8b0f2292174a0fcc27f05510766214816d096e07e405081d8856f1344266800501be05b4112c06d0636070c358416d80da12dc240850b020705ac051822481bf134426680df0206028c285410389a2133406f80a103b2028c06fc4d100da0014266810302d6037c214816d094505ae25c816d0a15037e268806d099a001408180df016a0ca40b5410389a2001426684b70206089613f81f980da07e428584e9057e15e417041f980da070c11287db01da02ec15b82a303f2213c85582b50196100a0fcc1f9078a3a8c25542a38bd254c438442258fee214c15a81f989de0a8c201411383b2142a081c06d038612dc0898429096212049d485790fe20b8483880bb020654c4221839f0f81001626884cd051205e403680050ed6003400182a9016a0cec0b5c6df1d6d001614484d1099a05e414181f9000612dc36f83c3000a100c46985b4800b541c42987db044a213c83e816b0e621bfc002422589b616ca002d507109e41f4426882b044a0e6c469876d0a7a14e44f280cb20d220cc28f942300090f0e25d84f10986172c2bb8a5c877f0fdc1df850a818b) (ReplayFast.packedGroup 6 0x920eecfd505fe3f0a0ecc0c103a70cd48c241a3a02e1d4c80840c18d821b3455480c0830b02a40bec179031904860bc80f102b601d409d80cf0166061cb1f8d1d032a062c09081c100c60214375836f0f4e041c344950b05920cbc0ff412191f204841b7816f8f4e09ac0838689065e0352090d0b5053e014401f816f249a0dfc042888704f25834090827f0e3d04861648319019209aa067c13b019e056c20f40cfa1fe04ec0be8315067203c409d90ff02fa0c5419b833b0db603440ab83390166061c2d085311a161e843d380cf0b9a104420580450daa09e2067cd0b249a43fc18a831b05ba44140048223110e09e404d960d04fe048467b83cf079a0bd4426884f20e241f490480ce82fb43fc39f85290a460b7488286db02f9040e3db840f020613ea0bec19b01a200040be8491143105f60cd8001011648f42e0856503160344009873f02761e9c36486d502fa061419d822102ba1f348c8418581a2022c05983ef02760a3c92583b504f6258c4b9845b061e040c18d8157030a1a2406a826a830b33dc339833501aa3ccc3b4816882fb062c068808b0e7e1cf4059813b051209fc0be838f04a223e418d894f030905f605983ef0276068c14c833702fa08fa0d1d24d0d4e09741b382b1061e344418d8185824233dc38f83351e21048634481071656059c0f540b3827602cc00081210b42170c0c28d0b02fa4b8439b873f255a441400481a30f4e524a0d1c0d103ba066e1528d04830b02cc09087a7016604842e1818b0b42061c000813b0e3256a40cd815523f2061468e853306b60e3c166855b09c6470c4cd83b306da19ec05a8209216a0dfc23b82eb01c6090c7bc419b8e320cdc05981210b8604ec0ae91b101a2066c222416f807e0c72090c0a9031a01b40d18339075a02cc09d87a902de107c87f815d0f960404090416f827605bc29941a381661c643d480fc81e302a40c640b381e202a40598339031902ce05980f101d203f2059c0f1015204ec05990ff0a664b8439b873f0a9205bc63a838d031902ce078813b11f20c5439b873f01664b842a48c7502df04ec97085490e6e1374036918b292605bc28440b382760c5439f873706d223e4078841f02ba040408a850302421d8c05991a682431bcca49957f0442387c2e340f18276168407881a30afa273c8d992e10e6e1cfc87f9105002600240e1815d022a23e409087170b9e0da400091a7099e11ba0e1c4dd0b4204ec8d9857d066e253c0ab821704b5068e078813b03460cdc19d927d26ea46b40e18533115e02920e1c7190b024dd493e85a121fe070c2988d0f09c628ac86f41c3a20a004c2c087630b4208a41ad81c3234d068e07885a1027605748d881a3014a034487f85bf062a1cfc88280132b220b3ca8c836306ca469c05990e50b9e070e9f3846e8347068c0cd86cf0509066e87f87bf0c5a0c54ac887370336266a0d1c5a1034643fc3df83152b22438c4cd41a38c0614cc29787371336152c0fd40f18b4204ec1b985c502b6107c299963f0e6e03c40d186010d9e07ea0d1c0f1027616840ad841f0a5e156c299873f0e6e58fc1b981a30cfe437c0fd835706aa183c187920121a9068e078813b02b6107c299873f0e6e58fc0c386e502424b9c1ab8355016a0c3c0d193ed216a074c0e140f1827616840ad841f0a5e157c2ae855b0a661cdcb1f818b06e617140aa899b07661c6414c94a1099e0d541c7897303464fb407841d38306032479040f1816a03c40e18277065e0c320e1c2cb1db9068e104947283370e440904195866e055450582d906aa596c4b94185866e0a640be813b0d0a48dc2e1965b062a04b4acd417d8b420cdc09d811525c2107c34240978e7e1cdc19b82990276258404b8c2306c60d940a1817d022a08e20bec1212b3608fc0aa86db0545050e09d8c2306ca0d8c2d08187066e0014a9b86510106045417d8221023a036c9418613083a1b240a140978e6e1cfc0908337053204ec04b80052a6e1944041811505f6047402995bb05a9025e14d829912c2074c012816306161cdc39f81210b420cdc0008079239a025c11b84dd0a460304acd823f02df055405241218f4e04820a3c399169d04ce01c8187030500e601c8d8107b900e60028147007208d400d8133144203240b780db1e1500e609982d7099e167401c94fd20e221340be89db1ade2f8a0bec903007104862c08c74807304cc16b8147099e061401c8bf117be2fe41d1877d0f662f3a01cc0c90b3a051c09984cf096e0e9c01c8c9725ce0c344fd4039a412200c3e287ff10e203242ce81470266168c26787a1000a12dc2328121007212bc34c87390f2e0d540ca858102f9065623283310af203ac17e847c830b1dac09982d7028e133c1c4857b030a2fc477f8bde830b167409982d7028e133c00283a703364fec5cc859d02de0a240f4838282fb33fc1144147831604ce0bc91ee81e33f8c7df82e71f9103363958220815302a40c280b681530614001817d01520f8c03683cd09b2213c429887d215620741d786f90d1603340fe87fd0506110c0d181d8819b0f8c0be8003079a213c85586f900da136443e83af0d16161442887c306f603e43c086290de60a242218257000a22cc3ac84fd011d02a6099806d09d20334054850f21661a0446b906b058209fc1fb40cd877e01b427483810a16)) (q (ReplayFast.packedGroup 6 0x6ee4a48002836f26fc00141b59182000a0d7d07f00050686b1c8002832b4f9c001418da5ce000a0c5d1770005061e2d08002830b15f400141818f4e000a0bfc7a1000505f62d1800282ef1eb4001416f830e000a0b5c4cf0005050e26580028227171400141038b86000a07fc5c1000503f62df800281e316f400140e98b02000a06fc57f0005033e00185c3019d033639281ba816f000c2be8a28815334e40014095807e02540548410812b000c04a81551e7a053c7ad80f302b63f6c0c3807d08a211248129019019a129c2528f1f2096036c88880d72186097c76b80871f6600bc89e40a9800602540a7815b1fb6062c685823501520fe42288449204a406405b80cd83de3ecc86584a5209502de80c9025016e129c2528f1f2186412a05bcf5b1fb63ecc18a82e3097a2c9a054c03f010a0194052c01b203102560018de9029e056c7ed8deb007e020c20784111a161d4c826917320320bfc81285bb090613fa047c5cd082101de22e80a480e708ac001406d8006168404a405f877a0b0a007d24d12ce0342006c0092431000e074806d031a000c27480a9001a1a940074003831a02a4006800f00060f3442790ab05120332007c00300e6003c258887d001a02a406a84a0801f01cc0c680a9001a003c1a0805f0476000c07e83cd109e42ac83e933124e205fc848811301360404379940900ee0cd43e380bb12fe52dc098405f8152017a039c4e9001e1204047800d00e642cc47087f911ba1f0c00186ff0af61dac07e829504ad01ce00684810a16028c06f8077068e01ca047c4e90a2a03f405480b701f2145c1f181050a1e1a342c286290f021bcc078808f01bd03c605485170756005c16482310a6d023e2c2800507f219ec4c4808e801f003c0788340819b503c066400f8006003c0c680a9001a15ec3c280cd90fa13c2007c00301fa12e40da816b01423abc748828f031a02a400740b18b0233b2045c1a1276d01ce0eb927080df05a4ab6927080a7139468e403d800a115c29185c10b42159401480cc80631e9c0c582d7006200661418018806304ec18a85331a2e060438c822e805b04ec00b87a7011628940c58019030e00b406d828f007a014c037815d00e602c401881190d4e2412058c29b12e6261494186a680df01f4224806f1a39014e01e87a70276289400b818b00320014016828f0b820c5439b88f90b42115c17d849b0a460554158825d2c1e00c201ec7a70276289400b818b0032014c016828f030e036c18a873f0e6e094c01e8683041e0feca0582fb0e320a6407f403d8f4e04ec512801703160064029802d051e094c04583150e7e1cdc1b480b12aaa2aa4048820f019a58444c6803d02322962066c5c1000a1e9c22b82fb0c2a469c0aa82a10e3100b609d801701160c5439f873705de0fc405a802c8117020437582a2805b04ec18a91c30e6e1cfc1f882ef03164c9c4c692270059014e09d83150e7e1cdc47c836905ae005c002808b00a60a644b994a106ca1ae433185c102aa469c08e408b8b4213742be93870d71014e09d831506d21c64029803d85ae005c0c5800513be00f2029c73f05ae168429186b90b824e1a01ec0170f5e168409d801900a60c541b4873f1a3a152c2ad84e52c7e157401e815d0fa2022c018818702de01e406d80978e3e4602045c64d0d9a1b04554827c80a7168468b81e32c7e14cc2a5855b0aba51cc01e815c80631ebc2d080c30032005c09d957f0062011e02381c6806349340db94df04a600b60c38017000a036c4df816f1fb23c748c280e3034900663d78017000a04ec328808325c60a8c37580190286033200cc13b002e1ebc328808305461bac2e08005023a54dc02993c3011600648c582cf012d006609d80170f5e0014a9b865101060a8c2e086eb023a014c9e1808b060e0c2c39086d50d920a242d08187003226d41fd80b5005a040a00cc651000a020c08e85230512469c00c8395035e05da00cc651000a020c08e872105121bac20e953703ca0064086846b0122104c2f6803102060484059918282431d4c7eb4103820602cc81d4103834a3ab2059c13503064b4c254918480630014059803120a640ac7c485f91db500c6002803106b2186482440319daa22d48848135030600c4969917f01ca38d2059d02f1ce6039c76f408b8b424d6468585310aba138c272803d076657ec8914079870e0cb418c4017802e01e4054923c80f3005c2e18078802f005c26e80b3011605f2059c079016604ec685963f0e1e26fc39f90ff038644141b4801301da120c000828681db26fc83f870f0b4200040814017a28a02cc1f7813b030a061c2d0818b002e056c0ca841f0a661c8439f93e700ea03b4827801584d61a24090891f0029048606480eb0be5005e03c813b002e07a4090822b05c21bacaeb41e9802e01e4059813b067607a411591050e7e0a020f4c44b0a660b843029216824343fc3e79104802f01e4059813b002e055cac886dd019e08acb2e90ff1319005e03c80b302761a140ae833b0dba002400b80ce81db0f1c91440cf9cd221ec0159040802f597424595d7245208ac87f8017020e413a03cc13b019e05e40c285a1139e0be414285c50e7e4ab42bf8079220a03b4004959104460342067c0cf0242076636d811c824304ec06780b307de056c090807f00f6061468e84e503b2) (q (ReplayFast.packedGroup 6 0x27e02b8155010601fc10b809f02b207ec081904708f6051c76c41af85ce41020acc6d700ad027e03f805702060554041801702b605bc0bc86d7042e07ac145809f1922325c37e894d051207b204fc28b17c2027c7ee8325147631ca04fcc6f064a3f7202bc083025a055403f821703d6015c00b807b029e056c0b7817902b2032c05886b7013d056638c81590d122f840b18215198e31546224163865613220acc1db1fb23cec7ac8219041a3e047d882ad05c630920a3c289016904be0bc806680af087c041807b00ae11c402891f70161015e041834708e2017c02b808d022f028c762405781060d1c238805103ca08447bc8ff100ae43fc058405788e2408423b8fa51e1a02d402b823b1ac5043e1c18b53164e051c5a640cb80da18b403380cb1b36575a065c10f0db6032a087c42500db061c036810f022e173494e8151016e09c208bc10f00ce017c0c3812d022e05fc089822904e215342968151133624fc60c8a5a822f04b4087806d00ce061c08b812f0c56266c053865302a2084c16c412f830e14b436d8228822f04b414d805f030e192405382a702a2053c09c8459022e14b48f1855f0452138c1d986c1041e30643334117830e149c4cd82d92506059c88a410f80da061c0a582710a6618ac05bc17f014d01b609d86db04e1019e03386db03ad019e03381eb02aa0342033c06d09ba01e40eb817f025a043c05b814f00cd043e0c38151236618dca978337231502de036860f0a0a137403c8185030e057409c812f027614ac05b8029222a012c0e8816304b6159420d846d041e1c2c0d281bc816f137403c806d0a0a057429581390c1e061402f8187016e0a8438581d101da100420d871b041e058c9c38aa881db061412d819b0016282205bc4dd00da14140ae8187027601e40d38a271c3e14ac09c812d0966072c0e880b70802441205bc50502ba04ec0c3818502de075c0bf812d0c1e1c5c0e581390de61c6c8c387230706441c048865b0262250c11682ba80db137403c81d702fe04b40b7818700be06dc0d781c3044604040ab8155029646cc31b806d052a101400b8001033643fc16e81a5092202dc70f813120ea250c15d815903fa2cfa036c1af02aa137403c806d07ae10740cd80ec80db06bc0a584dd00f2061c8d98637021e05540ab81010446070c0db812d030a05bc0098163220a0ffc153806d234e11b4048820f0186045a0d2c1a5034d045e09684dd0262045c05b81a5851206fa08bc1a720ea045c70f83831286056415d418b86d63c0a0b3c0df02c642e205cc669017221bc43a90710ff60ba205dc187029e1094297408b830e4ab46b5407984da053c08e405f830e1b54089856702ce053c0ff8195091e1b440aa818b03d604b402f816f02f219a413d82d900f2461405d808b0d3e2a9205dc4bd1891022e2ea829c80f304b40bc816702aa123c02f818b03d6053c36a81ff04f60b641388637030e044c2a8854f0a9a0654368807502de0b0404182cb01860a1c0a083f10fa202d41ca828f12ee562c05d807904d61c0437f82c30116337a03cc07904ee0692165c07512ba0b6416586ff1fb201e4195838285970aec7ec826b0e0203ac66342c183b61c048c286ff068e331a15dc3210656319a14ecc2f0d124d0a13dc60921c907ae26e825c83b7408c81e83111ffd062e0b38187007e182c0c586d50225019e142806703d5059e36886d502ce182c02f816f02f2061c0eb8113032a0aeca28928308260574a2f811b027604c4114811d034e076c70f81870226159c0ca8415025a19a483a8383073a237c34e8b52834f251c11041678da2034206cc13b0e6e07fa02fc6d102b6054416682c1030e034408e860b083a0a9c02f814505de461c06c405f82b6054416682c101a2182c153811d025a055c0b78179030e017c19f83370a22059c9d186972496498c319865f0cc20ecc0d7922b0826517c13d828e82cf061c1f8838f09c60b2c14e85312a5e06bc337405f82b60b340a882c102ae0c6c0b7817905aa0cec14480d10c1604740968187274618cc0d381af0826517c167817f00be1e5c1cb81671e410b3e09693a30e860b3a16ac15b02a20b3416080d10c160a9c0968179030e0d0406183f1041e0e54330926306020b3e36a81fe859b05440ab815b002e1b440cd811d01a204b40c382cd030a07ac26e81af044e04fc31b870b126613fa166c0d1030e518436a81948597061cae041379ef204dc74c42c385da1c0449242c193724b8a15dc04922190ace0c384fe854b40ec81082ff20290a8e31b82a2834b069475942a3ab5208ba14ccfc31f960b6c7de40b181623fc47f782ff1ff102c6058900905ce4072058c2db06224042001c0b10005014e0298002807b00f400140318062000a016c02d000503b60768002852b254400141338266000a146c39b0005076e0ed80028517438c001428785ae000a142d63f000509c6142800284df0a34001417b82f6000a136cd1d0005096e12d800284d30dc4001425da442000a12bc287000508fe1c98002847308e40014237a43e000a118cc9b000508ae137800284530c2400140238046000a111c70f0005085e1118002825b04b400142018e52000a0ffc2f9000507f619e800283f721ec00141eb9a16000a0c4c189000507a66c0800283c735c400141d7939e000a0e1ca0d0005) (ReplayFast.packedGroup 6 0xa1414f862700ba070401f801502aa05bc289802905c600bc1a48017298a49e401893af015e079c7bd40319486210c771402f85c60704433886b2346206c09381cd01e6290a014c01f029e105414280530c4e01740c9801502b605542898f2b01e600a41a487d110d6021c3de802f006a3aacb258f6880530a7c7ea82ff1f96040c7ee401f829e056c05b801f020600c401e803700520b9c7ae82e31a563f52014c03702b6053c0148031007a04cc00f805505c6357c6ae80331e9d015601b815b029e00a4018803d0266007c6cc8d9700663f0a01bc03d0062007c08180b7029e056c0aa8513089a014c3e88087006e3d3c1718fc2806f064c02e8627069221941828f2b1e9200dc07987b4807b007c08180291f6900ce07e80328063007c08180291f6a007c081814f00623d72019c159234d00c60c9801f020602dc0aa801502b605bc289805900663cfc0798031024e1fbc40c86dd216a02fc78191dd1e2d00ce02c8193003e02dc0a7815b02aa144c226845500a61f4404380311e563cbc79a8627069246dc8ee4031806e243a00fc029016e053c0ad815502de144c02f801f012200c480f8fa51e623d4438880550bee01648888477011500c60488081003e017c01480b7029e05540b781790a2600f403f80311e723d5c82180590bee11d4045403182f205bc0aa814f016e00a402f801f0122020401e807f02b6188c0188f251e923d5401b85f708ea129425483531e9e3b9c42d842501b603747a9825f03de0722018c17902de055405b802900be007c0488081007a01fc01880590c46064c238847708ea0234aa18f371e32021c01b80f304c61ed440a81ce8063144c0bc816f02aa02dc014805f003e0244040803d00fe188c03e801502b612a401980df0cf60b1405d803080670164019808d1dc63c642fb808a806700cc2f685ff0bee3c647be80db04fe4a62019c05901163a1c771803301b60d4c12f8812811700dc07991df06a501fe7938fad1f5e00dc2fb847506a6217c45e91db0476022c24d81831d4100f6048801f00be00a405b815500ea00f47938fad1f5e00dc2fb84750caa0d4c42f88bd23b619c425480f6807b007c0a7815b007a3f5c1718f56807b056c0a7802902660b7c048837900fa007c02f80b702aa07ac0b784a90282441c06b8aa9007a109403f8270807b034c02f81870dc203fc01e827c8283080c21280308267573c17182e51eb5024600f8029016e055400a814f02b605bc28990b500aa0c4416d8091095240ec212901481233c5c2128f0a80ab3e948108f311ea21c4478680590c4603cc13191a5024d007e00f812d00be00a405b815503d6053c0ad816f02f21b2436293c104e20684018806523ee550c3e88477037a3b640a0829b02c6038c38c86892045007e02f8029002a056c0b78179030e1b2436281130a9a4f0402a828f0c2e094c00f4055801625dc13f808a80633bdc7818ee31e1a3c6478b803708ea18740f785f0803f3c8400f871e8053432c0aa814f002a0bdc0a080170fa2021c1bc82df016e056c28980291e723f5c7ab803701e600c42268533202a18e402d81328063144c02f9021208617dc23a835310b61fa4093805500b63c6c0cb90148053053c00a82f7002e06dc227844d02aa07ac0ad8029006207fa014c155029e005417b8141002e1f440db844d00be2aa431d844f03d6056c39b820f01221d8c01482a10e321852048c14f002a0bdc39b8307036e148c00b844d00be05540a087d11a2e0ed431d837902de05e40c38167032e050c048847704fe07b40c18ec5037f12a474041838306269c18641bd9d563f2c0718f02836f053c00a82f702aa050400b87d106f214cc13694730c720c2c18387370ab615741398142835703cc0a3d1af0691050e4bb824f016a050c1778236826700dc07981270fd6468c3f187b510ce18442e4819106923ddc1029016816f00540a7815b02aa144c7de8f4d1e5a03cc0a381ab05ee005c0998fef016e016c7fe81270c42468c4338348826706ac0cb81328357053c00a815b1f7a051c0aa8f2d1e9a03cc0bc85131f42016409387ef1032092c2128f4d00b2144c299826d1fde18ac2ad84e30c4e4ebc0e781e704be3dd414786c50c0e03120a3cf4d05be0b8c17b8fa0826736bc0aa8f2d029e3d340ad8fbd1b5a0054289813301fa113400b8f9502b214447ba91a71f42079c3129000826702dc0a78f0902b63ef400a815500be3fc409980e31d7104ce7fe8daf1e5a3d346d685130076022c9218ff90c321d44800813303563e82099c51106160c1c12740b783f602dc07f9002816f061c3648112815f07bc9d740a7a0e20b1a04fc32f064a2ca2045c0af016a024411b408392860cac339407f8a6618ac0c380b6802b0054041801700f601fc0a7818703c605ac097808b0822173488280a68117017c00a8083029e061c33d808b0a5d015e0648168802b015c0818083002e01ec03f814f030e0054327864b0d9e1b0c8828053014e009455488f0802b027c02b80fd02060554041807f042e07ac00b807b029e056c00a8763031a02d476c8133036e051c8829375045d06de29992970dae1de200ac155010601fc10b81eb013e1c6402b810302b605bc0bc8075045e1c84827826b007200520a3c0fd010601ec03f814702b209548d341598ab6022a0a3c4e50115)))) (q (q (ReplayFast.packedGroup 6 0x61c005945f004e071c023869102221c6401480c30db6022c2a6801f03be00640838ee1206e039c73a40298ca200140918019020e04c41c190751286027c1ce82bb0aea52ea013c16f000a001c008945f08b2107420a8179001e019c328864d00be046c09d814b0a56048c013802900860062014c13120ea0cbc34e95be804f517c0968027008604c4087869d20e9009ea2f812d009a02d40138719235606c2013c27f0e3e062a008c00f0c9a00140bc80670ca2001c0b7844708264a0c0368009008a0124375813b024604b4a2f801100331b6c0c740118e3208fc36d8131026e3d044a1400f800e0014096805f030e0474068800f02ba04ec292852b0022009c00c84010096069c5138e1f00960114005822f0e3246ac38a81b105a6177c13b835b08de1ba407f8ed8804f001408e852b01a2183c1174019800a05e4033841280230014003811d0a4a4b8c0688187028a0fec38d82a702cd003e0028007023a03440968187001e156c2ae855f09c6148c1d9822e801f001c00280d10092052c08e841d25c605bc096805f030e05e4033801101be0fec1538167004a035c0868161092204f40d2800f0246387c04181308023052c0c38531000e0014068817900ce009c390804925c6104c2e7804f050e00a400882750d7100461438007000a03440bc80672506047420e92e302de04b402f86e10032077c13f80b5005a33cc8c28011010e02cc7c681211f0d00b600280b502f2019c13b801080530a1c02f8029005a272a027c007000a03440bc80672506009c08e816f1176069c0f489ff01b6387c04b40278c1e001449388af0dce439467f812d0e81004676a80052306056c0688ecf0e9a3b6476b8e13030205fc008861311763a5419b833b03ee041a008c00502b6249c068811d1db23b1400880df028a1b54364849d23ea3b4c0a8815708d2083c273802500d606fa008c15b1c264a0c2098e95004e01240fb8e870bfa204418b8011009e054474640af95d6038c0738e2481530d844c1830c814b196c9fe40918e8a18c43a083b50a69023e3a286310e821bb4187408d89be1b9c1184015802a3f42015cd051bba00ac6d6408b830e044a043c4790485020607481810c0101060208081010e0c0c80f40418082020414b900c810f010404082971cbd01060208081056e407a040c103208d01fe062828e8083010481c807f010e01040408de12c561efc00495d704ae120c097407f810e05ac045807e810f0104040807f1bc201948028087011705247fa40878db2401a032ccf5030e019410b800b0012441410385cd081613fc10040819be636cc302892c80ff010472a8e6b0c0a18b403f8d9b081d01fe06f862d0c0a34346f0962b0f7e0b740c380091c46104412b84831cbe044c360832280830104733407d8c1e1f24207800b001233d410382b280bb18dc9688065220a002410b404180820172032c2b50f6d0106168901f008233d43ae848d1e320384768404185a2407c6f18de1030e01047be81f700ca061426e856509060aa462e406599d243fc7d681d51da2061c2898de31bc2037c2418565234e14948228f5505e2231440b91a3272e038479b8f190092023c16e4061884610842e6826480bb18fc0b64037806e3b1202dc1dd1f9501668138e690606406a02ac18501be4a12029cf791dda12a47bf402f805e3f0a006c00d0d9a014a006c10300aa00340039172801b003406840558206017cb154053820602c45dc8072806f3b0417f8ece801b00dc00687be806f00dc67a800109ba061c0c2819b0aca0aa42078ceb001203b201bd1290816014420685cd1b36047200dc6db01be044c0c380370036406a01ec0df093612643668555022500de2c581a10d1603ba018c2bf0062394c16d8e58806b05e411a4033806605e431586dd0db608a405480a5046900ce0bc862b0dba1b6c11480a9046a406c813851906063d740a78e6880630afc18183131fdd00be7ea82e71f7900a61da88ed12e6046200fc20f07b203d200ac2af0761001e0a78015003e00c4142853304da014c2ae855f09c600a4017800700661f447d183f505ee51cc18582330ea647ac80b4033800e00a400f814f002a00c400b82f71f45001e0178029003e053c00a8031050a0a7c01f815b02aa05bc0038f270066531493c908f05b23d1c7d58ef71ec203cc0c88035055a453c0fa8811017a29a2019c51302aa053c00f801500620a1414f8029005e001c793845100be3eb47a38fab0bde016c30d8033069221a445b832706b1001e017814f002a007c018826d09c6157c2ae8533050a0a7c029803f02aa144c4ec806305ee51cc1858085004a0b7c119808723d600dc7a98f351ef6016c0798006806f00dc3a98f3a806f186c01987531eb100ce02d81aa805f00a400f814f002a00c4142829f02b60554289802f1f263cac7a48fc31faa0bdc079805b0c360b7c0a34007a3ae064401a8006805f00a40a7801502b6005c17b8f928053005400f8031029e056c0aa8029005e3f0a018c03f00ca1124042402f807e061c289802f010a0184032829f211e068a017c44907ea3d3c1308f2e8053007c01f8015029e056c0aa8513082a01743138285053e00a47a48f5303de00bc228834900be21a47aa88b70bde0d62017cf49082a0a140bc801724f2423c6a982d9128500a600f814f082a) (q (ReplayFast.packedGroup 6 0x8c200bc0150026047401f840f0c1e074a009c0150016001c11a80010c0a1b6c3688283004605bc0c280db022605f437d8247066a005c00940198016000400c821f006d00667628ec10606384a00ac00b000e099c058821f0061002e19a800b002a001c96891cb222d005600580150002001c11a800b0032078c0b7811d007e053c0aa94c5010a090480e8f0d00c61d143b388f908221c840dd81e301be006c09f899504fe0c7c01082c9267e0f3a00dc4f9230900660038015023a00fc0a78155081e0904134876702fe08a200ac0332391004e00c8f0c801705bc00382350002099c0588031053200f403a814f02aa090431586530c0e180c040929d1ef214341b7801507420cbc3444001802600ec00080b514320a2404240018016006c0008ddd1ba20bfc6e040018026002c01d801b016201548ea802702de4444243802d2c1a09fc009815b0036002c00380b100aa47540f8803b004e05bc8888487005a018c0f1814f06fe00843928001008603c424884ff0055010e37090510122023a016c0b1080a078c0a7837f000e07c40b7890b010a00b40c0877f0dc20824141874b0042067c3928094805b056c0aa800703e205bc016815b02aa053c1bf80b1000e016c02191e7033e1d4404a40438bb20a0c259802105421c941d980f10dc218c4828402d846208a4015c4df230a08bc8ad8202804f001c005801b0162004c01d908f08224a142e885cd03c61d040ad822e8037004c01d800b004e575c00d80130076286410f8084804f004c01d80271432550c90d808502aa097411484df0181009e013800b0926006a013c00b0026087c36d80332392068200cd62d0041005e046895a8027002c08e86db00b2002e00388f5000e002c50c8422801702b434781e302de05e4003818d20be026c210920b2c56099c8b9929f0b9a1b840cd8487082203c4144827f04a6000427d815d063638bc00583ce801f03bcb0f800b81aa0bd2003c187001e005c009800b01be05ac0f1819502de05dc003800100ce49e4013802b008a121c05595d716ba01cc0128071051204b471780188057004c007800b02d6061c0ca817700ce001c096805f03c6037c8fa827900561b6c0048073005a44140a882a2804f004c007800b02d6061c0ca817700ce001c06f812d00be078c01391f504f200ac004802d02a2010c3df82a32209010e007800b02d6017c0098187000e06540bb8067004e09e436d8078805b061c15e402b802e061c208871b117614c2013c0452c1a575c208925700e5002e009800f0016009a014c347022d002e00780170056002c0bc8029005a02a409a40298056002c0eb8013001e442c0c3876500d21b2c0ce8797005222ac032835f06aa462c14281512c2d00b6015800b016a3b62015c1770206019a005c18503ae1374009800f2216005c0c382b1001608c4100814b0b9a14bc8d98227220a017450c835b1a25002e0c384dd030a0ac40eb910b2362183c12d88cb0016344c1ad835d100201f408f8679047100a6003817909ba004c007910b002e061c1188201048e052c0ab85d10b9a14bc8d981a70e8607a41474027881617342068009220a003c009912900a201ca009c00f004e001c0678012804f1b74009c013001e005c013800700621efc9398179019656440ae821d0681009e00380d0802707ac08a818509ba141c0078017030e004c0d489bd0dce18ac03487428027061426e850703d6003c00b8187004e004c003876300d200ac2b2814b0cfa4d62013c1eb050a053403b401383d604540c284dd0a0e12cc0078017030e47e4882802b01a2004c09c889702d6089c8c689ab234d007e07180e51c25004656380eb192d003e0078005004e05e4033816f02f600a4008801f03d2036c4fb8f20805300140138187032a05e4033816f02d200440bd8ac7157e0e249d487fb11c64b0a013c179000a003c033816f02f605fc008801f02d22b1c56492bf0b36431446b8aa120d60cdc95b8ab0803f007c6508c9f13d204140648c311dd20cdc631401f803e009c5e192bf066e029c46b4027871203242b9875f0756538c83793fb0ffe1a8434d90ab20fa288c3b686f703f1007e18d8cad04b203247748c37066e319a008c005025a05bc007817900ce007c0f48011063605a401380290636207c862865b066e2aba014c39f103d009e18d8af306f615d4a4f86751572042419b8aac803f001c0078179000a019c18d816f025a007c0b4802702fe00a454e822515e500a6595881e804f05a406d8005025a022c2b383cd109e42ac83e802727aa0c7a013cf151c4e039caf4401f801e004618d80d4801f061c00780110db6065200cc019167e29b49f58b248033196c1bd801902d241d440f81e08033275c053884c802300140bc800f00ce19440b7812d00be007c008810f003202941c140198ca2193400280188023001400786510c9a017c0bc8011003305fc045854d03d205fc362828f280623c2008c005001e1944003801108b2107400f81230032009c36d827f0415009e002800f0ca2001c0088459083a007c091801902de05e41e086db0ca219243268005011615342a886c5051e03140c794df049a094486b401f800a05e400786510c92193402f86db011603642a6801f0d8a01fa00cc005000e004422c841d02f2003c03386510c9219340b7812d00be) (ReplayFast.packedGroup 5 0x4e0008179001605bc06f80050029003e006816f02f2002c00787f120d6004c9728ac8802b063434581290ffa2a844408ac080274fbc007c00d001e000e0068013001605e4a07838527c6000c0498cac80070034000817900160014001875901263282009c16f000205e4002940f070a4f8c5638ac10eb2000a007c16f000205e40058005001e2b2453f818d158e4b9431a88e9268a2b02007c0df000205e400580050b32003c5d19453031a1a3c3ff8cad24e2026ca6b849d1942118c501400f8126002a006c00d000206341bd8005000605bca5c800f151a004c1418b2b20c2563c2ba8adf052605a2009ca77065e542c3c2884f0aea15e485581990eb22b7a007c00f001500361bd909b02de0004005800506f600340078a7715e60cbc1e6884f215641f499892c315be18d40cc400f86f60332006c00b02de0dec1448283019a2bcc54f94151519002e003803480130e741be8a3b0215000600486dd00010026003800102d600248b98cf5019d002600080090206002c80d4009801201cc003800102d600fc207860f0ece040c140400982de003400380010d9608ac0be817f066651fc3cb839706aa0d7c0f480db05e61b5c0bc803900e605ac07e815502b6437c017831f20ea084400482d3147604ac02b400d800205fc0be807302d6001c01f840f0d960ddc115400b835e400a004c289016a0c34175400180020cd48134001800e00040bc8009063605bc0ad8157001658ac006817f0302034482f80130d1e09e403092d108421d741188407051249ec2598e2f066e0494057800e80270cd4003800102f2002418d816f02b6055c005962b001a05fc0c080d120be054411a86d504f2018496884210eba08c457584b303724e3c19b86af055500360bf80d120be08d4006910b0082004c01481ed002a2c5c762401583da007c00a837b20f2086c56f4015957e549c64c401381a2442c0bf8235051209fc00a8ec5068e004a00ac0d1221608d40518013802638bc59a401386f60f3411e8d87109a30348359626801700240ad80590012056c0ec400982f2002c00a8013000e417c21184212c5645cc94f80090b9a0a24110815d082204548c840138016001c11a80190026047400b801b00421b240a782a5000e08d4000802102de04740f2819f04820bfc36a828d202641ec10885f900a5008608e814f033e090417f901a80370054009811d007e005c0f180070ece10440058013023a084400b80150016004c08e807b0002078c003874501f20a44242803f004a05bc00d81151236026414180da8037005c0058013023a01ec00081e3000e1d1407c829103761ccc36a822902aa))) (q (ReplayFast.packedGroup 4 0x9bc19b81b310c500260058009000f0004001817d02fe06240f481e302de05a400393d511c2238c3fc885722324cc454a4007801605bc001817d000205fc0c4816903c605e41c5815f157d000e0bc816f001a001c5648003157e0e2c25e800f013a1aec13f8a92801f00040028014800f000c00681790016001c0058093001d00560c0818d016a3b32008c7ff100642ac43887c50af2002c051859902de00040bc8005002a004425e84650eea01d415c84ae802b4ea41ba80e90172437a007c179193232b42bc818d174603247794007800e574c64c92710fe21fec83888e3286e50845fd800f18d1004e93887f5110a1fc42bd875f09ae1bf4410847302e1003e9c8909121662e8c37981ad1871001e2bd83890ebe166439283ab0cd64ac4b1392d311d223bc8558a23100a02240ba400381be0034000817900160014007834f002616641d58003195a063434581290ffa30e44408ca0800700040bc800f001a004c1d580fb074631a41418b3f001603242cc8343069a001c2bd827f1746000c05080f704921fc43fb87f500ea19a48388827110a1ff40b982451942046c0f98153038a040419b815c80270d3c0b7800102f2002c0028ac90b2e1c941d483a515262ac40098ac70c6a2b040b286fd0fa61ddc080894d15420c6c53f82a10039) (q (ReplayFast.packedGroup 2 0x7a40da800700122a7456e9407158d0026a5c800b0b32001c000800302fe00140da81e903c605e45fc8c97018e00448a140078006001c004800b0b3200040be817f031207a40b78179001a028c009806f17e500361c4800102fa05fc0c481e903c6002c0bc8bf1192219b426b87f30fa62e646308c2f071e) (ReplayFast.packedGroup 0 0x16f000205e4002800303c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35773 : (runProg 6 (evenMask 217) (s35773,get4 s35773 0) p35773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h39 h44 h60 h64 h72 h76 h80 h88 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35773 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R (R Z7752 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R Z1015 u24 24),Z4547,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1753,Z5546,Z1753,Z1753⟩,⟨(R u113 Z2549 113),Z6696,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3707,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 Z1232 88),Z5212,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1949,Z5700,Z1949,Z1949⟩,⟨Z2769,(R (R Z6894 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z459,Z4200,Z459,Z459⟩,⟨Z1393,Z5321,Z1393,Z1393⟩,⟨Z2180,Z5998,Z2180,Z2180⟩,⟨(R u60 Z2962 60),Z7120,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z759 80),Z4366,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5437,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2358 109),Z6416,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,(R (R Z7549 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3525,(R (R Z7799 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z1039,Z4595,Z1039,Z1039⟩,⟨(R Z1812 u103 103),Z5587,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),Z6742,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z3761,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u93 Z1293 93),Z5236,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,Z5737,Z1976,Z1976⟩,⟨(R u39 Z2804 39),(R (R Z6964 u44 44) u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z533 u12 12),Z4231,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u60 Z1417 60),Z5347,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2214 u44 44),Z6068,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2999,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z883,Z4418,Z883,Z883⟩,⟨(R u29 Z1564 29),Z5462,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z6524,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u120 Z3298 120),(R (R Z7590 u44 44) u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3577,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u65 Z66 65)⟩,⟨Z1105,Z4666,Z1105,Z1105⟩,⟨(R Z1839 u44 44),Z5612,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u60 Z2642 60),Z6815,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u8 Z305 8),Z3816,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5782,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u120 Z2871 120),(R (R Z7002 u44 44) u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z554,Z4274,Z554,Z554⟩,⟨(R Z1461 u124 124),Z5373,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2302 45),Z6138,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3046 u124 124),(R Z7291 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z936,Z4467,Z936,Z936⟩,⟨Z1604,Z5494,Z1604,Z1604⟩,⟨(R u80 Z2477 80),(R (R Z6574 u44 44) u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3331,Z7697,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1161,Z4731,Z1161,Z1161⟩,⟨(R Z1870 u108 108),Z5654,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2714 113),Z6861,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3878,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1362,Z5292,Z1362,Z1362⟩,⟨(R u109 Z2116 109),Z5855,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2887 120),(R Z7035 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4318,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z5411,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6352,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7494 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z986,Z4515,Z986,Z986⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5522,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3412,Z7720,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R (R Z7769 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u88 Z1021 88),Z4551,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1758,Z5553,Z1758,Z1758⟩,⟨(R u113 Z2553 113),Z6718,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5217,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1960,Z5711,Z1960,Z1960⟩,⟨(R u120 Z2773 120),Z6914,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u14 Z478 14),Z4207,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1402,Z5328,Z1402,Z1402⟩,⟨(R Z2184 u108 108),Z6006,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2979,(R (R Z7130 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z813 80),Z4374,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5443,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2381 u78 78),Z6428,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3233 u64 64),Z7554,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3533,Z7803,(R u1 Z37 1)⟩,⟨(R u29 Z1057 29),Z4603,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1817 u103 103),Z5593,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z6793,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3765,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1315,Z5241,Z1315,Z1315⟩,⟨(R u39 Z1987 39),Z5745,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2809 u56 56),Z6984,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z537 u12 12),Z4247,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1424,Z5356,Z1424,Z1424⟩,⟨Z2232,(R (R Z6076 u44 44) u108 108),Z2232,Z2232⟩,⟨(R u60 Z3007 60),Z7240,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z908,Z4434,Z908,Z908⟩,⟨(R u29 Z1568 29),Z5468,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),Z6538,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u120 Z3305 120),(R Z7611 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,(R (R Z7827 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R Z1119 u24 24),Z4674,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1848,Z5623,Z1848,Z1848⟩,⟨(R u120 Z2660 120),Z6833,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3825,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1347,Z5267,Z1347,Z1347⟩,⟨(R u8 Z2048 8),Z5801,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7011,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z558,Z4288,Z558,Z558⟩,⟨(R u29 Z1472 29),Z5380,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2313 109),Z6154,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3050 u124 124),(R (R Z7346 u44 44) u108 108),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z958,Z4486,Z958,Z958⟩,⟨(R (R Z1629 u16 16) u64 64),Z5502,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2498 49),Z6588,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3339,(R Z7704 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1172 u24 24),Z5195,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1905 109),Z5662,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3882,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1374,Z5298,Z1374,Z1374⟩,⟨Z2133,Z5954,Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z7066,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4328,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1494 93),Z5421,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z6368,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7515 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z992,Z4525,Z992,Z992⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5527,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2520 113),(R (R Z6646 u44 44) u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3422,(R Z7731 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R (R Z7776 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u88 Z1027 88),Z4556,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1762,Z5570,Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z6723,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,Z5223,Z1254,Z1254⟩,⟨Z1968,Z5718,Z1968,Z1968⟩,⟨Z2777,Z6948,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z499 76),Z4215,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1408,Z5335,Z1408,Z1408⟩,⟨(R Z2188 u108 108),Z6024,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2991,Z7149,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4380,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),Z5449,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),(R Z6448 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3258,Z7580,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3542,(R Z7811 u64 64),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),Z4618,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z5601,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z6800,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3774,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1323,Z5247,Z1323,Z1323⟩,⟨(R u39 Z2001 39),Z5756,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2820 120),Z6988,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u76 Z543 76),Z4252,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1434 u12 12),Z5362,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R Z2238 u108 108),Z6092,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3018,(R (R Z7265 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z926,Z4446,Z926,Z926⟩,⟨(R u93 Z1582 93),Z5475,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6548,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3317,(R (R Z7615 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u1 Z91 1)⟩,⟨(R u88 Z1132 88),Z4692,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1857,Z5637,Z1857,Z1857⟩,⟨(R u120 Z2673 120),Z6840,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z340,Z3861,Z340,Z340⟩,⟨Z1353,Z5272,Z1353,Z1353⟩,⟨(R u120 Z2073 120),Z5809,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7017 u44 44) u108 108),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4295,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1477 29),Z5385,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6180,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3061 60),(R (R Z7370 u44 44) u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z967,Z4495,Z967,Z967⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5511,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2508 113),(R (R Z6602 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3355,Z7709,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1179 88),Z5201,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1924,Z5675,Z1924,Z1924⟩,⟨(R Z2755 u56 56),Z6874,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3886,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1380,Z5306,Z1380,Z1380⟩,⟨(R Z2157 u44 44),Z5968,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2942,(R Z7094 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4343,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1498 93),Z5426,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z6380,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3183,Z7520,Z3183,Z3183⟩⟩,⟨⟨Z999,Z4530,Z999,Z999⟩,⟨Z1733,Z5533,Z1733,Z1733⟩,⟨(R u49 Z2525 49),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3451,(R (R Z7741 u44 44) u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R (R Z7780 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z1031,Z4584,Z1031,Z1031⟩,⟨Z1789,Z5576,Z1789,Z1789⟩,⟨(R u49 Z2576 49),(R Z6730 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z3756,Z244,Z244⟩,⟨(R u93 Z1281 93),Z5229,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,Z5724,Z1972,Z1972⟩,⟨Z2787,Z6956,Z2787,Z2787⟩⟩,⟨⟨(R Z510 u78 78),Z4219,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1412,Z5341,Z1412,Z1412⟩,⟨Z2209,Z6052,Z2209,Z2209⟩,⟨(R Z2995 u124 124),(R (R Z7153 u44 44) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4403,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5455,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R (R Z6508 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3263,Z7584,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R (R Z7818 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1091,Z4653,Z1091,Z1091⟩,⟨Z1830,Z5607,Z1830,Z1830⟩,⟨(R u113 Z2616 113),Z6807,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3810,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1330,Z5256,Z1330,Z1330⟩,⟨(R u39 Z2031 39),Z5772,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2839 u103 103),(R (R Z6994 u44 44) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z547 76),Z4260,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u76 Z1445 76),Z5367,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2297 45),Z6120,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3042,(R (R Z7274 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z931,Z4452,Z931,Z931⟩,⟨(R u93 Z1592 93),Z5488,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6564,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3323,(R Z7622 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1137 88),Z4706,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1866 u108 108),Z5645,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2688 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3874,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1357,Z5279,Z1357,Z1357⟩,⟨(R u45 Z2095 45),Z5842,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2883 120),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u76 Z605 76),Z4310,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1486 93),Z5401,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6244,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7380 u44 44) u108 108),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z980,Z4510,Z980,Z980⟩,⟨(R u80 Z1651 80),Z5516,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2512 113),Z6616,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3393,(R (R Z7715 u44 44) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3682,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1193,Z5208,Z1193,Z1193⟩,⟨Z1940,Z5691,Z1940,Z1940⟩,⟨(R u120 Z2762 120),Z6887,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4195,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1384,Z5316,Z1384,Z1384⟩,⟨Z2170,Z5980,Z2170,Z2170⟩,⟨Z2953,Z7101,Z2953,Z2953⟩⟩,⟨⟨(R Z750 u13 13),Z4351,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1502 29),Z5432,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6396,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3205,(R (R Z7539 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z1009,Z4535,Z1009,Z1009⟩,⟨Z1749,Z5540,Z1749,Z1749⟩,⟨(R u49 Z2529 49),(R Z6672 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3456,(R (R Z7748 u44 44) u108 108),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3464,(R (R (R Z7753 u44 44) u64 64) u108 108),(R u1 Z9 1)⟩,⟨(R u88 Z1016 88),Z4548,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1754,Z5549,Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R Z6700 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3708,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5213,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1951,Z5701,Z1951,Z1951⟩,⟨Z2770,(R Z6900 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u14 Z465 14),Z4202,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1395,Z5322,Z1395,Z1395⟩,⟨Z2181,Z6000,Z2181,Z2181⟩,⟨Z2964,(R (R Z7121 u44 44) u108 108),Z2964,Z2964⟩⟩,⟨⟨Z776,Z4368,Z776,Z776⟩,⟨(R u29 Z1507 29),Z5438,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),(R (R Z6422 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R (R Z7800 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1042,Z4596,Z1042,Z1042⟩,⟨(R Z1813 u103 103),Z5588,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),Z6743,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3762,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨Z1304,Z5237,Z1304,Z1304⟩,⟨(R u39 Z1980 39),Z5738,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2805,Z6965,Z2805,Z2805⟩⟩,⟨⟨(R Z534 u12 12),Z4235,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1418,Z5350,Z1418,Z1418⟩,⟨Z2229,Z6070,Z2229,Z2229⟩,⟨(R u60 Z3003 60),(R Z7162 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z894,Z4422,Z894,Z894⟩,⟨(R u29 Z1565 29),Z5463,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2411 109),Z6527,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u120 Z3299 120),(R (R Z7598 u44 44) u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3585,(R (R Z7823 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z1114,Z4668,Z1114,Z1114⟩,⟨(R Z1843 u44 44),Z5615,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u60 Z2643 60),(R Z6817 u64 64),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u8 Z306 8),Z3817,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1342,Z5262,Z1342,Z1342⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5788,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u120 Z2872 120),Z7007,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z555,Z4276,Z555,Z555⟩,⟨(R u29 Z1468 29),Z5375,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2304 45),Z6140,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3047 u124 124),(R (R Z7313 u44 44) u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z941,Z4470,Z941,Z941⟩,⟨Z1606,Z5497,Z1606,Z1606⟩,⟨(R u80 Z2481 80),(R (R Z6576 u44 44) u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3333,(R (R Z7698 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,Z4732,Z1167,Z1167⟩,⟨Z1871,Z5656,Z1871,Z1871⟩,⟨(R u113 Z2719 113),(R Z6862 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3879,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1368,Z5293,Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z5856,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R (R Z7046 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4322,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z5418,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6358,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7495,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z988,Z4518,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5523,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3413,(R Z7722 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,Z7770,(R u65 Z20 65)⟩,⟨(R u88 Z1022 88),Z4552,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1759,Z5554,Z1759,Z1759⟩,⟨(R u113 Z2554 113),Z6720,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3719,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5220,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1962,Z5712,Z1962,Z1962⟩,⟨(R u120 Z2774 120),Z6924,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4210,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1404,Z5329,Z1404,Z1404⟩,⟨(R Z2185 u108 108),Z6008,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2982,(R (R Z7138 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4377,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1527 93),Z5444,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,Z6432,Z2382,Z2382⟩,⟨(R Z3234 u64 64),(R Z7556 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,Z7805,(R u1 Z38 1)⟩,⟨Z1065,Z4604,Z1065,Z1065⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z6795,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3767,Z283,Z283⟩,⟨Z1317,Z5242,Z1317,Z1317⟩,⟨(R u39 Z1993 39),Z5746,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 Z2815 120),(R (R Z6985 u44 44) u108 108),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u76 Z539 76),Z4248,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u60 Z1426 60),Z5357,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2235,Z6080,Z2235,Z2235⟩,⟨(R u60 Z3008 60),(R (R Z7241 u44 44) u108 108),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z920,Z4435,Z920,Z920⟩,⟨(R u29 Z1569 29),Z5471,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2424 109),Z6540,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3306,(R (R Z7612 u44 44) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R (R Z7828 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R Z1121 u24 24),Z4675,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1850,Z5624,Z1850,Z1850⟩,⟨(R u120 Z2661 120),Z6834,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3830,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1348,Z5268,Z1348,Z1348⟩,⟨Z2067,Z5802,Z2067,Z2067⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7014,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4290,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1473 29),Z5381,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6156,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3051,(R Z7352 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z959,Z4490,Z959,Z959⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5508,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z6592,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3341,(R (R Z7705 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1173 u24 24),Z5196,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1906 109),Z5667,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2743,Z6869,Z2743,Z2743⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3883,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1375,Z5301,Z1375,Z1375⟩,⟨Z2136,Z5956,Z2136,Z2136⟩,⟨(R u113 Z2933 113),Z7082,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4332,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1495 93),Z5422,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),(R (R Z6374 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,Z7516,Z3158,Z3158⟩⟩,⟨⟨Z993,Z4526,Z993,Z993⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5530,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3424,(R Z7732 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R (R Z7777 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u88 Z1028 88),Z4564,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1763,Z5571,Z1763,Z1763⟩,⟨(R u113 Z2558 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),Z5224,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,Z5719,Z1969,Z1969⟩,⟨Z2778,Z6950,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z500 76),Z4216,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1409,Z5338,Z1409,Z1409⟩,⟨Z2189,(R Z6026 u64 64),Z2189,Z2189⟩,⟨Z2992,Z7150,Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4386,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),Z5452,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),Z6496,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3259,(R (R Z7581 u44 44) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3543,(R Z7814 u64 64),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),Z4619,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5602,Z1824,Z1824⟩,⟨(R u113 Z2613 113),Z6801,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3793,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1327,Z5248,Z1327,Z1327⟩,⟨(R u39 Z2002 39),Z5759,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2822 120),Z6989,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u76 Z544 76),Z4254,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1440,Z5363,Z1440,Z1440⟩,⟨(R Z2239 u108 108),Z6096,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3037,Z7269,Z3037,Z3037⟩⟩,⟨⟨Z927,Z4449,Z927,Z927⟩,⟨(R u93 Z1583 93),Z5476,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6552,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3318,(R (R Z7616 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,Z7837,(R u1 Z92 1)⟩,⟨(R u88 Z1133 88),Z4702,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1860,Z5638,Z1860,Z1860⟩,⟨(R Z2678 u124 124),(R (R Z6841 u44 44) u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z343,Z3866,Z343,Z343⟩,⟨Z1354,Z5275,Z1354,Z1354⟩,⟨(R (R Z2078 u72 72) u103 103),Z5810,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2880 120),(R (R Z7018 u44 44) u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u76 Z599 76),Z4296,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5388,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2318 109),Z6192,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3067 60),(R (R Z7377 u44 44) u108 108),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z970,Z4496,Z970,Z970⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5512,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2509 113),(R (R Z6603 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3357,(R Z7711 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3675,Z139,Z139⟩,⟨(R u88 Z1180 88),Z5203,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1930,Z5678,Z1930,Z1930⟩,⟨(R Z2757 u56 56),Z6875,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3923,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,Z5312,Z1381,Z1381⟩,⟨(R Z2158 u44 44),Z5974,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2946,Z7096,Z2946,Z2946⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4344,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1499 93),Z5429,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z6384,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3195,(R Z7521 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z1003,Z4531,Z1003,Z1003⟩,⟨Z1735,Z5535,Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z6656,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3452,Z7742,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,(R (R (R Z7781 u44 44) u64 64) u108 108),(R u65 Z28 65)⟩,⟨(R u88 Z1032 88),Z4586,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1799,Z5579,Z1799,Z1799⟩,⟨(R u49 Z2578 49),Z6734,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨(R u93 Z1286 93),Z5230,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,Z5732,Z1973,Z1973⟩,⟨(R u39 Z2801 39),Z6957,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z512,Z4220,Z512,Z512⟩,⟨Z1413,Z5342,Z1413,Z1413⟩,⟨(R Z2210 u44 44),Z6060,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2996 u124 124),(R (R Z7154 u44 44) u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4404,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5457,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6510,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u120 Z3292 120),Z7585,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R (R Z7819 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1095,Z4654,Z1095,Z1095⟩,⟨Z1831,Z5608,Z1831,Z1831⟩,⟨(R u113 Z2617 113),Z6810,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨Z1333,Z5257,Z1333,Z1333⟩,⟨(R u39 Z2032 39),Z5774,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2867 120),Z6998,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u76 Z548 76),Z4262,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u76 Z1447 76),Z5368,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2298 45),Z6128,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3043,(R (R Z7275 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z932,Z4462,Z932,Z932⟩,⟨(R u93 Z1593 93),Z5489,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2470 80),(R Z6566 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3325,(R Z7632 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,Z4707,Z1140,Z1140⟩,⟨Z1867,Z5646,Z1867,Z1867⟩,⟨(R u49 Z2694 49),(R (R Z6856 u44 44) u108 108),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3875,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1358,Z5280,Z1358,Z1358⟩,⟨Z2107,Z5845,Z2107,Z2107⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7024,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4312,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1487 93),Z5403,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6260,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7381 u44 44) u108 108),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z983,Z4511,Z983,Z983⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5519,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2513 113),Z6620,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3395,(R (R Z7716 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3684,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1200,Z5209,Z1200,Z1200⟩,⟨Z1943,Z5692,Z1943,Z1943⟩,⟨(R u120 Z2763 120),Z6888,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4196,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1385,Z5317,Z1385,Z1385⟩,⟨Z2171,Z5986,Z2171,Z2171⟩,⟨(R u60 Z2957 60),Z7104,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4352,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5433,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6406,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3206,(R (R Z7546 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R Z1010 u24 24),Z4536,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1750,Z5541,Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z6676,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3458,(R (R Z7749 u44 44) u108 108),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3465,Z7754,(R u1 Z11 1)⟩,⟨Z1018,Z4549,Z1018,Z1018⟩,⟨Z1755,Z5550,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z6712 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3710,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5215,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1956,Z5708,Z1956,Z1956⟩,⟨(R u120 Z2771 120),Z6909,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u14 Z466 14),Z4203,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1396,Z5326,Z1396,Z1396⟩,⟨Z2182,(R (R Z6002 u44 44) u108 108),Z2182,Z2182⟩,⟨Z2965,Z7122,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4370,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5441,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2361 109),(R (R Z6424 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3229,Z7552,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R (R Z7801 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),Z4599,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1814 u103 103),Z5589,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2590 49),Z6746,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3763,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1307,Z5238,Z1307,Z1307⟩,⟨(R u39 Z1983 39),Z5741,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2806 39),Z6982,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R Z535 u12 12),Z4236,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u60 Z1420 60),Z5352,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2230,Z6072,Z2230,Z2230⟩,⟨(R u60 Z3005 60),(R (R Z7181 u44 44) u108 108),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z906,Z4425,Z906,Z906⟩,⟨(R u29 Z1566 29),Z5464,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2412 109),(R Z6532 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3300,(R (R Z7605 u44 44) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R (R Z7825 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R Z1116 u24 24),Z4670,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1845,Z5618,Z1845,Z1845⟩,⟨(R u60 Z2648 60),Z6830,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z3818,(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨Z1344,Z5263,Z1344,Z1344⟩,⟨(R u8 Z2043 8),Z5797,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z7009 u44 44) u108 108),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z556,Z4278,Z556,Z556⟩,⟨(R u29 Z1469 29),Z5376,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),(R (R Z6142 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3048 u124 124),Z7321,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z953,Z4471,Z953,Z953⟩,⟨(R (R Z1627 u16 16) u24 24),Z5498,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2482 u108 108),Z6580,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3335,Z7699,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1169 u24 24),Z5193,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5658,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2726 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3880,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1369,Z5296,Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z5862,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2908 49),Z7055,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4325,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1492 93),Z5419,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6360,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7498,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z989,Z4519,Z989,Z989⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5525,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3417,(R Z7726 u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,Z7771,(R u65 Z21 65)⟩,⟨Z1025,Z4553,Z1025,Z1025⟩,⟨Z1760,Z5558,Z1760,Z1760⟩,⟨(R u113 Z2555 113),Z6721,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5221,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1963,Z5715,Z1963,Z1963⟩,⟨(R u120 Z2775 120),(R (R Z6925 u44 44) u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4211,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1406,Z5330,Z1406,Z1406⟩,⟨(R Z2186 u108 108),Z6012,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2989,(R (R Z7145 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4378,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1530 93),Z5445,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),Z6436,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3235 u64 64),Z7561,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3538,(R Z7807 u64 64),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),Z4614,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z5598,Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z6797,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,Z3769,Z292,Z292⟩,⟨Z1321,Z5245,Z1321,Z1321⟩,⟨(R u39 Z1996 39),Z5752,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2817 120),Z6986,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u76 Z541 76),Z4250,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u60 Z1428 60),Z5358,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2236 u108 108),Z6084,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3009 60),(R (R Z7250 u44 44) u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z923,Z4442,Z923,Z923⟩,⟨(R u93 Z1580 93),Z5472,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,(R (R Z6542 u44 44) u108 108),Z2435,Z2435⟩,⟨(R u120 Z3310 120),(R (R Z7613 u44 44) u108 108),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z87,Z3614,(R (R Z7830 u44 44) u108 108),Z87⟩,⟨(R u88 Z1122 88),Z4686,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1851,Z5633,Z1851,Z1851⟩,⟨(R u120 Z2666 120),Z6837,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u39 Z318 39),Z3854,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1351,Z5270,Z1351,Z1351⟩,⟨(R u120 Z2068 120),Z5805,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2877 120),(R Z7015 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u76 Z593 76),Z4293,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1474 29),Z5383,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),(R Z6166 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3054 60),(R (R Z7355 u44 44) u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z960,Z4492,Z960,Z960⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5509,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z6596,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,Z7706,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1175 88),Z5197,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1917 109),Z5671,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2752,Z6871,Z2752,Z2752⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3884,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1376,Z5302,Z1376,Z1376⟩,⟨Z2145,Z5958,Z2145,Z2145⟩,⟨(R u113 Z2934 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4334,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1496 93),Z5424,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),(R (R Z6376 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3181 u64 64),Z7517,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z997,Z4527,Z997,Z997⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨Z2522,(R (R (R Z6650 u44 44) u64 64) u108 108),Z2522,Z2522⟩,⟨Z3427,Z7733,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R (R Z7778 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z1029,Z4570,Z1029,Z1029⟩,⟨Z1765,Z5572,Z1765,Z1765⟩,⟨Z2574,Z6725,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1266 29),Z5226,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1970,Z5720,Z1970,Z1970⟩,⟨Z2780,(R (R Z6952 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R u76 Z501 76),Z4217,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1410,Z5339,Z1410,Z1410⟩,⟨Z2203,(R Z6028 u64 64),Z2203,Z2203⟩,⟨(R Z2993 u124 124),(R Z7151 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4388,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1552 u78 78),Z5453,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6500,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3260,Z7582,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,Z7815,(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),Z4620,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5603,Z1825,Z1825⟩,⟨(R u113 Z2614 113),Z6803,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3794,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1328,Z5249,Z1328,Z1328⟩,⟨(R u39 Z2003 39),Z5760,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2828,Z6990,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z545 76),Z4256,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1441,Z5364,Z1441,Z1441⟩,⟨(R Z2240 u108 108),(R Z6098 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3038,(R (R Z7272 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨Z929,Z4450,Z929,Z929⟩,⟨(R u93 Z1590 93),Z5479,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6556,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3319,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3618,(R Z7842 u64 64),(R u1 Z99 1)⟩,⟨(R u88 Z1134 88),Z4703,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1863,Z5641,Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z6843,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3868,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1355,Z5276,Z1355,Z1355⟩,⟨Z2083,Z5816,Z2083,Z2083⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z7019 u44 44) u108 108),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4306,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1484 93),Z5389,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),(R (R Z6208 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7378 u44 44) u108 108),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z971,Z4506,Z971,Z971⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5514,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2510 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3361,(R (R Z7712 u44 44) u108 108),Z3361,Z3361⟩⟩⟩,⟨⟨⟨Z141,Z3679,Z141,Z141⟩,⟨(R u88 Z1181 88),Z5206,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1936,Z5679,Z1936,Z1936⟩,⟨(R Z2758 u56 56),(R Z6882 u64 64),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u1 Z415 1),Z4191,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,Z5314,Z1382,Z1382⟩,⟨(R Z2159 u44 44),Z5976,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z2947 60),Z7099,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4346,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1500,Z5430,Z1500,Z1500⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6388,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3196,(R (R Z7524 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z1004,Z4533,Z1004,Z1004⟩,⟨Z1736,Z5536,Z1736,Z1736⟩,⟨(R u49 Z2527 49),Z6660,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3454,Z7743,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3512,(R (R Z7797 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u88 Z1033 88),Z4587,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1800,Z5580,Z1800,Z1800⟩,⟨(R u49 Z2579 49),Z6735,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3759,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u93 Z1287 93),Z5233,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,Z5733,Z1974,Z1974⟩,⟨Z2802,Z6960,Z2802,Z2802⟩⟩,⟨⟨Z530,Z4226,Z530,Z530⟩,⟨Z1414,Z5343,Z1414,Z1414⟩,⟨(R Z2211 u44 44),Z6062,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2997,(R (R Z7155 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4414,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),Z5458,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6516,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3293,Z7586,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R (R Z7820 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1101,Z4655,Z1101,Z1101⟩,⟨Z1834,Z5610,Z1834,Z1834⟩,⟨Z2626,(R (R Z6811 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z302 8),Z3813,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1335,Z5258,Z1335,Z1335⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5778,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u120 Z2868 120),(R Z7000 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z550,Z4266,Z550,Z550⟩,⟨(R u76 Z1451 76),Z5371,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2299 45),Z6132,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3044,(R (R Z7276 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z933,Z4464,Z933,Z933⟩,⟨(R u93 Z1594 93),Z5492,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2471 80),(R Z6568 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3327,(R (R Z7690 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,Z4708,Z1146,Z1146⟩,⟨(R Z1868 u108 108),Z5652,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2708 113),Z6857,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3876,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1359,Z5283,Z1359,Z1359⟩,⟨(R u109 Z2110 109),Z5846,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z7026 u64 64),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4314,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1488 93),Z5407,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),(R (R Z6266 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z984,Z4512,Z984,Z984⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5520,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3397,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3688,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 Z1228 88),Z5210,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1946,Z5693,Z1946,Z1946⟩,⟨(R u120 Z2764 120),Z6890,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4198,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,Z5318,Z1390,Z1390⟩,⟨Z2172,Z5992,Z2172,Z2172⟩,⟨(R u60 Z2958 60),(R Z7106 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 Z756 80),Z4362,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1504 29),Z5434,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),Z6408,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3207,(R (R Z7547 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R Z1011 u24 24),Z4545,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1751,Z5542,Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z6680,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3460,(R (R Z7750 u44 44) u108 108),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R Z7762 u64 64),(R u1 Z18 1)⟩,⟨(R u88 Z1020 88),Z4550,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1756,Z5552,Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z6713,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z194,Z3715,Z194,Z194⟩,⟨(R u88 Z1238 88),Z5216,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1957,Z5710,Z1957,Z1957⟩,⟨(R u120 Z2772 120),(R (R Z6910 u44 44) u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u14 Z476 14),Z4206,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1401,Z5327,Z1401,Z1401⟩,⟨(R Z2183 u108 108),(R (R Z6004 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2978,(R Z7127 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4373,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1509 29),Z5442,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z6426,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3232 u64 64),Z7553,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3531,(R (R (R Z7802 u44 44) u64 64) u108 108),Z35⟩,⟨(R u29 Z1051 29),Z4602,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1815,Z5591,Z1815,Z1815⟩,⟨(R u49 Z2591 49),(R Z6747 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3764,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1309,Z5240,Z1309,Z1309⟩,⟨(R u39 Z1984 39),Z5742,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u39 Z2807 39),Z6983,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z536 u12 12),Z4246,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u60 Z1422 60),Z5354,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2231,(R (R Z6074 u44 44) u108 108),Z2231,Z2231⟩,⟨(R u60 Z3006 60),(R (R Z7220 u44 44) u108 108),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z907,Z4426,Z907,Z907⟩,⟨(R u29 Z1567 29),Z5467,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z6536,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u120 Z3304 120),Z7606,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u65 Z69 65)⟩,⟨(R Z1118 u24 24),Z4671,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1847,Z5620,Z1847,Z1847⟩,⟨(R Z2651 u56 56),Z6831,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u8 Z308 8),Z3823,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1346,Z5266,Z1346,Z1346⟩,⟨(R u8 Z2045 8),Z5800,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2874 120),Z7010,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z557,Z4280,Z557,Z557⟩,⟨(R u29 Z1470 29),Z5377,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6148,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3049 u124 124),(R (R Z7325 u44 44) u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z954,Z4474,Z954,Z954⟩,⟨(R (R Z1628 u24 24) u64 64),Z5501,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2491 49),Z6584,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3337,Z7701,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1170 u24 24),Z5194,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5661,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2731,(R (R Z6864 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z366 8),Z3881,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1370,Z5297,Z1370,Z1370⟩,⟨(R u109 Z2128 109),Z5868,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R (R Z7061 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4326,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1493 93),Z5420,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6366,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7500 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z991,Z4520,Z991,Z991⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5526,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3420,(R Z7729 u64 64),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R Z7775 u64 64),(R u65 Z22 65)⟩,⟨(R u88 Z1026 88),Z4554,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1761,Z5567,Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z6722,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5222,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1967,Z5716,Z1967,Z1967⟩,⟨(R u120 Z2776 120),Z6946,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4212,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1407,Z5333,Z1407,Z1407⟩,⟨Z2187,Z6016,Z2187,Z2187⟩,⟨Z2990,Z7146,Z2990,Z2990⟩⟩,⟨⟨Z830,Z4379,Z830,Z830⟩,⟨(R u93 Z1531 93),Z5447,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6444,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3242,Z7579,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,Z7809,(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),Z4616,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5599,Z1821,Z1821⟩,⟨(R u113 Z2605 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3773,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1322,Z5246,Z1322,Z1322⟩,⟨(R u39 Z1999 39),Z5754,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2818 120),Z6987,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u76 Z542 76),Z4251,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u60 Z1431 60),Z5361,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2237 u108 108),Z6088,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3012,(R (R Z7258 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z924,Z4444,Z924,Z924⟩,⟨(R u93 Z1581 93),Z5474,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6544 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3313 u124 124),(R (R Z7614 u44 44) u108 108),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u1 Z90 1)⟩,⟨(R u88 Z1124 88),Z4688,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1854,Z5636,Z1854,Z1854⟩,⟨(R u120 Z2667 120),(R Z6838 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u39 Z320 39),Z3860,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1352,Z5271,Z1352,Z1352⟩,⟨(R u120 Z2070 120),Z5806,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2878 120),(R (R Z7016 u44 44) u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4294,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1476 29),Z5384,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2316 109),(R Z6168 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3056 60),(R (R Z7363 u44 44) u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z962,Z4494,Z962,Z962⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5510,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6600 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,Z7708,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3671,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1177 88),Z5199,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1920 u103 103),Z5673,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,(R Z6873 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3885,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1378,Z5305,Z1378,Z1378⟩,⟨Z2156,Z5960,Z2156,Z2156⟩,⟨(R u113 Z2939 113),Z7089,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z724,Z4342,Z724,Z724⟩,⟨(R u93 Z1497 93),Z5425,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6378,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3182 u64 64),Z7519,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z998,Z4528,Z998,Z998⟩,⟨Z1723,Z5532,Z1723,Z1723⟩,⟨(R u49 Z2523 49),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3428,(R (R Z7734 u44 44) u108 108),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R (R Z7779 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z1030,Z4572,Z1030,Z1030⟩,⟨(R u39 Z1770 39),Z5575,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2575,Z6726,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z239 65),Z3741,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1267 29),Z5228,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1971,Z5723,Z1971,Z1971⟩,⟨Z2785,Z6954,Z2785,Z2785⟩⟩,⟨⟨Z505,Z4218,Z505,Z505⟩,⟨Z1411,Z5340,Z1411,Z1411⟩,⟨Z2205,Z6030,Z2205,Z2205⟩,⟨(R Z2994 u124 124),(R (R Z7152 u44 44) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4402,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z5454,Z1553,Z1553⟩,⟨(R u45 Z2394 45),(R (R Z6506 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3261,Z7583,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R Z7816 u64 64),(R u1 Z44 1)⟩,⟨(R u93 Z1088 93),Z4650,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1828,Z5606,Z1828,Z1828⟩,⟨(R u113 Z2615 113),(R Z6805 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3799,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1329,Z5253,Z1329,Z1329⟩,⟨Z2030,Z5769,Z2030,Z2030⟩,⟨Z2831,(R Z6991 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z546 76),Z4258,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u76 Z1442 76),Z5366,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2241,(R Z6100 u64 64),Z2241,Z2241⟩,⟨Z3041,(R (R Z7273 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨Z930,Z4451,Z930,Z930⟩,⟨(R u93 Z1591 93),Z5480,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6560,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3320,Z7620,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1135 88),Z4704,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1865 u108 108),Z5642,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2687 49),Z6848,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3873,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1356,Z5278,Z1356,Z1356⟩,⟨(R u45 Z2084 45),Z5838,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R Z7020 u44 44) u108 108),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4308,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1485 93),Z5398,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6224,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7379 u44 44) u108 108),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z979,Z4508,Z979,Z979⟩,⟨(R u88 Z1650 88),Z5515,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2511 113),Z6608,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3392,(R (R Z7714 u44 44) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3680,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u88 Z1184 88),Z5207,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1937,Z5688,Z1937,Z1937⟩,⟨(R Z2760 u56 56),(R Z6883 u64 64),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4194,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1383,Z5315,Z1383,Z1383⟩,⟨Z2161,Z5978,Z2161,Z2161⟩,⟨Z2952,(R (R Z7100 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4350,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),Z5431,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z6392,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3202,(R (R Z7532 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z1005,Z4534,Z1005,Z1005⟩,⟨Z1737,Z5537,Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6664,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3455,(R Z7747 u64 64),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3517,(R (R Z7798 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u88 Z1034 88),Z4593,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1811,Z5586,Z1811,Z1811⟩,⟨(R u49 Z2586 49),Z6737,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3760,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1292 93),Z5234,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,Z5736,Z1975,Z1975⟩,⟨(R u39 Z2803 39),Z6963,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z531,Z4227,Z531,Z531⟩,⟨Z1415,Z5345,Z1415,Z1415⟩,⟨(R Z2212 u44 44),Z6064,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2998 u124 124),(R (R Z7156 u44 44) u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4416,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z5459,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),Z6520,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3294,(R Z7587 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R (R Z7821 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1102,Z4656,Z1102,Z1102⟩,⟨Z1837,Z5611,Z1837,Z1837⟩,⟨Z2628,Z6812,Z2628,Z2628⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),Z3814,(R u39 (R u8 Z304 8) 39),(R u39 (R u8 Z304 8) 39)⟩,⟨Z1337,Z5259,Z1337,Z1337⟩,⟨(R u39 Z2035 39),Z5781,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7001,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z551,Z4270,Z551,Z551⟩,⟨(R u76 Z1453 76),Z5372,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2300 45),Z6136,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3045,(R (R (R Z7277 u44 44) u64 64) u108 108),Z3045,Z3045⟩⟩,⟨⟨Z934,Z4466,Z934,Z934⟩,⟨(R u93 Z1595 93),Z5493,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2476 80),Z6572,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3328,(R Z7696 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z4730,Z1148,Z1148⟩,⟨(R Z1869 u108 108),Z5653,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2713 113),Z6858,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3877,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1360,Z5284,Z1360,Z1360⟩,⟨(R u109 Z2115 109),Z5852,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7028,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4316,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),Z5410,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7490,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z985,Z4514,Z985,Z985⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5521,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3399,Z7718,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3706,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5211,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1948,Z5696,Z1948,Z1948⟩,⟨Z2768,Z6893,Z2768,Z2768⟩⟩,⟨⟨Z455,Z4199,Z455,Z455⟩,⟨Z1391,Z5320,Z1391,Z1391⟩,⟨Z2179,Z5996,Z2179,Z2179⟩,⟨(R u60 Z2959 60),Z7118,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z758 80),Z4364,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1505 29),Z5436,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z6412,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3208,(R (R Z7548 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R Z1014 u24 24),Z4546,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1752,Z5545,Z1752,Z1752⟩,⟨(R u49 Z2532 49),Z6692,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3462,(R (R Z7751 u44 44) u108 108),Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35773 ok35773)
