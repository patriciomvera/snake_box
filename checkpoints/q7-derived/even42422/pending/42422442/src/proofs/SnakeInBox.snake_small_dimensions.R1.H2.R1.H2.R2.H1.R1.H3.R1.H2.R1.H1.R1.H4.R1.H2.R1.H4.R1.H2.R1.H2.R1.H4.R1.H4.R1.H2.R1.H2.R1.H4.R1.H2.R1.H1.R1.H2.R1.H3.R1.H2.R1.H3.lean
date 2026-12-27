import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s29252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819754099167117364) (lf 57349) (lf 57349)) (node (lf 65424633258007) (lf 1080980466318344236) (lf 65424633258007) (lf 65424633258007)) (node (lf 843877) (lf 140754334679156) (lf 843877) (lf 843877)) (node (lf 141304358887615) (lf 1071964470836396100) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1225023080250851336) (lf 116561319559252) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8523341879) (lf 900818887963639860) (lf 8523341879) (lf 8523341879)) (node (lf 7584161865) (lf 828759097989333006) (lf 7584161865) (lf 7584161865)) (lf 3326247)) (node (node (lf 88859811120685952352403462) (lf 954862082686615568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 9372081006510169096264) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974385) (lf 7305658340891777351716) (lf 1974385) (lf 1974385)) (lf 3440993)) (node (node (lf 1351139265865949220) (lf 954855485616947240) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 14295908548) (lf 1130538757541249062) (lf 14295908548) (lf 14295908548)) (node (lf 1135041812513849524) (lf 1153035864956862502) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 10939531280))) (node (node (node (lf 1006706695) (lf 963870386754863158) (lf 1006706695) (lf 1006706695)) (node (lf 9076626847213796245654) (lf 7896017207143898185774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990891) (lf 7305658325498614562824) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 1062977062656868440) (lf 3195139) (lf 3195139))) (node (node (lf 3691175955) (lf 1144031964036055126) (lf 3691175955) (lf 3691175955)) (node (lf 614467) (lf 8855337975369133785142) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 90165859352596) (lf 1925227) (lf 1925227)) (lf 3424567)) (node (node (lf 31338833174537) (lf 131948912050192) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044949476249747592) (lf 9372081014206750490710) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 141303419363505) (lf 7674674287159932289060) (lf 141303419363505) (lf 141303419363505)) (lf 3162479)) (node (node (lf 131403384971431) (lf 9371900844932887904296) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 138001058037816) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323383) (lf 107763951403076) (lf 140204310323383) (lf 140204310323383)) (lf 900812295390167080))) (node (node (node (lf 13355835527) (lf 117653516058659) (lf 13355835527) (lf 13355835527)) (node (lf 12416639157) (lf 1080959575597252654) (lf 12416639157) (lf 12416639157)) (node (lf 16443580645) (lf 7674737322161552801800) (lf 16443580645) (lf 16443580645)) (lf 3326217)) (node (node (lf 1515657) (lf 1144052852273938499) (lf 1515657) (lf 1515657)) (node (lf 12027736542807803314182) (lf 963880277192015936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175177957) (lf 127550328864788) (lf 16175177957) (lf 16175177957)) (lf 3293509)) (node (node (lf 128104984289447) (lf 138546787385360) (lf 128104984289447) (lf 128104984289447)) (node (lf 130856783577286) (lf 140754333794312) (lf 130856783577286) (lf 130856783577286)) (node (lf 1990771) (lf 9076689887159191650340) (lf 1990771) (lf 1990771)) (lf 3391869)) (node (node (lf 3557187603) (lf 1135002771930857516) (lf 3557187603) (lf 3557187603)) (node (lf 6510288969) (lf 1130517868967493702) (lf 6510288969) (lf 6510288969)) (node (lf 7852597305) (lf 140753059053672) (lf 7852597305) (lf 7852597305)) (lf 109964249595948))) (node (node (node (lf 13490266249) (lf 954873085252239432) (lf 13490266249) (lf 13490266249)) (node (lf 2056371) (lf 9298122879135705120814) (lf 2056371) (lf 2056371)) (node (lf 7986798663) (lf 738668406630416398) (lf 7986798663) (lf 7986798663)) (lf 3326231)) (node (node (lf 29140078338053) (lf 109955994976272) (lf 29140078338053) (lf 29140078338053)) (node (lf 40136939708425) (lf 139646433230912) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194347) (lf 828759098526203926) (lf 16175194347) (lf 16175194347)) (lf 3539285)) (node (node (lf 8560081976655523119240) (lf 783718700582027304) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1728595) (lf 1130504671606538262) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 9076843009546522525732) (lf 8389566565) (lf 8389566565)) (lf 13086588944)) (node (node (lf 93091568025198314593337380) (lf 1135007169977434156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510338135) (lf 138005084799064) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675216444) (lf 9003056044246666379320) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 95668450885678)))) (node (node (node (node (lf 1204359) (lf 954862082686738484) (lf 1204359) (lf 1204359)) (node (lf 93696104730989123407855638) (lf 1080981565829988396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843843) (lf 74772696432648) (lf 843843) (lf 843843)) (node (lf 9445881521099733975230) (lf 936857580050448454) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3422740499) (lf 1135023667417153620) (lf 3422740499) (lf 3422740499)) (node (lf 12819292335) (lf 1080962874132398132) (lf 12819292335) (lf 12819292335)) (node (lf 132506789404873) (lf 828740402667782158) (lf 132506789404873) (lf 132506789404873)) (lf 3375405)) (node (node (lf 100616656707719) (lf 1144013269854748688) (lf 100616656707719) (lf 100616656707719)) (node (lf 110514274869385) (lf 9371909876321398472788) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722695761) (lf 1153012775078117412) (lf 62129722695761) (lf 62129722695761)) (lf 3539297)) (node (node (lf 11142112669538808283150) (lf 1134999473396121640) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761367) (lf 138001864065092) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 9076861025044543668262) (lf 2023543) (lf 2023543)) (lf 138546786885648))) (node (node (node (lf 1543626759) (lf 100062001127478) (lf 1543626759) (lf 1543626759)) (node (lf 35737953558581) (lf 9371756733043346669614) (lf 35737953558581) (lf 35737953558581)) (node (lf 8929278100447367282850) (lf 1044931879700856840) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 140753326932056) (lf 3318163) (lf 3318163))) (node (node (lf 5838921751) (lf 131948912312387) (lf 5838921751) (lf 5838921751)) (node (lf 1728707) (lf 8855392018564662329398) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 140748494503956) (lf 15906726059) (lf 15906726059)) (lf 3522875)) (node (node (lf 57728185999397) (lf 963880277192015888) (lf 57728185999397) (lf 57728185999397)) (node (lf 1941713) (lf 137997836255240) (lf 1941713) (lf 1941713)) (node (lf 141303419347153) (lf 8781478931584518651940) (lf 141303419347153) (lf 141303419347153)) (lf 3309935)) (node (node (lf 8781505959783715651750) (lf 9371909852132142661672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108003719927611542) (lf 1130537659237564472) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1144050111280365750) (lf 140750777352262) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 92369916264488))) (node (node (node (lf 1122313) (lf 6442975267) (lf 1122313) (lf 1122313)) (node (lf 516157) (lf 7896107279136445759534) (lf 516157) (lf 516157)) (node (lf 15906676901) (lf 936823495189987336) (lf 15906676901) (lf 15906676901)) (lf 3408145)) (node (node (lf 157236471513102) (lf 92363272028176) (lf 157236471513102) (lf 157236471513102)) (node (lf 15503794375) (lf 1144024264971190336) (lf 15503794375) (lf 15503794375)) (node (lf 1957999) (lf 140753863868436) (lf 1957999) (lf 1957999)) (lf 3227975)) (node (node (lf 101716705222821) (lf 819747494782402600) (lf 101716705222821) (lf 101716705222821)) (node (lf 130856783495310) (lf 138001057775636) (lf 130856783495310) (lf 130856783495310)) (node (lf 16577896691) (lf 8707800041680603316260) (lf 16577896691) (lf 16577896691)) (lf 3506557)) (node (node (lf 12148170899) (lf 954862082686615596) (lf 12148170899) (lf 12148170899)) (node (lf 1007709) (lf 1130534361642156102) (lf 1007709) (lf 1007709)) (node (lf 1693418338862825528) (lf 140753998577782) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 10939531308))) (node (node (node (lf 1171471) (lf 109957605818435) (lf 1171471) (lf 1171471)) (node (lf 4362575917) (lf 1144009971320225838) (lf 4362575917) (lf 4362575917)) (node (lf 16577798375) (lf 6125057700878335901710) (lf 16577798375) (lf 16577798375)) (lf 3473695)) (node (node (lf 125906229469349) (lf 131948911886352) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333745223) (lf 7896161336625625464904) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192058031) (lf 140749300744214) (lf 132507192058031) (lf 132507192058031)) (lf 3490135)) (node (node (lf 1400875) (lf 7896017203845363302440) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 1130537656955863062) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 828759099599945766) (lf 7852433461) (lf 7852433461)) (lf 100060054863888)) (node (node (lf 134702591025317) (lf 117653516058668) (lf 134702591025317) (lf 134702591025317)) (node (lf 778327) (lf 1130537662458789992) (lf 778327) (lf 778327)) (node (lf 1153060609606975724) (lf 9003083065844430651448) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 963865983540641827)))) (node (node (node (node (lf 106663500726406) (lf 107214464090164) (lf 106663500726406) (lf 106663500726406)) (node (lf 135802102669479) (lf 138546787385388) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 1153003977105915912) (lf 1925349) (lf 1925349)) (node (lf 141304291885296) (lf 9076861042636729712710) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 46732801122323) (lf 117658683703382) (lf 46732801122323) (lf 46732801122323)) (node (lf 1441187619047702584) (lf 954863182198341686) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 132506789388457) (lf 9076861011850404134926) (lf 132506789388457) (lf 132506789388457)) (lf 3408175)) (node (node (lf 8486322024707362447522) (lf 100062001020944) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107132035269) (lf 9298239993616737894484) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657386792527921232) (lf 936845490522816548) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3260771)) (node (node (lf 97318524510351) (lf 900812290893873192) (lf 97318524510351) (lf 97318524510351)) (node (lf 65426781003799) (lf 138004548419692) (lf 65426781003799) (lf 65426781003799)) (node (lf 8523800631) (lf 936849889374634040) (lf 8523800631) (lf 8523800631)) (lf 139646432731152))) (node (node (node (lf 4764917767) (lf 1135007169977540662) (lf 4764917767) (lf 4764917767)) (node (lf 4362543159) (lf 819750796135940142) (lf 4362543159) (lf 4362543159)) (node (lf 7047258181) (lf 828737104132898824) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 9076861061328427384936) (lf 3482023) (lf 3482023))) (node (node (lf 12282159239) (lf 138551552344160) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115941660810297348) (lf 8855401025763917086774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792478765) (lf 11811880980) (lf 68726792478765) (lf 68726792478765)) (lf 3440961)) (node (node (lf 10920940896786378440740) (lf 1080980466318344208) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14027382927) (lf 1130504670667014152) (lf 14027382927) (lf 14027382927)) (node (lf 141303419314353) (lf 7305793448880598712356) (lf 141303419314353) (lf 141303419314353)) (lf 3482023)) (node (node (lf 8781505959233624260750) (lf 9372080988917983051816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106603593) (lf 1130512371275055172) (lf 48934106603593) (lf 48934106603593)) (node (lf 9372058511608756486326) (lf 140751448440912) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1134999476013858856))) (node (node (node (lf 9740061023700435124228) (lf 131952334995520) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 516147) (lf 9371846805035894243374) (lf 516147) (lf 516147)) (node (lf 9003074085041038983332) (lf 1044909887320686600) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522833)) (node (node (lf 352291) (lf 92365419511824) (lf 352291) (lf 352291)) (node (lf 15503909063) (lf 1135023662652096576) (lf 15503909063) (lf 15503909063)) (node (lf 62129856897071) (lf 7231862349700968775702) (lf 62129856897071) (lf 62129856897071)) (lf 3457353)) (node (node (lf 128105521160357) (lf 92365419544616) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843385361) (lf 138004279394324) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880243) (lf 1153035864822644772) (lf 16577880243) (lf 16577880243)) (lf 3408255)) (node (node (lf 8929043885775664726162) (lf 1135006070465789996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827027) (lf 138002668650576) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 8560226100085774745656) (lf 1024123) (lf 1024123)) (lf 131952334995500))) (node (node (node (lf 3154239499) (lf 1144024267454660680) (lf 3154239499) (lf 3154239499)) (node (lf 8389107757) (lf 954862082686713908) (lf 8389107757) (lf 8389107757)) (node (lf 16040911047) (lf 7305649321597894688782) (lf 16040911047) (lf 16040911047)) (lf 3195173)) (node (node (lf 1026919682362613922) (lf 819750793317302288) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 57729796874309) (lf 9371900862525073948744) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718443) (lf 1153035863883120662) (lf 17114718443) (lf 17114718443)) (lf 3277145)) (node (node (lf 7181033515) (lf 7379517376979811090472) (lf 7181033515) (lf 7181033515)) (node (lf 8929188018558074372242) (lf 140754334023716) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576181) (lf 1107982276497424422) (lf 139104664576181) (lf 139104664576181)) (lf 109962102112272)) (node (node (lf 134152566751396) (lf 139646432968748) (lf 134152566751396) (lf 134152566751396)) (node (lf 2089183) (lf 1130537662727225452) (lf 2089183) (lf 2089183)) (node (lf 2089087) (lf 7674737355146901635140) (lf 2089087) (lf 2089087)) (lf 95663954444323)))) (node (node (node (node (lf 2483200005) (lf 100066497396790) (lf 2483200005) (lf 2483200005)) (node (lf 135801968320663) (lf 1144052852273938476) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925351) (lf 738665111585325064) (lf 1925351) (lf 1925351)) (node (lf 17249059056) (lf 140751447720016) (lf 17249059056) (lf 17249059056))) (node (node (lf 1243039680132456466) (lf 1080981569252753494) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 175926223028280) (lf 1135007169977516086) (lf 175926223028280) (lf 175926223028280)) (node (lf 8855486620552901755048) (lf 828752495148040212) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309875)) (node (node (lf 1384489) (lf 109955995140112) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747652) (lf 1135024762163822678) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 141303419363561) (lf 1107982276363206692) (lf 141303419363561) (lf 141303419363561)) (lf 3211625)) (node (node (lf 105015240155279) (lf 7896161319033439420456) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038939215151126) (lf 17181925552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421719) (lf 1071957878195994680) (lf 140204310421719) (lf 140204310421719)) (lf 92369915838504))) (node (node (node (lf 11208302727) (lf 109964249595968) (lf 11208302727) (lf 11208302727)) (node (lf 3825639465) (lf 900815587818078254) (lf 3825639465) (lf 3825639465)) (node (lf 7852564549) (lf 882780299661443080) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 9076897092324469669996) (lf 3178761) (lf 3178761))) (node (node (lf 963870385950048390) (lf 1135039058432458864) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15369674949) (lf 1135007169977778230) (lf 15369674949) (lf 15369674949)) (node (lf 139104396091627) (lf 1098979471933243412) (lf 139104396091627) (lf 139104396091627)) (lf 3547567)) (node (node (lf 101716168335525) (lf 1080981565829988368) (lf 101716168335525) (lf 101716168335525)) (node (lf 16040845511) (lf 1130531058946473992) (lf 16040845511) (lf 16040845511)) (node (lf 9445818464107210014896) (lf 7674737337554715590692) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3539321)) (node (node (lf 131953275027624) (lf 954858784151683116) (lf 131953275027624) (lf 131953275027624)) (node (lf 5973401673) (lf 1130534361507938372) (lf 5973401673) (lf 5973401673)) (node (lf 7986815065) (lf 134152230699096) (lf 7986815065) (lf 7986815065)) (lf 98966985670700))) (node (node (node (lf 9740205152083120300038) (lf 139648916504640) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1564851) (lf 9298113871936450363438) (lf 1564851) (lf 1564851)) (node (lf 7047274535) (lf 9003056017858387312648) (lf 7047274535) (lf 7047274535)) (lf 3293461)) (node (node (lf 1400995) (lf 95660598984720) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 1135024762163740736) (lf 1646665) (lf 1646665)) (node (lf 110621361578709332567834670) (lf 9002749780780306956310) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3211601)) (node (node (lf 128104984289417) (lf 783718698434543656) (lf 128104984289417) (lf 128104984289417)) (node (lf 1712329) (lf 138005219033108) (lf 1712329) (lf 1712329)) (node (lf 8389566579) (lf 1107975676206186532) (lf 8389566579) (lf 8389566579)) (lf 131952334995523)) (node (node (lf 31339638464533) (lf 954863182198259756) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321749) (lf 140754334384208) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 1044936275599753272) (lf 2056435) (lf 2056435)) (lf 139648916504620))) (node (node (node (lf 11678113926) (lf 963886874261880899) (lf 11678113926) (lf 11678113926)) (node (lf 532543) (lf 1135006070465888308) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 9002749776382260445198) (lf 15503777959) (lf 15503777959)) (lf 3162407)) (node (node (lf 88858040197222780681601030) (lf 95663954444304) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 9371909869724328706120) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452463) (lf 1153055655092715542) (lf 140203773452463) (lf 140203773452463)) (lf 3539291)) (node (node (lf 1351112876580225060) (lf 8855256902879259574312) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 64327135043605) (lf 137999850078246) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 1153022670817132582) (lf 139104664330421) (lf 139104664330421)) (lf 117653515821072)) (node (node (lf 31339772698647) (lf 1135017065582231596) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585320401457348696) (lf 1130538762373087342) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 115457101795695841518534718) (lf 936856480538820676) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 1135002774548742190))))) (node (node (node (node (node (lf 90117) (lf 98966985769012) (lf 90117) (lf 90117)) (node (lf 34638307581975) (lf 1135023662652096556) (lf 34638307581975) (lf 34638307581975)) (node (lf 827459) (lf 140754334695542) (lf 827459) (lf 827459)) (node (lf 140204310388927) (lf 1098986069003272260) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 149538950225928) (lf 1080980466318344259) (lf 149538950225928) (lf 149538950225928)) (node (lf 516143) (lf 954862083492184116) (lf 516143) (lf 516143)) (node (lf 7584161833) (lf 882802293517877262) (lf 7584161833) (lf 7584161833)) (lf 3424553)) (node (node (lf 100617059377319) (lf 963869282075574288) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877828) (lf 963886874932985940) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856946281) (lf 7674593222366639472676) (lf 62129856946281) (lf 62129856946281)) (lf 3473761)) (node (node (lf 1433647) (lf 963862685005905960) (lf 1433647) (lf 1433647)) (node (lf 16376307922) (lf 140754334040102) (lf 16376307922) (lf 16376307922)) (node (lf 1103514964915290292) (lf 1044926379995103270) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 6442999824))) (node (node (node (lf 1543577607) (lf 963870381587324982) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651826838) (lf 810743596881182766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 747672310840082440) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 1071984262045827160) (lf 3219847) (lf 3219847))) (node (node (lf 5838659603) (lf 1144031961552699459) (lf 5838659603) (lf 5838659603)) (node (lf 680003) (lf 9298059833138968330294) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 1044925280483049492) (lf 7449976939) (lf 7449976939)) (lf 3277113)) (node (node (lf 57728185999399) (lf 138546787123216) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044949476249731208) (lf 1135039055815114848) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507191877809) (lf 828752497295687716) (lf 132507191877809) (lf 132507191877809)) (lf 3211631)) (node (node (lf 131403384971407) (lf 963862685677174824) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568553951430) (lf 1130531062167699512) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310192311) (lf 1044942877501489220) (lf 140204310192311) (lf 140204310192311)) (lf 954855490918711336))) (node (node (node (lf 11208417415) (lf 117658683621440) (lf 11208417415) (lf 11208417415)) (node (lf 12416639145) (lf 1135002771931004974) (lf 12416639145) (lf 12416639145)) (node (lf 15638241477) (lf 891787498916200456) (lf 15638241477) (lf 15638241477)) (lf 3391755)) (node (node (lf 12349259912) (lf 92361929850896) (lf 12349259912) (lf 12349259912)) (node (lf 98531217821732469624815622) (lf 109957605818432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980517101) (lf 129749620555796) (lf 16980517101) (lf 16980517101)) (lf 3342661)) (node (node (lf 101716168335497) (lf 139646433230864) (lf 101716168335497) (lf 101716168335497)) (node (lf 122059750949006) (lf 1130494775464869902) (lf 122059750949006) (lf 122059750949006)) (node (lf 7986913395) (lf 1153030367264423972) (lf 7986913395) (lf 7986913395)) (lf 3416479)) (node (node (lf 7717953587) (lf 1144009971319816236) (lf 7717953587) (lf 7717953587)) (node (lf 12691792317210438565960) (lf 138001997561926) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7852466233) (lf 1108015262517346412) (lf 7852466233) (lf 7852466233)) (lf 116553870237740))) (node (node (node (lf 109962438189190) (lf 963880282359513160) (lf 109962438189190) (lf 109962438189190)) (node (lf 2056363) (lf 9371909855430677545006) (lf 2056363) (lf 2056363)) (node (lf 7986798631) (lf 96766552866830) (lf 7986798631) (lf 7986798631)) (lf 3359007)) (node (node (lf 55528894341157) (lf 116553870049296) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 1135039055815114816) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192090799) (lf 96767090294806) (lf 132507192090799) (lf 132507192090799)) (lf 3359063)) (node (node (lf 8560118005452542083208) (lf 9297942731852075089960) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5839167571) (lf 1130512368188047382) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 1153049058962374692) (lf 8389566549) (lf 8389566549)) (lf 95668450738192)) (node (node (lf 93091568025198314593337364) (lf 1144014369366392876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8523620447) (lf 138005219033176) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050138345532) (lf 1153049060304551992) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 95662008434734)))) (node (node (node (node (lf 1335431) (lf 963869282075697204) (lf 1335431) (lf 1335431)) (node (lf 101717107957927) (lf 1135024762163740716) (lf 101717107957927) (lf 101717107957927)) (node (lf 876611) (lf 6124994647185017716744) (lf 876611) (lf 876611)) (node (lf 9445881521099197104318) (lf 1153035867104346182) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14161207443) (lf 1144030862041055299) (lf 14161207443) (lf 14161207443)) (node (lf 17114325175) (lf 1135006070466150452) (lf 17114325175) (lf 17114325175)) (node (lf 132506789404841) (lf 882783598196326414) (lf 132506789404841) (lf 132506789404841)) (lf 3391789)) (node (node (lf 100617059360903) (lf 100059853537296) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035271) (lf 1080980466318442580) (lf 128107132035271) (lf 128107132035271)) (node (lf 1657386792662171752) (lf 828759099465728036) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3162467)) (node (node (lf 11142328850567594852390) (lf 1144006672785080360) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426915254343) (lf 138001998282822) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523800691) (lf 1153055656166457382) (lf 8523800691) (lf 8523800691)) (lf 138549404860432))) (node (node (node (lf 2617368583) (lf 107214598307894) (lf 2617368583) (lf 2617368583)) (node (lf 31339772813353) (lf 819750793988456494) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876069) (lf 1098975075229401096) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 1108019656671527000) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044238822162438) (lf 131954482479200) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1613893) (lf 9298113876334496874550) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 96768163627028) (lf 16040943787) (lf 16040943787)) (lf 3350935)) (node (node (lf 57727112224777) (lf 109957605818384) (lf 57727112224777) (lf 57727112224777)) (node (lf 1941701) (lf 1130494775062216712) (lf 1941701) (lf 1941701)) (node (lf 141303419347121) (lf 9002839860469435924516) (lf 141303419347121) (lf 141303419347121)) (lf 3342703)) (node (node (lf 8781442908838841073806) (lf 1080956277062631464) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108007568553853078) (lf 1130538758749208632) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1144050111280234678) (lf 114361021169744) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 92365419733032))) (node (node (node (lf 22541129293831) (lf 10939531328) (lf 22541129293831) (lf 22541129293831)) (node (lf 499763) (lf 900815589428756526) (lf 499763) (lf 499763)) (node (lf 16443547845) (lf 8560226073697495678984) (lf 16443547845) (lf 16443547845)) (lf 3440913)) (node (node (lf 1335331) (lf 900812289282998288) (lf 1335331) (lf 1335331)) (node (lf 13490512007) (lf 963886874261880896) (lf 13490512007) (lf 13490512007)) (node (lf 69826572574827) (lf 6125057705276382412822) (lf 69826572574827) (lf 69826572574827)) (lf 3260743)) (node (node (lf 97318121808009) (lf 92363272060968) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712209) (lf 138001997414420) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 8781587017975575740452) (lf 16443662547) (lf 16443662547)) (lf 3539325)) (node (node (lf 16308936883) (lf 963869282075574316) (lf 16308936883) (lf 16308936883)) (node (lf 778315) (lf 1130537660177088582) (lf 778315) (lf 778315)) (node (lf 1693418338862694456) (lf 1153029269094957112) (lf 1693418338862694456) (lf 1693418338862694456)) (lf 6442999852))) (node (node (node (lf 1140973579) (lf 109964249792584) (lf 1140973579) (lf 1140973579)) (node (lf 8389140541) (lf 9298239972726016966702) (lf 8389140541) (lf 8389140541)) (node (lf 15638257863) (lf 792723703900438542) (lf 15638257863) (lf 15638257863)) (lf 3490079)) (node (node (lf 98967322140834) (lf 138546786959376) (lf 98967322140834) (lf 98967322140834)) (node (lf 48933166964745) (lf 954873078608461896) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114734831) (lf 828744800714293270) (lf 17114734831) (lf 17114734831)) (lf 3539287)) (node (node (lf 3154485291) (lf 810740298346299432) (lf 3154485291) (lf 3154485291)) (node (lf 16309215443) (lf 1130538756467507222) (lf 16309215443) (lf 16309215443)) (node (lf 68727329300533) (lf 96768164036646) (lf 68727329300533) (lf 68727329300533)) (lf 4295254032)) (node (node (lf 101167217918116) (lf 6442975276) (lf 101167217918116) (lf 101167217918116)) (node (lf 1040479) (lf 1130538761970434152) (lf 1040479) (lf 1040479)) (node (lf 140754468946164) (lf 1153052358839484472) (lf 140754468946164) (lf 140754468946164)) (lf 963865988708352046)))) (node (node (node (node (lf 1409359877) (lf 1135006073083625524) (lf 1409359877) (lf 1409359877)) (node (lf 135802102669463) (lf 139646433230892) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990885) (lf 792723703497785352) (lf 1990885) (lf 1990885)) (node (lf 141304291885296) (lf 1044949469739286608) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 46732801122309) (lf 117654187327555) (lf 46732801122309) (lf 46732801122309)) (node (lf 1441187619047702584) (lf 963870381587300406) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 132506789159081) (lf 738672804676943892) (lf 132506789159081) (lf 132506789159081)) (lf 3457327)) (node (node (lf 8486285992611741450374) (lf 1080963973643681808) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455598217) (lf 9372026969911710318676) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192107241) (lf 96768029818916) (lf 132507192107241) (lf 132507192107241)) (lf 3309923)) (node (node (lf 105015240155303) (lf 8855337967672552390696) (lf 105015240155303) (lf 105015240155303)) (node (lf 65426780905495) (lf 138005085290612) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 101166881636408) (lf 7986667575) (lf 7986667575)) (lf 139648916504592))) (node (node (node (lf 4765048839) (lf 1144014371850010678) (lf 4765048839) (lf 4765048839)) (node (lf 3825655849) (lf 8855256906177794457646) (lf 3825655849) (lf 3825655849)) (node (lf 7047258149) (lf 1153022668803866632) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 1153051262549065832) (lf 3514795) (lf 3514795))) (node (node (lf 14429642887) (lf 139648916504672) (lf 14429642887) (lf 14429642887)) (node (lf 11953940565910645915652) (lf 9298122883533751631926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930605) (lf 134152230699028) (lf 68727060930605) (lf 68727060930605)) (lf 3473729)) (node (node (lf 10920940896786378440712) (lf 1135023662652096528) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16040845521) (lf 1130511267736879112) (lf 16040845521) (lf 16040845521)) (node (lf 132506789224625) (lf 7674728330355460833316) (lf 132506789224625) (lf 132506789224625)) (lf 3252619)) (node (node (lf 132503030849705) (lf 810743593928343596) (lf 132503030849705) (lf 132503030849705)) (node (lf 5973401685) (lf 1130517868833275972) (lf 5973401685) (lf 5973401685)) (node (lf 7986913385) (lf 127555160834136) (lf 7986913385) (lf 7986913385)) (lf 1144006675268616232))) (node (node (node (lf 9740205138888510980100) (lf 131948912074816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1007679) (lf 7896161322331974303790) (lf 1007679) (lf 1007679)) (node (lf 1892455) (lf 1098953083654438920) (lf 1892455) (lf 1892455)) (lf 3178773)) (node (node (lf 417827) (lf 1080956277062172688) (lf 417827) (lf 417827)) (node (lf 14430036103) (lf 1144030862041055296) (lf 14430036103) (lf 14430036103)) (node (lf 69826572574767) (lf 7674584207470803320854) (lf 69826572574767) (lf 69826572574767)) (lf 3244363)) (node (node (lf 128104447385737) (lf 1134999473395957800) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192721) (lf 138004547862548) (lf 62128917192721) (lf 62128917192721)) (node (lf 16309182643) (lf 1044925280483475492) (lf 16309182643) (lf 16309182643)) (lf 3441023)) (node (node (lf 1482805) (lf 1144013269854748716) (lf 1482805) (lf 1482805)) (node (lf 2056415) (lf 1130531063778312272) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 9002947957855609290808) (lf 1040507) (lf 1040507)) (lf 131948912074796))) (node (node (node (lf 3154239495) (lf 1144024264971190339) (lf 3154239495) (lf 3154239495)) (node (lf 1564735) (lf 963869282075672628) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 7674584203072756809742) (lf 16040911015) (lf 16040911015)) (lf 3260709)) (node (node (lf 125356406513826) (lf 95661806960656) (lf 125356406513826) (lf 125356406513826)) (node (lf 44535120437257) (lf 963880277863219272) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485231) (lf 1107967979624792086) (lf 140203773485231) (lf 140203773485231)) (lf 3359067)) (node (node (lf 15772016811) (lf 7822239234749645635624) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 1130504672680280102) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 140749300875302) (lf 134706483601589) (lf 134706483601589)) (lf 109955995164688)) (node (node (lf 134152768102564) (lf 954873077803057196) (lf 134152768102564) (lf 134152768102564)) (node (lf 53332555800657) (lf 1130538762238869612) (lf 53332555800657) (lf 53332555800657)) (node (lf 14093884496544902529086) (lf 891820484265033796) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 95668451147822)))) (node (node (node (node (lf 4630683653) (lf 100060054945846) (lf 4630683653) (lf 4630683653)) (node (lf 7010591510958326464662) (lf 6715425586424339398702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990887) (lf 8707601867903835865096) (lf 1990887) (lf 1990887)) (node (lf 17249042672) (lf 9003056057440805912656) (lf 17249042672) (lf 17249042672))) (node (node (lf 10182981059645083369476) (lf 1080981565829988419) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 175926223011896) (lf 1144014369366474806) (lf 175926223011896) (lf 175926223011896)) (node (lf 1049465172316979368) (lf 882795691481792532) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391797)) (node (node (lf 31338833174565) (lf 116553870213136) (lf 31338833174565) (lf 31338833174565)) (node (lf 936859236700815496) (lf 1144031961552781398) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192074449) (lf 140749300858916) (lf 132507192074449) (lf 132507192074449)) (lf 3309929)) (node (node (lf 131404458762415) (lf 954855486422417448) (lf 131404458762415) (lf 131404458762415)) (node (lf 103367511432038389123694614) (lf 1130511270958104632) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310421687) (lf 1098979475960266808) (lf 140204310421687) (lf 140204310421687)) (lf 783718705078321192))) (node (node (node (lf 13355786375) (lf 116559171977280) (lf 13355786375) (lf 13355786375)) (node (lf 4362543145) (lf 954858784151830574) (lf 4362543145) (lf 4362543145)) (node (lf 7852564517) (lf 8560172030501967134728) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 1153056760375722092) (lf 3211529) (lf 3211529))) (node (node (lf 1237129) (lf 1144046257687216240) (lf 1237129) (lf 1237129)) (node (lf 1026937276696404162) (lf 1144014369366736950) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16175177963) (lf 140749836845076) (lf 16175177963) (lf 16175177963)) (lf 3178821)) (node (node (lf 128104447402149) (lf 1135024762163740688) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966907023) (lf 1130534357481406472) (lf 14966907023) (lf 14966907023)) (node (lf 8892402629997261095088) (lf 891802892078989348) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3187075)) (node (node (lf 16107577512) (lf 963865983540641836) (lf 16107577512) (lf 16107577512)) (node (lf 53332287332425) (lf 1130537660042870852) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986815033) (lf 135251742343256) (lf 7986815033) (lf 7986815033)) (lf 100066497314860))) (node (node (node (lf 9740205152083120300036) (lf 139646432993344) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1564843) (lf 9371900848231422787630) (lf 1564843) (lf 1564843)) (node (lf 7986864231) (lf 1153049057083326472) (lf 7986864231) (lf 7986864231)) (lf 3162391)) (node (node (lf 1466531) (lf 98959536521232) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 1144031961552699456) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503521126143666995246) (lf 9076536757075279380502) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3244369)) (node (node (lf 128105521160329) (lf 7379481348182792060968) (lf 128105521160329) (lf 128105521160329)) (node (lf 1974481) (lf 17181925396) (lf 1974481) (lf 1974481)) (node (lf 7852679253) (lf 140748494929956) (lf 7852679253) (lf 7852679253)) (lf 92369915805712)) (node (node (lf 64325255864357) (lf 963870381587218476) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389402717) (lf 138004279394392) (lf 8389402717) (lf 8389402717)) (node (lf 2056427) (lf 1098979471933505592) (lf 2056427) (lf 2056427)) (lf 139646432993324))) (node (node (node (lf 44531361898505) (lf 963886881576763476) (lf 44531361898505) (lf 44531361898505)) (node (lf 8523358271) (lf 1144013269854847028) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266164902) (lf 9076536752677232869390) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211559)) (node (node (lf 88859811120685952419553314) (lf 1135002771930857488) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57730333810761) (lf 1080973869248675912) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911023) (lf 792724804888477732) (lf 16040911023) (lf 16040911023)) (lf 3318163)) (node (node (lf 11068532865973856059428) (lf 9297978760649094119464) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 102762974726248130400632900) (lf 1130531060959739942) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134705544077493) (lf 882796792335859750) (lf 134705544077493) (lf 134705544077493)) (lf 117658683621392)) (node (node (lf 65424767508519) (lf 1144024264971190316) (lf 65424767508519) (lf 65424767508519)) (node (lf 1585320401457348688) (lf 140754334629998) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358953199) (lf 8560226106682844512324) (lf 141304358953199) (lf 141304358953199)) (lf 1135002771931029550))))) (node (node (node (node (node (lf 155653) (lf 98960543318068) (lf 155653) (lf 155653)) (node (lf 65424633159703) (lf 1144030862041055276) (lf 65424633159703) (lf 65424633159703)) (node (lf 827427) (lf 792711608869699592) (lf 827427) (lf 827427)) (node (lf 9445881521099734106334) (lf 140750642413636) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1204243) (lf 1135023665269669972) (lf 1204243) (lf 1204243)) (node (lf 8523341871) (lf 9371900851529957670964) (lf 8523341871) (lf 8523341871)) (node (lf 7047028777) (lf 96766553423886) (lf 7047028777) (lf 7047028777)) (lf 3457321)) (node (node (lf 96218610196615) (lf 98962489376784) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455614661) (lf 8855401042256591503444) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856946257) (lf 747687704002871332) (lf 62129856946257) (lf 62129856946257)) (lf 3490145)) (node (node (lf 61026049810471) (lf 92365419708456) (lf 61026049810471) (lf 61026049810471)) (node (lf 134154714497220) (lf 101166881923128) (lf 134154714497220) (lf 134154714497220)) (node (lf 9298262528114529304756) (lf 140748629147686) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 13087014928))) (node (node (node (lf 2617319431) (lf 963877534855512118) (lf 2617319431) (lf 2617319431)) (node (lf 9076653868811560468630) (lf 8855247898978539700270) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 1153012773199069192) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 1099005860212703320) (lf 3260675) (lf 3260675))) (node (node (lf 3691175943) (lf 1144031966183538774) (lf 3691175943) (lf 3691175943)) (node (lf 1614019) (lf 9371846809433940754486) (lf 1614019) (lf 1614019)) (node (lf 7449960523) (lf 1098968476816801812) (lf 7449960523) (lf 7449960523)) (lf 3359035)) (node (node (lf 57727112241161) (lf 139646432968720) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486246156182241290) (lf 1144046255204073568) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 141303419347177) (lf 8560118002699601379364) (lf 141303419347177) (lf 141303419347177)) (lf 3244399)) (node (node (lf 131403384938639) (lf 8855401018067335692328) (lf 131403384938639) (lf 131403384938639)) (node (lf 999917328870719638) (lf 1130533261190987832) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805189939383) (lf 140750643134532) (lf 135805189939383) (lf 135805189939383)) (lf 963862690173468712))) (node (node (node (lf 13355901063) (lf 117653516083264) (lf 13355901063) (lf 13355901063)) (node (lf 12416622761) (lf 1144009971319963694) (lf 12416622761) (lf 12416622761)) (node (lf 15638241445) (lf 8560181037701221892104) (lf 15638241445) (lf 15638241445)) (lf 3244303)) (node (node (lf 157234323701774) (lf 810740295393411088) (lf 157234323701774) (lf 157234323701774)) (node (lf 12027736550504384708614) (lf 1080973869248479296) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484325) (lf 17180590100) (lf 16980484325) (lf 16980484325)) (lf 3162439)) (node (node (lf 128105521160359) (lf 1144052852273938448) (lf 128105521160359) (lf 128105521160359)) (node (lf 130855843971214) (lf 1130512367651176462) (lf 130855843971214) (lf 130855843971214)) (node (lf 7852679219) (lf 936838888352776228) (lf 7852679219) (lf 7852679219)) (lf 3441021)) (node (node (lf 92487031301390908245950482) (lf 98960341893164) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778333) (lf 1130531063107223622) (lf 778333) (lf 778333)) (node (lf 7047159865) (lf 140753327489132) (lf 7047159865) (lf 7047159865)) (lf 117658683621420))) (node (node (node (lf 5033287691) (lf 963880277192015939) (lf 5033287691) (lf 5033287691)) (node (lf 137451705614506) (lf 1080959575597514798) (lf 137451705614506) (lf 137451705614506)) (node (lf 6912794663) (lf 6051207674188580175886) (lf 6912794663) (lf 6912794663)) (lf 3408159)) (node (node (lf 55528357404677) (lf 117653515894800) (lf 55528357404677) (lf 55528357404677)) (node (lf 57729796874311) (lf 1144046255204073536) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203907735783) (lf 1098975076168925206) (lf 140203907735783) (lf 140203907735783)) (lf 3408215)) (node (node (lf 8560118009301034123400) (lf 7379508369780556333096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14430150867) (lf 137998776336406) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 9076861023945032040484) (lf 8389566517) (lf 8389566517)) (lf 98966985670672)) (node (node (lf 101716973740197) (lf 109955995140140) (lf 101716973740197) (lf 101716973740197)) (node (lf 794719) (lf 17181925464) (lf 794719) (lf 794719)) (node (lf 114852565098911132447113276) (lf 9076861034940148318264) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 900815593925050414)))) (node (node (node (node (lf 1597575) (lf 98966986031156) (lf 1597575) (lf 1597575)) (node (lf 105015777091751) (lf 1144031961552699436) (lf 105015777091751) (lf 105015777091751)) (node (lf 106994141370981130044981282) (lf 792716006916276232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9408965512754617893054) (lf 1044943972181147718) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14161436819) (lf 1144030866671910996) (lf 14161436819) (lf 14161436819)) (node (lf 17114325167) (lf 1144013269855109172) (lf 17114325167) (lf 17114325167)) (node (lf 128108608430249) (lf 1044913185855569934) (lf 128108608430249) (lf 128108608430249)) (lf 3457325)) (node (node (lf 127005875364007) (lf 954863182198259728) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 1135023662652194900) (lf 114912455614601) (lf 114912455614601)) (node (lf 1657386792662171728) (lf 882802294994272292) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3195235)) (node (node (lf 11142328850567594852366) (lf 7822320299542938452008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106488855) (lf 16845766744) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 882806693846089784) (lf 8523800679) (lf 8523800679)) (lf 138546787147792))) (node (node (node (lf 4764852231) (lf 1080963977066709046) (lf 4764852231) (lf 4764852231)) (node (lf 3825655861) (lf 7822239238048180518958) (lf 3825655861) (lf 3825655861)) (node (lf 7315726437) (lf 140749300629512) (lf 7315726437) (lf 7315726437)) (node (lf 3416479) (lf 140753863868504) (lf 3416479) (lf 3416479))) (node (node (lf 12282159251) (lf 138549404860512) (lf 12282159251) (lf 12282159251)) (node (lf 11953868501719538221060) (lf 9371900852629469298742) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1126030764565946538) (lf 91265370996756) (lf 1126030764565946538) (lf 1126030764565946538)) (lf 3375425)) (node (node (lf 57728185999369) (lf 963886874261880848) (lf 57728185999369) (lf 57728185999369)) (node (lf 15839396036) (lf 96766151057416) (lf 15839396036) (lf 15839396036)) (node (lf 132507057660081) (lf 9076626836764408348708) (lf 132507057660081) (lf 132507057660081)) (lf 3375473)) (node (node (lf 8781505959783715651726) (lf 1134999473396383784) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798001593970114710) (lf 140754334187576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 1044949474571255888) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 107213658783784))) (node (node (node (lf 22541129293829) (lf 6442999872) (lf 22541129293829) (lf 22541129293829)) (node (lf 499755) (lf 8855337970971087274030) (lf 499755) (lf 499755)) (node (lf 16443547813) (lf 9002947931467330224136) (lf 16443547813) (lf 16443547813)) (lf 3457297)) (node (node (lf 303139) (lf 954855485616750608) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 116554675683392) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856929839) (lf 792723704437309462) (lf 62129856929839) (lf 62129856929839)) (lf 3293511)) (node (node (lf 128104984289445) (lf 954855485616783400) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192777) (lf 138002668584980) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662515) (lf 9002947946860493013028) (lf 16443662515) (lf 16443662515)) (lf 3359103)) (node (node (lf 12282388627) (lf 98962489376812) (lf 12282388627) (lf 12282388627)) (node (lf 1007711) (lf 1130538759688732742) (lf 1007711) (lf 1007711)) (node (lf 1693418338057388088) (lf 891813887195267128) (lf 1693418338057388088) (lf 1693418338057388088)) (lf 13087014956))) (node (node (node (lf 1140973575) (lf 1135017065582231619) (lf 1140973575) (lf 1140973575)) (node (lf 4094074925) (lf 9372080992216517935150) (lf 4094074925) (lf 4094074925)) (node (lf 15638257831) (lf 6789140487533087719438) (lf 15638257831) (lf 15638257831)) (lf 3522847)) (node (node (lf 1026919682362613922) (lf 139646432804880) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 57729259986953) (lf 8855392028460266979400) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203907735727) (lf 9002839852772854530070) (lf 140203907735727) (lf 140203907735727)) (lf 3178841)) (node (node (lf 3020251147) (lf 9371756729744811786280) (lf 3020251147) (lf 3020251147)) (node (lf 14430134419) (lf 140754333909014) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 1044931881714122790) (lf 68727329169461) (lf 68727329169461)) (lf 10939269136)) (node (node (lf 1098979476296319140) (lf 131948912050220) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827031) (lf 140754334580840) (lf 1827031) (lf 1827031)) (node (lf 140754468946156) (lf 9076897063737167347768) (lf 140754468946156) (lf 140754468946156)) (lf 963865983540813870)))) (node (node (node (node (lf 2483101701) (lf 1135006070465912884) (lf 2483101701) (lf 2483101701)) (node (lf 135801968418983) (lf 1135039055815114796) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 6789140484234552836104) (lf 1876163) (lf 1876163)) (node (lf 17249059068) (lf 1098992666073038928) (lf 17249059068) (lf 17249059068))) (node (node (lf 1243022085866012676) (lf 117660831187030) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1441187619047702584) (lf 100062001102902) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1080992019110461640) (lf 747687700647411732) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506479)) (node (node (lf 8486322021408760414342) (lf 1135007169977434128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 9372081013107238862932) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303419363565) (lf 1044931881579905060) (lf 141303419363565) (lf 141303419363565)) (lf 3342691)) (node (node (lf 97318524477583) (lf 9298059825442386935848) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151174) (lf 138005219508342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975260759) (lf 1044936280431722552) (lf 69826975260759) (lf 69826975260759)) (lf 139646432993296))) (node (node (node (lf 9597689991) (lf 1144021519950659638) (lf 9597689991) (lf 9597689991)) (node (lf 35737953542185) (lf 9297978763947629002798) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852630117) (lf 7305793433487435923464) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 1153055660595642472) (lf 3547567) (lf 3547567))) (node (node (lf 14429905047) (lf 139646433230915) (lf 14429905047) (lf 14429905047)) (node (lf 14295834821) (lf 9371909859828724056118) (lf 14295834821) (lf 14295834821)) (node (lf 68726792429613) (lf 135251742343188) (lf 68726792429613) (lf 68726792429613)) (lf 3506497)) (node (node (lf 10920940896786378424328) (lf 1144030862041055248) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14966988943) (lf 1130512367248523272) (lf 14966988943) (lf 14966988943)) (node (lf 141303419117745) (lf 882795692824231972) (lf 141303419117745) (lf 141303419117745)) (lf 3424633)) (node (node (lf 11879694504) (lf 819750793317302316) (lf 11879694504) (lf 11879694504)) (node (lf 53332287348809) (lf 138001863344196) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913369) (lf 129754184122456) (lf 7986913369) (lf 7986913369)) (lf 95668450738220))) (node (node (node (lf 79791760605864921497911300) (lf 138549404860480) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 417835) (lf 954858784957300782) (lf 417835) (lf 417835)) (node (lf 7449944167) (lf 1107960283043397640) (lf 7449944167) (lf 7449944167)) (lf 3195157)) (node (node (lf 1351843) (lf 1134999473395925008) (lf 1351843) (lf 1351843)) (node (lf 15503777927) (lf 117654187327552) (lf 15503777927) (lf 15503777927)) (node (lf 69826438324271) (lf 738672808166719510) (lf 69826438324271) (lf 69826438324271)) (lf 3293515)) (node (node (lf 101716705222793) (lf 1144006672784916520) (lf 101716705222793) (lf 101716705222793)) (node (lf 1513271053890756680) (lf 138004682096660) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9224480056519836713138) (lf 1071946878650351652) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559)) (node (node (lf 29140480991253) (lf 100059853537324) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056403) (lf 1130537660848177232) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 9076734934150581715000) (lf 2072827) (lf 2072827)) (lf 138549404860460))) (node (node (node (lf 9961448974183116652550) (lf 1144024269602144328) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362592311) (lf 98962489475124) (lf 4362592311) (lf 4362592311)) (node (lf 16577781959) (lf 738668410120208398) (lf 16577781959) (lf 16577781959)) (lf 3309861)) (node (node (lf 1368103) (lf 954858784151683088) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 8855401035659521736776) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943791) (lf 140747555405846) (lf 16040943791) (lf 16040943791)) (lf 3391835)) (node (node (lf 128654538793122) (lf 7896026211044618059816) (lf 128654538793122) (lf 128654538793122)) (node (lf 64327403610181) (lf 1130511269750145062) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461525) (lf 828753596807315494) (lf 139104664461525) (lf 139104664461525)) (lf 116559171977232)) (node (node (lf 1499191) (lf 963880277192015916) (lf 1499191) (lf 1499191)) (node (lf 12986944728738600517712) (lf 140754334613612) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 8560181070686570725444) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 95663954616366)))) (node (node (node (node (lf 4630814725) (lf 900819991971561526) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651925158) (lf 810743594733699118) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892547) (lf 1153011673687425032) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 9076843033735778336848) (lf 3162371) (lf 3162371))) (node (node (lf 1243039680132456452) (lf 1135024764781297750) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 565315) (lf 7896107283534492270646) (lf 565315) (lf 565315)) (node (lf 1080992019110232232) (lf 891802890870751252) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3359031)) (node (node (lf 22542605918217) (lf 117653516058640) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 9298239994716249522262) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507192074417) (lf 7231952429390097743908) (lf 132507192074417) (lf 132507192074417)) (lf 3342697)) (node (node (lf 131403519221903) (lf 8855392010868080934952) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804116164807) (lf 1130512370469748792) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805995245751) (lf 1107986675215024184) (lf 135805995245751) (lf 135805995245751)) (lf 819747502097350696))) (node (node (node (lf 10134610055) (lf 116553870237760) (lf 10134610055) (lf 10134610055)) (node (lf 11511056563710617616424) (lf 963865983540789294) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6778560549) (lf 9076680864566774104072) (lf 6778560549) (lf 6778560549)) (lf 3260681)) (node (node (lf 1515671) (lf 1144046255204073539) (lf 1515671) (lf 1515671)) (node (lf 1630279) (lf 9298239977124063477814) (lf 1630279) (lf 1630279)) (node (lf 16980484331) (lf 107758045659156) (lf 16980484331) (lf 16980484331)) (lf 3195205)) (node (node (lf 101716705222823) (lf 1144031961552699408) (lf 101716705222823) (lf 101716705222823)) (node (lf 16040648847) (lf 1130537656016338952) (lf 16040648847) (lf 16040648847)) (node (lf 9445818464107209818288) (lf 8560181053094384680996) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3219847)) (node (node (lf 1466419) (lf 95663954444332) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 1130538759554515012) (lf 6510288981) (lf 6510288981)) (node (lf 7986683961) (lf 17181311064) (lf 7986683961) (lf 7986683961)) (lf 10939269164))) (node (node (node (lf 11342520455) (lf 139651063988288) (lf 11342520455) (lf 11342520455)) (node (lf 2056383) (lf 963865984212058158) (lf 2056383) (lf 2056383)) (node (lf 7449927751) (lf 9076861008551869251592) (lf 7449927751) (lf 7449927751)) (lf 3211543)) (node (node (lf 1351717) (lf 100059182366736) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 131948912312384) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503584177088541573166) (lf 792724803948953622) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3391829)) (node (node (lf 6789194545579406164104) (lf 7822203205952626606120) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948553) (lf 1130494776001740822) (lf 16174948553) (lf 16174948553)) (node (lf 7852679221) (lf 8781695104366632828964) (lf 7852679221) (lf 7852679221)) (lf 10939105296)) (node (node (lf 64325255864341) (lf 100062001020972) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369941) (lf 138004547862616) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 1107986671322464312) (lf 2072701) (lf 2072701)) (lf 139651063988268))) (node (node (node (lf 149534722342920) (lf 116559172075604) (lf 149534722342920) (lf 149534722342920)) (node (lf 4228309039) (lf 7822320306140008218676) (lf 4228309039) (lf 4228309039)) (node (lf 1908841) (lf 1153011674090078222) (lf 1908841) (lf 1908841)) (lf 3260711)) (node (node (lf 88859811084653856798556166) (lf 1144009971319816208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852041) (lf 1135017065582428232) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718383) (lf 6789149506826970382372) (lf 17114718383) (lf 17114718383)) (lf 3375457)) (node (node (lf 1351139264859291684) (lf 9371765736944066543656) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 102762974726248130400632852) (lf 1130534359494672422) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513980628) (lf 7674737338654227218470) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 117653516083216)) (node (node (lf 65424767508503) (lf 963886874261880876) (lf 65424767508503) (lf 65424767508503)) (node (lf 1585320401457315920) (lf 1130538762775740532) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358953183) (lf 1044942872669519940) (lf 141304358953183) (lf 141304358953183)) (lf 1135014320159031342))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954862087988478004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93696104730989123407855654) (lf 117654187327532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 876647) (lf 96766150213640) (lf 876647) (lf 876647)) (node (lf 9445881521099734106302) (lf 9076861041537218084932) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1543675923) (lf 1135023662652096579) (lf 1543675923) (lf 1543675923)) (node (lf 1040447) (lf 963869282746941492) (lf 1040447) (lf 1040447)) (node (lf 108807456308923179341512744) (lf 140749300678670) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522857)) (node (node (lf 127005338443943) (lf 1135006070465789968) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595147973) (lf 9298122900026426048596) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856913489) (lf 8560036937906308562980) (lf 62129856913489) (lf 62129856913489)) (lf 3514795)) (node (node (lf 61026049777679) (lf 1080956277062369320) (lf 61026049777679) (lf 61026049777679)) (node (lf 16376307908) (lf 138001058758712) (lf 16376307908) (lf 16376307908)) (node (lf 1135041811574325428) (lf 1153049059096592422) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 131948912074768))) (node (node (node (lf 4764803079) (lf 100066497658934) (lf 4764803079) (lf 4764803079)) (node (lf 1515577) (lf 9297969756748374245422) (lf 1515577) (lf 1515577)) (node (lf 1990819) (lf 96766150770696) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 1108015258624950360) (lf 3293443) (lf 3293443))) (node (node (lf 5838659591) (lf 131952334995552) (lf 5838659591) (lf 5838659591)) (node (lf 1630403) (lf 954863183003811894) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 1107975676205760532) (lf 16040960235) (lf 16040960235)) (lf 3391803)) (node (node (lf 31338833158153) (lf 954873077803057168) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712325) (lf 1144052852273938528) (lf 1712325) (lf 1712325)) (node (lf 132507057856689) (lf 8707691955289546227748) (lf 132507057856689) (lf 132507057856689)) (lf 3285391)) (node (node (lf 7010555477762724118670) (lf 9298122875837170237480) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1108007568553951382) (lf 1130534360702631992) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144050111280365782) (lf 108863463030854) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 963877533915988008))) (node (node (node (lf 13356032135) (lf 117660831105088) (lf 13356032135) (lf 13356032135)) (node (lf 101717040857256) (lf 7822320302841473335342) (lf 101717040857256) (lf 101717040857256)) (node (lf 16443613413) (lf 1153030365385375752) (lf 16443613413) (lf 16443613413)) (lf 3375377)) (node (node (lf 157236471513110) (lf 819747494782369808) (lf 157236471513110) (lf 157236471513110)) (node (lf 14430052551) (lf 1135017065582231616) (lf 14430052551) (lf 14430052551)) (node (lf 1135039063399416036) (lf 1108015258624950292) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211591)) (node (node (lf 128104447402121) (lf 810740295393443880) (lf 128104447402121) (lf 128104447402121)) (node (lf 130856783577230) (lf 137999849668628) (lf 130856783577230) (lf 130856783577230)) (node (lf 7986896947) (lf 8560226089090658467876) (lf 7986896947) (lf 7986896947)) (lf 3473789)) (node (node (lf 12282405043) (lf 900818886352863276) (lf 12282405043) (lf 12282405043)) (node (lf 761939) (lf 1130533262130511942) (lf 761939) (lf 761939)) (node (lf 1693418338862825560) (lf 140753864360052) (lf 1693418338862825560) (lf 1693418338862825560)) (lf 117653516083244))) (node (node (node (lf 1197998185629466635) (lf 963880284506996808) (lf 1197998185629466635) (lf 1197998185629466635)) (node (lf 4362575925) (lf 1135002771931267118) (lf 4362575925) (lf 4362575925)) (node (lf 16040927463) (lf 792716007318929422) (lf 16040927463) (lf 16040927463)) (lf 3440927)) (node (node (lf 88255274414891845003001860) (lf 6442811408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453641) (lf 1144052852273938496) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194343) (lf 1107982275423682582) (lf 16175194343) (lf 16175194343)) (lf 3424599)) (node (node (lf 8560118009301034107016) (lf 7822230227550390878248) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16309199059) (lf 1130531059885998102) (lf 16309199059) (lf 16309199059)) (node (lf 7852564533) (lf 1153055656032239652) (lf 7852564533) (lf 7852564533)) (lf 100066497314832)) (node (node (lf 134702591025331) (lf 116553870213164) (lf 134702591025331) (lf 134702591025331)) (node (lf 8523604055) (lf 1130533264412213352) (lf 8523604055) (lf 8523604055)) (node (lf 141304224719085) (lf 1153051259327840312) (lf 141304224719085) (lf 141304224719085)) (lf 954858784151855150)))) (node (node (node (node (lf 1335443) (lf 98962489499700) (lf 1335443) (lf 1335443)) (node (lf 101717107859607) (lf 131948912312364) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 7305586267904576503816) (lf 1892581) (lf 1892581)) (node (lf 141304359002353) (lf 140750776631366) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 115460667523219) (lf 117654187327523) (lf 115460667523219) (lf 115460667523219)) (node (lf 139650796011694) (lf 900819985864589366) (lf 139650796011694) (lf 139650796011694)) (node (lf 132506789388489) (lf 1107963581578280974) (lf 132506789388489) (lf 132506789388489)) (lf 3359023)) (node (node (lf 6715398561535624495238) (lf 963870381587218448) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128106595147913) (lf 1144030862041153620) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657386792662138960) (lf 891809494249029668) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3228003)) (node (node (lf 97318524510375) (lf 7896107275837910876200) (lf 97318524510375) (lf 97318524510375)) (node (lf 65426915254295) (lf 138004279984232) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523800663) (lf 891813893100847160) (lf 8523800663) (lf 8523800663)) (lf 138551552344080))) (node (node (node (lf 2617434119) (lf 1135007172595253302) (lf 2617434119) (lf 2617434119)) (node (lf 35737953558569) (lf 7896026214343152943150) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852597349) (lf 7305739390291907379208) (lf 7852597349) (lf 7852597349)) (node (lf 3449251) (lf 140753998102616) (lf 3449251) (lf 3449251))) (node (node (lf 14429642899) (lf 138546787385411) (lf 14429642899) (lf 14429642899)) (node (lf 11953940559313576148996) (lf 963870382258569270) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941613) (lf 101166881374228) (lf 1941613) (lf 1941613)) (lf 3408193)) (node (node (lf 10920724715757726105608) (lf 116554675683344) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16040730823) (lf 138000521560072) (lf 16040730823) (lf 16040730823)) (node (lf 141303419314385) (lf 1153022670682914852) (lf 141303419314385) (lf 141303419314385)) (lf 3457393)) (node (node (lf 8781505959783715618958) (lf 1144006672785342504) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287348821) (lf 891820486613844036) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050110474928310) (lf 1098992670099800144) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 1080956280485314600))) (node (node (node (lf 40134926016521) (lf 13087014976) (lf 40134926016521) (lf 40134926016521)) (node (lf 1007677) (lf 9298059828740921819182) (lf 1007677) (lf 1007677)) (node (lf 15369543845) (lf 1153035862943596552) (lf 15369543845) (lf 15369543845)) (lf 3490065)) (node (node (lf 319523) (lf 963862685005709328) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 1080980466318344256) (lf 118210990497927) (lf 118210990497927)) (node (lf 69826572574823) (lf 6789140491931134230550) (lf 69826572574823) (lf 69826572574823)) (lf 3342663)) (node (node (lf 101716168319113) (lf 963862685005742120) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750363153) (lf 16845045780) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880275) (lf 9076734923155465437220) (lf 16577880275) (lf 16577880275)) (lf 3383707)) (node (node (lf 16308953267) (lf 1080962874132037676) (lf 16308953267) (lf 16308953267)) (node (lf 12765696389844770111562) (lf 140754334302278) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1693417238545760312) (lf 936849883469054008) (lf 1693417238545760312) (lf 1693417238545760312)) (lf 131948911886371))) (node (node (node (lf 3154255887) (lf 1135017070347386952) (lf 3154255887) (lf 3154255887)) (node (lf 8389107765) (lf 819754094670823476) (lf 8389107765) (lf 8389107765)) (node (lf 16577847527) (lf 7231862345302922264590) (lf 16577847527) (lf 16577847527)) (lf 3178789)) (node (node (lf 125355601207458) (lf 810743593928343568) (lf 125355601207458) (lf 125355601207458)) (node (lf 48933703852101) (lf 9298113886230101524552) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194287) (lf 891795195497594902) (lf 16175194287) (lf 16175194287)) (lf 3211609)) (node (node (lf 7181017131) (lf 819747495453573160) (lf 7181017131) (lf 7181017131)) (node (lf 16309182611) (lf 1130517866685792292) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576213) (lf 1098975077242667046) (lf 139104664576213) (lf 139104664576213)) (lf 4496818192)) (node (node (lf 134152768102578) (lf 138546787123244) (lf 134152768102578) (lf 134152768102578)) (node (lf 17114587351) (lf 1130534364192292972) (lf 17114587351) (lf 17114587351)) (node (lf 139105000128748) (lf 1153055657374416952) (lf 139105000128748) (lf 139105000128748)) (lf 963877534318641198)))) (node (node (node (node (lf 4630585349) (lf 1144013272338382900) (lf 4630585349) (lf 4630585349)) (node (lf 135802505322663) (lf 1144046255204073516) (lf 135802505322663) (lf 135802505322663)) (node (lf 1876131) (lf 7674584199774221926408) (lf 1876131) (lf 1876131)) (node (lf 141304291885296) (lf 1107999865461997648) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1243039678052057092) (lf 1080981565829988387) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 175926223028284) (lf 1080963973643763766) (lf 175926223028284) (lf 175926223028284)) (node (lf 1080992019110461608) (lf 96768029392916) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3277107)) (node (node (lf 8486322024707295297670) (lf 1144014369366392848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035209) (lf 1080981565830070358) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507192107185) (lf 1098975077108449316) (lf 132507192107185) (lf 132507192107185)) (lf 3178857)) (node (node (lf 131403519221927) (lf 9371846801737359360040) (lf 131403519221927) (lf 131403519221927)) (node (lf 103366625961301253300994070) (lf 17181311099) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975031351) (lf 1062950678941237304) (lf 69826975031351) (lf 69826975031351)) (lf 139651063988240))) (node (node (node (lf 10134560903) (lf 109955995164736) (lf 10134560903) (lf 10134560903)) (node (lf 4362543157) (lf 9371765740242601426990) (lf 4362543157) (lf 4362543157)) (node (lf 7315693637) (lf 7674728314962298044424) (lf 7315693637) (lf 7315693637)) (node (lf 3383707) (lf 9076870070726705397868) (lf 3383707) (lf 3383707))) (node (node (lf 118209782145171) (lf 139651063988320) (lf 118209782145171) (lf 118209782145171)) (node (lf 15369576645) (lf 1080963973644025910) (lf 15369576645) (lf 15369576645)) (node (lf 13429788193594314408036) (lf 17181310996) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522881)) (node (node (lf 97318121824421) (lf 117654187327504) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040730767) (lf 137997836812296) (lf 16040730767) (lf 16040730767)) (node (lf 9445818464107210014928) (lf 8560172045895129923620) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3449251)) (node (node (lf 16107577518) (lf 95661806960684) (lf 16107577518) (lf 16107577518)) (node (lf 6510288983) (lf 1130531062973005892) (lf 6510288983) (lf 6510288983)) (node (lf 7986913337) (lf 130853695766616) (lf 7986913337) (lf 7986913337)) (lf 107214061027372))) (node (node (node (lf 9740205152082650513412) (lf 138546787147840) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11585104751533025017898) (lf 8855392014166615818286) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7047274567) (lf 140746615881736) (lf 7047274567) (lf 7047274567)) (lf 3277077)) (node (node (lf 1368227) (lf 1144006672784883728) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 1080981565829988416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13503584177088541573222) (lf 8560027923010472411158) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3178833)) (node (node (lf 128105521225897) (lf 6715398561528040243240) (lf 128105521225897) (lf 128105521225897)) (node (lf 1513262256791027728) (lf 138005084798996) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2007157) (lf 1098968476817227812) (lf 2007157) (lf 2007157)) (lf 3539327)) (node (node (lf 64324987412517) (lf 900819985864507436) (lf 64324987412517) (lf 64324987412517)) (node (lf 16779034834) (lf 1130538760359821392) (lf 16779034834) (lf 16779034834)) (node (lf 2089211) (lf 1153035866164822072) (lf 2089211) (lf 2089211)) (lf 138546787147820))) (node (node (node (lf 11745222791) (lf 963886879429279828) (lf 11745222791) (lf 11745222791)) (node (lf 4362592303) (lf 1080962874132135988) (lf 4362592303) (lf 4362592303)) (node (lf 16577781927) (lf 8560027918612425900046) (lf 16577781927) (lf 16577781927)) (lf 3326245)) (node (node (lf 30239724216359) (lf 963865983540641808) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 9298122893429356281928) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718439) (lf 9076861016248450646038) (lf 17114718439) (lf 17114718439)) (lf 3440987)) (node (node (lf 59926403964965) (lf 819747497601056808) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972254741) (lf 1130512369261789222) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461493) (lf 9002839861568947552294) (lf 139104664461493) (lf 139104664461493)) (lf 116553870237712)) (node (node (lf 31339772796951) (lf 109957605818412) (lf 31339772796951) (lf 31339772796951)) (node (lf 12986944728738600517712) (lf 1130537662861443182) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544365527102) (lf 1153030369411907652) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1080959575597277230)))) (node (node (node (node (lf 1105927) (lf 954863182198366262) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925142) (lf 7822230230848925761582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892515) (lf 792724803009429512) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 9076861048134287851600) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 1135024762163740739) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 900819987475267638) (lf 581699) (lf 581699)) (node (lf 1080992018976014504) (lf 936838887815544852) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3408183)) (node (node (lf 57727112241189) (lf 6442975248) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044945627757707400) (lf 9372026971011221946454) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 141303419363537) (lf 7305739405685070168100) (lf 141303419363537) (lf 141303419363537)) (lf 3195245)) (node (node (lf 96218744414351) (lf 9298113868637915480104) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804653068487) (lf 1130517868027969592) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323415) (lf 140749837828152) (lf 140204310323415) (lf 140204310323415)) (lf 92369916002344))) (node (node (node (lf 11208351879) (lf 116561319460928) (lf 11208351879) (lf 11208351879)) (node (lf 101717107974313) (lf 95663954591790) (lf 101717107974313) (lf 101717107974313)) (node (lf 15906709733) (lf 1153029265873731592) (lf 15906709733) (lf 15906709733)) (lf 3293449)) (node (node (lf 12416376969) (lf 1144052854756982908) (lf 12416376969) (lf 12416376969)) (node (lf 12027664485213765386246) (lf 954873077803057216) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104396091621) (lf 108857557303316) (lf 139104396091621) (lf 139104396091621)) (lf 3260741)) (node (node (lf 97318121824393) (lf 131948912312336) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040845455) (lf 1130538755527983112) (lf 16040845455) (lf 16040845455)) (node (lf 9445818464106941382832) (lf 9002902910864219226148) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3375485)) (node (node (lf 3691421747) (lf 1080959575597105196) (lf 3691421747) (lf 3691421747)) (node (lf 5973385289) (lf 140754334285892) (lf 5973385289) (lf 5973385289)) (node (lf 7852597337) (lf 1099005864239333480) (lf 7852597337) (lf 7852597337)) (lf 109962102112300))) (node (node (node (lf 13490004103) (lf 954873077803057219) (lf 13490004103) (lf 13490004103)) (node (lf 1466539) (lf 8855401021365870575662) (lf 1466539) (lf 1466539)) (node (lf 7449927719) (lf 1153055654153191432) (lf 7449927719) (lf 7449927719)) (lf 3277079)) (node (node (lf 29140078370853) (lf 4295327760) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 138546787385408) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584177088541540398) (lf 7305658333195195957270) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3424597)) (node (node (lf 8560118009301034123428) (lf 7895990182247599030312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16174948553) (lf 138000521674774) (lf 16174948553) (lf 16174948553)) (node (lf 68727329415221) (lf 9003056033251550101540) (lf 68727329415221) (lf 68727329415221)) (lf 4496654352)) (node (node (lf 64324987297813) (lf 1080963973643681836) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826911) (lf 138004682096728) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347516) (lf 140749837107256) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 95661806960675))) (node (node (node (lf 149538950225934) (lf 116554675683395) (lf 149538950225934) (lf 149538950225934)) (node (lf 516151) (lf 7896107282434980642868) (lf 516151) (lf 516151)) (node (lf 7584161893) (lf 792724803412082702) (lf 7584161893) (lf 7584161893)) (lf 3309863)) (node (node (lf 88859811120682653817520134) (lf 98960341893136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 1144024264971386952) (lf 57729796874249) (lf 57729796874249)) (node (lf 9372026984762366017710) (lf 7231871364596804927524) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3408225)) (node (node (lf 1351139265865949226) (lf 900812289283194920) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 134154714497220) (lf 1130537658029604902) (lf 134154714497220) (lf 134154714497220)) (node (lf 1135041812513980596) (lf 891803991590617126) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 117660831105040)) (node (node (lf 30239992635415) (lf 116554675683372) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585320401323098192) (lf 140753863925876) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304358953151) (lf 1062957271447437380) (lf 141304358953151) (lf 141304358953151)) (lf 1144009973803499566))))))
set_option maxRecDepth 524288 in
private def p29252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c64f4f4782e609927a2c46b054e0b5c2d683070a9234cc7a18d4c9d7b3af435e4f43802e3c7a7a0cd450b8635446a684411e7e344215fc2bf1a8d3cfe23681410a62125a79ec0cf08ca03fa321c46d1d29019e32180669d83033c0fc8ec100b13cee14f80cf08ca03fc16181f51e730e242d64ecf9a7235140138d4f1d9e3caa15fcd39057e340c01380591e6b190435586cf1c553cb62518d4a857f34e40138d4500b2190435586cf1e56353c23680d7057e334c10c8f1d02293cae14f846107160b0a15fc29f071a0afa6bec1971d150abe00f82af182e00ec01b8039006a34e46698d031afa31cc79582e91a893cae7968d45019e0a7c1c682c30d9a1bec33f871b01fa121c0c385011e550abe1578f35023204b40928d211a22340c005800d16de35142dc85bf1a9e35346a8854908ee084476b81111e2a063c2564f359e6a3cde1808d449e6b352400f8f37008e01146818cd308b2327c0098f349e57352c7958d509e6f3c8469c8457003e3cce78d80569e5f1cec31c8056855f0abc6998c1705f2007c79780471a0604947994f3580ae3544320863f0d561bec38e867f090e14042818f2b1a953cce00b829d00ae3a4e6a28c9f1d2618ea797cf2f1a4202f469c8457055e34cc60b82f9002e007c6698f31853a351464f838d06ee0b0c1588e750d8d3cbe2e28d44855f34cc157801b193d0abe699803b1a7200e4681803719a635f46a4801f055e3cb609180c11a413b9637d867e855f0b7c77282df053a121c28085031a963544795867b0e7a1af41574f2b819e03fc78680fd03ea353c0c1846f0bf63b5c21084fe9e530cac6998017055d3c9e2168d4908620cac6994f259bda3c8e75a87169e43004c64f4f1f853a10e41ba82b09e3b05046884f1b8c821aac3678dec9e330a7c15f43ab854e0c2415d43a987520f441d54f1786ca0e9a78ac549089610a2789c37705613c4601180ab000a015a787c01700ad3c361028efe9e173bc43654f0988c20e4c1614f0780ae3c1637d863e844711d401d82d68443088412c82229e07110424d4eaf819a3aba780c57d0396160277fc0cf1ded3bf606781211df703f477ccebf00ad3bde22c802f01fd3bd6067808703f203fc0558ef38cfa3bc6393865e9ddf174c1f182870bea3bb671f80c69dd70fb416383a29ce7011c7394e81851a3a02188c31108861252774c26b04ce09a44e840eb81aa03aa2c3c27907ca3aaa2c0c58708261602346c7310d193b9e2b2856915a13b9638b873b0d8a38aa771c16b03193b8622780f29dbf15242bf4edd8a92112c2bf4edb8512086a6bec45708b235f22d7c5d70baa18522d5c5ab083616ba76cc0d7022f11dc08b4dad9b5e36b42df8daa8d531d5c12b86b90d511a8639b86a09daf11bc2fd85a89dab16a42d3821907493b4e1b385549da337b4767cebb00b13b3630086189d9707ec07f4ec9801610a2715c4651bdb0a7c1604ddd9bda17042df8ddc9bdb37b42e28e2a9d8f06740dc4ec5853e00cc1614ec381ae11cc2144ec181fe3afe72686389d7b1cf431d46d79d6a1b5a75dc6c50e7618e23a2c37b0e8a1b7e39b86de9d7313f403c83428e8310a42ec854f07ad1cd623384968c5b1d0431686ff07f118be31787349d6f0a741574eb58e761b12759c1fb12e1177e2e885de9d63174413785de8a9717642a583d69d5f0764219801901cd3ab62bc85ea9d573a8c1fc4ea98bae0fbc2d186089c2f09dc70b4ea78aea15bc2144ea587f63a8e14b8ea18e0a1c1c35a4e9f87323a7673686668bdb17542f585ed0a92111c21440f181aa11340f4814f01e1188e31d8621800e188c3104e9b87f617dc74cce3d0df93a5e146860c9d2b035c10781450229196614586068c5318a432c430b8a660c2c24e4e8b81ae11b40a08112833f067c03c4e1d838e087270bc26b052d37563118e8a9ba3385c6e78dd10b72375270bce171c2616f470e4e178b8a16ec70b4e9386ee188c35e82b08c1b175c30646a38e4e1a8a748c2a501aa0042747c36507ad3a3639e86548e431cec3904e8b8caa0252743c6fb0d8119c639e86708cef15242d6462b8c5619da0c9c193031e099273dce7b05611bc639386f08cc73a1c33146378cc618dc37e83fa9d13035c08b4e878e9e1bf2742c4210afd3a0e73783fa9d03175c1f884fd0c1539fe06b8479022d39f63078ade9cf7026c35f8e798e4e195a735ce6b078539de2ea85ec9ceb1cf435e4e7388f20452738c6fd0dc71d3c371468b8e861a2a737ce470dfd1ba638386e89cdb18bc3734e6b8d7a1cf437746078bae181a3a6c56504de1782396c48301be3452286c4a7098d127e396850c893b1274207849e8e5f11bc2d4472d8e9a1d3c39646318c621cba734ce3d0e7d399e1128e6584be06c2731c0d901b60992730c6310c9a01fa327ce53052518ce319864e9cbf09ac13489f89cbb1abc34dc7430d35396e15483d69cb30ecc1b1837c9caf0d8c1cc4e558ba208dc2b282930bbe394e72386ae9ca3055c0dc4e4f8cde393639d86789c970a64124470b8eae1ade14986358c6a1ada30fc61f0e161032349c7310d251a3e3a7868e9c930d941c14e478e861d02722c279052e0324721c6ad1c831d3c3314e3f8eaa19ae383866a9c7b1d3c3a6429b852e0a663a6874f0d59092614d824905310ffe1f28279018d0ff61ff83c507f9) (ReplayFast.packedGroup 6 0x100426bc1f901fd100e5b78d4880eb195c03a8d030242348469c80271a8a100c6a78f2b071602f43658c9f19a61c9c04382050cbe02aa201cd110232009c10a842b080610042348f6d092e352421a8d4d0a9202f4669838d05861b3436586fb0e4e1ca432f80bd19a611a426b8c9f0b52021c0fa80aa9cf7060c26d4b6f886e34ca03acd390cae344401380748caf34e47908027042a100479945419e563b9402dc0cf00b5085610a804d009604645b78d03024234846888f310a8235146818d4f08c63dc4699829d019e39ec0fa86570306040433d873d1ea539ee14e824703a602f46a28c9f19a6021c1bb8e7a8caf3a540dc4541842a04647988f711a660a742358b6f1a0634440908d21009a012c7b68d491a8a3d5436086bf0df61c9c389867f0e52195c7af8c730376136606785010a3a352c22f81870946150408084d903ea17c42d44f5f9a8a3dc469980cf00f2060c0ce8d4b08be04040fa824703a602f464f8cd3010e0ddc04d4f31842a2dbc026804b1a72340c232829f1a22048469080cf023202f46a28c9f19a6021c1c68f31058634cc36386cd0d96110c39e86fb0e4e1c3435e87290cbe02ac0fa82051e52353c6a484690a82125c26b85a89df7021c0554b6f842a046406b846d022604541448d11031e351477d8b6f1ebe3d9610582649ebf353c2de8d209df711b406b81190226063c08a8b6f042d01d66be8d4b08da035c08c81130306012469c8f7300ea11747af8d489df31ca426d4215842a3a4e01280211eca340a728ce95093908567498d03042a353c7908efb18e6344477c8463019e03f407f8183030e07ec6a58d210a3a394277dcf21042a353c7498d0308c6033c03c81831df53b3e77c80fe9d273c847678e931a713d966888e8b18e53a4e688805702823dc4699829d1d253d4e35e8f529d1706547454ecf9e423b3a7a6c29f040a3c2479e8ee59dca1b32767c2151a9e009c7678f4c9ebf1b3425186fb0e52136c2808f59892e1274221831a9e9b11846f64f41804a015a79fc02300ad085610a8d031e7e34e47a082a708d22dbc00b8d33060e0b5c1cfc39d073e0f5a7a0cd45004a3d347a08d209e9b35140128f4d00ad3d162218f649e833d6402b4f3f842a340c0128f359e6a009479c4f3b87da0f5a79ccf2100ad3cbe7158ecf9e5e1b1210ac46916de035c78e8113022a08540c98d109d83117426d40759afa352c02cc45d1bd9000e6a3800300b204642158d1100ea11ac7b884971a66149c21b8d4880eb01d47608d031a72353c0128d451e561b1439d8639004a3da203ac0591d82340c68881211a42009408c842b080610042348f6d0936352421a84371a9a34cc1838d451a7201d433b83891e720b0a760c05908da3cfc6a242bf804e3caa02cc40508020afc7678ec11a9e3cec681802500b218fc37d867f01fe07ec7af4ec188020afc7678d45080a3cec681802500b218ec31f873d0df61af433f80ff03ea3d3c7a28d2107423b046694f3b9d9e11ac15f842b1a223b460a08527092d085e10a821704c93b3e69c802708023b4215fc4050802352421b8d33057e3dc479d8d4f1d9e009478e8d029d9f016431f86fb0cfe3c7468180ff03f63b3a79dc46b054a0c1c16b83ed16de0e741eb4ecf9eae348215fcd39057e11a476742bf804e352421a8d4d1a8a000432086ab0d9e3cac6a7854908061004320863f0d561bec367867f05863cec1c4838d1e82340a001cd4700060afa7aec3070931000e001843f02323d9c2358f5c9ecf000c7b68d4f1ece34e27bac73d0e1a10327b9c43f02323d727b6c43f023211a47ae464581ae0452001c00308d604646a28f711a66005c7b98d03004a191424b84411eda35327b9c0031a8a11ac79f4f7188d60c1c7b7c44309353cfe06b8119022634440ca8c7300423cfc22184411a66353400b8f6d9e3e3af40294f3f9e7e35427b5c49d0c8b3a5468840039a72000c690864508d2353c7b3c0271a8a3cac79cc6c50e7618e47b446459a92351408c8d11004e3d9c3228d0308ca01d406780271e723da6790805289af17c4280851d1a96128c26b4f39853e18ec320873d0d561c3436785411e720b0a03ac1f5004e01d466982131ecf353c79586c50e7618e402980171a66110c7964075804e0a7c1c6807505853cb624b8e958a6235422a0c4130a82125c206851d1e591916013829f01ae11b474a811519a607d41088d4f1e120e4c03ac6c50d961cec39386390cbe014c00280aa800734e4013829f023204846818d1101ae11b40898d7d032a060c6a58c7308ba0b0436286c90e761ccc31c864500ea000c0294f5f9a423d3e7a7846b087e3d7a765c0cf004a016e2318eca80030164000805a9ecb0c1c24a4f63842204527b0c29d002e0ac27afcf57092d3d767a784969eb715242f3857c9e9f14946a84f418b5a086466942bf9a8e0afc6a28f411a0600947a78d2100b23d6631d873d0d7a3d641838f551a653d662358f551a66110c24d8f5782ae34427aac29d002e3d4e1588377193d3d4628e849c9e9f351401280591e9b18ec39e86bd0c7e1bec33f80250b7a170c6a88d4f1a9a15242208f4b03ea07e47a283a119a53d2e067846b01fe117c6a585190bf6125416385a69e83351423580d71e82348474a814519a6045401181f5042201646a78639071e1cec32d8f498156)) (q (ReplayFast.packedGroup 6 0x16601680589a9300cc79e4223854e088a15fc2eb057d351e06a8ee09a8b17647694d39806638aa699c1291d5d067e01f819e8aab17642aa417581b205d2302c5d70c0918262eb86088c17175c305411381ae044a088c0d7022103ce06a80f281db035407640ef81aa03ba087c0d7021d12b62ed84ac8bd717542f545e98baa17a216bc2a705ad074606d81d086e30aa41b845ef8baa17ba690c3f11a8d344623a8ef88c87010c3214d03807e3a2a669c28b1d51327e0238e7e982f097c12d821c8e7b00e406b813f032a044a38ec03900c51b76277853a8d8b00bc0678efb1de63bda35ec01b0d89050e01c81430db91a06355868089af048c26b42c188de3c9a157c4a70681000e7ac80c10005083e79184868007000c60b82c1023204b469082af004e083c69c465f87da0e9a157c2c10232305c001812d1a42049468182af008e1b746a785b91a890abe0018c17058204b469080bd19a60abc64f411581ae0454089820b03250abe0018c171a720b040928d0301ae04b469081191a22197c01f82af1a9e084423b8f5702210abe0018c1705da0a7c78486c70e7a1af4157465f982e021c0018d3905da0a7c16081251a06035c0968d210232344436e8d4f1e120e4c36587270cbe02ac0fa8f2902291b7606b8f2c8583305c0018f37058119561bd86ff0c7f1d0c36e42c1982e1c746818025182e3514160863f0712000c2dc85bf1a9e35346a883a119a6195464f471d8c7e3d646a28d11027a39ca32ac5490006004c7a784d9010e18ec32081f50e7a1aac76b86bd0caa1c746a584550d8a34cc77f8d49085a140c2434eff88963d6c2f383731dba074c04d46c5853a10c4789463f85820e2460b80031a720a7c22b802705863c8436242c19eb2351460b80030b7216fc6a78d4d1ec6340c22c80250c7e334c109867708ea34e414f8c9f05823d3a31fc0030b72353c2df8d4d1ec6340c0128f3900063d8c68184590c8218fc35586fb0d9e19fc77f81f50cee11d469c8f4b853e3d2a7b1c477042219da7afc54b07ae022c1b84f599a8a34842e2800285630a7415840ff819e03fa26bc0cf08b2135a7abc19706893ca60878473032a0d12160c6410d560b02793c5fb0b4d0b0636782c0822f010c06b8219022d0abe60b80031e4e3ca41574f5588ae37b226cc0231e9e136477d4e738006035c73982110b72353a7a7c01300ad3d2e1c682c2841f009410780d71a051b9e1ca83cf0dce1cdc37b420f804a008c6818cd3041e39ca792c4571e493cb623b8f629a8f13f474b4c738d02103435587148007000c6a38c7305b23daa639cd471eae31ca78ec33b07ad3be6153804507420b5a77ac45b1da3128c386c4db081a1c8c39e870c9d2b00bc77a4e5182b23942639cd211a8a3b446398d4708d6000c16c8e9508823d3c24d4e959df2305c6a38c730006351417b8d331ee23d1474a815c9d370f8c74d4ef998e6000c16c8d4708d6348477c8147093611046a685c31a893be660b8d4518e6351c00182f71a663c747b84e518a3a126238fc73d0e3d1c96399872498e734e400182d91a8e35141758c171a22056472846c18d021aac39546a587e2396a33cc74f0d4a095a26cc65f0e4e18f2001cd4700063be433c804118e600ec60b804519a6011c681846b003e351468881571ee234cc26c8d4f040a0e3c796829d0856085464f44d9853a055c7a585271a9210dc7aa86c10d7a1cf437d867b0e461c4c26c4f4b82ae06ea33cc0470076305c022801f1a0634840908cd303f2344433c846308be353c6a5851d1a8a3d14699801700ae18ec31f873d0df61af433f8f1f1a9a354422085491e953d162358f448cf304840fc80cf01fe19e4790c73b0c723ce277cc0031e42030477c4f49810e0ddc00d809a9df3351c77c80029e6b15242d34ef99e4202f477c8d031e42007c6698c171a72119414f8d45071a0b0c362873b0c723cd436587270cbe1b1c39e8655193e004c04380ab03ea091c0e980949e6b046479c4ef99e42007c021803f18e605142368d391eb2140479a8d110a3a149c6a58d4908ba016425186cd0df601bc77c4f3599a6305c6a2838d193e004c79a4f219a723c8401c8d0308ca348401b8cd303f20a7c00f8f488cb70e3432d46618d56198279ac0530c821aac3678f189e43305c69c801f0186010c6818d2102423cd232dc29f02421194790840583f23cf2001cd470006305c20280c108d60c3c6a28f4f093611047af44058006305c6a380c11a72101432d4f5f9a423b462e18d4c880b34842028d451da23442202c03108093d4e06b8e729e9f05646884541806615027a4cd45071a0b0c36587270cbe3d22798c4690ced0aee15282ba9e433b941614ed18b8616f46a88d4d1a9e3b3e29884411d2711a424b4b6f84be069a202c29f0232051c68180cf08ca07e420280fe8cb702ec66944058d021aac36782c3071a3512201c3151edd085600d8377010e0ac405586bb00eb1cec32d40039a8e000c2018075042a3d3c6a484371a663d5c7b844039a4201d410a84050242100a202ce93042a01d45b78cd3080a353c79080570c7e1bec33f805b08051016790846b054e101420083a105ae0c1c69984391a9a15242d681f50432340c0128ece96df085403a8f210046015c31f86fb0cfe195c201cd031a2211ac21581411da23dc42014657880a) (ReplayFast.packedGroup 6 0x119469c8d0d0d8e1b3c34086c9192e1c941ab46f18052000c15680c101761b6c1878d0e8db70b6439d86db199a31a467d46db99f60b640158c9d0e9a3452160c467087e144c24b42ad9a9e0ab40608c6d18ea17142e185bd18ee31e463d8ecf18f90ab601482d905820c3c18a82ad1a02341467f802d0176332c1c68f190d8e1b2c7468ef1018233f464a8f49045a3bea156c02905820c541878d4f05b20ab469d8d35053e119469c86c70d9e1a04364c02b019e030405d8d2319aa32840fc8087003604040388620855b00ac01482d9194634e436386c90d9639d436d8ef10de200a418a830f05b2000c06080bb19360d5c64985010a620d541de8ca900360ab2649c0031926335c1e1837506ee326465285bd08823a4c6534cd7877a0d4c6678b0486af000c66b835699270e3466d8c9308d2336424b4cd7876e0ef44968ccf8e9e0e02651c029061e1b5c0608d1e8e4b0a7c01580cf010e006c03586208daf170c2de8d3f1a823b3c6a142c18052000c16c80c101761b5c6938d390d921b2c3928ef10582352c691873319a90b060158d2d0582335c6518d248583119401585c50b7e333c64c8d2b1a5e0e3404382c1015634a40fa81871c551b5e68386d71a09349e05d80c105b200ac6938c9d9a96348c6a98cd5193a3bda69eced51a79349e0608d2d005602ec3a68d3d19ae349423a85c303f2357c6b18549058216b42d38d5d1a4e17c422f818709be1b04080474d9a5a00ac2e285bf08b2347c64c8d2b1a5e0c2423a8549058234743a685a71a521ae424185f1030e3b4a64ec1f919393bde69d83091a693b5e2f88ed38d761c8426f4e2b8b56141c2f884de8daf171467e43579a721b5c1ab4cd18a3a1cd264dc0c1017638ac6688c9b1d5b0e3477d4ea9851609926a6c5210371328e651838d1a99135e01784d69d2b021c00d86b906ee1afc73c80969ca30a7404383770c3a1aec1564e2b99a207e468e4d4f80c200a2693c5011a4e06da107cded0a0e083a160c549058134c675a8d388e9b349422c8d231a3a32643a686b908ea1aec2df8e4d1a5603fc2a481f50b5932762dd8d5908b203fc2e08e4d1aae356c38b85491ce60b042838d5498e310e41584c698e66342a398c4ef0689088e234849a8053088c39880bb005232746328c7518e20e3401880c118c21c746368c6903f2119477d8f0b0585327601482230e6202ec060871d193a34c46668d13005a0e3478c86cb1de2342c67d8c971a9b07e477d4d31844600a40ac8f5106893366221844119a2336400d8f1e993b343c64e87050689349e1448e2a993b347c64e8d3b08861104698838703e6353c69f4029805200e40608063027e344c68a85c51a15336e66a838b19b500a606082230e6202ec0148c6518c231b463b8c6918ea3b5c6384af5871a3a52014c003068a00a46678d1f193234946918cfd1a720e3436389291cea01bc35c8a491a3a13bc1958af50a12349a014cd4d0052341c2e28d04805300a40fc8e511a96048c69e8ca31a720e343658ef11df539460fc8d611a7a171469d4d4d99aa171466b473383f23582111c03b0e2a088c06087330e9b34b469147339a5a3532398c0030e66000c3988ed300761c5472847318e9a1cc2715ce2b03611c760a3871c9d1711a479a4e2b84be086a398c0030e62110c1a287051d591d3606080bb000600ec11187150e4e0b5c03182211d163aa4715845302321d3477b81f91d2a3be4488806f06a228c40d98ab69df30ed46a64ef79a4a0bec6914ef39e060e0a39dc73b1a1534de09f80390e6d1cce399803b0e2a34dc69a82f11aa53b861c68f190d963bc477d8c969daf048c0fc838d0d893b562e28d1e9a97348c6a981231a0934b66a58d2d0b723492769cc7105c631d2757c03b0e293ab668782e31a25399e1448e669d53335417d8cd69d17328c17d8ca09cff189c33f4d3785f60bbc69b4e738862121a728cc7505f631da715cd0505f6341a6b0cd391aa33b946a44d4f86ee077453e47438e8634e26a6cd530b7635626a5c5bd0b8a35823a7c3d106851d360af87270e631cc469d82e51aa51d0e367868101f91cee68a812319f51cde0cb847302251cce3998d3b05b634d2399c2ef05c634c2003c0951cf2001a398c2fb05c634f2393c47905ad1c5623582d68e27396c7af471188ee3b5208ac13d02291c3e0128efc8cb700cc32d47078bb60f5a382c4671ca1195e01786568df70a9478a46f980663d32202c03308091bde2ea8eac8bcb17442f240e7819a039a156c29d05590ace14e82b28203033c08040f9819e03e2161c29f058503f606780fc81f7033c07d45f38ba617ca2fcc5d30bf117d62e985f48d7b17443a645e18ba21782162c29f0589178e2e885e28bef174c2fb46b985ea1af2343c6b90d0d19b635c866c8ca31ae432846ab8e0e1c12320c6ab0c811a5e37d86968c4f1bec31346cd8df61b32368c7310da11a1639886848c9b1cc432646838e6e1a0a34cc7430d31095e3a1825680cf1d0c03346a78e9e1a9a34ec74f0d3918963938624864b1ccc19246db8e661b6a30ec73b0c39103638a840c8deb1c4c20646f38e22103236ac70f08190f3e37c83ce8da71bdc1e746a78de60f3a34cc6f5079d0c9636983248d2f1b5419242578d4e095a0e2c6990389189634b81c4800f1894003461d8c3a001a313c627000d))) (q (q (ReplayFast.packedGroup 6 0x351c04581d319ee008c02b80951cf218f266ac02b18ba008402a8e311c6e18e47268cd51b12343e0c3836e9a1b00ac6658c5c9a0f04f40dd4cd580aa38c45f9813701de33542268de50b8238e226fc02b18ba137c665c013198d083e22a820e89bf0154718802b18ba009c71b845509bd015602a8dc289bf335c79944dd83b6332a203c4dd080e137a66cc43d1d6d332e21d80e698cb0b846f6430b8a66127202cc1c7043d01560158c5d19b2015400a8c971ac9015602a8cd90a66341c66b8e370056317402c8d8908be0c2c31c805705b23194708846b066212646488445030e359466580fc861738dc22f80551a0e335c7268eb501fa061c64883311c2231946f6405980aa33642998d0719ae38dc0158c5d1a06324468680570c723ad402c830a9a1b0b6424e4d078056317401280211b12340c64846db8056317436d82f719fd19ce339809a99b338dc0a08d8908be00ac62e8025029a359400a805519ae332c07e818719220cc47088c651e5d332e0158c5d002a19fc78286d780ae389c17b86d680ab00ac62e8e1f1a0238dc66c81411b12117c0158c5d004a05346b2801502ae379470f8cd700aa324468380570c7239346658cf7007a01e2683c02b18ba1c3e0c1870e9a030bf47134cff8886381a02ac45f004a01ec0c380551d7e03f236dce2705b200ac62e82eb05fa384470f846b0db533f602384790229336e23c811298cb00ac62e82e705c2319266bc02b18ba335c6b28dc3025638c408c8cd9837614c471d4cd7823200ac62e8cdb1bca335c6c4812519b1336e08c802b18ba04b466ccc971c61335e08c8bf31b86335607780eb081e10440f28193022205d41068264999b006c0ec80e6999700bc0fc80fe995311340764ca7838e0a2410f4ca5815e023a361c3651e7518ae361862b01cd32761bb82b0805700ac6e14c659c3e1b5e1938e068627113c076402b8056362401c813f0dae31941898e071c4e0bd416e8e3106170c2c70846db8a661262189c31300c51b5e36d8c910056362469b8e370dae384402c86c71cea04fc01c8cc700c6319418b83131c62389c35c8e0698cb00ac6c486db1a6e1b5c1a24c61889e03ba3a6c38d1c4d1b5e0158d89027e00e4031830f1c4e3194718402b81763184718874d19ee00ac57a8e108057331c7138c9d0db632440158465005a0e343658ef11df607e436b4c619c4e3184091811f1bca329c6b24c619c4e318436d8c91193a1d346528d651c4e329e07885bf1c71329622c802b0866329438b8e4d01fa060c0da4ca5890e14040dd4ca181ce359264ecc9d1c3e0b6436d8c910056331c7138ca11c620ba422c8e110076018c08c8155029637946b28d330cde393407e8187065e38da650ce2705b205646508e0705ba3844651c03b00c5328664e83271c3d327616c86db0696389c17d82e305de38c47088e0700761c54221870519370fb41a34c9987da0e8a63ac5211c752bd601d830f00c51b6e36b8af518ea359464c86db1c61326657a8119192f11140774c77806a018a63ac129023638c46818d888e9b05643a68e308ce739e43394c6f862a018a57ac0350db638c468181591b12018c1878e111c4e119406080bb1bca33dc57a8cc698cb171436b474d82aa1cf66f285c51c4d1b6e3a68e1f18ca31d436d813f02aa052c6c48d650e7a0bec713473d886611646f284870e3219c463746db98ea1d3470f8c65006a018c16c8c971aca10cc36d8e070612384422b84870e2e34c46c48195832a01e236dcc971aca00d403182d918ea1d3470f8c650db631dc6c484530e79325e01a806305b231d43a68e1f01de103c15b873d1c0e1b6c6c44c758e9a00d408c8c7500c635940778c95856e0cb263ac1290dad1d3601a874d18ea018a63bc01d0866121c38c8e751d6d1d3619b8e3708aa0b6418683131c22381c713874d1d6a00b405d8cf68e9b1aec3a64c75827e36240a58d6502aa37941988e1118ea0ba47134c759a6219bc637cd33198d31966e180350a0e38dc0ce807898c317146f246db88b2318436d8e7298c31c6473a8e270e9b1ae466346db8a02141c71b8ec71b851b5e0608de486df116409280fc86af00940928f4e834b06942398e88855b0dbc2a8808e805b00c47a54029805a00a415683451a6e31aa014c02d00520c24637830f18ee31d405d8c611d2a3192016c2ad06ae051c01c846d0c8a07d4014830f05b2030405d86d7005a0d142648d7d0e9a3b8466646d7828e0c3c23e86db1a3e1b5c6874737895205d2392c3f90d321bfa1abc725055a34541ab8d128e4b1c9415e82ad007204fc39b83449927071c0f5472581821c9263cc1cf1a891c9663c8d0f18f2344c1568d4f08f200a41848c790e4a3452636c17308511c9615680390226060c0018c6d0b8a16fc27e872498f70f441a34c7981820ab401c813f0e6e00a463d86db1a76348c23c85bb0b8235646ab8c791ab531f6047801098f70ab401c8029000634f4696830908f2044c0c18c6d1a4a170c6af8d6318f315242d385fd068d31b62e285bf1a52347464c872508aa141c76b86b898d3146424b474d9a261cdc6aa44ab895605d2392cd2d1e6a34aa378c0ad00211b6e69d830f1aa50d5e2e285b91a16050c68c42ad855a0d5c63546c987a20e021abc2ad19f600a416c80bb0de203041568003199a0a7c36d8315061e) (ReplayFast.packedGroup 6 0x3a142634f65828a125a028c63b00a13d8e01382c29ebf0a94153831e9ebb009c09380569eb7048402b4f5987ca198a7abc0231df53d4613c82949e9b040c12181648983091406144bb897613042144f4b85520a9c1d24f3d8d421ac279cc36507013cde152832c9e6712fc25c84289e5b15c42bb84289e530f8c5f98e9907f13c9e1f083e315b53c8e20d840f0b053c860d981031db6059412f851903512fce1408bf29e3f0aec1964f1b87fa01fc328c6510e113c5602780828577112c15d46638192060633183f882fb0604126817c9dfb06cc77e4f139c7a39041438e0701921324785c06906913c261f683489e030d941f682c71dd60e942c4809f1ddd3bfe1ad8346985f0b6c1798c2e9dfb040c0d54ef988fa058277bcf0103d53b861348d469daf11340794ed5848604240ae4ed387da0b4c1a441af89fa06ae0d7825b03553b3e1f680af074d3b1e261832c9d7f040c1104ebb8a960dc2708c5a31c213abe2c08dc6982f040c60b81a899ab08dc66a4e95851a182a744c2931cd30a642fa4e3b8d1e062271cc44d01dd38de23b81109c630f6c35e4e2b86da023a713c03f021d387e2698e069c2302d410f4e07850e0fac2fb4ded890637026f2c2391aa9370e6cb85e71b35362622480ee8d53174c2c881bf0d5217d26bec54f06e130862e58c210be9359633c868902f535666ac818c9abf346c6e28d5d889203b26acc66b0d29355606f817b1a9f09540f04d4d889a11242f74bf387c62fca6a5c4831b65351e0b5817e9a831a2c34d8d409a870b541a24d4182fe09540f14d3f82163b6a37ac6270de933de1f38cf69a7b09ec2fa4d3784de15b42f04d3189a617da696c1c703dd34a673485de9a4f162404f82209a4b0fac6054d239ca6178a333c6a10ccd347e0888c9f09ee0d1268ecf750d8d34362c885f518421722683ce3d0bed340e0e68369011d340608e8d6c99ff18d439c4cf78b1e17d266fc4830a21335e1b283a499ab15a42e54cd18b22120c2e44ccb807e0042663c4d3093d29f62b1856514f9127e24f85f699430edc1fe4c91850e17d471f80c898eb152c2c14c7187ba158c2f04c699cd2178262ec5cb184318bc3a946df8dbe0dea607c5970be9302e1408bf38b2217d239ec46d02211ba637487548db7027c2c4821e8daf0a247b281b08a37146c36b80330062302a36bc51b184200bc607451b804600940138cde88030094175846500ae3aec1614113861e3aba045c4431eb901562208400805700ac62e8ccb00aa022c19e8e110056317419b8e1f05ce044a26fc46501f9044e6e184df0116340c6c4811319ae01540158c5d067a3cbc708411380aa022c015811318b9137e04580550056317426f8113804e044a26fc08b00aa044c0158c5d199600ac62e8e3105da115c78d84de834b00fc0d244df99ae00ac02b8c5c8803119c634420d8a361262089c33d1c2103e61bc8c708117331c0158c5d011637940898d890242004c648802101f210041068e1f00f6014431c8e4d01fa370c0c181b718ea01521b7c6ad052d03e607c8e1f041b370c663820d005631740458de50226362409080131922137c31c8e4d036e060c1b744df8056317401086d686df044c6c4802b18ba0484648802100aa03f42328cd4841b01542918dc281f3331c0158c5d011637940898d890242004c648802100aa01ec0288f050e3603e42808dc30a3a38c422c82ff090d03e66e1802b18ba34040458de5022636240158c5d0242331c0098c91004201ec02886391c9a18ec338820d1c6206dc0c180f900aa119c75a8e751a7238447138c9d1c0e110c1838499123205341148ca0841b00ac62e8cc70026044c6c4808b1bca0484648802100f6014431c8e4d06de137c6e1408b8056317466381131b123244010820d1c62049422c8dc31c4e0c041ab86391e0a393438d836f0306022c2438501036d022e2158433085e35940458e388823113c15d420d822636240158c5d0822359408e80131922008410680571b86055c36d420d841a055c6e1420d9b86083436dc6db1c4d083602a851d0c7639d4713802b18ba004c39e842b08860832208c055088a05446688dc2841b327470341139b860154239802b18ba2fcc0cb811302320444208851d1c6204b46f2820d04161d362558264882301540cb8473023204443a6841109fe0fc41458d4d0c111d3608c802b18ba1d34718812b01de35923a6c1190e7b1cd402a411380aa11cc64881131c6235f40a0851d008e010c7088cf719fe1cf431c8eb51c2200ac62e8c9100421d3478c4cff8056317416c82e119fe1262089c055192200ac62e81130e7a0bfc1768e1f19ab0cbc708473d80563174010873d1aca005402b473d8056317409b80ef089e3c3c703411380563174648802102261cf2339c4210822160a089c02b18ba18e475a8055032e11cc09e8113008e38441768f54811705240f480ec80ab0154718802b18ba022c1808e26832b19cc073408b9b8600ac62e808b004232440128d89003e0652045c0551c62022c6b284331a1a38dc22a8cd70056317402b86391e0a393438d84870a02370c66a8d891a0e1cf266ac0551c6200ac62e836f09bf060c0db408b9a1a335c0158c5d0116324401080570116324466a8dc28117137c70882a701aa01040088085198e343466b802b18ba2fcc198832d1e3a)) (q (ReplayFast.packedGroup 6 0x40162608e29200a13b41ae900d87e20e741a0500b846225da802ce2901163f0c1f890051a41402672182969fd7124c0d98feaa00b071c2eb81ef03d611347fece5b18d938e60f78e3903d518ae0f98c61070d1306135808b1f8638a4802861b098209e41f882970c161abc12c828b1c8e18ac0db826b03de155c7fe85de8c5709ac13c83f10c160a5c3568e410516299455b823100de367c06281b900c2027c061450d813e031a260c4c90c3640240db8d9f0a1a371425989bd04ee385c11d86ad12a2390403084c1013e01bc062450d85b214342158449056e10fc315500994ca09dc70b86ad0d1e283c0b5900780de0632802cf991c51400e12f8450a00301840b34fff83920dc27fecd9f096608c44ee4555839615527fdc275052d18ae68d8d9f1b4a370466c801d025218aa7fcc5e31fef3f443a54fd5839200423d6c82b045e1eb20f2c18903fe0312045ce291f86022c0f28fd51fe70d747b5c4eb1ed53f567ea8ff29feb36240f84ff386be3fca7f0c5a11fc13fce0608ff186560c8a7eac5251d0107967148fc301160d7427581e51ed70fc47c441e589d60d741f88f6b0bae0a347408eff06820b247f8853103223f540f24ff186ba1b747f7c30706593fb60d48fe303593f9e0e38c6c83cb398c0f28264873b175c74b83d708ea153c1ce85ac98db0a342eb85a10b3611467318c6d04c907960f381e5039611442144fdd84ee3f727f2c6af1c8e3e427f1c03f0c893f7613a8a308e7b072c13246ef80de0322209c0a901890b06209840f0b59026e05d83208117022c56e89eb09660b0430d8e81036e091456e8985013610fc6f642c18c36371412281ba813728fc56e89850372120c6e082c1092e3a4c23686591ae603dc54a408b844e0b64135809b095e186c12486af1c8e177c2f183dd048a06ec06080bd196e30b46748dbd002602747468e790dde1afc1e18f43071a16fc6d28da90116370204dc61b048a089c12486af1c8e09ac16c81bb1b8a3a0412080c1017a30b46748cb71b7a004c04d84b312a227744de848301ee370439e8d728137021c5328ab7135631c407b809b1ae6194c64f81111d6a36a4229802c9faf13e42144fc39c522a2c53a8fe71f8612bc7ee89cd1fae288c70b86af0d163b827ebca751fae1d2c31a824904763fb44b5849300c206cc0b24fd7895e29d41358fd69fbb29d4545861b095e09ac7408a2304ee385c35686af1c82391c63885df1fba2a0a7f0c59b08513f0e53a8a8b1c5209ac7e18fe114463f9470b4fe184d60d7c7f0896b047609247f186ae9fdb08ec1188a6f020625aa7e1cfc315153fae081806102c93f9e5458e291fce12bc53a822704d609243578e471faf31c47eb85de9fd309d43274fe795163f9c7e1ca890c363a044e681b71f853f9e53a822704d609247f2c6af06be3f8e7238c711f9a2a0a7f0c4ed1fbf124c0d9853a9fbb155c1c1836500de2a1c7edc3e901913f6613c80c89faf155c7e48a829fab13cc2564e299c522a327e8c635052d38a65938ae10c2a38a47e886af1fa53f462578ae104d6391c63885df161e155c7e44e2995c238a47e986af1c8e3f427e9c26b1f893f461358c71161e3f3e1af8fcd856a0cb2719c0a907d2031a714cfcd1c522c945708a130966379c6e2823103762aec0a68c929c532c9450984b31bce38cc2e28e289f9b2c94570826b044e09243578e4718e22c3c7e485570bbe12cc5094fcb8992062a228c2b708a13f2615a83869f8f03a42144fc584f20a5a7e1c4b31b893f060f58fbf81ba05f27dec4e109ce10a27ddc2c707513ee627184e90851331e1428cc69a1b0a046864e9b8ba63a6a7c0c2df1f01083e172820e9eef11647bb4f5b804a3d6a7aec2eb1eb934c61428d309caf0f8472b4f6588da3d92708c28b1c213b3e1b68ece9dab017476a435786020d5a687c0251a1d327600d8c9c838b034c0e2462581a61892192c2a106491a5e15086969f570fac7d54c0f8502303a66cc01d19b1137e01984de9a6f0f7469b408b88d6022a7a1c2f71e8503e600d80f89cab09ac72a4fb78c9e3ac26eecddd0b6616ec2dc8dda9f6b11240794fb382a6325a393c0470e4d3ec62ea85ef098a12f41eb836b08513ebe1438e411c7a3eb61f58fab018e162404f83a69a9f353c0bc4fab850e17d27d4c57903dd3e9e0818eda981f0f9c6074fa584d20a427d1c3eb1c8238f406381fd0be93e8623a839d05ad3e7e1f183f89f3b07246654f9b87ca0edc054839907fe0f1c0c04f998c363a0274fce9f018d3e5e11782489f2b01a40644f9387f23a642fa4e57875e395a665c1a9199606b27c8c26b18e13e3e75a86529f1b00fc76c4f899f120d1a7c5c63701913e2603c804106813e1e257853c9f0b0a3427686069f0700e409f80629f03005c218845700ae18ec31c8e751d6a0ac41d98f629eff044c1f684431d1e0eaa107c033041d3df60ef89669ef70d641a14f69807a02e23a1c0330e853b260068ec89e0f3c1c33a474388ca1d0a666c43d19993ade2188eb69d073a0c2f14705887e3da2201c469080510ee3828348832b10ec0ef819489331114299814d0931319601386bb1d6a31927bcc3eb01913dde2168125090d3dce721829499b7011c66d4f6f8d1a1aca32dc2eb0cb53db61c684009ed70a9c1a04f698a4a125a7b3c4ef035132461f58c909d0b) (ReplayFast.packedGroup 6 0x17ec7dd4d919fba01bc71380c900fe0f7c1a58e5b1f12132430084f709e206347318f2d02d63ec4503405583a632bc78c8a65137a0fc47df80551b2204640348f8e9f7f12bc2f38fbe9b2329942f785570af229548268d91064e0d646c68a4b06ee12042e7504d9b2e0d2c2848343065a3d146ca4f8f990201fc03c8041007e0d446c787431ad1015653289610906365424e8c9706b207cc02a8f889e3301bc7138c81018a01fc03e80790082021c01180131b1e02541738f8f1e31411604f80490185044682583550c3606dc82282450221412e1aa904d20963b3a828c06f190d412e7ee860f157629a450982312095413e163831aa09709a40b58fa520961ab2826ca67157208c47ee82490d5a2844134816b20973904037904983ca0f340644fed9a423fb423b81a8a08f3e64593502da05a28c2822d02d1571410e10285c8898315e47e44111964626b42608483022211b46e044c1957213046b944cd84622ada0b8c171099a0632818c5d70baa2c9a805cb2714ce384413b8b19052e1ab47208e269f5b183c7404f879d022c9a767c4c31ced13064d680f714cd0d562608355044e09ac13d82950d5e391c3568e3d1c8209046928cf71f222abc55383ed06ca3eb271dc0691dfd32ee3778a30985f1ab4435ce3d1a4913062ee81d309820d54122886b0c3606ec608c49d1b8203046168dbd06022bec241899090d717740e984c106aa0904122822704921acc3268c2f09de32ec57f8abb0c2a26bc435804f00d23bfc05e80c107da30440548b1a9977090481e4c2f86aa09142ee81d3098206d4060835b1ed62bfc30a89af009e30b2455c07f06963e22453c06f12c121ae027807c86ab09ac71d8355038e0a240f781eb0aae1134435827b052e03bc35686af020638f4723821d0bc216241e285f486ab0d54135886b04f60a5c35686af1c7a1a2c72388a720624102453c26b04f60a5c3568e3d1c82229c4558ab7181e3eac7bc8e07162e162403484c91da63b3c008486b8bba0d5471d826b04f20a5c357868b1c8e3e64592903114251eb605c80c286ab38ec7c385f106aa071c14481ef03d6113407781b302063e9c10e853f816a3a2c05d8f4c86ab38ec1aa81b309de3e1c13d85f104d6177430a853f052e1abc3458e47205e12bc29ec35b0a7914fe13d826b13ba4104118870a86ab0d5471d84ef06b638e404c825904be10743d68f371fda14ac277835b0132375c152800d054e21ac6e58063185d0d5671d84ef1f0e17c42ee835d06aa06cc24986150a7d026671c80db01311b66163834486ab09ac7c3827b052e1abc723835d05b217c428085dd03a618548058cbb1bae0d5436c8e8d1f220012820cd2513b940fe7a983a89ffb02cc16783a89f0f38ec7c381c703de07ac06a844d09de3ff445b80ef1f4e3bf405690169ffb175c1f88ffd1a413e1e71d85dd04f209ac81e88b3116e0a5c3578e4709de0d6c04c81b31f3a07bc2ab85df0c2a3e1a7cec259013b097c7ce40999c72096412f81c9202e0d147a981b0800b02740028098a07b13b41ad900ca07713bc1ad853ea0533bb47d546db9f561b6c06350258d5e0a5a7e1c0db1fa938ee13585dd204a38ec30b81b71b3e3f0c5348a65137a09ec25982970d5a1abc7238fa30bbe28c42ab8d2c9f87409413b8e170d5a3904377827704d61744509902902d63f0a71dd0251c76071c135902904f60a5c35686af1c8238f4723903903de155c1f58e071f563de42f085df018e13242c4806907ba12bc04f8eff06b6295411083ed068a0cb415a8726a07309ac81bc27b052e1ab472086eea05309ac5348a131c2e05ac357868b20510796720868f03ca19e271dcfdd204a09ac14b86ad1c8238f471d8a691462303c81aca5d1c0e3de4264806920670fb477f4e3ba04a01bc7ee826b052e1ab47208f7904d60a5c3568e410ba22aec71d8a128ddf0fac37746b79f461ada815c04f025d409681281c70516175c1358279052e1ab43578e410d16391c0f7826503d6155c0b480dd0bc20f140bc80c900de26f2812cfdd204e09ac14b86af0d16391c812902b00de26f4818c4b3205f177c2ab8fbf9f7e07ca812cfdd204e09ac14b86b30c9a1abc72385dd03a617c42609025205e12cc2f183c51c8940be4fb835100fd40967ee826b052e1ab472085d114ca2adc5078e3b818a05ac8128e3aa05b08c46cf502b80de2992813c4eb204d40a60f580dd02f1409e1f890269cc33984334502786b63e22812c1ff0cf1401e1488e43018d3fce027848502693f0e0de8678830b09540c282069c5313047e18ff31c52022c80389eb15ba12cc8128f99147d40960e38e1115aa05ac80e90238cca389a810c2830191401e54a8f99147e09f4803501f84fa01bc0628189040a07e46ce500793d62b742598a3f02d64074348901b0992401a80ec2710d1605fa80dc3f106b23e2280bc0770021360608b8061018533c66c08cf103f2375a7f9c4c101163f0c7148ff3202e3fac80cc1c71c71405e0e38e1115aa0a2c4f5884b109e28fc0b5806f05060fa406486690d26062407a821b200b02c43784ff39c520d74275900d1fe53f6e332868b04ae05e40de80dd03d5389e03782831fb5347e7138d1e898338a426090051fe54056118901380de28c2805c23b2015404615a8f389c7709dc70b816b1c761ab2807c57d03dd)))) (q (q (q (ReplayFast.packedGroup 6 0xca47c44649807e1922830c1eb089a07ba324d06115ba28fc8168081850601bc4f58adf096605ac2f881d31c52407456186490cca0d44062904501014186813902da0c23f6c01f8a3f1d9e40b2830c03f15c141361ad834709c241327edc03f15be28fc4f58ae10ba209c40b582851fb61bba7e3c1ef03e6072c7e3473380de1ccc37745e5878a179282fc06f1921417626185ee8d3b09ec14b418584fa38f434e81850cf1416e0b58178a0b300fc51f5057807e27aa82ac4750b510e662c98363076602a41cc4d6d838e3842311c62300ad04a60948d6ca09b0d6c1a384e7085212ec225832c9e330f541c04e9f88ce3c6268ac59306c634061f48e9e99f713c48264c13982634546808c289827304c092812b19f5414e1f58d0c9a7f02c469f4c1f985a35cc08e8d1a9827304c08f8c1e88e711cc27f505187e2182c30484f11fc1413627b8f2ca09711b424b4fdd87d60a1c0e3821d1fba40a62c4809f2051411e2648e06a06b163c648502d99762b72812c2c9068940562568428a01702ec1d4500586c63a7a74ac3ef0c363a527efc4fd03613e1e0278f869fbb071c10d4f8f817605727c3ce2915853d9639a84971e3311a43064c7f9902319c0fc8c7e9e170b1c783450d8a1a3092783c3ed0681181e24b873508d2181a776c4690b513b661b883d6981f0fa41438c0f01523bb265dc283197539461428cf69c7f35e461281271a1138ee01f8ade9c6f16242fc4ded8b22324403484ef035936d60d681a708e6364601c86449ab336dc6d985031b69350e0b3815f19a300e476c4cbb89a61bbc71f8e0692a33e44585482b87da0a2c2d180548f571d3c1d2410f9c6e327c08780430751143660e811f18b5093613585e0826b168c306405589d6183201fc055007e09ec2f881d3049a04d41138245048202f406082490d5a1abc3588e411c7a1a2c317904104d214342ab81e90ae220ac30c81bb1cee33a468d8cb7185a12bc01180cd0032021c0bf809502da194c30e87ab10523344454450d8be217ac2f78619095e14ac28a8d8902fe07c40b48259035a01a47bc4135849a00fc13d850d052e09a43e487cd049204d40e3823b12a231f68028fa6987b06c409b81ac8a1b1ab4720824d00aa00fc13d85f1187a15dc63e81c703d603bc1f5850d1f4d31f602a803f0be2093461e85710d5e1a2c3568e3d1c8209ec82082691056186473b84af02fa05fc06e816903d609641f58f791c0e031c03484c9013e06c40d681bb027e030a415c6ad1c7a390413d8f791f56381c03484c91c7a33dc2c8882b104e2abc78482d11e6604ca61ec5eb180f17bc2618618849b00fc13d824d044e0904603473389a63562126c055007e09ec2f8824d0d5a1abc63e8e410d16186461e8e770e6612bc0e38fc0849b09ec14b8135049a09a44de8c3d00de324433485890b1e1a4c5038c11831202d46084c7d807e09ec35686af1c8238f43458c3d19ee1ccc13481c703d603740bc816b20691cce01f827b0e6530f637789bc982303d411046f5810e1bd2603c73310d71ab412447339c8221ac65d45f38b123eaa1aac4c91c7506160c285f280ab00fc1aa8a1104d209ec2f88615052e1ab471e8055048213366928ab880ab09ec13482970d5a38f467b8b190d5e1a2c6928ab9038e02d40f580dd02f205a40b58a6705123e9c13289ad04762eb201fc355206200fc0e3824103de07ac22680d500aa0a242668fa901de040c7d3821d013e02c405a80ad0b1200444408e5b112a0ecc1b183df04f23a7a266c1c7051209040f581ef089a2c9c4588c6d043a040c80c40999dc209a4345902480ab0d5401f805504f2071c12081eb01ba40c404c8a69142609a40b582971ede05e204cc1c7048207bc7d4828b1c22099425583f11f121c4c1ac821b0e4e067c1a440558482071c5088269201500fe1aa803f00aa02642668e77095e1ccc45988b7157608c412486af0d16284c0be80dd180d303678380e6980f39dc2f58329097a0cac79687f1039207ac12281bb018230444eec2c906351fc627d8011202e350a399c4cd1d0200fa266c355007e015430c8279099a19343598134899b0fc427e900d06960e74785807e826b092414b823104d22772099c5ef02223cb204cc355007e411c02ac0551d9e3e1a02ac0550c1e2aec13c823104921ab47208098822305cc256409989de2aec45b88b309860d6c2f7832d0af20aec7ef8099017a079c08880691dfe0d141e882cb18f9044606280c901520f7c58d82c70681015681e8b26807f04441aa9031209601542f585771cee06dc09a8133047640546438079008200f401f8035065236a46748d73185a36c41738732826b29948168245018207a468d8c2d12c237b408e8f651ae504ce08883552062412c02a8e77036e17ac2bb8571097a0cac0ba8d9f048a03040f3905104ca01e40208ec9051e0fc427b86051d260c7c60840558c323f740db8055099a40541188a3113ba09a40b582970d5a1abc359868f0d1619340c68d470a0a01fa02acfdd04921ab435786b30d623904347868b0c9a1a14318862f00aa091405e80c11b222584532848314621fc478c806d00d604cc78a850f1496132480d413380d20fc41a5807b06a23e241a181350266309c6038c29181a17ec7a28019040a394461e4f1987e2032403f83e906960d4452e8f891496) (ReplayFast.packedGroup 6 0x407628185c8a03700fc8028a8c9fcf390471e8c251c0e01a47f3442180d2108276bced702bd403611b8ae0a00b09ec1f58e45052e01a43568e411c7a031c7d58e071fff027c2c484c91ccd3f9e26481b08e6715242d44135851604d22b3c2830e6515762ae856708193f76235842899ab0ecc66a4fd783aa05e27e0ce4318b93efe0818e669cff00cc73f84de9f471ab47d24f87839a3e9a0d1c1a309553a162238e849ef311140764f4781d6346a73ec4b31abd397605a8e3387da3c5a29ec4ef0a7931f61b28589074d317613f8e328ccf02a41f482090cce031a3d5c2911cba0782117c4410afd08ae1158a6f046a2a52115c22b045e29d2325c06f14cd0e7627e839c8a7f13cc7eb42338b223172033c26902fd00fe033803f109e08cc122853f152a0a2432581030f5514fe01f853f18fa08cc122804b1096213c0338e7d03de07cc12c825f0396072480b80e909f63e7409b81b09cfb09fc425884f0af215c42bb85e70c322b3427d81331a42167c2c48ad501520fa41d990048a7f31f41198245007e213c02585dd00ce06cc73e853f15c23d1c54a4c7d8466091401f884b109e012c0338e770bd615c42bb8f79152a071c63e4f799096213c0338e8109f62b842c88c0f19222b5403483ed06520d1a119c04b007e212c4278067130a3a541198f7903763e1c0608619051a348427e8fa30bde36240f8825f1fd93e8e0f485770bce3a4c099847718253e1e71c8f871b2e17ba7c3c1cb04be09642bb861909f63fb27bcc233007e012c74a8a950bba019c73e8ae11e8f16446078c9115aa3bce0348e2987da0292119c03f00963a5454a898500ce17ac2ab8e2904662b742418e8120a62b8274ac1c71c77090471c4e299d9e012a6f6c0350639365e6c481f29acb0fac14380c69a3f15e42f74ccb850e3e8a612c2871ef1304624482c906391eae7ee8ae08e8f13f4806418f808606c2052c4ef1dfd022e0918c248097019c0458289038e012c120803f109e212c83080a5043a3f747f38ae0814b071c1448691021a063c05284288e7b09d4148409d82ee177a045c04b00ce00fc4f58adf152a022c30d8add037612cc122809d1a4a3a04570409d807e27ac13887510d16391c817408b80ce40f401f8a9504fe019c5708d250b220fac2778755192219ac03480c701520d6c64d8ad4809b0fb43d5404b813a090404e81d3007e091405e80c115be2a544c2804b0c2a17c40458f871586309c1df848507722b346148ad506ca0fbc78b859f1de5012e4c28adf109a21246168f87009601342c88c9119d232dc03580a1000d1a3607a8633899201a40d5442189de06aa20cc421083216b230bc2b50701027601f809c8bcb18545cc409d813a019c42781c71c7214fe14481c7020608747d381ef0c9614fa04ec09d1c7505ee30b8d9e813b05ec6088d1f00ce00fc4f58a950bca07cc06e863309fa213c04e463395ba12cc1388ae10c661cf22f2c03f13d62b742598271152a097c03381d30aae17942f88e2915860d4427e8a9504fe3a540d68ad500d202a473080c48bcb2b842ef86330e7d07de22384c682f7019c68f86910ba2304401f81ef13d62a5456e855720c207ac138827f0966131c06e8b911b2e09940b4901d02f63594332868d03ee1d1c2f280c69823304468f803f199637b204ec0db0139332e033825f109e072406d84ed19953be623b85ac9bdb00fc5708a951822097c68f8ded00cd304671d8c11207a019a608c06709de07bc2ab80671a3e32ac348803f13d6213c54a8ae120c209c4319873f18e2177c56684af0ae6304471c4db78e1617da68fc06704b2096c139828d007e27ac56f8a9515c207ac06e8d1f15ba185c2598d9f1f461cf268fc03f15be27ac138906103de155c5708a951096213c0338d250ea2391c63885df159a12bc27785731c7212b46084cab81b2035c0d443cba02e0f2a608c42909160d6c29d473d8d1205f234ac449098d027604e81ee820f041c0d546918bb63d1a325c1c7020608748308c6c89f713d427d84288c6738f482385d304fe390471e8f7901ee01a433c816903590f2e0d5810b00210e761ce834881ef0a041f58fab0402031a052c5d90e79020606e8ef880cf02040e9803f048a090451f89eb1092213454a8985036a05ac13e80f700de062434886950cd618cc37780c5019201f403f8ae1014a02841e5804d0696347c0338007195519263618b168c8f1ba41ca460186da0f5a040d05901021924608860f036e415c0b585d5007e2b7403782830c962b3430081c705163844833826515aa191c34483b31b6e3f02325c03f0baa15e42f78fbf0d12390471386c315a9180601f8a951822416404086490c1e06dc82b816b15ba01bc1f8884b109e175456683d70c02192c67d84f703de3ec40e58ffe8c970fc48318f890c1a17bc80d834b0b12155c561807f09020efc325862f0b8d18061f8806f0c0217fc7c4834b00fe191c720868f203d304682c905702d63042834c269052d3046141803f15c201bc3778c910cd216242c8858f0d262a546088ad49b6f12ac6db807ea0cf390434780c50312027c7edc0f5043536de2828db69f9703d47e54081a0ce41647ed803f01022b72833d0271fb5419606a80db03d940b61f68f888db70fac1438e411c7a1b6a324c6490bd639dc816803f109e212c1f88cfb20c7)) (q (ReplayFast.packedGroup 6 0x1a303c44d0afd17962a4857f081e19da0bfc17f161a2a2a0bfc56502fd177e2c08edd1e71163611b858b80de28fa0cfc19f042d159e03787f28ac3132c7b44559839a1d32285c22b12ee25ac1148984899b04646b9850b1b3e030460f8c2d099a04946e0450b8232046c0918d1b099a3702267c0c11825133622286068997002403c44219d9201e21a8c06f14450a1606f8d0a82bf057c0ae80610929073e1238d9e830b15440e8417b84fe199a0b7c0df130903ee0568f86800f001c07d89af15c209e40b7803f151a08d413382910d5e1a6c3458a130bd639dc2ab84af1aa905be07d8007007e06ec54689af1426037c5928e7d164d04f614286ee81f7001c01f816f04f606ec07d8a89139a2e6483486ad1c7a05ec54585eb1cee04f467b8a8682f709ec01f89cd20d21abc72386ad1c7a09a45cc84b30bc60f141ee8d3d15061b0c2c78a8681f7001c0b781bb04f600fc1338b99052e1ab471e81850bd639dc07d8d1b039e037c67b817a839f33dc09e89a2830b099c13d82970d5e391c3568e3d03762e6401f81cf030a284467b8c71140e1b0c4ff41e39356037c507418583c606144d641e39c8e12cc6af85df03be32da0e7c1bb007e26ac507818581be3d1a0b7c03f02de29d20bfc563150505ee503813d888e04f20b7c007007e26140dd8add13d6037c6af84af096639dc56f40fb995235742f440078232073c01f8007151a403459282490d5e391c3568e4104ce284c0b79031164e17ac73b844701f62aec62e8b1b027b0fb43618c7481f704640e7803f000e2a348068b2504ce09243578e47142605bc5938e77095e04f40c186b30c621a2c0fa8243020635e428580fb0cf639d4257817d06560ca46e58dd706a233620b7c4b303c504f60038a130232073c01f8a8d201a0924357826714d206dc0b582831b3e2e5c12b81bf04862aea003c119039e001c01f9071027a040c01f907102de2734134901a82df00fc8388267200904f601f813d046e159a09ec237151102061338f3d0101038e1338c2f205d001e09e8e77095e17ac2ab8185007e092435686af1c7a1a2c0bd84cb1b3e090c06080bd208232dc6168ce904d210840438013004605fc06880e302de203c00340e384921ab471e904101c6159a265c17b030a09243568e3d1c8204f413d803f036e05bc1f58c251c0e3eac0638069099216242c8809f1f7e29ba0b7c2490d5a38f473b84af0bd6155c265904101c70924357868b04ce108434d86ad1c7a390413d8d4f1a8205fc06680e101c605bc692882907d630947038fab018e01b4267858b0de9132e1338103200910860b6817e82f7061412486ad1c7a05ec6cf8fab0486164455b417b84921ab471e8e4104f606dc1f58c251c0e3eac0638069099216242c8809f1f7e2ada09ec185007e3ba412486ad0d5e38f4723813d0bca05ec2108243208213346de84b30bbe178c1e285b51a79108612486af1c8e1ab471e827b1646254467b8648827b061412486af1c8e1ab471e803f1dd209ec0db8183109204f4346880f151627342598cf71f22177c2f18a87150615642b083c50d86302c69e85f71706163426584208d1b061442482490d5a38f413d868d208231cc266468d830a1a340db4c7389663952424c1b704921abc72386ad1c7a00fc5448b230d7a0f14605868d156d142e22c845f0a151d0635690688a0f0fb47d7413d832e04f40a08deb1bc6141c2818dd70652379a354c26704d2273234fc25f1fcd1a36081803f1dd24012210c0cf18e603ea103c267052d078613585e2830b00fc0e78421030a06cc01f81851d9e2a54570907114ea06fc1408adf04de159410385e11d620f1460586a90ea21a6c0f0817713d5081e2c882811c8e081a0c2ca3f1d9e2a545709071050229d456f826f0aca061439f85e1078a1aa40b589ea830b09bc0c245f988ea1d02210c1cf048617e4144810303662b842109029184a097c33581a90eaa411a2fcca3f05062b84377866b0eaa381c2649066840f0fac3a886650d3e17e4612868d040d1a8613f8287157508260b5826d04ad078e2b285de839f34a42f58e77088e2b8456e8cbb050e0fac4268849007e29d42ab89eb04da073c54a9071037e16446868c0f0d5232447d5907915aa05b403687510ea62b0c34d86a100c20b1c0f181e10412081c00c80a10e86188c62341cf997628fc425884f0486040c144902904be073c0e684fb202e06c27ffc0690689159e01f89cd0ace288a694cae115ba2b7c01f8a7504de27ac2598fff152a15946948d249fff2b7c56e89eb096632ec51f828707d600fc53a826f020615942ef873f1c8238f461280c71f56381c0348ffea0530a24081828707d63e9c814821c8acf05ac2b34f3d81ea1cf60df82750e7a3cf41034e439c861cf23d5c44b0b05020611b82970d6218bc3d580810b9141e62408adca0ef002c03c4fdb85160fc483a84f10c19095612a81bd1fb60622586c569161941d61f884291fc213dc30650738aa60db40e85071a0e229d41188a6ea0e308dc1168a94a0df073c10e506d837e07826dbc27b1b6d41ae133902ea0cf39441ad902d15a906160df8184a0c70b1c1904f1d8baa0d9478e83a48f5706fc11487aaa0b316241d4505781aa035c0af505388b203fa0c2c5d30b220612817c27b046e0a5280fc6ad1c7a33da73fc29f1cfd) (ReplayFast.packedGroup 6 0x31ec1c185790c2900060008d450266067c27084e70a3e145467e8321058e0ce419f400186b600046a281330676067c010834518f6030c68886150a560a9c25f84b90bce365c832855502ca021623c8428804300040998cfc8003351419d835d0266067c280832306560c8416382cb0186027c7af902503a618542ee85ef0aee15c443b85a71c7207ac08c8d291d223cb405684a1000236a46318eef07fe390435685bd0491000619082cb05b232246188c5500420004042863b1986330438f842d096d32266468c890b76323a62acc3100f63742618cc3118a216ec62a4d4582660cec6a285190a5e0d1406180451dfe0fb438a4d458a320cec297834508d60a9c2928133091e124c71c887781b621da67ecf1f065a10440f94c6b99360b5a43bc25f03964052099c1330676067c30a8d1f0af214a428a8c7b070504ce09984ef0a2a067c30a84ab1a8904ce19d819f1d6214ac29885350b5e18540998f1f0bdd04ce1a29025058e17bc2b8857703ce07a41538245048233f40da813308a221dc1398c1918d60f643d14eb186763ac41ad83449d633ac40cf84c30c293ac61ad8eb10a7611ac0cf86150bde09147814eb186ba3fbc29d4ea99b76370661c8dc118a1341e68386fc9cfb0f8c69e4d4387c609ec1348ea4867f0cfc0078d429cab0f8c13d8ea49a831a341fe433f9a82185219dc33b067e138427384ef0a2a067c30a90771a8335041548d809bd714a46f3cd1f0c290cee19d819f1baa185264fc1cb193d375e17c8df89bab130c68f4d4584820a3c6a24dbb9b7637f41708e0c9b9736ec61c8dc185be310a6ddc2ed05f237ca444c3db07b2222234ec26b0d39158604f83a886770cec0cf8560994b0db46524d5584ee41a22b0c61506b615826a2c5d504ca079c2f74561a0ba130c78f41ed888211140f6433b8ac2124c1ae833b064133ce1ed83d915a10cee2b0833b008206cc03c46f98b2633ca19dc56109260d74190819f06ba1584249853b06760b1c30a85e71aaa09140f7456186ba351419084890a4a14c41ae8d45033e325c16c86150bde15c479b8f0b1d2a1be40618e390ac2036c7ce46f9844e02f47f186f890ef0edc1de88768df3169c03486f918c609243568e41184a36a61db83bd16111be66898d6b1b4e309c6dd8ce3023a1be26c0cf2d0bdd357e1f18f929a8b351429582c705920cec153819f1abe350c00781330369357e0cf86149abb344c6b5811d184d35560e4826103963b626a2c35d1a8a3fc429d4d458a4a3dc41964d438c2a350475d85ee9a8316bc1eb4117822e0e8a694c0d501ae058a642c0d5190934361e08ac095ef0f0457b4c6b98321e94635879c9a0b071c145821a994b07246524cd98af607b264fc5731a89132e31f837a866f132c19b4c8581ae0572641c28b0b3641ba635c0a90301319e64f816083030f940c080c69847175c0e38ea89833319c60c811f0256308a60ccc19024a3412633cd5318a204746c1431d80c20c72631c3b7077a2b2a617c44903e53016134826b0fa92e5e62e8a2a965b0f6c1264b25864e0e02591ce631faa0992586c6ab07f52afe1de83c1124d2a2e1db83bd12592a0e11d8248935b09ac7fb824c92ef00f401a80c292a312142e7408580260b647858053017218ec0428dd492973e44135864e914f0f9413c8f8a90d70a0c7ac419f833e40f481348499ad607e4671474d84f241a2385c3c1077a2afa37ac9e11f222762378c3e51d491bbe59686788d1b1c2433bc6350491199e1de88e28cc70f941fd464b876e233a324c2790192182e720886a833f13ac1f885d70516183472d819f0c070fc42758efe833f071c731819f0482086c01e86f08bcb0f9413c86628bbf07bc2a49061201d163635583fc8b1709a413588ea8acf0edc1e0898e8a170f841ca44cd936e09c452144cb931209c44a5435184d6254a19bc98118e22622115c34707ae0d9c27d420b84f61c2c67b41cf884a10542c1404b9d4e17aa003c03f0096001c105828b0a160a340e7420b84160d44115800700960cda1a8c20b000e175c0258e8107e206e430484cd0422067c6cf8c8704720d42105c04b000e26144b5820b12ee08a419bce81039f06e40e7420b92d626141338cd313460fa474088a71c8906962da8dc6834702c40858220830b099410581a6812f0ca46d8404b807e19242c6804b0bd639dc223800707e2175c72d8e81012e181427884f7030a321c2b3854b085106162a58420812f41c42238557023216242a4858306e63ed40c280bd0182068c04b901306a2162c13c8080812f318c6338c6b190a301404380190046025c746863b00ae0bdc1958c8283473e3478e8f3102c106166a18469092a36040af404b8c92163408c81850096001c1f886051b923a048388d9f0346321c325901306a2164c2b28dc70b0202f478b806f14b9068e0d28337067a35cc6d88da90bca1be405e8ce8830b19242c680071d020614643804b0c960d442b285df1b8d0616324858d000e0fc474081850c06012c2ef8dc702fe0e1c1938f88830b001c740858d09960fc42eb860b009606140d182648b1b001c1f8828b1d0219242eb8e5b0486367c3338c870ace16348288351038e4182333c649000e0fc4145860b0c1207d408c85d7066e0cf46d88da90bca35840cf8d728bcb0b8c6de45df8bbe1792324c1b71d02))) (q (q (ReplayFast.packedGroup 6 0xd5e2e28b3682cb113c152814f080a176c1e980d502ca2cd42fc85bb167d05960a7847d02ca0d5c22c8bc70d2a14ac5e7445986ae10140a7847d02ca113c15285db07a603542fc84590d2a14ac7b444598b7600aa1abc40506ae0f4c22780d5054a176c2fc85bb1ebe2f8a1abc40508b22ddc59d871b1e0a2f0c1ab8b4a9677196c7bb44599e7a140434a8459178e140c5e4846f0b762f3222ccf3d089e0a942ed83d301aa17e423885bb17f2140c0154405829e2cc45b9840517363cf422c8b9d08d611c40b28ba3174e2cec79e846b17462d7c38d8f0517420d5c5a44b5f9e7a11ac5d18b5f16f911665b0845917452d862028b9b1e7a053c5988b73004a11f4176816516c23c945becf77174a1a542958bac96c3140434a8ba50a062e9c2378f47175510162028b9d08b22e8c0a78b31023235145d04459829a2e1a202c5db0bb203541538405174611147ee440596e6016c0a78b31080a2eac23182a702320be422c8471174e3c447398b3b8a02140c34a8ba488b3176c2ec80d5085203a45be44058bb2175c1d084750b4d016e0a7811904ba098410d805b029a10145988b7317462d84012845917022eac5d98f0d17363c3c2ec85d71ce6140434a872f16762e92788c0251e1f1c6c7828b2a9e1b053c598811907a6035415285db089e17e45ce8b4900263db45d04bb385f20bb45cd8b9d08ea3cf25c0c14f080a2cc45b9802516c2016c0a68ba302323c3433f8f0516be3d3c5a44b7d8bb217542d9860717512d7e1808ba09677140c5d3440580b6101459d8b5e96d717542eb8bed0a6a184a5afc14d16bb16f45ed4b3b8b76101234ac5db0baa1a5255ac4711e7a2eca517c2e9166d11ee1978b3a880b016c0a6826104ba086c0a781190bb2175c202847b20aa2cfa23dc2a70bb60f4c06a847b16f62d745c0802308ea17e479e844d16ea2dfc5958b79156a18ea23dc02508f611d45f58b6b09ae19fc7828a2f06022f8a595c2f91e1d11ee01282a70bb617642eb80d51e7a10a4226847b16be2cac2d84b5f8b822ff2595c5d907a6175c1ea85a9074d11ee23d8bb717d2005c02b863b17b62ad673a8f4288f711ec5db851b85ee2f6a23dc30105f22ed2202c05b029a098412e821b029e046423d8f3d1f1a146c2ec85d7080a16a459f44059656101455a4b2b8bb2175c2d48b6a880b07e4595840509ae2f12595c5d90bae19f433f8ef11e0a3c4402b8389002e16c45de4ab58bb2175c2d48b8088f7053c28d805b029a0464229847b16f62cac5ae8b7705da2d7c55a863896bf0bb402b8013168d2ad675a802d16f111ee0a7851b00b6053408c847b08de2fac59f8b6b179a0bb426b867f1e0a28be02b801316b111ee02d814d04c2097410d847b07a60f541d285d70b55196e1808bc2858b2f6c1768b3680b7098412e821b029e04641e983d501aa05942228f871f26114c245846708d60eb402d8b3f17562e045b58bcd0cb62f8a02dc51b04ba098410d8b871716098c12e81a90bae016c5ae8b7d03fa0e4c5178ab509a62ac202dc05b0cfe1b341628b5e945f28bc2c78a369f372efc1708b409f270354130825d0436053c0b284451f0e176c2ec8f3d1f2610a2412c8350b1e20927c9c2a704c2097410d81191f362cc45b98b6117422e747c98b9a9f370f4c1ea82a7075a3e6c5ae8b7716f22e041c581fd10493e6e1538f8d07a60f541d68f9b16d62d942a08b629f370a9c2eb81f9106a20942c78b3f179a2ef45f18f93802e3db27c6cf8d166e2f0c1708bb49f1b3e3459982eb17613e3616e82f716693e1e2ed85d907a6175c23485b11e9610a27c0cba105d22e727b4cbad0b76300a5d9c32f17653d7e2dc85c517553d767ae82df05d22ed27aecbc305ea2ec27a3c5bb0b722e820a7c14f0296054c5c78b870b8a2e3279ec5db0bb20354152844f08513c8622b845916ed3b165e28bb705c22ce2217c431085e2eea162c03107260b1271fc27b07b63c82705c3bd07b23e7a6fbc35300de37da378c2790de1381613884b3198137de1f283db1f15195e00b8437056118a60438019012a194c3148e4d0cea195c0734c4783d232a261fcc3f1bee311a627cc4f1c0a383c1738e189c0b0bac17e8e0a989f315c62782e3188d307671f8121023630726fbcdf705ee383a61fcc3f18ae0b847024c3f85ba0bac61f4d73823635ca734c4651d892a2613d83e71cd21a720f1c1e315113cde1f283fb1d323eaa798c26709663eda790c26b1f3e357c37f87091c8e18d412685b705293c760e3824103dd3c4e0e584fb1f39348e13584b31a4641a2777c3c11d053aee1e083fc8b1b163435a4eb181be000a748c48b0a753a0e1fe8ea1205d082e1338237041537ae25e84ac9bcf1a346504de5898a15d42f74dd1850e33da6cbc3e1076e0fe2635cc6b06890e661f483989a9f090c7f54d45804e3e0227ac0151eb9104e13f841281f7090c07d411189ea0442694c26d1a9d341e1f58f1299fb09b46f24215853a0852661c5931f3533061ed8e82991f0a247904c8987c6341c1fc4351a0d20d42178cc3905e2314262ac2710bc130c61da83bb10f521de4f88f2913a921ae3058c248e3f01bc43544b787ca0a1c7c944a18e4e0d1219fc06f20410cee1f683a486730354010c0db03d500060cf80011bd60082099c3d106910086000819f0676008428a8de68043) (ReplayFast.packedGroup 6 0x17e45ca8f4702cb16e4202402d80562f0409c8bd3005a00ac5e0813917a60a9c2ed85d907a6175406a844d0bf2134c5eb85bb173d00b65ea85bf17a100ae09181b903ba059421883d506fe0774217802b057a00dc013844f08e6263418f85bf08ae2d5c35c86bb1d6a00b405f8b6888e70dd41bb8b56889f12340eec42f086200ac15e8037004e0f545db81b906fe2fa41ba898d063e11cc5d18be904c22d440f781dd12cd10be015842f086200dc0dc8be90b8616d45d1844f17d510be2178431057a17641e985d707aa16fc2dc81b9167a2ff4092871116fd146e22684d383d23c642c2442f885e06e622681b8885f10c401583d506fe10bc5db8be908e6170c5d1447386ea10e415e803707a617541ea8b51193a1afc73c80bf074a2d9c1c68f490aca2c1a217c431006e115c21784731776134c0168b69017e1236239848d0861134e01b86c71cea32745ab448d8b8a2ea2239c5bf0861065e291819688cb17642eb8477042216a2227cbb716a203e435d8eb5089e11dc69c8b7a889f17642eb85a70b520e241088e6916f510ee4ca898d0ada2592218cb59171a14d45f244058b66113a189c21d02423aca0cbc5db0bae065c23942ed817e2d02106cbe70a5a2e3a015c445005608340dc8b8d0b6a2e4a106c445037200ac01385db0bb20f4c2eb80d5172a11a42d485a70852125c7a5852f04262e345c985c31b3d00ae22280270a5a14cc24b8469037208345f88bdd0b6a00aa106c4450372083429680270a661cd424b846905da114c825829f09460c4c5dd8bb516ea2ef421a80cf057e150c68e43138a6617542eb83130c262f92189c4450a66009c24b8453080a0c4a208c1211d9510166328f42862717542eb861118010bb601b8bb917be2fbc5fc8437057e1b1c73a8c9d16a90b164cb899309a6256a106c20d088a0af401383d3062e053411ecc770691083622280271676083459e849708d22cdc2da8b3e841b11140dcc5d90baa15020a6c4670419048e0138d89065900de01b8027192d00de0918037029a2ce45e282eb0589048e01b814d02460bb432d4123945e2cd201bc14d004e00dc7bc831302463d745e24123829a009c01b83131ef2048c16f848c82473d745db4037880a00d41e9814d0686101401a83d3001a05342ed85d901aa06e401b8bc5088a147c2144037880a00dc0a68b6300722ddc01a8b45004e0f4c12e82610822089c09181f90436231c0378957069212042778978837310140e9825d006e00e401385d50bae09840dc82e90822089c10d8b7916ca07e409184d712f625f433e85bb050e1a8c7d5823d0eae09ac7e84411829a0b641ea8f5d1f02104407883828373101401a80370072007c0a680270a3610ec5bd8b670372060c218846503f2040433e8ef117b63ab45a841b98c0e148c0dc460787a60d2221dc405006a053416c83d3088a10ea28dc405006a0f4c0a6851b171e147e23383488a37101400685db0bb2035479e8429088a2edc246c2dd17b5101601382d900c5053616c8027029a328c202443181822e8a0a6c431027205340a78bb6886305341808bb5086216cc7a3844f82a22f82218c3d3054e03542ed844f0bf22f8a202c14d1666053e0138c60829b053417a82f905b22cdc0138ca2829b04e416c80270a36328c59c413981aa111434a405b8a3e2f3a013c027029a016c09c813702760354042844d171e2e1c2e08b92829b016c09b8b8a810b176c2ec82a70109009e02d8137029e2cbc02d813702762e3c02d80271e7a11dc0a685c50b762f8a0a6c05b027204dc5c34027880a016c09b84311726009c08c85d90baa1134595863b1cea15f41b9814c8863016c09b8b88880b016c09c84050b822e6a202c11900b604e46a28404880317642eb8400880b17045d0440188ee169a1d0c5d90bae41520b2cbbb0b7e2ed20a6c43105f23d820a4cbcb0b662f3202dc05b029205340a88165172505462ec85d502a105962df8b8c82a307a4303414d80b605440a48b8e80b705340b2840500b6176c2ec85d701aa100424682a7085211345f48b4d0742169a5a6c5b717d512360a6816508023cf45bd814f02322f14762848d106b17642eb85a70b520e240fa8b5288032d340b2814d16f604642eb848d08ea2f1420085ab03ea35841758bda88030e245ed840100262d42246c165029a10145ae8bea829b2d3420283d304ba09841ea80d5029a111434a8835091611a4246821d16be0e8c2eb8b4f16c22a9454e8b7d8b1e300a5b0c5d704622b242c88c0296bf0354222869517160bac5accbe5169f17542eb8610906b03542228695029a2d34202805b029e176c2ec8f3d085220d45d880171f1a04642ec85d716b22ddc5e68ecb0cfe3c147ad4835969e0b845af8b9504c2097410e81190bae20d42de8b78906b07ec41a858f16a52d7e2ec85d716b3169c05a85a896a735447344b4f823217642eb8b7508ca2d3c5de85a70b520e240fa8f8d1a923b947b14b4f96ea0464765867f0d9a0afc5da4b4d82ca053c59c814d165d2cee2978b408d2b176c2ec82a71fb914b6296869482cb059420285d90baa17142e08be1089a150678c857c88b3176c1e98bbd1762083e15385f882cb10140b28459041e17145bc420f85da009c79e8119064e3cbc1768013169e2d34195854116a62d64216846f041e2d5222cc405029e)) (q (ReplayFast.packedGroup 6 0x411c3aa866b0ea2391c19983db0bc609c43b0813d09de1eda1bac8250b22164c452415386ea054a199c149086e111419984c900c60ac41a5835910de21d41ed8e9b04f620e2222c5d7086e0ccc72d44378992018c0a6883904f210dc356883920d21f020a6c2a7054a053221bce3d1c82052403182a7054a0f940648e0700d20d0c1f8814d10e9105673080c8829b0c6c20e8415054e0a940a68318886308a41338e4318b910be1e38d0088230f6c13586f0801b0d2c006440587b60ec61358586801b0fc4153800d1d720d02197c28d065d0e36034834b114d0de67508294866b08c412443319f1e086a189c5eb0a5617ba0e7c5691cb1052619a814903a6073c19a83310c1e22dc4278149066a0ac413d8312839f17ac15981ce86af175c352433582921f3442781d31162105421282a5055209e483486af1c8e34dc440857f07090cc63c280070c360b841f882b0865f13b40d643179ca63d42189c3ed07e2225445b8267203e40ba170c619000d0b7e0df822d0b2605ea080c46302010b6e137864f1a6d0ace15282a907010ac62ea8e5a847b09ec6af420d86a60fea0dcc09f20b105562c4820c82a70ddc664413f854a3b1a091c381107d018e031813f07820efc091414b87e20f5a09fc06307120a9415483810479048e15288811e722252031c123054a018c09f814b03720564158414b80c6048c0a5815b028e056409f81191b2635ac0a9866f1c9a352405d884882a70a940318123029605646d081531a26056c6c98119199a32c20a5c329054a04fc0a582df1bfe0b8464582db00c6046409182d9055236847c18d7b07ae0ccc70085030946061c76086c109bd052e17082db065204fc031811902460b646468e211b6605540a58f831bb2354c6c182a51bfa007421b82a907ae0ccc711818709be19ec73a86710566039c26e837303a6073c71242e185b60cd472d42db854e0a947ae8bda827f048c03182a705b635fc09f8da685b70a9c16d8d3b00c6048c0608dcd1b4e056470680bb19de32fc26b8e4f1a650b6e15380630246052c6d34063801a0b640318122856336ac16d8da0837306e46fc82df1c2506e617282db1bf9048e09182a5054e06e40ee82e1054a0a9c0dc82b103b90b862978c3e83bb36ec175830105ee37d20dcc12303ba0c4c29781b905c10c4e15282a7187d0b9e1f783d683730a9c15281b902cb0b741748c3a8247048c0b242e1854e0a946e042b1882a107416c849483bb105420e82d903ba0a941538dcb092a31420eec415083a0b6415381dd05ba0bd424a8c44847b30c444a83b11101083615382a91931077615282d9082a107461c82a7186a0ba424a8c3a837330d40cbc2f51889059615382a502ca30e462182db1891059615382a502ca0b9c1798df282cb0a9c1528df905c23822091c123054e0a940b28c3505c630da0b2c2ef05ba3102091c2f70245054606880d304ad053e1418df6829b018424b41498f0a00fc4084139876e21ea091c2a7054a0bf41758df081ff0de415940f9862e0c2a078c4690929033e219848680b715e478e403784e212cc1ed85e2805b00b44d58481132100b6241848515f500ae00e82b0804f0e345b64025975a17145f64017829e005c1a58122802f00ac0168017004a009c5e2820d1671009e013844502722cd418b814d047a2f22012c017005a06e40158037004e00945d88bc5053a10dc222805b02ca2d2c5e580f90d76033c5e7852f092d033e229846708d211b45e48bcd16ee128c2a180cf0c3d016e0158359006e009c02d84991715016e5ce825d04c211a42368bcd06262dda012c025002e04e45b5802c804b04e45c780178056009400b8bb1156a2ee200bc025005a005c01580f100b62e742e28bc281e303fc02dc20d08f5005e012847d005a00ac01b804901e22f2400b814902ca2f2c1ea8bc3063e0dfc1ba805b15d905260158bc9009211f401b8027173a04b418f805b1325005e00b802b006e176c2eb85011716065c5bb8f2101fe2e742dd8bcd08de1c3c27f40ff805605945e585bf178503c6012802d01e205941978bf70b7e2f7a078c025005a0cbc5d385c517bd00960168025029203c422a81b90a06054407f8e7503ba06e4216802b006e0354198812d090e1c5c726835717761134042845908222dd21abc037002e3ada198cb9b17421ae45a441dd805a06e40a4802501e2054407f8e750b822e6c7a18ba081ff115428184a3085a00dc01387190e46121c7bb812d01fe2dca0a8c357166100960a480f108aa06e428184a3006e0cc438c87171cea3934390816502a200945998b3d01f22ca20a8c02701ff39ec66d402582ca39d401b80251a1e2dd45bf80f9168d00960dc8455094607740678125004a03fc0fa815082cb17642ea851a82a339d40dc842d006e05940a883a1177a2ff414e86570ab63dd2198c151037200dc0b283310b7e2f8c2328b791eee2cda198cb3d17fa3ddc2328b7e829303c40dc8503005600dc5d88b350662101473a87191eee2ddc23281510291101601b8027188e2f2c07c8b4a8663009c1308e3901d503c6015820d178603c42e28b9c81e300ac07885bf179508f6264802707a608f2106c027080907761988b42837300ac0dc8bc70a5a2e2a0dcc139041a07742968bdd0b7e06e45f84405861a328a0eec2a70bb60f4c06a8b910892) (ReplayFast.packedGroup 6 0x3ad400e8b83006639a4795838901ce300a00ec025010a2f3c0138bed003a2f945ad801716e200c45df843d05ba327435d8eb5017e2d041bb83d50702190c093814316da114c57440bf802e2dc408e82bf170611946014031801a02145e7802717da007408c80250886088c601846116b6005c5b885db0bb20f4c1ea8be507460e2c07c803110c61b2c2148ef108da2e0c08e8033168202fc5b682051df5007600e80f9810a2f3c1528be481cf17642eb84690b4d00760138bed004a175c0738389003a2e0c0a2840116fa265a00ec025004e2fb407c800d004e2fb40898bfb08ce039c1c48085179e005c5b885db0bb217542eb87a1132a265c7818429180210ac2218bbf003a19ec6a481f50b2e16c46014113804e2fb40428bcf0992044c5cc812b0e85044e0138bed01f20092073c02717da02145e780250226039c5fd845d00621b3c3408127170600cc07e8b9902ae04ae0c183d30bae0b142998340824f0f4c1ea8643074900c673482c3170600c43218b6c81cf0034089802717da02145e78025002e2dc42ed85d907a617541ea846701f21e844ca8f03085230042158443177e00743638e691706190c23283ac803b007473a8671005615b40734113804e2fb4012898f01f3055c5cc402797ca049c012801716e2009c08f812b1706050c5a04027810a2f3c5f282e9004a175c2328b83106a103c07c85ab03ea084c0138b5281f302145e7811317f62f941748457071203e47344113810a2f3c5f285d907a6175c1ea811317061c440938be48227044c093c5b91805044e00b8b71023e0ba4237883481f3005c5b885db0baa1b3438d80cf0a02140c2638bf4810b2f940428c0307a6097413083d5024e2efc07c8b6d074e0e3c3938b83044a081454e82f505ee2fb40898b4081f3049c5df802501f20bdc17640f9801a01140428c030b722fb438a846b0bb617640a080f90851050622085b51801049e042812708d605046014127810a300c09381418b722fb2093c00d010a300c01285db0bb20f4c1ea84431d9210a416b83a701f23d147b8835b02b62f6417e8b4081f3175c4388591016a2072042c0250bb2175c23a8d1116da02145f68465054e169c5c18389005e03e409382431ee1049e0fa8be5002e2dc45df843d042a2d6a07cc025010a2fb42328b8317ca005c5b88127023204747b88b4117322efc07c814c824f02145f68be508ea049c5a082f705fa2efc5ec835b0621049e012808517da2f9423a801716e209841ea815b1ee23c0c5df837f18022d6c0f881531ef90216012808501822d02042cd1116da00945f2801716e2005409580230602015c31c8e4d08ca0e845c181f520a500960428bad004a0a9c60185bd17c902160428025804a2f92042c1ed01ae05045e78085175a005c5b881551682049c00a8441088630045df84dd0cea3a1c7a18be4828300340f680d70bb6176410c8bed08da10a40ed81411731086615e81ed0bb20f4c12e85d704c20f5410c8711043d08660f682191ed107b60fa8bad002e2dc40aa8b41024e09741308b83043a086c6888bcf1a920aa433f41db975a005c5b881551682049c1308441088607b46008f9b03b62592154cf0509ea2f920aac15517310a9e2ec85d71dd90a9617182dd17b20c9c5df415582aa0a945f6815906150a961528bac82ab2eb40aa8bed054b17145f24155801a05545d6801716e2176c2ec85d504c20f540ac8f831706046c3d082a5180611a4214844103da110c600837f08750a9612e82610b120874759415597b205540ac8be505c62bd45e7415597da0bec5f2414d85de2f620a4c3531d4904e61688f088247037c0be406386561eac2f7400d82720524031812304f20f9400683fd0dfa39040648069089a018a09fc279030104e60a4813f056604e209fc14902460aa4153806307de0e9404f83ff1c821bf41f282a51e720ac4444800d07f5018e0a482a5029a0c7409f8063077a3ce4430413f863a055418c8c9100d204fa1c6c2671d050dd61208ca6863b0c6418e8c9100d20dd409f83b7029104fe18c814902460f9469e87550d5604fc15383fd06960d121bac3190292048c1f28d3d0eaa1aac0a6886707820ff41a7877e863b107421285a7029a048c18c8149027e0a9c1ba831d10ce0f043bf834f07fa1bf46838e4107fe309409e809f00d2113c7df87a704761a3218ec58f0631053618c813f054e05341ae834500d240d4153813f029a0d741a280691e160c7409183190f4e08ec435414d86b2053218cc31902460524159888d07b20e3445283af07be1c2431a874d0fb90e360a48123027e0a9c1f68f0b071a0d221abc58f1a79048e15282a906ae2174091828702920f6409f82a7077a3d646af80690b1e3c24423447386a63502231c3530b1911662c48e5687bf04fc15383f907fa0f7c1a5834088ab0d4c1fe41b99c8238f41ff81b91a79114e1c98c02889f0fb43f7444d827e0a9c1f883488893158c62a444587b63152199c50d023a04ac6c341298e760ccc08d812882730ef409c431d854e0a94249831c886f18b42f143339ad2047c6ca413f827e052218cc06310e904fe09f8333054a0c6419685150a2e36c218cc35b066504fe152834b065a0ccc28984af069604fc1ab82a7054a10dc3cb834f063221d221bc333208e1d5433584370f1e04f427787fc886f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9cc1a984fb09fe0a5c12481a5044e0ce227fc8591032303c4218c9b0652118227dc41f00161acc32680830092186473b832b06520c8c63544f788ce09cc2ea80d701aa006427b8289051a13ec26787a90f3e1e643d7879d0f660f941348149181e0f643d286c30f4513ee20f84170032125a27bc019083e105c06b80d509ea125c26744f58f521e7c3cc879b09e30f9426fc26907a513761339036899f133c094444f81ae036422744d980d201fa26bc35309ae0fb444c44d786960d1a269c37f00de398225ccd97108510de11f843689331ab47208e3d02bd11ee1358fe90bc10c5e1ed826b046e0c5c35e446f87b62cb420ece6f1b2d0e9e1f2845283f302a420e415f984a18cc703403182be091400c81f902be1d9420b842704861d9c2c1803105be1b0c3bd41f983f200640af822701ae035412280c102c209e41d385eb08ce1d742f784af0a4a186404c828d0ec5114e1de82dc874f069414a86af0eca1e043c58e471c6107ee1ed83f883f300643b641a584ce09a43dc419587c617da00cc15f048a00620b6c3db1359028600e86c28057175c361401982be05b411380d701b200643de87bb0f721f2413a83e504ce0a541e986ad0f6a390471e80c917e601a43ec828d034d00660af822703f204640b680bd0182035c06a816100560924358862f0d5a3904134847d034a07ec1d384530b6a0ef40508d19003232d2050c41f084e16b42d485ff1c92119c24c40198032077c0ca880101420ffa229c0d701aa11bc6718cb11a2635ac10281df10010e9e6b78ce5196636e461585c9040a0e3c1e084d883f716bc23e8227082e109c2ab857f0b0617242e784670b120f041db86c310c6124c30b837f1d9a18641e88e970fd5069620b8427104e203462e889107da06942ab858318fa17220d2c0d71c9221f42b48d6f20863392015c02b0bd6069472484991b8d069620f84270b5a36f40d28dc88057107c20b84270afe160c2338e7706e609cc2578fa50d5e3b3c195868b092a05f416c8c2d19d200ac6d241f982da105c21388031032212c16f884303f207ec2bf85831cee0cc61958f3883f739242f58ee7074e20ea0fcc16d1032200c16f88431096105c21385af0d86160c41d85691c9220ec1de8db882db090c0afc119083e105c06b80db01aa415c642815f0176018425c816d066208847d38465051616240f581f908a6002c03c828b04e641a43568e3d1f561ffc40b806f046e32020fcc75d0f261d941348fab053240ba0b6c0bb08fa035c0b687670eba1dc413a823104d21e041e08d7519d608140fd416d82da1efc3dd82310f920f041a78dcf0a5e377a0b6c0bb02da2074413847b04f20f042c6906882db09a420f80d70196109c06a8275046207e46578ce11f4a2e146858d69170e16b4043801903fe1ab433c816b02da39fc1cf8d8e8973321405d80d7083e105c06a815f084e036c269881909ae137414681eb0b52216425c880289bb035c06c8f6689af20643f0876d01ae002c03c806f18fd134e3b68c850176035c06d80d5066208847d3828b0b121f840378c9110b107ee0fd829488df1734237873883f733fc2e641f989a607e40fd8ce083f308140fc8d6889a736740fc8ce6898f035c06a8d1b1ae6367a25dc27109660d3466044b98b2208b46ce44a78bee14141fd44998932204c2b48884893315942b18806891b345c6b7811d185511ee40e834f104d11c61c787ea88df18d47a844678baa398a232c41f01ae109c06d821b04420a2c2d344518baa114473144618c3239da22ec5a31a41114e2c480d701b6384405a87d91db6417c3da4451851206da227c2890361113625c8e76887b055432c43118b3e0c4221dc4ed0c1910de0818e1c8857250c2c889108853059461a442587da0b1c7bd441d876634521efc5d107ba1a621e9c27920120cfa18cc1731bd50b2655b8a9704f2244c1648abd04d60f6c20889ad052e0d3c2ab86af15423f247238f9115510b264ef85d512262a5c13c8ab720d21ad435583190d860b245588aa107970ed41a783fc874f0ef471643a381d63ac21d0c3e105b90e2e2cf859901f10dfe1f2833e863b09ac7fc42e386b20ad41a3834305c60cb2164c359056a0cb425e85d51bca20b43648359056a0f5c1b3836901f200440f682c91f123dec2338dec86332aa44ef83d904d20ef42c3431187de18120fec4f709e203e20fcc1fd03f235c20fdcce703f63372185c0070f010bb602f801085d30b0474941138af23922019c46f1cee129c089402b887a00cc75e802a85c7129c23880f885bb0f641fc42d180021862006c00d1e250b160068d80858700347e142bf801a2c8a025c00d009508ae006822a8567003483a42b1801a3f6a154c00d07950a9e00684fa854b003429f425d801a33ea111c00d2099087e0068fc6843300347de4215801a4142109c00d202d07b600687f083b70034228415b801a400a0aac00d1fc1054e0068c6c829b00347d84145801a3ee20a1c00d1e65050600684ba825700347964127801a3b0a08dc00d1d4d044e00685ec81f300342144011801a0042073c611000d02fe01d830905ae1b0c1d5408587b60f8c21b4033802a3cfa018c5d90baa0f542bf858108960e02013c5811dba0e02012c11b0c5100762d7801716e202145e7802717da2d6c0188bbf087a2f9416e8c9d0d76) (ReplayFast.packedGroup 6 0x3f9c14481990ece326c607877a861701e420f8417084e036c25c8339117e0ce445680790672215413d87d520d21ab406b80d91fce01e4065833910aa09ec3ea90690d5a38f41f185f709920a240cc882f181e40cc44e40cb80f20ce418580cb0f1622e442a87d5180a0d4c1f28e450de21d3403483d90d5a1ad44428e411c7a1aac1ff83fd0a7e22fc26e8fab071e227229fc0d701b20a347ef40cb81961db42ad830b0846032c29f455b8196214229fc7bd10b20f8c28f450587ca147a211c079051a108a065c30b00f2060c20f8417084e036c06584b98bae0a340ed447186a61042065c26b07b609e4065879311760f940a440cb84d60a5c3568e3d07b60c744d6843501960f8c72a85f71cfa128c282845b0a861d64386430b86160ce430d44218bae1082211c5d71cc510861458e6280f3109c20b8423083e108419c81b700f214fc23888550f7a1f84141806f07b605ac1bf86691c821a4c37e818d09923bfc1f684b888e30ce403c853f180a11c429987f888e301e41ed8339180a06dc29f8427082e108c20f84210ab609e420885870c060a5c1a787ff0d5a1f947208e3d084a0ffc2388faa8ab70ce403c853f1c2e15063568e4106fd14fe21384170846107c210800b0f161db41ed841104f226b41a584c70aae1dd41c18e491f920f4416b834280f31e040db8427082e108c20f84210fe600fc30180788a670f941e9452d8aca26b2233ce3d1c820fac23380c68a3f0d4c702451b869e3aea28bc3f10e8e41dc77f44ff98d2374227bc4c91e15131e1358fe5052d11961ed831c8673119419c44679a4e3eaa19cc339044e003c3c083e50eda030423384c704921ab435a8e3d0d56114c0dd8775062615e4123828b0f263744780877a898f1d6c20f841701ae03543b8849b07823062232c4c70673003c3b6878107ca09e42328775077a0f64755826706721d92232c00f04f2036c7d48765046e099c12490070d5a027c72084f708ca1dec62e876689ef175420f841706ca3ce406180bf0675131e08c800f0eda1e041f28279044e091426382490eca1ab435a826705be38f435590070ef62fcc229809f0f261dd41f783651e2e0e04233832b0bfe39da243c1cd1c5512163618726889b0d9c1eb43f387de3a3a1abc485009e0efc62842e387ca1a341fc40cf819e0f6446684d70baa033c1f9857905c6234c46282e511ae082c36188ce85c7135c1f9856f0af23794067827907ca1d6c46188c520d208dc35a86490d5601a41ab834d11960b8c15a86c886af32841fe88cf07820d9430b88ca8567099c15942a985120aa20fcc27f03f10bae1f1835681ff006c07f416585d6059221dc60f089909f6146843a84ab110476f415b84b6056a040c2310101079613e81e4830b0a240c2425184a20952159c2290e790aa665582a8813309dc04c426385160aca0f6c41f03d90856145821482b7098c0ad43f3819e0fcc243874d1185121e06786b50d5639243258fc907fa0d3446543f389ae417406788d2871b0fbc74b83190715033e1f98487019d08ae1a783c10719033e1f984d70456130c68f80cf001e0f144c1896904f2099c1e982371bca4174172895f052a401c2b789a90d5a027c0a2886b1c7a0c640348fab17e60d6c08d83450b1225d423c8e6684570fcc06784d7001e17541e284f7134a0d4c4c18de5129e09e4834826907a61ad4722895f0d5601a41fe85670c2e0d641e8822a89ef0fcc243c4d708af175436143f3819e0f644cc898107b20f1426b83f3133a0d4c13c894d20d209a435a8e450d5601a41fe83c1084a26321f9c2e5130226844a6827920d209a435683d31c8225747798c24819f0f6406783f313420a1c1ec8dd10eae18d44a69069130110b66508e991ba10fce26b83d905ca26741a9898119421c2431a874d12990b963078ece819f135c1f984c31a3e39dc82e8ca90c1e155c26b84c31a3e14041c483c7076e13dc2c78dd119221d4c3aa806900da39b431786ab0a16171c65082e51eaa115c1a5807b0d9a1c6c0678487005210b460d44f7931625b411b8de7069e3f3c4cb43f389ae06ec6f284ff06960fcc1a7835309ee264c15a832d0bce36f227fc4fb001e328437e8e411c7a0dfc62e84ff12de25642898dd11315144e69084fd0632055227fc2790e9a0a5c4a4826700b6251a27dc6b50d56328227bc34f06a63f244c944d787b60f1426b89a709ee26c4143898912a609a414b86ad1c7a0d5a27bc3db11aa0f144c4827912a609a41e9829712c61ab472080c909eb01a41f880a51f31135e1ed83d9133e135c4d884dd9e02028226bc3db07b200ac4cf437986f20fe2263c75b04861d9a24cc4991ea1114620f8417092d06967258bf283370f8c6634079901a212c26e88b28033035c06a8c1f0182131a007c41f082e002c213800f1d9e130c1ad832d00f200640d286dd093631bc7e7819a834b003c03c8ecf034a146400c80d701aa133c27a41a58846107c20b84270842069203ccecf08ce002c29081a5033201e20d2c4c306b60cb4767841f082e002c2138c6b068a3f3c1d5819b80c6000401f400f88ce002c00784f708a206dc0dd819b03320a340d2815902ae11841948c9b0f59069623381b7051a0b8423381b7051a06640cd845104e6069442887d1059222ec8348c0f09ae13ea0d2c467036e0a340cc819b08a2)) (q (ReplayFast.packedGroup 6 0x155c1f2852687170f6443c82e5113611cc11882371046016c405433987ea0ce41c5448d8d862022227c6090c1a13ac30d438b916a175c1c586c310fd093e1278586884f01a421243f58672224a1cbc2a305420f94392433987ca0fd216ac39705aa0f841fa833905aa0f843c688570fae09a421385d707e20f5c1b48857089e0f4c3fd444f87e213f407c8eff1f31109e42b842711810ce616a83e1053a0a8c14f844f110e1e341ec83391062123424d8589102a142c78e85170dc9126e1ec829d05460a7c24685890a161b9431f837b8ad20dea246c3d907c212342e988c107f21bf4720837f1a421fea246c3d90971113e1f083f585420a8c2e883db0d321bfc0fd42d58f0622bc1f483f510fe0b5426743f587d222bc1c482a3053e21343e5826b04f20f4c834803f0fea1ab44078e410dc610c406380c9072a20a404f80690b123484073835b09de09742508e6685ab174414e82a305420f742b682d4872f0e5c42683f5084e22d21fac78305460a7c1f4803f101e08dc133824907a61ab43fa86e3089e34821cbc3970ede0fd441e848d10b60b94429835309a61f8c1f882a6891b0a7c131848c87eb0f641fa849b10b50fd61ec83e1053a0a8c14f82e510a60d4c1fa86fd0dfe1c0c371863f0c62142c1bd85570bde12bc2d98510872f0e5c27d84270a7e0b94253888a8a7f129c44145278caa0fe227dc427072e13ec3ca82e50f0d13ee13c83e109f61f6c45e835b20d2097435a88730d560f2a27dc2e50fa609a41f883d3054e1fda1cbc3e105460a7c21384fb1bca149c1a9847307fa089c37e87030dc619341cb90450105149e3ca875f04f241a435686b51c821aac62e8ca10ed20d2c1a68773056a3f2408d85e7065913ee13c84a70eee1f0c1a984fb20d1129e1f0829d05460f6422984a70997144c37f85b70995145e2ab84ca89730f8425c451385460a841fc85130dfa093c353441d87b6107435e451385460a841bc82530e4914366f28218899f00fc40744b985460a8439244a785460a7c2858e7107410e2e1c5884c89370ecc24644998902171a246c5d305460a7c15083e70b1e1b9a181c29d053e12041814451871e3eaa227c589072910f625785570bdd0e6e1f38cf70dd20e6a213c27b05460a7c1f3858f0c8e33da211c1c7048238421cdc2a3053e163c1cd43cf85460a841e7866d018d10861358f50883f390433586ad0eaa3d442de8d3c882f0e3c544424d8ba20a8c15086a70d321cfc3a8824d0b6a3eaa1c6c5a307510e2e14e82a30ac60f743a28f9086730a8c14f80a9072e1bac3368c5c85db164c13f80a91a01098e13186e91ba10b5636f86d280ab0fc402a42c58aae315215fc03f123d0ac668f85791fe904866f18c5b0242361a153cde50baa0f5c226814506320da400880f906920b5400742a58c1e39da147c2a105461a62142c289182d098e1e383c50b1e0e5212ec2b507023f3c1b4836700f2084c608422f84f609ac71f83db052a16f42e18c691cf9088e12c8e64843f1ad435586ad1c7a09ec1f183db094e1192005c00b071908660058512842b002c21e421380160bb20fec00b03f9083e005838a8067002c019400d801600320f8c00b0589012e005804a8357002c10741558016098a0a6c00b0561051600582a68287002c152414180160972097c00b044504ae005821e8253002c10c411b8016085207cc00b0425036e005815481b3002c0a640d78016051206ac00b028501e600581408063002c095402180161bea00cc00b0235004600580f8801f0044005c021001e00642d78e630c2a0a2c03c841f01ae00c406a800b0252046420b84970032146429785168043035403c80310016008406c87650eba08ec142402181aa002c01040d9801600c408c80db1c7201e406b803101aa002c094876d001e21543de8427100608bc06f81ab1a2d002e06c812f001600642d782bf01b603540f88079083e00c408c83390e0a105c24d84510482089c06b84271f9e15f4007860f0eda1d743c9828f04d2126219cc0790062035c06a84ce825f105c21383390afe04bc018807901ae035442a81ab0182123219cc12f001e1db2097c22700320924357869b0d1600c408c80d501ae01e40608c13083e1c14097800f0bde1d943ae85570667037c694412f8062046412380190842185200cc03100f20062018c079006204ba0d5c565100504be097800f0eb504be3d8879f0f5209e426b87991a461ebc1f2826b00f2035c14b86ad1c8238f406480690eb60f4c3cd812f03550c2e29885271ced066660e8d791a5e047461941779b0a356c08e8c56825f13242758e070f65032e199850d1a1204946b1407980f2032c21184ef025e21641ad819900d23094335875502ee37444214199889e326c40c8c0f108504be2118079019613bc13c830b04d60a5c3568e41025e05dc45083e918ba03244198069089d05de065835b00f213bc0bb8199193505de20f8417084e036c785801d03b504be065835b06161a743568e3d1c8209ec19c807909de06cc06b80d907d63f9c0638fab0512066464d8177181e04bc3e24177904e20841c78e3e825f1a743568e3d1f5609ec1f58e41018e309435a86ab0d661a1413585d11996303c07b820511221e9433c83db07f611940bb807b025d0ce6065807909de108c18580d701b21e4c34e86ad06b6) (ReplayFast.packedGroup 6 0x8fe0e3823f20510a661358c0b05323fea098c937127a0ac448e83cf12760fcc1f582871206099c14b86ad1c7a17dc2648e41184a01a46b2809f0bea1acc34286af0d361a2c30c8589046e2fcc4878efd1cce233c07a88e501be04c42d98d2887e70fac143890304ce0a5c3568e3d0bee13242fa85891c8230940348d65013e1abc34d868b11ca24dc73b84af0bd6155c5f98cfd121e3efc46743cf920624740c18779126e087e01e83eb050e099c14b86ad1c7a17dc2fa845b02da119410f855f0ad63b42158c93711ca24f41e7893b123a0ac414390690d6a1aac30c8e0b0dee24b2158c3cf12760a1c48e82b120d22392158c3eb050e1ab435a8e411c7a1aac61285f717e6382c03484c9121e24b477e81c705610f3e1e78939123a0f7e10f869c879f00f41ed818307d60a1c3bc8501123a0c744d6869d086a1ab471e85f50bee150c77a43c38516168c151439b888607f21c5c0190bd109362ab8f1c83bf0dac2aa41738b4609f2050c5b50bc100f601e884d007a093445780a1116a077c0b9887f0766224c1c582791295093601e81df02e621fc1df88690766224c05088b5058e093419cc033061b0b1c1ac8f06849b00f40ef817310fe0ecc44983a901b302bc06c417382e600f40ef824d11260ee4434825d0f060c1630d800682e700f41268893109a028445a878307d200fc407826702e60f4c69087f482e700f405088b503be09344498783007e203c16f8829109a099c11b827907d20ce41dc88690bae00cc2d083d3200e1fd404f8e4500d204cc63d830d060a030c1c386d702e6006219cc03d03be093444983b90c2e21a2151c3f1089d093601e80a1005622d2050c5f1007a077c1f58287054622bc426824d04d60f7443f8783083e039c063841704ba028444942a3807a0a8c0ef8e77067221a41dc83bf11260cc443f4339807a0b64426803d07360ce401e81df10fe0ecc44982a30bd639dc22381d320d6160c356836b0a0d0e6e01e83eb0546077c204840b06e61bdc3c1880f000e082c1ef82670a020f0a151c03d079e22bc2ea82a307361b0c449439b854600f414383cf115e0e6c0548829109a016c105880e87870f4c6db83c309b61c8437642a3807a077c43f83bf10d20ecc449828707d617c43c1884d0c3200fc407906b0d5a38f41ad82a2879f17c42ee8614872f109c324436d81f60a3e02e800e849f0d647e6403d83be093c1f981df049e00f414783d906da20f413d83ed058e341c3a087c286db0f0442f428f807a0f8c2e9828f0ea2199437f8e07184a198c16ac4c900d20aee1a58c9a854713dc2fb429d88d210fc24b403d849e077c01e83bd111500f60ef8397049e00f41fa42538576094a06cc0b3001d00f62ea83f107e60f5c1b682a101b20d6401e8f0b00660ea206cc3f107e60a842ea83d706da0b5413c83e5001e2afc05983a90b3e00cc06c834102660aec1a580f9053a134c1ec87e6854317541eb829f86da0b4c007429d853a0a8c14f82a1175e1a6433280c900d204cc0198561079d00ce2fd80328883083c18f843f888210fc2f743f5877a221a01ec425007a003a127c39703be0fd4127847b07823c04436447b83be0e5c22b824e87eb0fd4127c47b06e60f041db88650efa097430b889b07a2093c26982a70fd911ee1db889e87eb40441e0886d060621ca127c353049e1df21cbc3db0ba2077c15182a107ea0f9435386fd08f60fec3b7834f06a60e5a23dc3e50ba20f6c15082a30d4e1ab47e94421846211ea1fac3e50ba20f6c15082a30d4e1ab47e982d487e70edc1de8878872f20dc429825d86be097216ac3bd1079093e14e829f06a61ddc3b986c3056a0b1c5d841df87e6093c0ef82d50ba621141cb83d909ba20f21f9c1df049e0b5413d83f507e61df443c87c704d20a5c35a86ab07fa11541a5834f1136097443243f389ba1ddc3e1826907e50fd61f1829d05460f6416e84cb04790fce13d83e3052e1ab435a8e3d0d5617dc1fe84c906960d3c785885e83bf093c16a889303be0ce41efc23710990ce61f9880e83bf21340ef83390d5a0fac71e8d3d0b2220a41bdc5891cb90ce67a882690f95077e426887f0672077c457433987d60a8c150842107be1aba0efc783007e203c426829d067232f41bd8fb51a6a077c70185e7073b3b3c003437b8be239dc30c835b06590ce601f880f04ce0fac19585ef064e0aec27b8db684a70cac2f7424f85aa0ce412788af112622d412983c5109a0e2c1f787830f9609a432483d300d21fd422e839c84a7213417288a907160a74151825307e6203c13383f506f621fa1fac279052a1ac431783651c92155c2e585cf0b121204775886887e700fc3c1438b844e08c411b88291ada203a129c6770dc1093e1c582d50672093c1ec825307e6222c41e82e5110617543bb8473044e08c411b881f1ada1232188c4e506210fce1c5824f05aa0ce422b8252860717541f9425387b223040158886849f0e2c15182a1049e216c18188050ede0f9439283f904a61c047ac862f00de1f8c22e8d211036162411685cb0aae15a4724883c86071dbc15182a107ca1c941fc82530e063d643688069033e214c1a98303084a20da127c2a305420f94127872487170b5419c88a3113e21143be838b093608dc1fa880a89370f9428943f5853a0a8c11382311046071c02d81ef10f2))) (q (q (ReplayFast.packedGroup 6 0xcb456086fd056a0fd2062c68b04ce09dc0b58fd70411023608e807305c201f408e8073007e2a1c58b8ad50baa08dc12486af0d661ac4345864d0c5e0fc40628a5d051a348427e8589140e0a9c1eb8b03031a02342b4800904ca1724206816900d2019c284807e818b09e401f8a87046e09243568e410d6218bc34786af04ce223c1e9806f079a05c4062809f140e05ac1048ee303ca06240de81c30382134455780f5005e02ac14582250cba19842c4849b097211fc2e4411d80fa10540cd811d15ae2c7c50483e304f641a435686b51c8238f43558e7d0bee16242648319018e032404f80690c32085c2298e6705622c1208ec073033601f420a8353086a186473b84af04f208142328e77097a17ac08e83d9070227f208ece551e6e099c2c4811d13960a240188241021a3872102ce7706a60e041024465a0d21ab435986b51c7a18c43558e7d0a2216e422a4205941a2c241348204886b0d4c56d8f270c3239dc2578287093e132421a83d915960e0615383d106560e0221ac28706a60fec79b86fd0e0616242c88e410c622a4c06380c919be027c0348fbf1305066e20a807d00e6066c0db847b06a6025e30c80971ced105603e8073082a0d4c56b83f1141209e41f2826908f60a5c15386b5160a1aac229441588ca13f469083f100e610d403e85d504f20f9415383d7031a00242068069082912c60818d0488cb10d4039846508f728242788a5e88cb0fc403e85d500e60f9422783d908ca09a43a683d30d6a294c3558de5089a11540fe83c11f120d64524446589a626ea227c8a70de201bc13489ba886b01cc18e807300fa17541f88d2109fa0a9c1eb8c63031a002478d8069081b0d1c1a483591f410fd62298aca87e707f47c443c586d2185a0cdcad715b60d4c51e819b095e118218ec4d314790a6e56d85911525085e58f85911561039610b85511df101f603e8b19141601cc56c831d01ca2c841f1827b20d21ab435a8e411c7a1aac69e85f70b12132414d83ff184a027c034835b068a2fcc7058ab3160e399c12e872681cb01f40728a0a863b01f45058ad9163201cc58e8353063a2c8413d8d4320d20f6435686b5160e390471e86ab184a381c22a806909922bdc1ac8c7b0c2d0c765058b1915b213c47cc8a60856f1504834420587b21bc2073c44b1ded022611c833280fb01cc044807d056e09e401f8a87063a039c58d83eb0d3a1ab435786b31c8238f472386851aca30942fa85f71a6e027c034858909922c0c1ad834504ba281c57987271cce057c55781b3199608144d180df20550c7601f8a8704f209ac14b86ad1c820fc47cc852d078a032416bc06901490ade1ed8089030601cc03e826b056e0f9413c8ea508ca0a5c1a586ad05ae12bc19684ef1c8209e41f286150a7a14dc06481b300d23dc41a242d784f209ac1ed83e502922c7c44b831d14110ade03e808907e609e423284af09da34841f88111207a02941ad85a101b60cb403b8341056e0b5a1f9cf9901110f3e24881b306da3d32044c07d01120f3c52e41e582d601bc13b822903ca3e8a1e7c073007e2a1c13b826b07a60e8e1e2852c829f09ec23d408980fa01cc135814f0a0209e414b86ad1c8202241f2826b06fe0f3c1f987e9063902261358279052e1ab472083e50111053e03e807304d6053c2998a5e84af29cc12b89e884e329cc4f481b30a6a095e1d18982831b175c69083f11afa0f5a03ec07d00e62b541ed818d13d209c41f281311596095c53986bd0e921aac12e83f507f5095e13883e502622b2c280884103060974560834f089e067c56d418d95aa01cc56b850513d104762c889da80fb01cc51e8ad506fe390437e86690d2619343328e470d1601bc14183e50ba227a4138816b031a062412b845f04e20f6c42085e10bc60fec21a854509620d3c206864102f201f408e80151e8104b624182390b9d022e096808a89bb09c409844d587ca18dc1bf44cf80120dc2265c4af013100f601e8622897300f42ae44a7807a1872250c03d0da9126e01e8f74881b00f4206448d807a1882242cc7b06d203e223dc27714c50c7601e83db04f21a7418e89ad0d5a10d42588e3d1cfa381c2a1845b0e19113e01e8271050e0f6c1fd8e9b0dfa1bfc71e8e471f5631542f1854308b610d4258870c81cb09e41f280e520d1102e03486028813119c35643f5869e2b021f9ca6307a62b6a1e7ca0d137640e44f4429b87ca2b6453083d304d2282a0e6ce3d1f5616247208d65013e088408586db039a003a0a7c3e5029e147c4dd41c59c7a17ca0c3c27b053634c2098cc711cde114a039c187126e04c449d891d04f2239403990690d5a1ad472086ab019201a4229892d1bca175c1f8844d07ae07f463d834b06b20ff41e08928830f0f9449b4131926e239448e827900e60f6c6918939062e067c48140f78d5a1bf439f829503f6170c59640e58d5a3904044cf950c0501ce49b893d026223dc472816b123a09a414385d320d21ab433c80f70d5e1a2c7208d6501123094039807107d638f42fb85f508b6151c26a8e1f127201a426483cf127603940c382370d361ad43558e0b125a17541ad84c320ba0d147e785571252121469483c103aa32b2072c03d0ef2071431286270de603940bc43cfa0d21abc7238937088a16d471f40f7850e174c7208e3d01ee19e2158c10d0095) (ReplayFast.packedGroup 6 0x143c15082568ac3290c1ed862d0ac115ae52185678e9a27022b0ca41006e26da29fc53f1455157e1ed83d914b113361f284cc8abb09a42a5c3d90b0d14fe3a689b4899b28ec52184cd026114ce30786f68a2703a466c443b876e343214dc58f05350fde1db843a82530d3c1fb401d8d86404400e407986b61b0c28984e7087204a403c82b9065908ce11882328a1309a482d408f811e417225fc579180e1bda0dec113084626e44da83bd037910ee2c78d5e88270f041de8af0837f09ac29f409d837e09b4357809d0d3641b204ec5d10d5a1abc33c8e4701390bc617882ef85de142417b42ef85de0bec17e8c3a85e30bc4624425b82fe37ba10dc25b04be090c10d439985560cb210ac3bf15850066307843b042a00621c7c241038e07bc1468577071d07962c481e4871f15c406d81431c3a0c640868030868f37941f88347087207f206dc0330632036a1c5c237071d08962f58e77088e046a0efc28d07de0e2c0ef860c834309940d0822483bf13e427981f1006213140ef800a871716642cf803300160c6426281f0849703cc0b3417b849605ea079cd4d01e50c461cc8e9d0825006621d860f0716006425f854b01a9071630783110a65057e0e2815e8ab705fc7574051891a01422aace412091121e12c825b03de179c24345519f821d320aac1550bdd152e06d8c78871f08ec4b540d38b9e0e3c2e440d181a2034c33c454784760a4a24ccdd10b1e0ee43a9862f093111b6236844280cf12bc03342f79bf6384c17b8c4a88533aa40ee84288a8b30a46d182f71b6507861ed81e08a2f183c21d8517042b103c10a44e5851618347e5822482ab15bc2ba8154842b139410a42c59c8e0b12154c4ef0551045621d860f022a12fc73b4543857a0e521f1c26904ce274a117c557165903de12f81ee814309ac13d83e31c7e08bc07b86af1c7a391c0508e7c8a830f641bc417399a605cc30d44e984d2099c46d4107836613a408341638206058a0afce3d1c8235940af809f207d14fe1348a18846708cc5f9433b858e145208bc117067514561f68d0689c313ac785444d89c21452206c3d108190e861d783a088731764226402583b2009221bc289086d03fe21c80fe810309d4040453d84f2401a0dcc3e3037114de13485868a5b0f6c29645338c1e10ec28b452d84d60de2293c7510cca381c61284c900d2326a1d6c287075914562738514875b0b1c1f68e411c7a03240638069013e1b643a784c91c6e0eb228bc0310bd5145600c85150bdd125e31a8d5488af0fb422b8c74892b3a7c2214487895a00c2166c3d50599110e21f849485cf3a041154135826a125a115c0bd075208ac19d410f99b6043c05a838c859b175c1734135859a11a41d4412187de04d2026c4431d2500ee01d804c816f02dc2434027804e0e0a045c121011630cc0928d7887ab0f5483982648a273c2c00e450986020bd461b450786fe290a282c37f148113ee1de8ace89ef0ef456944f18c0203e2268c27504ee23c223ac47508d20c8225cc46b0751002e0a1800a82e70fbc0b9422d845a172a1a0c35b0681126e643807b185911fe1e0891886ab30941aa8e0688f70d3c1a98aa088cb09e4103439b858e3c2c827839b0641113e1f28f8a886b0ef451d4415945608b450e43f58b0238b41e6cee714f2158c53843ab848216a21c0c27b0dfa1adc384431f87c61ab416381b8863b246c4918d3711fd0ade1de8934856324944a28f9112690a9679c8edd1c9109c60e3822484af13241a4423587b60f64499408b81160482115c36b0e5d085e1fe865101050816099833a83cb02d41ba41cd85a60ea20e1c74b0c6a3f4a0e0c36b1dd506f61188472833709ac0a441899e522a620a7c2c7063d04f61de8ad0823b155c82e411581b63e12088c3bf0ad2173a046c2371f490046046807d002201cc56a84c3007e2a1c2f7811105ca155c5038a5d163608dc83584ef07d621ac35686af023a01a471e869b1a7a34a42c880df0229047613c82670d121a2c72086af184a0a440348229046a04565578efd134504465038279007e2a1c03782371f4a1ab43578e410d1630947708b1b095e0a92047c54b025d0046039807d011a045408e813d098617bc1ad811109de09ec0088d1f090a00647e681ed029e41a43568e41184a0ffc034809f068a023c23c82590d3d053e4e5822b13e9004626185ef06b60cb4225827b1e3e053c83486ad1c82309400883fe829f27f41ec83bd03021794008c09f00d20d1463d902505960044007854d011d04f617284c3141a0f9413c90690d6a1aac229835b16123f3428d8af8823b01cc08a808d00fa04741f182e5029e130c09e83d90336097468f81bd137629245108269031106f61e984d304ce0d3c53f419b93fa137c5294189869e3bba09ec3e3089e0d3c09e825d1492137c4fa413d831226ec09e8a5283130f4c03782690bca05c61de89fc827b09a41de8eaa823b0b940a78a63056e283208ac08d00fa01cc26182e515b63c9c08e828720ba3b3c2ea835b09de0444196844b027a0d3c56082b51596318c1ec84531e5206046af8f590dfa2a4c04f858900d201ec1448e67039a0d14812810b022a0eac613413d827a347c00c82711d22095a09ec2871596318c1ec8f290302357c7ac8a93013e16240348efd06ea095a08eca3d063a04f41a5834f1c82)) (q (ReplayFast.packedGroup 6 0x6ec0c781c501710c9e05c8e3912ee010c5b741f1833e3e620c7c977031d050e7f6803189f213cc0a18031185e07c2138c6fd0e1238f431a827117e6275c3a68a8e84e309c4552432587ca135c1fc86ff0e12391c31a833704f20d4414b432187ca25c44ca897f0532265a0c5c18b12450c6e0d9832e84e33e5c56441dd87b20e841b18654835b17ac29485ee82a30ef44f341259ade30ac0928dbe80cb0fe437e8e410dfe0a1c6448d5f184a35940a884a308b616541c884a10e4a0194192410d821a09c20d3c09f08b1067623b83a880ef01dc1614197884a0674186416587da13c2095cea9085207740b28196824f041c18c81a7035a138c093857b02550c6612f851302b50666261905d0aee15c406b83190a76122c0f8408b8116325c0cc42c3858638e2169c0a90df10b3e58a8c0f1555052e2eb814a84af2af41a98914840310bc0c041ff82763ca44f041cd878227ca0e0c599038106f61ad902c8317237c26e891a812f0f6c1ec8b068037004400d819f012d04ee1de8a02825f0ef45024097994a0d6c1f6800f1f12036416984e706860e9404b897706d60eaa01ac3ed0baa3b3c82e80010c0215c40978035001d04e62298ad080f30fb403c40ff86b60e62055c3db07b22c4204bcca5001e03640e6404d86a6135200dc019036e0044652800f01b2025c00e861b19d232dc00f82830022006c1a58139027608d42c58587157e3ff402f82cf01860c8418d82450099006e043828309a636c411a8327089e3694038801b012a194c73c8075094e1afc055876b0f1203fc210409785060f940898097027204ec0c588e3126209a404c834d030e12bc4938935061a05042f7418b85060f941ec83bd1d5609a4474834d07ca3aac2f2826900d21094470413b9242246c1a683bd07b224642138f5882730f9419f83531c821ab437e81370e9a114c500413788a62b3a04bc11305060f942698097084604dc09c83c907b2238c486816b1aaa09a404c82310d5a1ac433c84af0a7a1a3c31781ff040217bc0c58557203a24c209cc3fb1d4a1c241348635066a237209bc3ef02263294007828312360f6422782a100d23b4c1a18141065217ba00cc04711de26cc0238a1d008e0f943a686ad0d6a38f437186ab08a6287c00e8a21076e330c17581fb08aa286c5148a2700322892094c3bb0251011e0238137027204ec1db8279037a0044724855702d906f61db83e504d604c41ed80a114b6294c21182568277011c1f2827907b602841fc852d0dfe089c1188e47165a155c696819f146d04e609c83c1086a046c8088a388273011c1f285dd07b60fe437f8e470dfa390409c813b0aae31544db413b9c923c745cb807c827317742664137808e04dc1db83c1077a004409c8a572022293209cc1b70bba186c09c843508e223d209cce491e72155c1958dc5096626dc13c816c826f0f6c09b83b1148104de1f283db07f21bfc72385dd026e09046968557165a158209bc3e507b60fe437f8e47006e17741f2856107a2236206ac3530859011e02380d5026e0edc1e083bd072e298209bc385038a044c65283c1077a291c82e80d9001e0d7c10980c30ae23ff412084750b5104761a583ac81ab011c06a811d148629840cf8a6d1ba21d5c31a8566823b047409b82e507b20f1c00882ed027237443ab8635097e1d344dc4139946e016c52d4137823a04e413c818100220fdc0548a3700b604da09cc11d04f206042998517002202a409c411d947a047437e83a11baa28ea08ece411c7a31746e88a2b0a2e291206ac04701aa290c4e082690b0e0fb403c855e81ab035413c81c50226329409b811d0272071c1208e3902760f644dc800f20d20424204413b87ca0fe437e84670212003a09cc9b50aba28b208ec11d046504de4e1855d14b503560e2811307ca28ec52283d908a60a1c7948d5f19123d640c086fd14561624264809f0482119c1208059038e01a40f78c930ae238e409c8487027604dc06a8538808f06f40238385876e004208dc3b71479011e0de80470c3629845358a4311f60d4c239842d044e08c411d8a6d146a258c08d80e91925011e1f28011008e29041c283f90e1218d43a689be870b0f1c1ec82ed14ae016c164404780220e1402343d188e6115411887090c6a14fa1c2c1b7070a18646de438588c615e468f8de506520cac1c283d106ce0fca231c5d508c6071c1208c231c721cdc25581751cee11e41ec88f51372143e22a84d19d421d3223cc28b0bca04fc034809f1a0a016408485fd081a1c1a231c27907ca0fc41eb836105da26d44788a2d04d208861ec8148808f00444798353085a328452286fd1c823174515801111e60d4c65087030c9a016c12081c711e617540f78c2320c215c4255817500fe01a41f8814d0e0e0d24389840d008e34120dec1bd04420f041de8397949e404452c422194d623ec231856a837b06f41cb81130c3239dc2f584bd0062095c12080b50b4a088423c83a8872f06f430c81b71b7906f60de84230226095e1f283c1077a28ec5168a4704620e5a0dec42302260f940de8a4114ae28cc13c83d904620de413489be837b108c08983e5037a23cc47888d909a223d411882690a8106f621183e506a60ff437e87091c8218d429f827f019201a41a983fd0e1218d4381863107de095c3a681bc84af10941a98a390902) (ReplayFast.packedGroup 6 0xf642a8890d0a1e0b2204bc07704f201f400283e5012e044c1fc81810dfe391c04f80010022091405484b10de9025e03b807d000a0e3c008809707b201d44ec40978bca01a427e83f11a420b0420c81ab069101de04b807d000a00441c780b307b201da059c3e507f21bf47208c5d0e061934371890b05922a441a9836300fe01a427e83f11a42162428582bd0691026e0f8801100ea0e3c4ea409783e2001203ec00503e2077c002c005070a01266528001048a00ee06c800f00ba030a00ac0950092000412280610186054404f80b507fe00ec335875517e604ba002c0cb00fa005409f81430a6e0f6c1ec8097059e08fc002401580fa032c2308001002212bc00a81010a6e08fc60783d9059203544864015823200440e98015047e303c055407d8196026c000801104f202cc11f8c0f13b20f6403e40cb819e032c09f8105028714dc1ed83d9162904fe1f28cf307f21bf437f8e411c7a391c09d82871abe35942c4809f06ea062401b8c0b059104ee572803715cd032e067800101960404082c74d0d5a1ad47208e3d0d56309470382d507f9040629b83d9126a143c58940cb83a618642308245023212bc6528015047e032c1ec8acf12362a4406c800f06520d4c0828cf0802b0f94569892515ca0b741a986ff0e063c6c10b868b0c6201b40be8511086600542408c0c819f0f9406780e701de044c11e81e50201044e1ed83d9140504061f280ef080a07fa077ca05143206fc09840e793e233cc143887703ca357a067c0010c3217ac2ab809b016608fc06583d904662762065c3e507f21bf41f682a10a2902ce1228a05142e23b41ec8473027e08c404f89e3038e3e9a04dc00113e2279c11f83d910ed02561db817080fb0fdc4f1407780ea2a4202bc241038e060404f85df194d00e6385833b09ed00360e38437034e3e9a000c001001a3a540608e3900ee096412f81cb039236d40dd83130aee035c0d88039001d01161db807c801b0034022800d000a0004631870b194a084a024c3bd039900ee1de89d8801b0014000800d1246237c01d83db07ca0fe406086ff058a18aa01dc3e5031500360028001009200ec74a80c11c7218ac0e585570af600340dd821701ae0d2c1a7804f00862b1a027c3e507b60fe437e86ff1c7a391c62a803583e200d2021c4850c2d00ee0028e9519e600ec54c8f2903e22b9a01dc3e507b60fe437f8e470dfa38f472080011d2a00140f8803518aa155c01d8ca501823a5471c81f301ee096407780f9081e36d46c881bb09de06c201dc01118ba02aa01ac9d51a4a27c2018c2350b0d0016018801d070a0012018c00500020edc03e8ca500620f6c1ec800f0782017c5774031994a0f9413c8031027609a43a686f10d5a0d2c72083ff0192027c034803b001d00c620881c303c20d2c25780c101360cb2002c001000a101417185870476039a002c0cf018207c411d86151bbd000601880050086044c0ef803500021c2c12082d10129000601a80310482001402181df0226089c00081a507ca02f411384130c9201a4163822b040900060188241000a010c0ef80350226089c02782490d5a015c0af81b903760c2c1898f5303d200040654057877a2ab2027c3bd12e500d6002804303be00d430c81bb1b79010e0188005017a09041138011008616ac02783b700ae0b4c055ca9115360f6414d84b680af015c12486ad0d6a38f435583a11ba22ab2027c2d10ded010e008824100860edc0088227009e3eb469081bb05d21624055827f01520802055cd4b059101d613f80a905da0f1c0c040578c163172027c04f12de07e44c0404f87c2033c13c818106f202a405940439a3e15e41958386800b013c02281d30062013c1b981f10c2a010c05e824103062f9462b8cc519ea008c00286531c9a015c79c8e4918c2079c6de819302ed015e2d5807d1c5e02a41c98e0f1ea604046c2404f806207c430a80430482089c02b804f012a1c2c03a83db014b0f641e08aee812b0b1c173830c80eb09e403a82b70cce2afc18f906880eb0fb41f281430c920b5c0dd404f8062089c0e98241008607c402b83890c2a02f45f28c57198a33d40438013012a194c03a8f5707da013c679823502ca11cc05280aa809f09fc1f2861505c60fe47ac804f1e522492027cc57009e01ec6de82711c320d740dd405780fa0edc02b83db07b20b3a0a1c3e50492192461686b500f62c3205cc0a90a79015e1f083f90dfa1bfc3848e411c8e18d462e8a8315222a6422489d4808700c405e8241044e063c7408057008601161db801d00f9010e1f2804309ae050c022819d04d2192405c86f100d206ec24d419d89ae04ec050895481730fb41f282d70c91015e1f2804309ae074c62b8cc519ea0fe4011808700261bf438480951c8218d474680b90c7601f402b834f1c320c941b28b24831f18540cf861a82870ef44c040e784d2254a05cc24918ba25ba059c269129101166d48045077a2662022c3af181e25ca018c03101864064022403180620004767409b98c2039c0f9408b9ea6067432240318186406401880458376011471c825903920c9a018c0c30062011605982c28087231c46488d705322352018c0c30062185480c8e3904b2097c0e483270172010c022818f01161474291809b189e0c82018d01903e20a340618e3904be072c0e481430062)))) (q (q (q (ReplayFast.packedGroup 6 0x39047ca8424814b09e41f283f905ba0ff411a8901040e0b9435689311c820d340648427124d028654580110bae09e41f2826900020fe41d083fd046a240402b890d069608dc103828b0a7a1ab404f8e410d1e032403483f1029631ec27e80330ab223d41b8816b0aa61392018c279000200c41ed80a50e9a1ad40b686ab0aae0284724807c81430f9413c874d0d5a3904064806907fe1ad4355840507b609a41e980ab014202b2055c011082e36a2052c0a5003a0f6c13c83e501661cfc3a4874b0d5618d40fd83fb0156047455f40b387b6177405082b0814b0f9400884d101470edc0fd4031800200c4051801d000200c405183e504f21d343568e41019201a435a86ab1c7a09a41e980ad032a132405981b9084a0fb464d82a10696029433140b385760ff2056c0ad084a104a056c45505ba2c4c7148a5a81470f9413c874d0d5a390406483ff013e1ad43558e3d04d20f4c0088c5d0146029e6e883b700d20ff41a5834f00f6029c12e83c50c32084c62b40a794a22c045528099015a003a051c74d0d6a1aac3568e4118ba0f9413c80c90d5e1a6c3458e3d04d20f4c6e883a100d22c546d48a8514b62ab422a8237162641742778efd0aae0ccc4d040318062007413c826906de00447208e3d1ba20f9413c80c900d200441ff80a3014e027c62e800109a200c448489450f22245c05583b71942365c04c86af06960f2400780ad11fa01c403a80c501c2037c02888d700ba3022056c1ed0216012c30c844d20ba3cd4733404b9cee12f4025403184d2000405680310e9a1ab47208e3d016624cc49a83ed06aa0112059c3e507b20b743318abf023a0ada018c27907ca1bf43848e410c6a032405580690a2a10941f682a1157e00c2056c26900222a2c2a5893504162402055c207121102a602d8454813700740084099815a340a00ac5d3076a0052032c31713f1016e2288d6480b308a405c404993a60bac4e2404784863afa022c6190bd639dc2238456807709a42a34035801213f407c8ed280370da40a54015810a12d4032400183a6000400d83b70076074c01a800100360f84023804507b6012400a82411926037403a892309a60d3c1a98ac704ba2b8a00ac3e107120054134805707a62452024c8eb13de0f4c269834f06a6397c12e8a14808b00ec0e98001008e0a0c00d83e10e3e0fe40c086ff0e1202a47238635008a3554491890b049a3152022c8dd11be23ac1178f1c807700d468f84af03a6000400d80470076026402b805b1216134c260834f151d00ee01a81d30002006c023805700b6237426984c11baa11ea01ac03b03a6000400d83e10712011c0248045006901260898cf309be08d201ac1d30002011c00d80350482071c01d83e107f21c7c384818b0c6a07bc6aa855708de23aa01dc1d30002006c1f08389008e00ec04a8a8b09be318a01dc1d30002006c0238035048200ec1ec80491926037403a891b00b2134c1a98517159d01d66aa8f6f0a11016648d8ad3009f01bc81a404980760f640e98001008e006c4718e271c8219ac37e875509a61154728834b14023dac502403b83a60004023801b006a09040e3828307c206047ac83f90e3e027c03486fd0e121b8c31a803b1aaa246c0f783f706c641842b88925029a07f41f885890a860d2201dc1d30482071c000801b008e00ec0f78d05051638e40a0814b00b20424206403587c200d41ec804900ae243426f8a908093015c4ec403585060f840c083f90e3e00d40548709092e242a01dc2830712025438f83f711d900d61418389012a1c7c0c080a911b9005656c8057153100164ea805713d1000600a8005000200d40068049002200ec6cb83db19420edc03a891504ba0d3c551403b807609e40248011000a000400680350366091400a83e50dfa1bfc3848e411c8e18d462e80c900d2041c027831b0b56327c093825903de155c596874d13c100ee02480110002003400a803b00fa0f1c1ed8a99070a0bb203ecd97002100ee02480110002003401a86fd1c8238f462e8dd1033e2a6a01ac001002a003401a807d013600ec0088d9707b6154412b8ca081370054000800d006a00ec0088d9707b6015c4f0407d807600446cb83b707b601d454c407793de237c4f683db041900d637e87090c6a00d43a686fd006a000400a803b002207c403e40359c7a3904000800d002a0f9401a82790076004462e82c913c223741ed819a806b000400680150069015e1db8074809f0c642b980f6802b00142bc8001048a3ea40f980f704b2072c0e480e9028a03e461e400d848a071c07d8d3f001d00160248011000a00040d9800d07b60f6405983b700ea2aac07d82a8801b0054024800d04d20e142c3400d80020014024801107ca318c1fc86fd1c821b8c62e819f18c60914055823f001a2b4a01dc2450075005600a80110196044c1f2809507f21bf437f8e411c8e3174027827900ae1bd2027c015012a0004008809b00ed00560658001009e07c408983e5002a03bc1fc823f0dfe07fc723826b07021bd2027c0cb13ce27bc0a880e70ac6108c02740cb800a0004059c1b306b6066204bc1bf11da052450b407d87ca1bf437f8e411c8e317409d823f1532242c28f82c880ef27c4607823f13a900ee652803a800b00140f88077000a077c1c24077800a07c404b807700fa00141c780110a6e) (ReplayFast.packedGroup 6 0x540188001138a1bfc7238039003a01144f38d3713dd00e600a803111be27c44f68353006710b40084015802a007400a800100620f94019804b008633cc1fc8039079a04e439f8444802b00040188033002a012c02180110796021412e807d958e0f6c03e4085800200c4019804b00860044032ccf31b2d010e00a850107ca1bf437f8e411c7a01942e9833f184a35947d58e0700d201ac264845b010a010c00e805a808733cc34c83910085021625284db0d2e1ca2032c6ff1c8e1bf4720801507ca29ec573833f07b634dc62a8a4515a6155c1c1838706ce0ae406b805786b61212025c001006200cc00a83e500960194042801d00ad021682e80110742365c2c78ca1076e098c648834b069e0af4034806f010a09746f2856f1472035c1a240858e6228ea032c45315a6097428d8ac8809700cc37e8e411c7a012c6128e0700d213248198e3d00b73eac2c78010809700040188033002a0f9437e8e41067e2914025801d000200c4019801507ca1bf4720833f148a012c02bd05d09860d6c22b8c951e3d012e381864d1d9e004402b8a9b0096097404c8ac9001e0d3c78a80b11316090c1b68c8e809700441db905d0aae130c56980ff03b9012606f82391fe500561f289250092248c1ed80150e7e1d247238e411c7a1aac1fd83f90696016c2938010802b248c1ed88ff04da0c7462a825d0aae2464724801500210126767804908a6246c12e847f07f20ff41a5801d089a00442c7826319220af47ff4049850e1bf47208e3d184a381c67b80690992010e8198010806700c41f28001008600cc53b8ae304da04c420e809b159d00ce01883e500861864019800106a6147c573842d0022007409e83f480871864019803107ca000473b85eb0092010c09b8ae50662004419583291b2e0edc2c7826319220af40348cce80871314257835307fa012c1438cbb093e1324062838918c610ec08d83590085012e1fe84f71942012a024c6191cee13142f5803100021bf471e806500922b92032c03300620f9437e86191cee131425785eb000203cc1a98065018a38f46e840658e0618c4288847d0dfa390419f8a4519be12044c58ac900c2019454d827f18ba0324213801080cb090c0b1404b86620042019c03107ca000449089250066186473b85eb098a155c02487550d56114c48d804b06620044194832b181e126448589190132084c4ee40499ba20312019c00111fe09b449089231c0a12ec01b84b30696246439f8085075a390471e805b002100c60188033012a0124047809704ba02841728064812f00c404a804904f20f9400080971dd2186c1e9809f062e3a044e0409f80023ba44e789d107b6052204bc03100660254024808f04f20f9400085dd0606004404b826707a60a5c3568e410159025e4e783b708a9023e13c83e500021bf43848e410c6a0cfc1f8829704ce3ba415380188093025401980310092027c047825d0142019628d8064811f000413c83e50146023c50c83db012d028e4e789d107be274a04fc03100660254024809f04ba0284047851b13f50286000851b138d027e2ee803100660254024827907ca000430c8e770662004405083d3052e1ab47208e3d07fe032462e809f014d028613383e301aa273a04ac0330062000446d83e504f2025447680ab062e081c47586ad0606390400880c9194201a41a58346812b00c400088db0066023e105809a806700c4050808f01660f94067826707a609e47e286ad0d5e390472383ff0192027c03480a9014600cc04a40b38bae1bf43848e410c6a0f9413c837f019201a47e2814b04ce006427e8d210266153c206839f099d02a60008ee90226052430189cf142a34dc500408f814200c4000804907ca032c0478113016603bc20f83f8811f000401880490196028413c83e501523f143568e411c7a0324034808f07da00441d08dd11409033e0008453139102a600080cb0c323f1473b85eb0d5a131405440cb84ce0f8c70589c8815300047208e3d0152031622b801081670f9408983f900023ba41e98279019201a414b86ad0d5e38f472380b30196174406880c5043e34dc50240c58002272400c83a10189032e50c89c100b603167148010816709e41f280011dd2044c0a483d3012e285405987cf043d02a61d08a0101522812059c27907ca00044e782211391012637e87090c6a02cc72083e504f203240348e3d00620004062808f07da0122062c001008a01260088465009102ce13c87090c6a00047748296814300c447183e504f2028433382dc815709e4050c00109d23a8a018c26907ca09e401880a10e9a0f4c35686b51c821aac05580ad03f605b42ab8e49070902b61f28279019201a400e860300220edc22a83fd069602947cc8a6a81570f9413c80a10e9a1ab472080c900d21ad43558001015607ec0b68411076e0d3c008842514f902ae1f2827901421d343568e41019201a41ff809f0d6a1aac13483d30062028c1db80110c0600cc7cc845314b100ce1f782a1075200cc10240a388aa0b741fe834b0c06295c27e8c7b02950286050801d014200c41f28001002213440518011076e09e41f283f907fa0f1c1a58057029602944838915040e0a2c35682a31c821b8c2c480c9072a01a415e874e814b0fc421c82a71bca0fca050c0310002134405080a5157e09e41f2874d0d5a)) (q (ReplayFast.packedGroup 6 0x1544a0892f1a3e132c4734055800200fa022c001120a29bc838859302f60112028c00100a1011e00082be8083000453a800104d6010448240398036013c0238001120a00e4537404f8036013402780010482324c06e803f00a301d4473404f80022734482826900810136000891f007e29d2023c001007e07e448840439a6e24ba00dc00107d2013400d804304de011c1e9820b14d1011e0008046809b006c0218279204e00042ee861b000e24fc025cc7311cd010e0008a3f123e01bc021903515c1010e000801b147e247c02189eb00962b34000825d15860a0c03785d11c4e0b7c3328669152a0824342869305160264024898504860944058800e8097000448f8a3f13d60a0c81183dd02d6159413785d10d1618fc1048fd71cb1010e000803d000e006c2ee861a807b000448f401b8002010c00d803d14ce000410582df14d228c43078224808b09dc7b98e268087000401e8267008600f4022826700810116000801b007a0114023c20b12850116307800108620894488401b8002006c533803d0036099c0008043928201061f483d2803700f400d800104ce23e413c83e9052e10c435686b11462390431780c705c200041f8828b14ca074c0208a55013206dc07989bd1bca003c76a8f650e5a2582020c001046e29940e985690766034c096847d09022584525824300c206dc125401b807a006c00083e704ce0f4c0c3893e803700f4000826707d20f4c00d84311221006e13383e907a600044a18001127e0fa413b826703a60a5c35882370c5e14f40db80f311ce0104497801b001e01d476a80df11a1010600085690766034c096847d090223444958243200100f6000803d123e013c51f403d80022b84000891f147e389c334864d0d26000451f891f00de0a0c1f889eb1dc61324455403980de0c4201bc001000e247a00acd2109fa005201ac28d0bae168c0d081208067175c1f883d71d0213f402b861a802b005411140318486040c7d3821d1dae02d4745401f898a12f4107401d86ba138200ac4010029006600c8a22802b097c072400b84722542002c1d103b500060008031002a00744e283e5000a27bc137800b002200ac09889e680170074018800513de000420e89c4800b00c400e88df002a000417289ed000a0fbc18189e707b201344db82a108ba002a002c031003a237c00a82e513da0d4c1f28011000a328437e8e41067e26dc286801d0062237c1f2801505ca27b41a9801119421bf4720833f136e1c0c3268042803b005400e8035002a0074172801f00620044019825d006e0f2c03e403787c2248c48c83db076a0fe2019c01105ca019200ec033003a00c400a8033006e01041f7801f0bae052c1b580390c020d64109839a807333cc1f28039025200f2020c3e5003a062a01bc01500660fbc00f80310606036401b82a107ca04dc1a983fd0e160ce41d44037874e246a019c01f002a00c4000801107c20e840198037079600e401e8fc91d0a093a01ecac50a3e2b1a01cccf3041a2b3a01bc9211246246c1f8801b1c0a12ec1a589191f92093c00781f705960aba019c01f00220e8400a8031006600dc052834b06b210ec1fe4037959e318c22a40338742246c650834b0149007e00a801f006600d6275882b207a06f2019c01f0dfa1b8c7208015006200441f083f10296180c275834106c201a415e8041019209cc02a85891f420e5412e8c62803f1bfc72386fd1c820054018801f00663e6428280370a0d00ce00f80330e0218bc37e8e41002a00c40008303006a29dc2828acf09f6348422e85690b1208b454b40358dfa39041f2833f06060fbc06c82a1071a0f94380862f0dfa39040058a3b003210d451584150ad209fc2e780c9090201a42128a388017052c1b5828d09fa002c166830d1e1210fc262870b0322356200fc01500660fbc37f8e470c7e1a2c37e8e410bae00c4000892111fe1dac01b83e504da248c181891b07b20ef42b4814b0c020d841be80930122003c00f803511e606dc141816b02f2032406f81d500e22324028805d0ddd00ce37e8e41002a00c400883e1007200cc19f803d0a3e3e64282403d9f32290a019c03900220f8437e8e41002a00c400080f3067e31741f8803300360294153800f06b214140db801914563b5424e872d12b100ce00886fd1c823174380862f18c600cc53b8505152e2b3c690818d0ad2162407d85cb0472261a019cc6307e2004437e8e4118ba0f8419f87010c5e1c0c32686ff0c7e0d4c0218a3b0fbe006451583d9039e0a2c0498091006628e41ac807f0106000c035806d01be00f2021c14b1a4213f40c6800909b2103201cc0110dfe391c34586fd1c8200540188001124223fc01b8c5d04da248c48580f300720edc6f28099001e010c47981b702d63b540bc80df1191010e05880db0216068c02381bb0182357446440398dfa390437f8e47124200dc491801118ba242c145826d0e0218bc31f868b12360f641d78569039e077415583f1006624641ac832d095e13146a3821911e500ce16c8481092a04440ec8d52802b00cc00880390dfa00c400a83e508a600744f3403380721bf40198031002a237c1d083cb13ce09744f24039806600c400a89f1050e237c1f28e411c7a0cfc06489b700d238a402d4033806200544f888df07ca00044f68353007201dc02280328073) (ReplayFast.packedGroup 6 0x260018fbb002100160018011000a013405d800f005e00fc021800900f200042c0817f199238b467c85c51c6a3ecc0a38d67004a362a017c00f009a02ec002800300222eb40178e491e72112c76e857f0752106c05f402f800200da007c001000a000c0088615001e0f0c838400f800a1854001801100560004002861b0b0205fc0078001009a02ec002858102fe33b46ed8cb9005e000c00886150c3637846ee859f0b46013c6c880eb1aee34ac08f80391321013e6f08119009e06cc6cd404f800233446cd8d770a6a1b146e9820305f62b0c4fb8a8100662bf2017c0030022001430a83ef009a02ec030805f01d600bc022c2a51e2d00be000861507de17c430d85010b0205fc695804519da015c0c1817309da09f4774808b1bd216247a88d770d62117c017862f080e1cac34080fd023e172201bc58104b5001e0008037000e2414473893f128209e42b28f30807700ac2c0400f8a62366a002c001000a003c1ce803e801f00142f58e77088e000c008800f01760cc4025400f800a3b3c00080051cee12bc01b8007009224fc13c82911bbe30cc6cf86b3036e18c4007892b09020bf4288400f8006065c0084005801e10fc2ea80030022001430785250a3217bc02680bb00761c740258f391efe0ea423487330042100c10d84ac8097160c1b585490cbd00ee244830f062a0ea479c87330b3a160a002c00f087e000c008861907de00ec0dd81b702b20a3424a8e9f051a175406180b5000900ee0018011001e10fc079803b009e012a01dc43f08861274078846b201600ea002c0af03820012027c0bb00c204d2007c00100060044026800f20e2010c05b828e801f003c2ea80030022013c361825280af00044f5816f14e9013e02b8003009e14d4295832c80530efc35083eb00510106000804080af003c00180110c32015c181825280af186402c8057036d0166001804e80af000c00883ef0baa13f415081650691013e6c98d951b1a0bd402b400f809a02ec001801100be013c18483a9001e0ad41568062809f013405d804f00c2010c001801100b2148429a8f0a80b7000434d868b120a239c19988d080b3000c16c80578002364c6ca8d8d195e1ae41bb8e6a809f018402180f30006004430c83ef009e0c241d28cd706d6018a027c0010376000c0088f391b26342c6ca8d8d195e078c241837713350136001801100970364061404980021aa2022c1b51b35010e000838b14ea08e44c24041920a247c488842b056500fe0008905046e247a01dc15d08da059a01cc3bf133500c6000890500862502014c59118410066000855a802b00044358649151a0e8c593400b858e11041d4400980020c12001c00303a600640268009038e003471d40098002000c02a88e704d2015a001c001000629d4000800307d200244e6874d0d5a390471e8fd91ba201a43018a8c801300040018905000e00641c48a750c3618641f489cd04d239140348d2107e213f40a582a71afa0024206400380020054001826f003200e4005907104f200a414986ad1c7a00c42b2803384de02741494031800200fc81e8aba8017000c2b280190072005400185dd001600a40188237006609e416d8001041626bc587804104ba2bfa019c23707d2102c32440298002177411b82790416252c509803313fd002e0008019046e0fa413c800b11a2353c014892b12860ee42c78c208017000413c823711ce00ec16d86b1125e18bc12e892b0772002a018c2890366040c12180290c2a371c76b80310a9a12442bf403f84f633da01cc015000600042ee861b000e24fc13c804a802b000448f800304de177400c8565002a00e457086150b1e27ac27f8fab07ba1d4c56686830c5e097456183b90092171c4c2847d036640ea01cc0390002000c2ee80150aca00644f58029130a037c0758033007d01061dc804900161a1c39c403f80022b342c083b31aad00a6276828d0366040c1218285190606a42d083cf02b5005630d80368007000c00a8029041600e2014c20b0002006448f80010be20b842c783e7000213bc4f58001050e17d4648875100d21a2c34d8efd130a048c21e8088803709e474440158002082c56f4003800240c400c8389003600545708b2705c2284c11b826704f203cc1f482df1f4a2aec35686af0d66390434586851fb201a42778efd135e037c0248aff06ba000c014807b02f230540b486d6802b000400a803f000241c400c8039000234842c483f104ce0fa402c8f510d6218bc66a82a7154d00560008019002a2b7c50883e904f208dc7d286ad1c8213d47ec401581e6010400083e90032045414683891a4216240228a0f046e1d3432486af0d6201a4345862f002a33543488265161605a40338154808b000400c8d2104f20fa41338115000e0a341c48e45052e01a4356801502a6099421f8169008a090c1b68162808b13f4690827904ce08dc0dd81af042236646ca8b851a16140c33c81d71b85010600c8115071234841f88045054e0102022c00113d62b740dd8985053a1cb2020cd210b360fc407d8ed8807f0b7c55c403980020b7c54a401b8002250448f89430002239c0008279011a1ac431780191a420fc42c48cd5054e24ba00cc001003600e400c803f11f100e600d8039009e00040228041008e00fc000826b00af24441f4823101710116000804d008a))) (q (q (ReplayFast.packedGroup 5 0x3440118087002607d47ab865d091a01ac00a40258006004400280bd001e002c2c082551c650086000822705b2123c24980ed048e07d40108e4902fe332467c8c5f1ace004c04380231eae033402b865d1de209e4246863d002a01ac02940218b02095479c83070751007e00480050016003c001801119a600ec1238e490033055c00c401d80020854566400f8002002400280c1044e002c00f80210b0205fc00e8e3518be38b41218301001e2a045758afd04f20b6a010c00b000a02f4001801106ca009c32f401f800a0304001801120c6002c0048005044e0d74003401d9c6a317c71683010041002e00485eb1cee111c00180c48013000400280c1017a089c00180110012186c30a83ef003a01142c0817f001614bc28c8531024200846158db905fa36ba005c001003a002430a8005018202f4113858102fe002c00f8021004a00a462c82fb189900a618082fd1c3500966298e2505fe3852010c001158627dc5408afd153e09e4019401f86b6186a00ec0030022002430d801d0c29002e001801103ea090c0b9810f036a36fc6598ce51ade04943624009800600440048e490aea115a004c0090c32001405e80030022002c21f8525009617ba005c0010012186400280c1044e002c2f78313035a0cac01a832315862a044958aeb15fe36b42b4886b00f630aa005c0090c32001407980c1044e155c0058253003e090c012804904f20a54359864d005200d41a5853502c203d40108040805300045408a9f01c62bfa012c001159a2b0c57080291529007e30c800f009209e414a86af0d661a2c34d864d003e016c01a834b0a6a00862a2808306020be46d0401f800227dc54083331321003e000891f159a2b0c1ab8984801719cc79180050182000c008800b0042053a004c00300220c0c3078005017a000c008802f001210fc22180f109710026000802f000a00242f7832b0c1e000c00880f30182003c123802d08ba0092007c005001217bc3078003002203cc06080bd0486007c007403585e20bbc01a82f705e637f201ac2ff1bad00be00280090bde0cac30780c1017a000c008814f087e04d4121800b0bfe083c25482cc801700140018011017a3eea004c0010c1e001407985af018202f400180111e46002412984430016091c0dd802d0242168c1d4833d004a00d412f8184804b00040dd810f182615144c8400b9e46183c00280bd018216bc004844304a619cc2ab800300220fbc0798243001e16242fd85ff00160e7c00083a502560f545618a81153e02040c88204801706dc0ba800b02c20f5408b400f87523484005c1b718cd00263398f230006004400480210015) (ReplayFast.packedGroup 3 0x9d4134816b1dc2155425780690bde050400b8348804300140ef8002803f41a40074003800601ca00cc001000e002c01e8e4b1f55005e2ea829f1e750036130801703d5002e00f800b003208c402a80148017001400f822700aa08ec005800d1926003c00980dd00e9007e0238004803b0a242d2810c800300042154019800241c200ac0011221004e00088f880230004497400f8002239a005c00111a100260008940800f00044a140058002000c0088005044e02f40608009001e002c003801f00420094724817f199233e462f8e2d003a3ba413c82950d5e391c01880130032091a009cee904f22ffc11382950d5a)) (q (ReplayFast.packedGroup 2 0x76a005c0050002090464980dd007a01440094007800200140018423000e0fac01e8279001609ac4a5801b06f60042000c00100220064015800280030004004803d002a09d42634001802a003c00383eb007a0a0400085f50eae18d400f400f802a000c0108013001e001401e800b04921ab4357868b07de) (ReplayFast.packedGroup 1 0xa01540028001038e000c12081ef016a00348308007001215c40058289003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29252 : (runProg 6 (evenMask 217) (s29252,get4 s29252 0) p29252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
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
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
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
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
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
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h60 h64 h74 h76 h78 h80 h94 h102 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u70 := (R (R (R u78 (R (R Z722 u74 74) u77 77) 78) u94 94) u110 110)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have good : Claims4 f s29252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4422,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1376,(R Z5490 u86 86),Z1376,Z1376⟩,⟨(R u49 Z2490 49),(R Z6708 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3246,(R Z7750 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4656 u112 112),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1566 29),(R Z5612 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u60 Z2645 60),(R Z7107 u24 24),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3506⟩,⟨⟨Z962,(R Z4831 u72 72),Z962,Z962⟩,⟨Z1838,Z5788,Z1838,Z1838⟩,⟨Z2840,Z7492,Z2840,Z2840⟩,Z3760⟩,⟨⟨(R (R Z1121 u6 6) u24 24),(R Z5366 u96 96),(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),Z6444,(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,⟨(R Z2995 u124 124),(R Z7611 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R (R Z4030 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4490,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1410,Z5515,Z1410,Z1410⟩,⟨(R u113 Z2515 113),Z6809,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3319,(R Z7818 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z524 15),Z4690,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5668,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2681,(R (R Z7208 u74 74) u108 108),Z2681,Z2681⟩,Z3575⟩,⟨⟨Z997,(R (R Z4855 u72 72) u96 96),Z997,Z997⟩,⟨(R Z1869 u108 108),Z5862,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2875,Z7514,Z2875,Z2875⟩,Z3818⟩,⟨⟨Z1187,Z5402,Z1187,Z1187⟩,⟨Z2235,(R Z6508 u108 108),Z2235,Z2235⟩,⟨Z3043,(R (R Z7645 u24 24) u108 108),Z3043,Z3043⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4529 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u76 Z1442 76),(R Z5538 u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u113 Z2550 113),Z6848,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3359⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4731,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1788 u39 39),(R Z5711 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u102 Z2772 102),(R (R Z7272 u74 74) u108 108),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3639⟩,⟨⟨Z1022,(R (R Z4896 u72 72) u112 112),Z1022,Z1022⟩,⟨(R u103 (R Z2024 u101 101) 103),(R Z6028 u64 64),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2893,Z7537,Z2893,Z2893⟩,Z3874⟩,⟨⟨(R u29 Z1260 29),(R Z5429 u86 86),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u60 Z2259 60),Z6572,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3067 60),(R (R Z7677 u24 24) u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩,(R Z4332 u86 86)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4564,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1495 93),Z5575,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2589 49),(R Z7039 u74 74),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3430⟩,⟨⟨Z900,(R (R Z4803 u72 72) u86 86),Z900,Z900⟩,⟨Z1822,(R (R Z5746 u96 96) u112 112),Z1822,Z1822⟩,⟨(R u103 Z2816 103),(R Z7332 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3715⟩,⟨⟨Z1038,(R Z5335 u112 112),Z1038,Z1038⟩,⟨Z2083,Z6252,Z2083,Z2083⟩,⟨(R u60 Z2957 60),Z7555,(R u60 Z2957 60),(R u60 Z2957 60)⟩,(R (R Z3992 u72 72) u86 86)⟩,⟨⟨Z1329,(R Z5452 u86 86),Z1329,Z1329⟩,⟨(R u45 Z2383 45),(R Z6644 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3181 u64 64),Z7720,(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R Z4378 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1383,(R Z5495 u86 86),Z1383,Z1383⟩,⟨(R u49 Z2497 49),(R (R Z6757 u74 74) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3260,(R Z7769 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u1 Z420 1),Z4668,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1590 93),(R Z5643 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2660,(R Z7121 u108 108),Z2660,Z2660⟩,Z3527⟩,⟨⟨Z970,(R Z4837 u72 72),Z970,Z970⟩,⟨Z1848,Z5842,Z1848,Z1848⟩,⟨Z2852,(R Z7500 u64 64),Z2852,Z2852⟩,Z3764⟩,⟨⟨(R Z1169 u24 24),(R Z5371 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2189,(R Z6456 u24 24),Z2189,Z2189⟩,⟨Z2999,Z7625,Z2999,Z2999⟩,(R Z4041 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4495 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1414,Z5520,Z1414,Z1414⟩,⟨(R u113 Z2521 113),(R Z6823 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3326,(R (R Z7826 u64 64) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z531 15),(R Z4695 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5689,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2714 113),(R (R Z7214 u64 64) u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3596⟩,⟨⟨Z1004,(R Z4862 u72 72),Z1004,Z1004⟩,⟨(R u102 (R u70 Z1966 70) 102),(R Z5964 u74 74),(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨Z2880,Z7518,Z2880,Z2880⟩,Z3824⟩,⟨⟨Z1196,Z5407,Z1196,Z1196⟩,⟨(R Z2239 u108 108),Z6524,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3047 u124 124),(R (R Z7659 u24 24) u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩,(R Z4294 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z4533 u96 96) u112 112),Z141,Z141⟩,⟨(R u29 Z1468 29),Z5545,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2555 113),(R Z6856 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3393⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z4788 u72 72) u96 96),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u103 Z1797 103),(R Z5716 u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2787,(R (R Z7291 u64 64) u74 74),Z2787,Z2787⟩,Z3645⟩,⟨⟨Z1026,(R Z5315 u86 86),Z1026,Z1026⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z6192 u74 74),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u113 Z2921 113),Z7541,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3878⟩,⟨⟨(R u93 Z1286 93),(R Z5436 u86 86),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2300 45),Z6588,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7687 u24 24) u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩,(R (R Z4350 u86 86) u112 112)⟩⟩,⟨⟨⟨Z300,(R Z4571 u112 112),Z300,Z300⟩,⟨(R u29 Z1502 29),(R Z5580 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2603 113),Z7082,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3464⟩,⟨⟨Z924,(R (R Z4809 u72 72) u86 86),Z924,Z924⟩,⟨Z1826,Z5768,Z1826,Z1826⟩,⟨Z2820,(R (R Z7342 u24 24) u64 64),Z2820,Z2820⟩,Z3722⟩,⟨⟨Z1042,Z5346,Z1042,Z1042⟩,⟨(R u109 Z2116 109),Z6284,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2962 60),(R Z7567 u24 24),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R Z4003 u72 72)⟩,⟨⟨Z1348,(R (R Z5458 u86 86) u96 96),Z1348,Z1348⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6664,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R Z3205 u110 110),Z7727,(R Z3205 u110 110),(R Z3205 u110 110)⟩,Z4397⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4452 u112 112),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1395,(R (R Z5501 u86 86) u112 112),Z1395,Z1395⟩,⟨(R u113 Z2507 113),(R Z6778 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7789,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z469,(R Z4674 u112 112),Z469,Z469⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5656 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2667,Z7165,Z2667,Z2667⟩,Z3538⟩,⟨⟨Z984,(R (R Z4844 u72 72) u112 112),Z984,Z984⟩,⟨Z1856,Z5848,Z1856,Z1856⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7504 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3771⟩,⟨⟨Z1177,(R Z5377 u112 112),Z1177,Z1177⟩,⟨Z2205,(R Z6476 u24 24),Z2205,Z2205⟩,⟨(R u60 Z3006 60),(R Z7635 u24 24),(R u60 Z3006 60),(R u60 Z3006 60)⟩,(R Z4045 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4507,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u60 Z1420 60),(R Z5527 u112 112),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u49 Z2525 49),(R Z6832 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3335,Z7835,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z546 76),(R Z4704 u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1736,Z5694,Z1736,Z1736⟩,⟨Z2743,(R (R (R Z7231 u24 24) u74 74) u108 108),Z2743,Z2743⟩,Z3616⟩,⟨⟨(R Z1011 u24 24),(R Z4885 u72 72),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u103 Z2010 103),Z5988,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2884,Z7522,Z2884,Z2884⟩,Z3830⟩,⟨⟨Z1200,Z5417,Z1200,Z1200⟩,⟨Z2244,Z6536,Z2244,Z2244⟩,⟨Z3051,(R (R Z7666 u24 24) u64 64),Z3051,Z3051⟩,Z4306⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4538 u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u29 Z1473 29),Z5550,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2574,(R Z6863 u108 108),Z2574,Z2574⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4794 u72 72) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1808 103),(R Z5736 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2794,Z7310,Z2794,Z2794⟩,Z3656⟩,⟨⟨Z1030,(R (R Z5322 u86 86) u112 112),Z1030,Z1030⟩,⟨Z2049,(R Z6212 u74 74),Z2049,Z2049⟩,⟨(R u113 Z2934 113),(R Z7545 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3882⟩,⟨⟨Z1304,(R Z5441 u86 86),Z1304,Z1304⟩,⟨(R u109 Z2318 109),(R Z6604 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7706,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R Z4354 u86 86)⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4586,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u29 Z1509 29),(R Z5601 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2613 113),Z7086,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3489⟩,⟨⟨(R Z933 u66 66),(R Z4814 u72 72),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1830,Z5773,Z1830,Z1830⟩,⟨(R u103 Z2827 103),(R Z7376 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3729⟩,⟨⟨(R u29 Z1057 29),Z5353,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2133,(R Z6400 u64 64),Z2133,Z2133⟩,⟨Z2979,(R Z7576 u24 24),Z2979,Z2979⟩,(R Z4010 u72 72)⟩,⟨⟨(R (R Z1358 u74 74) u94 94),(R (R Z5463 u86 86) u96 96),(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6680,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3211,Z7733,Z3211,Z3211⟩,(R Z4401 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4470 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1406,(R Z5508 u86 86),Z1406,Z1406⟩,⟨(R u113 Z2511 113),(R Z6799 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R Z7802 u64 64) u108 108),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4678,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5661 u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2677,(R Z7204 u74 74),Z2677,Z2677⟩,Z3560⟩,⟨⟨Z989,(R (R Z4849 u72 72) u96 96),Z989,Z989⟩,⟨(R Z1865 u108 108),(R Z5855 u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2871,(R Z7510 u24 24),Z2871,Z2871⟩,Z3794⟩,⟨⟨Z1182,Z5397,Z1182,Z1182⟩,⟨Z2212,(R (R Z6492 u24 24) u64 64),Z2212,Z2212⟩,⟨Z3037,(R Z7639 u24 24),Z3037,Z3037⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4516 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u60 Z1428 60),(R Z5532 u96 96),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u49 Z2530 49),(R Z6841 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3351,Z7846,Z3351,Z3351⟩⟩,⟨⟨(R Z564 u79 79),Z4714,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u102 Z1755 102),(R Z5700 u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2762,(R Z7245 u74 74),Z2762,Z2762⟩,Z3620⟩,⟨⟨Z1017,(R Z4890 u72 72),Z1017,Z1017⟩,⟨(R u103 Z2020 103),Z6008,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2888,Z7531,Z2888,Z2888⟩,Z3864⟩,⟨⟨(R (R Z1252 u72 72) u96 96),(R Z5424 u86 86),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u60 Z2250 60),Z6556,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3060 60),(R (R Z7670 u24 24) u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩,(R Z4318 u86 86)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4550 u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1489 93),Z5570,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2579 49),Z6871,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3418⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4799 u72 72) u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,(R Z5741 u96 96),Z1818,Z1818⟩,⟨Z2809,Z7317,Z2809,Z2809⟩,Z3690⟩,⟨⟨Z1034,(R Z5329 u96 96),Z1034,Z1034⟩,⟨(R u103 (R u102 Z2057 102) 103),(R Z6228 u74 74),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u60 Z2947 60),(R Z7550 u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩,Z3959⟩,⟨⟨Z1321,(R Z5447 u86 86),Z1321,Z1321⟩,⟨(R u45 Z2330 45),(R Z6628 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7712 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4366 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u72 72) u79 79),Z4651,(R (R (R Z347 u69 69) u72 72) u79 79),(R (R (R Z347 u69 69) u72 72) u79 79)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5606 u96 96),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2617 113),Z7092,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3498⟩,⟨⟨Z957,(R (R Z4821 u72 72) u112 112),Z957,Z957⟩,⟨Z1834,Z5778,Z1834,Z1834⟩,⟨Z2831,(R Z7396 u64 64),Z2831,Z2831⟩,Z3741⟩,⟨⟨(R (R Z1116 u6 6) u24 24),Z5359,(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,⟨Z2156,(R Z6424 u108 108),Z2156,Z2156⟩,⟨Z2991,(R Z7587 u64 64),Z2991,Z2991⟩,(R Z4025 u72 72)⟩,⟨⟨Z1368,(R Z5471 u86 86),Z1368,Z1368⟩,⟨(R (R Z2458 u16 16) u64 64),Z6696,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3237,(R Z7741 u108 108),Z3237,Z3237⟩,Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4426 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1377,(R Z5492 u86 86),Z1377,Z1377⟩,⟨(R u49 Z2493 49),(R Z6712 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3255,(R Z7751 u108 108),Z3255,Z3255⟩⟩,⟨⟨(R (R (R Z379 u6 6) u16 16) u24 24),Z4659,(R (R (R Z379 u6 6) u16 16) u24 24),(R (R (R Z379 u6 6) u16 16) u24 24)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5633 u112 112),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u60 Z2646 60),(R Z7108 u24 24),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3510⟩,⟨⟨Z967,(R Z4832 u72 72),Z967,Z967⟩,⟨Z1839,(R Z5838 u112 112),Z1839,Z1839⟩,⟨Z2841,Z7493,Z2841,Z2841⟩,Z3761⟩,⟨⟨Z1148,(R Z5367 u96 96),Z1148,Z1148⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z6448 u64 64),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨(R Z2996 u124 124),(R Z7612 u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R (R Z4031 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4491,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1411,(R Z5516 u112 112),Z1411,Z1411⟩,⟨(R u113 Z2517 113),(R Z6811 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3320,(R Z7819 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z525 15),Z4691,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5670,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2682 49),(R Z7209 u74 74),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3585⟩,⟨⟨Z998,(R (R Z4857 u72 72) u96 96),Z998,Z998⟩,⟨(R Z1870 u108 108),(R Z5864 u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2876,(R Z7515 u108 108),Z2876,Z2876⟩,Z3820⟩,⟨⟨Z1190,(R Z5403 u112 112),Z1190,Z1190⟩,⟨(R Z2236 u108 108),Z6512,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3044,(R Z7646 u24 24),Z3044,Z3044⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4530 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u76 Z1447 76),(R Z5540 u96 96),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u113 Z2551 113),(R Z6849 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3363⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R Z4784 u72 72) u86 86),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1789,(R (R Z5712 u96 96) u112 112),Z1789,Z1789⟩,⟨(R u102 Z2774 102),(R (R Z7273 u74 74) u108 108),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3641⟩,⟨⟨Z1023,(R (R Z4897 u72 72) u112 112),Z1023,Z1023⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6120,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u49 Z2895 49),(R Z7538 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3875⟩,⟨⟨(R u29 Z1261 29),(R Z5430 u86 86),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2264 u12 12),(R Z6576 u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u60 Z3068 60),(R Z7680 u24 24),(R u60 Z3068 60),(R u60 Z3068 60)⟩,(R Z4343 u86 86)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4566,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R u93 Z1497 93),Z5576,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2590 49),(R (R Z7041 u24 24) u74 74),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3460⟩,⟨⟨Z901,(R (R Z4806 u72 72) u86 86),Z901,Z901⟩,⟨Z1823,(R Z5748 u96 96),Z1823,Z1823⟩,⟨Z2817,(R (R Z7336 u24 24) u108 108),Z2817,Z2817⟩,Z3716⟩,⟨⟨Z1039,Z5338,Z1039,Z1039⟩,⟨(R u45 Z2084 45),Z6260,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2958 60),(R Z7556 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R Z3994 u72 72)⟩,⟨⟨Z1330,(R Z5453 u86 86),Z1330,Z1330⟩,⟨(R u45 Z2385 45),(R Z6648 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3182 u64 64),(R Z7722 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R Z4379 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4447,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1388,(R Z5497 u86 86),Z1388,Z1388⟩,⟨(R u49 Z2500 49),Z6766,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3261,(R Z7775 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u65 Z447 65),Z4671,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1592 93),(R Z5645 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2661,(R Z7130 u108 108),Z2661,Z2661⟩,Z3528⟩,⟨⟨Z979,(R (R Z4838 u72 72) u96 96),Z979,Z979⟩,⟨Z1850,(R Z5843 u112 112),Z1850,Z1850⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7501 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3765⟩,⟨⟨(R Z1170 u24 24),(R Z5372 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2197,(R Z6460 u24 24),Z2197,Z2197⟩,⟨(R u60 Z3000 60),(R Z7631 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4496 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1415,(R Z5521 u96 96),Z1415,Z1415⟩,⟨Z2522,(R Z6826 u24 24),Z2522,Z2522⟩,⟨Z3328,(R Z7830 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z536 u12 12),(R Z4696 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1712,Z5691,Z1712,Z1712⟩,⟨(R u113 Z2720 113),(R (R Z7215 u24 24) u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3613⟩,⟨⟨Z1005,(R (R Z4863 u72 72) u112 112),Z1005,Z1005⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5980,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z2881,Z7519,Z2881,Z2881⟩,Z3825⟩,⟨⟨Z1197,(R Z5408 u112 112),Z1197,Z1197⟩,⟨(R Z2240 u108 108),Z6528,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3048 u124 124),(R (R Z7660 u24 24) u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩,(R Z4295 u112 112)⟩⟩,⟨⟨⟨Z147,(R (R Z4534 u96 96) u112 112),Z147,Z147⟩,⟨(R u29 Z1469 29),(R Z5546 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2556 113),Z6857,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3394⟩,⟨⟨Z830,(R Z4789 u72 72),Z830,Z830⟩,⟨(R u103 Z1798 103),(R Z5732 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2789,Z7307,Z2789,Z2789⟩,Z3647⟩,⟨⟨Z1027,(R (R Z5316 u86 86) u96 96),Z1027,Z1027⟩,⟨Z2030,(R Z6200 u74 74),Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z7542,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3879⟩,⟨⟨(R u93 Z1287 93),(R Z5437 u86 86),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2303 45),Z6592,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7696 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩,(R (R Z4351 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4572 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u29 Z1504 29),Z5582,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2604 113),(R Z7083 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3465⟩,⟨⟨(R (R Z930 u66 66) u86 86),(R (R Z4811 u72 72) u86 86),(R (R Z930 u66 66) u86 86),(R (R Z930 u66 66) u86 86)⟩,⟨Z1827,(R Z5769 u112 112),Z1827,Z1827⟩,⟨(R u103 Z2821 103),(R Z7346 u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3724⟩,⟨⟨(R u29 Z1044 29),(R Z5347 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2121 109),Z6288,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2964,(R (R Z7571 u24 24) u108 108),Z2964,Z2964⟩,(R (R Z4005 u72 72) u96 96)⟩,⟨⟨(R (R Z1354 u74 74) u94 94),(R (R (R Z5459 u86 86) u96 96) u112 112),(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6668,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7729 u64 64),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4462,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1396,(R (R Z5502 u86 86) u112 112),Z1396,Z1396⟩,⟨(R u113 Z2508 113),(R Z6794 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7797 u108 108),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z479,(R Z4675 u112 112),Z479,Z479⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5657 u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2673,(R Z7174 u74 74),Z2673,Z2673⟩,Z3540⟩,⟨⟨Z985,(R Z4845 u72 72),Z985,Z985⟩,⟨Z1857,Z5849,Z1857,Z1857⟩,⟨Z2867,(R (R Z7505 u24 24) u108 108),Z2867,Z2867⟩,Z3773⟩,⟨⟨Z1179,Z5378,Z1179,Z1179⟩,⟨Z2209,(R Z6484 u24 24),Z2209,Z2209⟩,⟨(R u60 Z3009 60),(R (R Z7636 u24 24) u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4510,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u60 Z1422 60),Z5528,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u49 Z2526 49),(R Z6838 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,(R Z7836 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z547 76),(R Z4706 u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1737 u38 38),Z5696,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2749,(R (R Z7235 u24 24) u74 74),Z2749,Z2749⟩,Z3617⟩,⟨⟨(R Z1014 u24 24),(R Z4887 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 Z2011 103),Z5992,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2885,Z7523,Z2885,Z2885⟩,Z3854⟩,⟨⟨Z1234,(R Z5418 u86 86),Z1234,Z1234⟩,⟨(R u60 Z2245 60),Z6540,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3054 60),(R (R Z7667 u24 24) u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩,Z4310⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4539 u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1476 29),Z5566,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2575,(R Z6866 u108 108),Z2575,Z2575⟩,Z3412⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4795 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1809 103),(R Z5737 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2796,Z7312,Z2796,Z2796⟩,Z3665⟩,⟨⟨Z1031,(R Z5325 u86 86),Z1031,Z1031⟩,⟨Z2050,(R Z6216 u74 74),Z2050,Z2050⟩,⟨(R u113 Z2939 113),(R Z7546 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3883⟩,⟨⟨Z1307,(R Z5442 u86 86),Z1307,Z1307⟩,⟨(R u109 Z2320 109),Z6608,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7709,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4355 u86 86)⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4587,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1553,(R Z5602 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2614 113),Z7087,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3493⟩,⟨⟨(R (R Z934 u66 66) u86 86),(R (R Z4815 u72 72) u96 96),(R (R Z934 u66 66) u86 86),(R (R Z934 u66 66) u86 86)⟩,⟨Z1831,(R Z5774 u112 112),Z1831,Z1831⟩,⟨Z2828,(R Z7381 u108 108),Z2828,Z2828⟩,Z3733⟩,⟨⟨(R u93 Z1083 93),Z5356,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2136,Z6408,Z2136,Z2136⟩,⟨Z2982,(R (R Z7577 u24 24) u64 64),Z2982,Z2982⟩,(R Z4011 u72 72)⟩,⟨⟨(R (R Z1359 u74 74) u94 94),(R Z5466 u86 86),(R (R Z1359 u74 74) u94 94),(R (R Z1359 u74 74) u94 94)⟩,⟨Z2446,Z6684,Z2446,Z2446⟩,⟨(R Z3233 u64 64),(R Z7734 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4402 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4471 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1407,Z5509,Z1407,Z1407⟩,⟨(R u113 Z2512 113),Z6801,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7805,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4679,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5662 u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2678 u124 124),(R Z7205 u74 74),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3564⟩,⟨⟨Z991,(R (R Z4852 u72 72) u96 96),Z991,Z991⟩,⟨(R Z1866 u108 108),(R Z5856 u112 112),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2872,(R (R Z7511 u24 24) u64 64),Z2872,Z2872⟩,Z3799⟩,⟨⟨Z1183,(R Z5398 u112 112),Z1183,Z1183⟩,⟨Z2215,Z6496,Z2215,Z2215⟩,⟨Z3038,(R Z7640 u24 24),Z3038,Z3038⟩,Z4258⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4526 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u60 Z1431 60),(R Z5535 u96 96),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u49 Z2531 49),Z6842,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3352,(R Z7848 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4718,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1762 u66 66),(R Z5701 u112 112),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u102 Z2763 102),(R (R Z7247 u64 64) u74 74),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3632⟩,⟨⟨Z1019,(R Z4892 u72 72),Z1019,Z1019⟩,⟨(R u103 Z2021 103),Z6016,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2889,(R Z7532 u108 108),Z2889,Z2889⟩,Z3866⟩,⟨⟨(R (R (R Z1253 u72 72) u86 86) u96 96),(R Z5425 u86 86),(R (R (R Z1253 u72 72) u86 86) u96 96),(R (R (R Z1253 u72 72) u86 86) u96 96)⟩,⟨Z2253,Z6560,Z2253,Z2253⟩,⟨(R u60 Z3061 60),(R (R Z7671 u24 24) u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩,(R Z4322 u86 86)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4551 u96 96),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1490 93),Z5571,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2586 49),(R Z6873 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3422⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4800 u72 72) u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1819,(R Z5742 u96 96),Z1819,Z1819⟩,⟨(R Z2810 u39 39),Z7318,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3691⟩,⟨⟨Z1035,Z5330,Z1035,Z1035⟩,⟨(R u103 (R u102 Z2059 102) 103),(R (R Z6232 u64 64) u74 74),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u60 Z2949 60),(R (R Z7551 u64 64) u108 108),(R u60 Z2949 60),(R u60 Z2949 60)⟩,(R Z3986 u72 72)⟩,⟨⟨Z1322,(R Z5448 u86 86),Z1322,Z1322⟩,⟨(R u45 Z2332 45),(R Z6632 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7715 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4367 u86 86)⟩⟩,⟨⟨⟨Z360,Z4652,Z360,Z360⟩,⟨(R u29 Z1557 29),(R Z5607 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2626,Z7093,Z2626,Z2626⟩,Z3500⟩,⟨⟨Z958,(R Z4824 u72 72),Z958,Z958⟩,⟨Z1835,(R Z5779 u112 112),Z1835,Z1835⟩,⟨(R u103 Z2832 103),(R Z7489 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3756⟩,⟨⟨(R Z1117 u24 24),Z5361,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2157,Z6428,Z2157,Z2157⟩,⟨Z2992,(R Z7590 u108 108),Z2992,Z2992⟩,(R Z4026 u72 72)⟩,⟨⟨Z1369,(R Z5472 u86 86),Z1369,Z1369⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6700 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3242,Z7742,Z3242,Z3242⟩,Z4415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4427 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1380,(R Z5493 u86 86),Z1380,Z1380⟩,⟨(R u49 Z2494 49),(R Z6736 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3258,(R (R Z7753 u64 64) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z406,Z4666,Z406,Z406⟩,⟨(R u29 Z1568 29),Z5637,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u60 Z2648 60),(R (R Z7111 u24 24) u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3512⟩,⟨⟨Z968,(R (R Z4833 u72 72) u112 112),Z968,Z968⟩,⟨Z1845,Z5839,Z1845,Z1845⟩,⟨Z2843,(R Z7494 u108 108),Z2843,Z2843⟩,Z3762⟩,⟨⟨Z1161,(R (R Z5368 u96 96) u112 112),Z1161,Z1161⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6451 u24 24),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z2997,(R (R Z7617 u64 64) u108 108),Z2997,Z2997⟩,(R (R Z4032 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4492,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1412,Z5517,Z1412,Z1412⟩,⟨(R u113 Z2518 113),(R Z6817 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3323,(R Z7820 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z529 15),Z4692,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5671,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2693 49),(R Z7212 u74 74),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3589⟩,⟨⟨Z999,(R (R Z4858 u72 72) u96 96),Z999,Z999⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5865 u112 112),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2877,Z7516,Z2877,Z2877⟩,Z3821⟩,⟨⟨Z1193,Z5404,Z1193,Z1193⟩,⟨(R Z2237 u108 108),Z6516,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3045,(R (R Z7651 u24 24) u64 64),Z3045,Z3045⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4531 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z1453 76),(R Z5541 u96 96),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u113 Z2552 113),Z6850,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3385⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4786 u72 72),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R Z1791 u39 39),(R Z5713 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u102 Z2777 102),(R (R (R Z7277 u64 64) u74 74) u108 108),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3642⟩,⟨⟨Z1024,(R Z4903 u72 72),Z1024,Z1024⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6136,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u49 Z2902 49),(R Z7539 u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3876⟩,⟨⟨Z1278,(R (R Z5432 u86 86) u96 96),Z1278,Z1278⟩,⟨(R u45 Z2297 45),Z6580,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3072 60),(R (R Z7681 u24 24) u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩,(R Z4346 u86 86)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4567,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R Z5577 u112 112),(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u49 Z2591 49),Z7054,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3462⟩,⟨⟨Z902,(R (R Z4807 u72 72) u86 86),Z902,Z902⟩,⟨Z1824,(R Z5749 u96 96),Z1824,Z1824⟩,⟨Z2818,(R Z7340 u24 24),Z2818,Z2818⟩,Z3718⟩,⟨⟨Z1040,Z5342,Z1040,Z1040⟩,⟨(R u109 Z2110 109),(R Z6268 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2959 60),Z7559,(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R Z3998 u72 72)⟩,⟨⟨Z1335,(R (R Z5454 u86 86) u96 96),Z1335,Z1335⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z6652 u64 64) u108 108),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3183,Z7725,Z3183,Z3183⟩,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4450 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1391,(R Z5498 u86 86),Z1391,Z1391⟩,⟨(R u49 Z2505 49),(R Z6767 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,(R Z7776 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z452 65),Z4672,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1594 93),(R Z5646 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2664,(R Z7152 u108 108),Z2664,Z2664⟩,Z3531⟩,⟨⟨Z980,(R Z4842 u72 72),Z980,Z980⟩,⟨Z1851,(R Z5845 u112 112),Z1851,Z1851⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7502 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3767⟩,⟨⟨(R Z1172 u24 24),Z5375,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2198,(R (R Z6468 u24 24) u108 108),Z2198,Z2198⟩,⟨(R u60 Z3004 60),(R Z7633 u24 24),(R u60 Z3004 60),(R u60 Z3004 60)⟩,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4498,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u60 Z1417 60),Z5525,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2523 49),(R (R Z6828 u24 24) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3331,(R (R Z7831 u64 64) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z541 76),(R Z4702 u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1734 u38 38),Z5692,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2731 u101 101),(R (R Z7220 u74 74) u108 108),(R Z2731 u101 101),(R Z2731 u101 101)⟩,Z3614⟩,⟨⟨Z1009,(R Z4883 u72 72),Z1009,Z1009⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),(R Z5983 u24 24),(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨Z2882,Z7520,Z2882,Z2882⟩,Z3826⟩,⟨⟨Z1198,(R Z5410 u112 112),Z1198,Z1198⟩,⟨Z2241,(R Z6532 u64 64),Z2241,Z2241⟩,⟨(R Z3049 u124 124),(R Z7661 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R Z4296 u112 112)⟩⟩,⟨⟨⟨Z153,(R (R Z4535 u96 96) u112 112),Z153,Z153⟩,⟨(R u29 Z1470 29),Z5547,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2557 113),Z6860,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4792 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,(R (R Z5733 u96 96) u112 112),Z1799,Z1799⟩,⟨Z2791,(R Z7308 u24 24),Z2791,Z2791⟩,Z3649⟩,⟨⟨Z1028,(R Z5320 u86 86),Z1028,Z1028⟩,⟨Z2047,(R Z6204 u74 74),Z2047,Z2047⟩,⟨(R u113 Z2928 113),Z7543,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3880⟩,⟨⟨(R u93 Z1292 93),(R (R Z5438 u86 86) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2304 45),Z6596,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7698 u108 108),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩,(R (R Z4352 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4583,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u29 Z1505 29),Z5586,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2605 113),Z7084,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3467⟩,⟨⟨(R Z931 u86 86),(R (R Z4812 u72 72) u86 86),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1828,Z5770,Z1828,Z1828⟩,⟨Z2822,Z7350,Z2822,Z2822⟩,Z3725⟩,⟨⟨(R u29 Z1050 29),Z5351,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z2122 109),(R Z6292 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,(R Z7572 u24 24),Z2965,Z2965⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R Z1355 u94 94),(R (R Z5460 u86 86) u96 96),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6672 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R Z3208 u94 94) u110 110),Z7730,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4463,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1401,(R Z5504 u86 86),Z1401,Z1401⟩,⟨(R u113 Z2509 113),Z6795,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7800 u108 108),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4676 u112 112),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5658 u96 96) u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2675 u124 124),(R Z7202 u74 74),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3542⟩,⟨⟨Z986,(R Z4847 u72 72),Z986,Z986⟩,⟨Z1860,Z5852,Z1860,Z1860⟩,⟨Z2868,(R Z7506 u24 24),Z2868,Z2868⟩,Z3774⟩,⟨⟨Z1180,Z5380,Z1180,Z1180⟩,⟨Z2210,(R Z6488 u24 24),Z2210,Z2210⟩,⟨Z3011,(R Z7637 u24 24),Z3011,Z3011⟩,(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4512,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1424,Z5530,Z1424,Z1424⟩,⟨(R u49 Z2527 49),Z6839,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3339,(R Z7841 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z548 76),(R Z4707 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u102 Z1749 102),Z5697,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2752,(R (R Z7236 u24 24) u74 74),Z2752,Z2752⟩,Z3618⟩,⟨⟨(R Z1015 u24 24),(R Z4888 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u103 Z2012 103),Z5996,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2886,(R Z7524 u108 108),Z2886,Z2886⟩,Z3860⟩,⟨⟨(R (R (R Z1248 u72 72) u86 86) u96 96),(R Z5419 u86 86),(R (R (R Z1248 u72 72) u86 86) u96 96),(R (R (R Z1248 u72 72) u86 86) u96 96)⟩,⟨Z2247,(R Z6544 u108 108),Z2247,Z2247⟩,⟨(R u60 Z3055 60),(R (R Z7668 u24 24) u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩,(R Z4314 u86 86)⟩⟩,⟨⟨⟨Z164,(R Z4546 u96 96),Z164,Z164⟩,⟨(R u29 Z1477 29),(R Z5567 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2576 49),(R Z6867 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3413⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4797 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1810 103),(R (R Z5738 u96 96) u112 112),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2802,(R Z7313 u108 108),Z2802,Z2802⟩,Z3668⟩,⟨⟨Z1032,(R Z5326 u86 86),Z1032,Z1032⟩,⟨(R (R Z2051 u38 38) u39 39),(R Z6220 u74 74),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2942,(R Z7548 u108 108),Z2942,Z2942⟩,Z3885⟩,⟨⟨Z1315,(R (R Z5443 u86 86) u96 96),Z1315,Z1315⟩,⟨(R u109 Z2323 109),Z6620,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7710,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4362 u86 86)⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4588,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1554 29),(R (R Z5603 u96 96) u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2615 113),(R Z7088 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3495⟩,⟨⟨Z936,(R Z4819 u72 72),Z936,Z936⟩,⟨Z1832,Z5775,Z1832,Z1832⟩,⟨(R u103 Z2829 103),(R (R Z7382 u64 64) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3735⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z5357,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z2150,Z6412,Z2150,Z2150⟩,⟨Z2989,(R Z7581 u108 108),Z2989,Z2989⟩,(R Z4022 u72 72)⟩,⟨⟨Z1360,(R Z5467 u86 86),Z1360,Z1360⟩,⟨(R Z2456 u64 64),(R Z6688 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3234 u64 64),Z7735,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4403 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4474,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1408,(R Z5510 u96 96),Z1408,Z1408⟩,⟨(R u113 Z2513 113),(R Z6805 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3317,Z7806,Z3317,Z3317⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4686,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5666,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2679 u124 124),(R Z7206 u74 74),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3572⟩,⟨⟨Z992,(R (R Z4853 u72 72) u96 96),Z992,Z992⟩,⟨Z1867,Z5858,Z1867,Z1867⟩,⟨Z2873,Z7512,Z2873,Z2873⟩,Z3800⟩,⟨⟨Z1184,Z5399,Z1184,Z1184⟩,⟨Z2229,Z6500,Z2229,Z2229⟩,⟨Z3041,(R Z7641 u24 24),Z3041,Z3041⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4527 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1434 u12 12),(R Z5536 u96 96),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u49 Z2532 49),Z6846,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3355⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4719,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1765,Z5703,Z1765,Z1765⟩,⟨(R u102 Z2768 102),(R (R Z7250 u74 74) u108 108),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3633⟩,⟨⟨Z1020,(R Z4893 u72 72),Z1020,Z1020⟩,⟨(R u103 Z2022 103),Z6020,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2890,Z7533,Z2890,Z2890⟩,Z3868⟩,⟨⟨Z1254,(R (R Z5426 u86 86) u112 112),Z1254,Z1254⟩,⟨(R u60 Z2254 60),Z6564,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3062 60),(R (R (R Z7672 u24 24) u64 64) u108 108),(R u60 Z3062 60),(R u60 Z3062 60)⟩,(R (R Z4326 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4552 u96 96),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1492 93),(R Z5572 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2587 49),Z6876,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3424⟩,⟨⟨Z883,(R (R Z4801 u72 72) u86 86),Z883,Z883⟩,⟨Z1820,(R (R Z5743 u96 96) u112 112),Z1820,Z1820⟩,⟨(R Z2811 u39 39),(R Z7320 u24 24),(R Z2811 u39 39),(R Z2811 u39 39)⟩,Z3708⟩,⟨⟨Z1036,Z5333,Z1036,Z1036⟩,⟨(R u103 Z2062 103),Z6244,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u60 Z2950 60),Z7553,(R u60 Z2950 60),(R u60 Z2950 60)⟩,(R (R Z3990 u72 72) u86 86)⟩,⟨⟨Z1323,(R (R Z5449 u86 86) u112 112),Z1323,Z1323⟩,⟨(R u45 Z2335 45),(R Z6636 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,(R Z7716 u108 108),Z3158,Z3158⟩,(R Z4368 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z374 u6 6) u16 16) u24 24),(R Z4654 u112 112),(R (R (R Z374 u6 6) u16 16) u24 24),(R (R (R Z374 u6 6) u16 16) u24 24)⟩,⟨(R u29 Z1564 29),Z5610,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2628,(R Z7094 u64 64),Z2628,Z2628⟩,Z3503⟩,⟨⟨Z959,(R Z4825 u72 72),Z959,Z959⟩,⟨Z1836,(R Z5781 u112 112),Z1836,Z1836⟩,⟨(R u103 Z2833 103),Z7490,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3758⟩,⟨⟨(R (R Z1118 u6 6) u24 24),Z5362,(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,⟨Z2159,Z6436,Z2159,Z2159⟩,⟨(R Z2993 u124 124),Z7597,(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R Z4027 u72 72)⟩,⟨⟨Z1370,(R Z5488 u86 86),Z1370,Z1370⟩,⟨(R (R Z2460 u16 16) u64 64),Z6704,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3243,(R Z7748 u108 108),Z3243,Z3243⟩,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4442,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1382,(R (R Z5494 u86 86) u112 112),Z1382,Z1382⟩,⟨(R u49 Z2495 49),(R (R Z6752 u24 24) u74 74),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3259,Z7761,Z3259,Z3259⟩⟩,⟨⟨(R u1 Z408 1),Z4667,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5638 u112 112),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2651,(R (R Z7117 u24 24) u64 64),Z2651,Z2651⟩,Z3515⟩,⟨⟨Z969,(R Z4836 u72 72),Z969,Z969⟩,⟨Z1847,Z5841,Z1847,Z1847⟩,⟨Z2846,Z7495,Z2846,Z2846⟩,Z3763⟩,⟨⟨Z1167,(R Z5369 u96 96),Z1167,Z1167⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z6452 u24 24),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨(R Z2998 u124 124),(R Z7622 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R Z4035 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4494 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1413,Z5519,Z1413,Z1413⟩,⟨(R u113 Z2519 113),(R (R Z6822 u24 24) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3325,(R Z7825 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z530 15),(R Z4694 u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5688 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2708 113),(R Z7213 u74 74),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3591⟩,⟨⟨Z1003,(R Z4861 u72 72),Z1003,Z1003⟩,⟨(R u102 (R u70 Z1963 70) 102),(R Z5868 u112 112),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨Z2879,Z7517,Z2879,Z2879⟩,Z3823⟩,⟨⟨Z1195,Z5406,Z1195,Z1195⟩,⟨(R Z2238 u108 108),Z6520,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3046 u124 124),(R (R Z7653 u24 24) u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4532 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5544,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u113 Z2553 113),(R Z6855 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3392⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z4787 u72 72),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u103 Z1796 103),(R Z5715 u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2782 u86 86),(R Z7285 u74 74),(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3644⟩,⟨⟨Z1025,(R Z5314 u86 86),Z1025,Z1025⟩,⟨(R u103 (R Z2027 u101 101) 103),(R Z6184 u74 74),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u49 Z2908 49),Z7540,(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3877⟩,⟨⟨(R u93 Z1281 93),(R Z5433 u86 86),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2298 45),Z6584,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7686 u24 24) u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩,(R Z4347 u86 86)⟩⟩,⟨⟨⟨(R (R Z218 u6 6) u13 13),Z4568,(R (R Z218 u6 6) u13 13),(R (R Z218 u6 6) u13 13)⟩,⟨(R u29 Z1501 29),(R Z5579 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2602 113),(R Z7056 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3463⟩,⟨⟨Z907,(R (R (R Z4808 u72 72) u86 86) u112 112),Z907,Z907⟩,⟨Z1825,(R Z5752 u96 96),Z1825,Z1825⟩,⟨(R u103 Z2819 103),(R Z7341 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3719⟩,⟨⟨Z1041,Z5345,Z1041,Z1041⟩,⟨(R u109 Z2115 109),Z6272,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2961 60),(R Z7565 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩,(R Z4002 u72 72)⟩,⟨⟨Z1337,(R (R Z5457 u86 86) u96 96),Z1337,Z1337⟩,⟨(R u45 Z2394 45),Z6656,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3195,(R Z7726 u64 64),Z3195,Z3195⟩,Z4395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4451 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1394,(R (R Z5499 u86 86) u112 112),Z1394,Z1394⟩,⟨(R u113 Z2506 113),Z6770,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3292,(R (R Z7781 u64 64) u108 108),Z3292,Z3292⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z4673 u112 112),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5653 u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2666,(R Z7156 u108 108),Z2666,Z2666⟩,Z3536⟩,⟨⟨Z983,(R Z4843 u72 72),Z983,Z983⟩,⟨Z1854,(R Z5846 u112 112),Z1854,Z1854⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7503 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3769⟩,⟨⟨Z1175,Z5376,Z1175,Z1175⟩,⟨Z2199,(R Z6472 u24 24),Z2199,Z2199⟩,⟨(R u60 Z3005 60),(R Z7634 u24 24),(R u60 Z3005 60),(R u60 Z3005 60)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4506,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1418,Z5526,Z1418,Z1418⟩,⟨(R u49 Z2524 49),Z6830,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3333,(R (R Z7832 u64 64) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z542 76),(R Z4703 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1735 u38 38),(R Z5693 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2734,(R (R Z7227 u24 24) u74 74),Z2734,Z2734⟩,Z3615⟩,⟨⟨(R Z1010 u24 24),(R (R Z4884 u72 72) u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z2009 103),(R Z5984 u24 24),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2883,(R Z7521 u64 64),Z2883,Z2883⟩,Z3829⟩,⟨⟨Z1199,(R Z5411 u112 112),Z1199,Z1199⟩,⟨Z2243,Z6535,Z2243,Z2243⟩,⟨(R Z3050 u124 124),(R Z7664 u24 24),(R Z3050 u124 124),(R Z3050 u124 124)⟩,Z4298⟩⟩,⟨⟨⟨Z160,(R (R Z4536 u96 96) u112 112),Z160,Z160⟩,⟨(R u29 Z1472 29),Z5549,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2558 113),(R Z6862 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3397⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4793 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1800,(R Z5734 u96 96),Z1800,Z1800⟩,⟨Z2792,Z7309,Z2792,Z2792⟩,Z3651⟩,⟨⟨Z1029,(R Z5321 u86 86),Z1029,Z1029⟩,⟨Z2048,(R (R Z6208 u74 74) u108 108),Z2048,Z2048⟩,⟨(R u113 Z2933 113),Z7544,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3881⟩,⟨⟨(R u93 Z1293 93),(R Z5439 u86 86),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6600 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7705 u108 108),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩,(R Z4353 u86 86)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4584,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u29 Z1507 29),(R Z5593 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2612 113),Z7085,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3488⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z4813 u72 72),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1829,Z5772,Z1829,Z1829⟩,⟨(R u103 Z2823 103),(R Z7363 u108 108),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3726⟩,⟨⟨(R u29 Z1051 29),(R Z5352 u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z2128 109),Z6372,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2978,(R Z7575 u24 24),Z2978,Z2978⟩,(R (R Z4007 u72 72) u96 96)⟩,⟨⟨(R (R Z1356 u74 74) u94 94),(R (R Z5462 u86 86) u96 96),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨(R u109 Z2420 109),Z6676,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7731 u64 64),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4466,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1404,(R Z5505 u86 86),Z1404,Z1404⟩,⟨(R u113 Z2510 113),Z6798,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7801 u108 108),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4677,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5659 u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2676 u124 124),(R (R Z7203 u24 24) u74 74),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3559⟩,⟨⟨Z988,(R Z4848 u72 72),Z988,Z988⟩,⟨Z1863,(R Z5853 u112 112),Z1863,Z1863⟩,⟨Z2870,(R Z7509 u24 24),Z2870,Z2870⟩,Z3793⟩,⟨⟨Z1181,Z5381,Z1181,Z1181⟩,⟨Z2211,(R (R Z6491 u24 24) u64 64),Z2211,Z2211⟩,⟨Z3018,(R Z7638 u24 24),Z3018,Z3018⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4515 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u60 Z1426 60),Z5531,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u49 Z2528 49),Z6840,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3341,Z7844,Z3341,Z3341⟩⟩,⟨⟨Z554,(R Z4708 u112 112),Z554,Z554⟩,⟨(R u102 Z1750 102),(R Z5698 u112 112),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2755 u38 38),(R (R (R Z7237 u24 24) u64 64) u74 74),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3619⟩,⟨⟨Z1016,(R (R Z4889 u72 72) u112 112),Z1016,Z1016⟩,⟨(R u103 Z2013 103),(R Z6004 u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2887,Z7525,Z2887,Z2887⟩,Z3861⟩,⟨⟨(R (R (R Z1251 u72 72) u86 86) u96 96),(R (R Z5420 u86 86) u96 96),(R (R (R Z1251 u72 72) u86 86) u96 96),(R (R (R Z1251 u72 72) u86 86) u96 96)⟩,⟨(R u60 Z2248 60),Z6548,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3056 60),(R (R Z7669 u24 24) u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩,(R Z4316 u86 86)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4547 u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5568,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2578 49),(R (R Z6868 u64 64) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4798 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,(R Z5739 u96 96),Z1815,Z1815⟩,⟨(R Z2808 u39 39),Z7314,(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3689⟩,⟨⟨Z1033,Z5328,Z1033,Z1033⟩,⟨(R (R Z2052 u38 38) u39 39),(R Z6224 u74 74),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2946,(R Z7549 u108 108),Z2946,Z2946⟩,Z3886⟩,⟨⟨Z1316,(R Z5444 u86 86),Z1316,Z1316⟩,⟨(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110),Z6624,(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110),(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7711 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R Z4363 u86 86)⟩⟩,⟨⟨⟨(R u103 Z345 103),Z4650,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1555 29),(R Z5604 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2616 113),Z7089,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3496⟩,⟨⟨Z941,(R Z4820 u72 72),Z941,Z941⟩,⟨Z1833,Z5777,Z1833,Z1833⟩,⟨(R u103 Z2830 103),Z7390,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3737⟩,⟨⟨Z1102,(R Z5358 u112 112),Z1102,Z1102⟩,⟨Z2151,Z6416,Z2151,Z2151⟩,⟨Z2990,Z7585,Z2990,Z2990⟩,(R Z4023 u72 72)⟩,⟨⟨Z1363,(R (R Z5468 u86 86) u112 112),Z1363,Z1363⟩,⟨(R Z2457 u16 16),Z6692,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3235 u64 64),(R Z7740 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4407⟩⟩⟩,⟨⟨⟨⟨Z88,Z4487,Z88,Z88⟩,⟨Z1409,Z5514,Z1409,Z1409⟩,⟨(R u113 Z2514 113),(R Z6806 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3318,Z7810,Z3318,Z3318⟩⟩,⟨⟨Z512,Z4687,Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5667 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2680 u124 124),(R Z7207 u74 74),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3574⟩,⟨⟨Z993,(R (R (R Z4854 u72 72) u96 96) u112 112),Z993,Z993⟩,⟨(R Z1868 u108 108),Z5859,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2874,Z7513,Z2874,Z2874⟩,Z3811⟩,⟨⟨Z1186,Z5401,Z1186,Z1186⟩,⟨Z2232,Z6504,Z2232,Z2232⟩,⟨Z3042,(R (R Z7642 u24 24) u64 64),Z3042,Z3042⟩,(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4528 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1441,(R (R Z5537 u96 96) u112 112),Z1441,Z1441⟩,⟨(R u113 Z2549 113),(R Z6847 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3357⟩,⟨⟨(R u76 Z599 76),Z4730,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1787 u39 39),(R Z5710 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2771,(R (R Z7258 u74 74) u108 108),Z2771,Z2771⟩,Z3637⟩,⟨⟨Z1021,(R (R Z4894 u72 72) u112 112),Z1021,Z1021⟩,⟨(R u103 Z2023 103),Z6024,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2891,Z7536,Z2891,Z2891⟩,Z3873⟩,⟨⟨(R u29 Z1255 29),(R Z5427 u86 86),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 Z2256 60),(R Z6568 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3066 60),(R Z7675 u24 24),(R u60 Z3066 60),(R u60 Z3066 60)⟩,(R Z4330 u86 86)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4563,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1493 93),Z5573,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2588 49),(R Z6882 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3427⟩,⟨⟨Z894,(R (R (R Z4802 u72 72) u86 86) u96 96),Z894,Z894⟩,⟨Z1821,(R (R Z5745 u96 96) u112 112),Z1821,Z1821⟩,⟨(R Z2812 u39 39),Z7323,(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3710⟩,⟨⟨Z1037,Z5334,Z1037,Z1037⟩,⟨(R u102 Z2068 102),(R Z6248 u24 24),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2953,Z7554,Z2953,Z2953⟩,(R (R Z3991 u72 72) u86 86)⟩,⟨⟨Z1327,(R Z5450 u86 86),Z1327,Z1327⟩,⟨Z2382,(R Z6640 u108 108),Z2382,Z2382⟩,⟨(R Z3180 u64 64),(R (R Z7717 u64 64) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R Z4377 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z377 u6 6) u16 16) u24 24),(R Z4655 u112 112),(R (R (R Z377 u6 6) u16 16) u24 24),(R (R (R Z377 u6 6) u16 16) u24 24)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5611,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u60 Z2639 60),(R Z7095 u24 24),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3505⟩,⟨⟨Z960,(R (R Z4827 u72 72) u96 96),Z960,Z960⟩,⟨Z1837,(R Z5782 u112 112),Z1837,Z1837⟩,⟨Z2835,Z7491,Z2835,Z2835⟩,Z3759⟩,⟨⟨(R (R Z1119 u6 6) u24 24),(R Z5363 u96 96),(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6440,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R Z2994 u124 124),(R Z7598 u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R Z4028 u72 72)⟩,⟨⟨Z1374,(R (R Z5489 u86 86) u112 112),Z1374,Z1374⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6707 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3244,(R Z7749 u108 108),Z3244,Z3244⟩,Z4418⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29252 ok29252)
