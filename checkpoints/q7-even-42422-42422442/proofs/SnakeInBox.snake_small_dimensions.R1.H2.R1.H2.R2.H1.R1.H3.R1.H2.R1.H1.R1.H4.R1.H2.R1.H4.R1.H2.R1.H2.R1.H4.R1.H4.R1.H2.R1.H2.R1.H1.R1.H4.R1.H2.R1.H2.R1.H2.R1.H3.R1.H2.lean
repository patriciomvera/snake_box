import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s12336 : Store4 := (node (node (node (node (node (lf 57349) (lf 8781505959783715651726) (lf 16040911047) (lf 15033958464)) (node (lf 92919001391241) (lf 12416639157) (lf 2072827) (lf 17181925552)) (node (lf 12282175639) (lf 1630403) (lf 3178821) (lf 828743699054985236)) (node (lf 8486322021408760414342) (lf 1007709) (lf 123159530987604) (lf 1153052362329145452))) (node (node (lf 2483101701) (lf 1466419) (lf 139104127393965) (lf 1130534357481406472)) (node (lf 1206988890263601156) (lf 2056383) (lf 3195139) (lf 1130533264412213352)) (node (lf 101715094462601) (lf 13490512069) (lf 3457393) (lf 17181311008)) (node (lf 128104447402149) (lf 14832804045) (lf 1008898685708599320) (lf 128104447402149))) (node (node (lf 2617319431) (lf 134702322458773) (lf 893033) (lf 1130512368053829652)) (node (lf 97316511015053) (lf 12953559213) (lf 3424537) (lf 6789140484234552836104)) (node (lf 14899724438) (lf 1062970472097415308) (lf 15033720976) (lf 8560118002699601379364)) (node (lf 1400875) (lf 1990891) (lf 1008911880922071080) (lf 1400875))) (node (node (lf 13355901063) (lf 9076653869361651826838) (lf 16577896633) (lf 1130511269750145062)) (node (lf 5704458261) (lf 35738222010401) (lf 3457327) (lf 6051207674188580175886)) (node (lf 125905424130181) (lf 65426780905495) (lf 123156846370860) (lf 8560118003799113007142)) (node (lf 130303739076749) (lf 15906676901) (lf 1008906383766503470) (lf 130303739076749)))) (node (node (node (lf 1204357) (lf 97318524526737) (lf 15503777959) (lf 1835208)) (node (lf 6198790635083801870468) (lf 12953526453) (lf 14020088513050675216444) (lf 1130534360702631992)) (node (lf 7896026202252887867526) (lf 1459221259480481796) (lf 3342661) (lf 9076861015148939018260)) (node (lf 22542605918217) (lf 2056413) (lf 1835075) (lf 22542605918217))) (node (node (lf 4630683653) (lf 31339638579237) (lf 9298226494919463764140) (lf 1130484879725854732)) (node (lf 112709673787525) (lf 1126004373065187498) (lf 3514795) (lf 140754334580840)) (node (lf 12416393365) (lf 128106595147913) (lf 3449251) (lf 6789149506826970382372)) (node (lf 101716705222821) (lf 140752589668572) (lf 1008905282778464280) (lf 101716705222821))) (node (node (lf 4764852231) (lf 9002857884217955877012) (lf 2007157) (lf 1130538756333289492)) (node (lf 79724123619464) (lf 16980091053) (lf 3522845) (lf 8560036922513145774088)) (node (lf 319523) (lf 778255) (lf 109964250251288) (lf 8707755005684329529380)) (node (lf 15772016811) (lf 1990819) (lf 123158993895464) (lf 15772016811))) (node (node (lf 1188963496369373188) (lf 31339772813353) (lf 2023657) (lf 1130534359494672422)) (node (lf 99516071190661) (lf 1441187619047669792) (lf 3359035) (lf 6789140487533087719438)) (node (lf 8412490009117514285188) (lf 135804116066455) (lf 109964250497078) (lf 1044936280431722552)) (node (lf 1433647) (lf 1892455) (lf 15033810990) (lf 1433647)))) (node (node (node (lf 1204363) (lf 106114751766697) (lf 15638257833) (lf 15034138710)) (node (lf 7379454317793767399558) (lf 516139) (lf 9445872513899808129212) (lf 1130534361507938372)) (node (lf 31338296188951) (lf 8412670170696942895236) (lf 3490139) (lf 6789140491931134230550)) (node (lf 57727112241161) (lf 2056403) (lf 112161461501992) (lf 57727112241161))) (node (node (lf 13221568645) (lf 64325255864357) (lf 131407344877742) (lf 1130494775464869902)) (node (lf 3154239499) (lf 8389140541) (lf 3260681) (lf 1130538762238869612)) (node (lf 4093812749) (lf 1044945627757707400) (lf 3391869) (lf 828759099465728036)) (node (lf 128105521160357) (lf 1892581) (lf 1135017067461705752) (lf 128105521160357))) (node (node (lf 9597689991) (lf 31339772698647) (lf 16443416757) (lf 138001863180320)) (node (lf 1204243) (lf 12953575607) (lf 3260711) (lf 1153051256106614792)) (node (lf 1466531) (lf 1744981) (lf 1134996726496591896) (lf 8781695104366632828964)) (node (lf 11068316684945203691532) (lf 7852597349) (lf 1008911881190506540) (lf 11068316684945203691532))) (node (node (lf 1188972293469052932) (lf 35737953542169) (lf 2007273) (lf 138001058758712)) (node (lf 954846693886673028) (lf 141300197695665) (lf 3522875) (lf 8707601871202370748430)) (node (lf 30239724216359) (lf 15101239497) (lf 12886237248) (lf 140753327489132)) (node (lf 11142328850567594852390) (lf 7449927719) (lf 954873084245606452) (lf 11142328850567594852390)))) (node (node (node (lf 7158066364012550996100) (lf 864788446912544936) (lf 16040960235) (lf 1130511267736879112)) (node (lf 909820592747806859) (lf 1548459) (lf 17248821441) (lf 1130533262130511942)) (node (lf 31338296188937) (lf 963880284776317062) (lf 3178857) (lf 9076536757075279380502)) (node (lf 57728185999369) (lf 761941) (lf 116561655496788) (lf 57728185999369))) (node (node (lf 13221666949) (lf 101716973740197) (lf 131407344877742) (lf 1130533258372415502)) (node (lf 9731956871) (lf 499757) (lf 3244301) (lf 140754334695542)) (node (lf 1279072875734892556) (lf 990904631520952460) (lf 3506557) (lf 1071953479344177188)) (node (lf 6789194545579406164104) (lf 1925351) (lf 1008900885805629480) (lf 6789194545579406164104))) (node (node (lf 10134610055) (lf 7010591510958326464662) (lf 16577880247) (lf 138004682096672)) (node (lf 3422740499) (lf 1564855) (lf 3457325) (lf 7305649320498383061004)) (node (lf 88255274378863047984037892) (lf 14295802005) (lf 112163273637928) (lf 828759099599945766)) (node (lf 103915728511141) (lf 7852564549) (lf 1135030262943416364) (lf 103915728511141))) (node (node (lf 92918464454789) (lf 11511056563710483300376) (lf 2105529) (lf 138004548419692)) (node (lf 47832447000599) (lf 1153027620096901296) (lf 3440961) (lf 1153011674090078222)) (node (lf 100617059377319) (lf 1843401) (lf 116561924350036) (lf 9076861041537218084932)) (node (lf 131403519221903) (lf 16040927463) (lf 13691699254) (lf 131403519221903))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8781505959783715618958) (lf 16040911015) (lf 1671368)) (node (lf 110511187435657) (lf 12953526455) (lf 2056435) (lf 1130511270958104632)) (node (lf 12282159251) (lf 1663171) (lf 3195205) (lf 1098959680723746836)) (node (lf 8486322024707295297670) (lf 12765696389844770111562) (lf 14228414548) (lf 9076897092324469669996))) (node (node (lf 4630585349) (lf 3691421747) (lf 1135037413930598604) (lf 1130537656016338952)) (node (lf 95117487743115) (lf 1466539) (lf 3219847) (lf 1130534363923857512)) (node (lf 10268893321) (lf 110514274869385) (lf 3482023) (lf 1108015258624950304)) (node (lf 97318121824393) (lf 16980353229) (lf 1008900884731887640) (lf 97318121824393))) (node (node (lf 4764803079) (lf 9002857885867424759972) (lf 202317522370664) (lf 1130531059751780372)) (node (lf 97316511015049) (lf 16980123837) (lf 3391773) (lf 8560027915313891016712)) (node (lf 14899724430) (lf 614415) (lf 15033983120) (lf 9076626836764408348708)) (node (lf 3154485291) (lf 1925315) (lf 112163609182248) (lf 3154485291))) (node (node (lf 13356032135) (lf 9076653868811560468630) (lf 17249001705) (lf 1130512369261789222)) (node (lf 5704687637) (lf 11806208975238779568160) (lf 3391797) (lf 738668406630514702)) (node (lf 99517413499013) (lf 16577650887) (lf 123158389948460) (lf 9076861025044543668262)) (node (lf 8707709976289488486564) (lf 16443547845) (lf 1008911881324724270) (lf 8707709976289488486564)))) (node (node (node (lf 1335429) (lf 106114751783081) (lf 9076870068535266164902) (lf 138553499156604)) (node (lf 7379382255801213173892) (lf 12953526441) (lf 14020088513050138345532) (lf 1130512371275055172)) (node (lf 1253401) (lf 11953940565910645915652) (lf 3162439) (lf 1153052356423565332)) (node (lf 57727112241189) (lf 1827027) (lf 1835203) (lf 57727112241189))) (node (node (lf 9463472261) (lf 64325255864371) (lf 1135037413527748780) (lf 138000521592844)) (node (lf 112711552868493) (lf 4362575925) (lf 3547567) (lf 1130534364192292972)) (node (lf 12416393353) (lf 15638012101) (lf 3187075) (lf 7305658340891777351716)) (node (lf 97318121808009) (lf 843877) (lf 900819991233216536) (lf 97318121808009))) (node (node (lf 2617434119) (lf 9002857885867424645268) (lf 68727329169461) (lf 138000521674774)) (node (lf 96766755192972) (lf 4362592311) (lf 3195173) (lf 1044931879700856840)) (node (lf 1351843) (lf 909327) (lf 954852741401444376) (lf 8781541981979301953572)) (node (lf 1417261) (lf 8929278100447367282850) (lf 15033761832) (lf 1417261))) (node (node (lf 1188972292462395396) (lf 35737953558569) (lf 2023609) (lf 1130537658029604902)) (node (lf 117108257235077) (lf 1441187618913452064) (lf 3391803) (lf 7231862345302922264590)) (node (lf 8412526037914533249156) (lf 1761493) (lf 109964250579008) (lf 140749837828152)) (node (lf 25841409253391) (lf 7986815079) (lf 1008906384169156660) (lf 25841409253391)))) (node (node (node (lf 1597579) (lf 97318390276241) (lf 15638012073) (lf 16913268860)) (node (lf 7379454317793767399556) (lf 11585104751533025017898) (lf 9335178535360133824700) (lf 1130537660042870852)) (node (lf 31337759301641) (lf 8412670172895966150788) (lf 3318163) (lf 7231862349700968775702)) (node (lf 31338833158153) (lf 2056395) (lf 109963243552820) (lf 31338833158153))) (node (node (lf 10000375941) (lf 64325255864341) (lf 131407344877742) (lf 138000521609230)) (node (lf 1215997189164187654) (lf 4094074925) (lf 3293449) (lf 1130537662861443182)) (node (lf 6241296397) (lf 13758980235) (lf 3416479) (lf 891809494249029668)) (node (lf 128104447385737) (lf 1925349) (lf 13423018008) (lf 128104447385737))) (node (node (lf 10134560903) (lf 65424767508519) (lf 139104664330421) (lf 138001997414432)) (node (lf 1543675923) (lf 12953575599) (lf 3309863) (lf 1153052355618258952)) (node (lf 1351717) (lf 64327135043605) (lf 10939990040) (lf 9076861023945032040484)) (node (lf 11068532865973856059428) (lf 7047258181) (lf 13423181868) (lf 11068532865973856059428))) (node (node (lf 110510650499207) (lf 31339638497305) (lf 2007225) (lf 138001864065092)) (node (lf 7822230218758660702340) (lf 869299194305118384) (lf 3350935) (lf 8781388847497343172622)) (node (lf 88858040197222780681601030) (lf 1843413) (lf 138551888470140) (lf 140753461706862)) (node (lf 11142328850567594852366) (lf 7986798663) (lf 15033860148) (lf 11142328850567594852366)))) (node (node (node (lf 1089541) (lf 864788446912544912) (lf 1941613) (lf 1130512367248523272)) (node (lf 1155085) (lf 2056381) (lf 141304157438144) (lf 1130534361642156102)) (node (lf 10330428900450345598996) (lf 1035937878814244998) (lf 3211625) (lf 9076861016248450646038)) (node (lf 97318121824421) (lf 1024093) (lf 1638544) (lf 97318121824421))) (node (node (lf 13221798021) (lf 103916265447589) (lf 7449976937) (lf 1130534357884059662)) (node (lf 96216999387271) (lf 8389107757) (lf 3162383) (lf 1071931485487104008)) (node (lf 1279072875734794252) (lf 1062962225558880396) (lf 3539325) (lf 140749300858916)) (node (lf 8560118009301034123428) (lf 1990887) (lf 1008905283852206120) (lf 8560118009301034123428))) (node (node (lf 11208351879) (lf 9076653869361651925158) (lf 16577781943) (lf 891802894427799588)) (node (lf 10134659219) (lf 1564847) (lf 3506477) (lf 9076861010750892507148)) (node (lf 88255274414891845003001860) (lf 134704470204565) (lf 1134999476013858856) (lf 1044931881714122790)) (node (lf 97318390243469) (lf 15638241477) (lf 15033794604) (lf 97318390243469))) (node (node (lf 110510650499205) (lf 106115288719541) (lf 1908921) (lf 138004682637422)) (node (lf 10256632912558071889926) (lf 565315) (lf 3473729) (lf 140749300678670)) (node (lf 127005875364007) (lf 1843353) (lf 15034056899) (lf 9076861042636729712710)) (node (lf 131403384938639) (lf 15638257863) (lf 15033876534) (lf 131403384938639))))) (node (node (node (node (lf 1106053) (lf 97318524526761) (lf 16577781959) (lf 1135023667752697940)) (node (lf 110512261177481) (lf 12416639145) (lf 2056427) (lf 1130531062167699512)) (node (lf 12282159239) (lf 1728707) (lf 3227973) (lf 7305649324896429572116)) (node (lf 1384489) (lf 1827037) (lf 1835043) (lf 1153056760375722092))) (node (node (lf 4630618117) (lf 12282405043) (lf 1135037413930598572) (lf 1130538755527983112)) (node (lf 112709673787531) (lf 2056371) (lf 3318163) (lf 1130537662458789992)) (node (lf 12416393367) (lf 15638012103) (lf 3309941) (lf 140753461166112)) (node (lf 128104984289447) (lf 1843423) (lf 900815593186639896) (lf 128104984289447))) (node (node (lf 1543626759) (lf 9002857885867424759956) (lf 7986913395) (lf 1130533258775068692)) (node (lf 97316510998665) (lf 12685058221) (lf 3440925) (lf 792724803009429512)) (node (lf 4362346521) (lf 909383) (lf 1335440) (lf 7305793448880598712356)) (node (lf 11745468587) (lf 1925283) (lf 963880282695057448) (lf 11745468587))) (node (node (lf 1122313) (lf 1515577) (lf 2105591) (lf 1130531060959739942)) (node (lf 99516071190675) (lf 1441187619047702584) (lf 3178809) (lf 6125057700878335901710)) (node (lf 6641602578041397330052) (lf 14430036119) (lf 1135006073083625524) (lf 1153051258119880742)) (node (lf 8707655931444491223180) (lf 16443547813) (lf 13423198254) (lf 8707655931444491223180)))) (node (node (node (lf 1597573) (lf 97318524493969) (lf 1908841) (lf 1835212)) (node (lf 7379454313395251101828) (lf 12416524441) (lf 141304224719085) (lf 1130531062973005892)) (node (lf 31337759301653) (lf 117111747289221) (lf 3293511) (lf 1071939182068498454)) (node (lf 31338833174537) (lf 1827019) (lf 109961364504600) (lf 31338833174537))) (node (node (lf 10000343173) (lf 64324987412517) (lf 909359) (lf 1130534357749841932)) (node (lf 7527046280383705464964) (lf 4362575917) (lf 3178761) (lf 1130537662727225452)) (node (lf 828746454143238280) (lf 13490495625) (lf 3219847) (lf 8560036937906308562980)) (node (lf 128104984289445) (lf 942183) (lf 1008911879848329240) (lf 128104984289445))) (node (node (lf 4764917767) (lf 1499191) (lf 13724904574675183108148) (lf 1130533258909286422)) (node (lf 96766755192968) (lf 4362592303) (lf 3162407) (lf 8560117987306438590472)) (node (lf 1368227) (lf 7449665551) (lf 123156242300952) (lf 9002902910864219226148)) (node (lf 24741897609229) (lf 1876069) (lf 1008901985585709100) (lf 24741897609229))) (node (node (lf 9740061028098481635332) (lf 35737953558553) (lf 2105589) (lf 1130538757541249062)) (node (lf 117110136283269) (lf 141300197744817) (lf 3473723) (lf 7305649321597894688782)) (node (lf 8412526040113556504708) (lf 1843415) (lf 123158188548160) (lf 140753059053672)) (node (lf 34637770711055) (lf 7047274567) (lf 1008911881727377460) (lf 34637770711055)))) (node (node (node (lf 1335443) (lf 106114751766673) (lf 1049465172316979368) (lf 1130494775062216712)) (node (lf 1006739467) (lf 1564861) (lf 17249050849) (lf 1130538759554515012)) (node (lf 18143619751945) (lf 1630279) (lf 3514795) (lf 7305649325995941199894)) (node (lf 57728185999397) (lf 1126021967398977738) (lf 109963377770550) (lf 57728185999397))) (node (node (lf 11074117765) (lf 93089501971846011145191444) (lf 16040935598) (lf 1130511268139532302)) (node (lf 9731956875) (lf 499765) (lf 3326217) (lf 1130538762373087342)) (node (lf 1279055281669701644) (lf 130305886822541) (lf 3441021) (lf 1044931881579905060)) (node (lf 101716705222793) (lf 1876163) (lf 13691453464) (lf 101716705222793))) (node (node (lf 11208302727) (lf 65424633159703) (lf 9298262528114529304756) (lf 138004279394336)) (node (lf 3422724115) (lf 1581247) (lf 3375405) (lf 6051171644292049518604)) (node (lf 29140078370853) (lf 12544308438262509879316) (lf 774711505823563816) (lf 1153051257985663012)) (node (lf 11068532865973856059404) (lf 7047258149) (lf 123158993928236) (lf 11068532865973856059404))) (node (node (lf 110512261111943) (lf 35737953443865) (lf 2105577) (lf 138001998282822)) (node (lf 954862087049461892) (lf 1153027620231151800) (lf 3375425) (lf 9002749776382260445198)) (node (lf 88859811084653856798556166) (lf 1745097) (lf 1638467) (lf 9076861034940148318264)) (node (lf 97318524477583) (lf 7986798631) (lf 1008911881861595190) (lf 97318524477583)))) (node (node (node (lf 872488965) (lf 864788446912512144) (lf 8389500973) (lf 1130531058946473992)) (node (lf 3020005387) (lf 1564851) (lf 3162371) (lf 1130538759688732742)) (node (lf 101715094462613) (lf 8486466154191170060422) (lf 3309929) (lf 891802890870751264)) (node (lf 101716168335525) (lf 15101305037) (lf 1835152) (lf 101716168335525))) (node (node (lf 1006706695) (lf 101716973625493) (lf 909421) (lf 1130494775867523092)) (node (lf 11745239183) (lf 1024061) (lf 3162391) (lf 6125057697579801018376)) (node (lf 12751913102) (lf 1062970472097464460) (lf 3383707) (lf 7231952429390097743908)) (node (lf 8560118009301034123400) (lf 1892547) (lf 900819992306958376) (lf 8560118009301034123400))) (node (node (lf 13355835527) (lf 9076653869361651925142) (lf 1112522164304265398) (lf 1130533259848810532)) (node (lf 1220629) (lf 1581121) (lf 3359023) (lf 1153052355886694412)) (node (lf 99517145063557) (lf 9003002017000365523092) (lf 11275624488) (lf 1071953479478394918)) (node (lf 130304007577765) (lf 15638241445) (lf 138550008840236) (lf 130304007577765))) (node (node (lf 92919001325701) (lf 101717107974313) (lf 1153056760913526968) (lf 138005085290612)) (node (lf 10268893331) (lf 581699) (lf 3522881) (lf 9076861011850404134926)) (node (lf 6715398561535624495238) (lf 1646745) (lf 138552156643452) (lf 9076861061328427384936)) (node (lf 7010555477762724118670) (lf 15638257831) (lf 13423345728) (lf 7010555477762724118670))))) (node (node (node (node (lf 1138821) (lf 106114751783085) (lf 16577781927) (lf 14228717652)) (node (lf 110512261243017) (lf 106115288703145) (lf 14020088513050675347516) (lf 1130533261190987832)) (node (lf 14429905047) (lf 1613893) (lf 3293509) (lf 8707691946493453205524)) (node (lf 31338833174565) (lf 1810635) (lf 1835171) (lf 31338833174565))) (node (node (lf 2483200005) (lf 1482805) (lf 1135037413930401964) (lf 140754333794312)) (node (lf 95117487743109) (lf 2056363) (lf 3482023) (lf 1130538761970434152)) (node (lf 10268876937) (lf 13490512009) (lf 3252619) (lf 792724804888477732)) (node (lf 128104447402121) (lf 1827031) (lf 1008901984243531800) (lf 128104447402121))) (node (node (lf 2617368583) (lf 9002839869819446395028) (lf 16577880275) (lf 1130534358286712852)) (node (lf 792713258540826760) (lf 16980091061) (lf 3490077) (lf 6789149491433807593480)) (node (lf 303139) (lf 581647) (lf 810737553325326360) (lf 8560181053094384680996)) (node (lf 11745452171) (lf 1990851) (lf 1135017068535447592) (lf 11745452171))) (node (node (lf 9740061028098481635332) (lf 35737953558581) (lf 17249001657) (lf 1130533259983028262)) (node (lf 117108257235091) (lf 1441187619047702560) (lf 3277113) (lf 792723703900438542)) (node (lf 8412526040113757855906) (lf 16577650839) (lf 12080930868) (lf 1153052357631524902)) (node (lf 8707709976289488437388) (lf 15369543845) (lf 1008922876441165870) (lf 8707709976289488437388)))) (node (node (node (lf 1597575) (lf 106114751783057) (lf 1621353597059760168) (lf 15034122324)) (node (lf 7379454317793297612932) (lf 516157) (lf 9445872513900345000124) (lf 1130533261996294212)) (node (lf 18143619768329) (lf 8412634141899923931268) (lf 3424597) (lf 6125057705276382412822)) (node (lf 57728185999399) (lf 2056415) (lf 123155504037912) (lf 57728185999399))) (node (node (lf 11074084997) (lf 31339638464533) (lf 16040935654) (lf 1130484879860072462)) (node (lf 1171471) (lf 532541) (lf 3211529) (lf 1108015258960576620)) (node (lf 2214764557) (lf 15638012041) (lf 3375485) (lf 8781397866791225835556)) (node (lf 101716168319113) (lf 106994141370981130044981282) (lf 123158725328920) (lf 101716168319113))) (node (node (lf 4765048839) (lf 31339772796967) (lf 16980549813) (lf 16845766688)) (node (lf 96766755176584) (lf 4228309039) (lf 3211559) (lf 9076861008551869251592)) (node (lf 1400995) (lf 5839167571) (lf 123158389784600) (lf 1153030367264423972)) (node (lf 59926403915789) (lf 7315726437) (lf 1008905284120641580) (lf 59926403915789))) (node (node (lf 1188972293469052934) (lf 35737953542185) (lf 17248985273) (lf 140754334040102)) (node (lf 810731505810817156) (lf 141300197728433) (lf 3506491) (lf 8560027918612425900046)) (node (lf 1368103) (lf 1761481) (lf 1135012670153392192) (lf 1108015262517346412)) (node (lf 61026049777679) (lf 7047274535) (lf 112163609280564) (lf 61026049777679)))) (node (node (node (lf 1597587) (lf 106114751733905) (lf 7449976939) (lf 138000521560072)) (node (lf 9597722763) (lf 1548467) (lf 17249050817) (lf 1130531063107223622)) (node (lf 31337759285257) (lf 12027736550504384708614) (lf 3162467) (lf 8560027923010472411158)) (node (lf 57727112224777) (lf 8389369941) (lf 123158188392512) (lf 57727112224777))) (node (node (lf 11074183301) (lf 93091568025198314593337364) (lf 16040902830) (lf 1130531059349127182)) (node (lf 96216999387275) (lf 8389107765) (lf 3195149) (lf 1130538762775740532)) (node (lf 1279072875734892564) (lf 1062970472097464516) (lf 3473789) (lf 1062946280089419812)) (node (lf 128104984289417) (lf 1876131) (lf 15033630744) (lf 128104984289417))) (node (node (lf 13355786375) (lf 135801968320663) (lf 2023543) (lf 130850138996768)) (node (lf 5570207763) (lf 12819292335) (lf 3391789) (lf 1071933684510359564)) (node (lf 88253503491431971867082756) (lf 16443416773) (lf 783718705078321192) (lf 1153052357497307172)) (node (lf 97318390292645) (lf 7315693637) (lf 1008922876306948140) (lf 97318390292645))) (node (node (lf 84122371432581) (lf 11511025036863824265240) (lf 17248886969) (lf 138004279984232)) (node (lf 1237015) (lf 1153027620231119024) (lf 3408193) (lf 9076536752677232869390)) (node (lf 88859811120682653817520134) (lf 1745049) (lf 1638595) (lf 1153052358839484472)) (node (lf 131403519221927) (lf 6912794663) (lf 13423263798) (lf 131403519221927)))) (node (node (node (lf 1409359877) (lf 864788446778294416) (lf 139104127590605) (lf 1130533257969762312)) (node (lf 3020005381) (lf 1564843) (lf 3187075) (lf 140754334302278)) (node (lf 10268893333) (lf 1035945575395639430) (lf 3285391) (lf 130853695766560)) (node (lf 92919941079177) (lf 16980386013) (lf 900812294651707416) (lf 92919941079177))) (node (node (lf 1543577607) (lf 134702591025317) (lf 909417) (lf 138000521658388)) (node (lf 783705509597364358) (lf 12953559221) (lf 3277079) (lf 792723703497785352)) (node (lf 14899396750) (lf 8707854107422429315212) (lf 107213659177000) (lf 7305739405685070168100)) (node (lf 8560118009301034107016) (lf 1892515) (lf 1008906383363850280) (lf 8560118009301034107016))) (node (node (lf 11208417415) (lf 9076626847213796245654) (lf 2023669) (lf 138000521805862)) (node (lf 3556974613) (lf 35738356228129) (lf 3408175) (lf 6051198666989325418510)) (node (lf 125906229469349) (lf 1761367) (lf 112161730093100) (lf 140749300875302)) (node (lf 130304007577741) (lf 15906676933) (lf 1008905284254859310) (lf 130304007577741))) (node (node (lf 110512261111941) (lf 101717107974297) (lf 1024123) (lf 138005219508342)) (node (lf 10268893319) (lf 1614019) (lf 3547567) (lf 1153051256509267982)) (node (lf 8486285992611741450374) (lf 1008923978503880856) (lf 1671331) (lf 9076870070726705397868)) (node (lf 8781442908838841073806) (lf 16577847527) (lf 1008922877649125440) (lf 8781442908838841073806))))))
set_option maxRecDepth 524288 in
private def p12336 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ce02b84f280fb0d1c3a3401b80a6006c14e802d00620024091810905b2050c1c58385074a0dfc238835c80370a74029807d0fa6006c05986ed01af1e7c29586e681670d1c1a5874b0a561cca00dc02d005600c400d80b30daa035636f812f0dc502ce1a3834306921d1c32d86d90e8a1c14395809505f6128c0a480470a02000c25d80d701aa02cc099813103d607b41c1407d853a00c400d800900a6061403e8109049a1f4c07686ef0dda1bac2518501086a1f04372859383461b9a076c7d300a60a74004807d021201e401683470e0a163406f80e10b26166413e845101d91f4e02983188fa311e437c453388f21d3a18ec40106390a7614e853300a60c643e7c733068e1b9a299c0530f9e083429983b90f3d14ce18c83b90a651f3e029812301151f0e22087488f5b14cc3cfc347068a1bca2d2c12f0e0914ce376834b0e9514b639a818f0e4d14ae0fb8517880605fa27fc409063913ce1fd831c84970fbc12544bf808212fa037c3ef00dd09de020827689df014427744ed87f21eb21f9c0410b490956027825485fb0bf41f94147828e1e7a0abc14702ad056e0a3815a82e705240b9431785fa0c5a0bac14902e913ae23f8516891311fc244448b88fe122a264c4ff099112d627984b4893b14cc24e44b78a5a12da001c52b00050a4e2768292893b13ac1494003893a000a3e0c04f0f851ed60a587b4812712040494027832a009a14ac2d505290546169815082ff05340bf416d829605b20b5c14b02d5059e0a5816682d3052c0b4417d829a05f2189c2ff0625123e240848e863b0c0418e416582960592249c481092512ae15e84aa8f4b10143e041a580b60692187c2ff061d1e1e1d187868093012402786e485470a8c14f825a8f3300641de817e8a2b03f400c4511818a02220bbc3ef02921e940bb41e780aa05340d181f502fd07960f2829903cd13be0da80c301110e0e1c1829309de1442285c40106350d8e1f587a50f750986193830106c60982266c3ed099a1e643dc44fd85ae13f2277c51509dd12960c784a4899b052417e84cd0a1605dc18b824d06be0422281c2db02850a5e0c7829686131ee401482fd0a3614b4281830880df063c03787a58f4a103a3e6c089000e02fa0c1c14d030604f2171c53105c51ec60ef87b086170bec18547cb829205da252c14907de12923e4c3d10f710c9603083248f830c04030836906391eb60db84148b4b045c1198276889b0f641a9844c84ef0634129827700dd12ee29584ba8a7b0f6c1ac87c089d314f427482928a1b169416d813c8a0f0b5409e44d1824e00b4045431185fe0c4225ec52b09791296128817680df0524037432587f60c0419284d0834b07d40d2433583d202fa12ac2fd04aa0fcc3e183350a1906060a6818087eb12942834097812e030405f407182920104037c3f50f590006037800100e11f1e17d802306151e5620c8432823b04743ca47c185fe1f023e2c1c905511f0601c87c08f8705241fb81768f830cac18847bf825606d4002451383f20ee214bc251046609dc14b424b82920444128818f01f6092c0bb43358a26134a056c1df066a02b23dec3cf081d0f061ff845d078210e21f1c3e306ae111a3ddc255052d0fce1f98361062d1e9e3dc80430a3a01b4259c51309650a760918053011d098620280570639097e12f829d04c1009e0a38026852f052414b451f83d20ee2268c365063912fe0a4818d02ea1e9c036429787de012c0bb424b89a2147c25f40ed82ba03b4123c24b052e091a215c14b006a0592213c0db01dd0ece21583b3084d148e29b84d98a4613623dcc3ed081d1ede0e181f28f6b0f9c0b647b3874a050a0c1c2d905b6060a3d8c3df066a10aa3d7c3850f5d0bde16982f689e30a4c27f84f08f5f02fc0a147ad84a605da3d5c2fd009e0c5a3d4c14d08060f2a3d3c43509591e9621a85188a5307140fe450f8a52143a223c2ff065a00c418843958796120c22383948f470b3417247a18562121a3cdc2fb06111396295850a82b3051c0ac448788fe121a251c2fb07a60c22013c22f07aa009c0ad427784ee133429584e489230b6c1dc443785b210da17cc2cd0f350bde0e2820704010a561c2814281270e8c248409185f20a5417b40058126001404844a18006128c250431f80c20c7a0a8c20702a1130629484c0863f0c041b48405063d1e7e1ea8158834b05341fe81a502fd1e76112825a8f370ac417347998a5614623cac0db0211139e28f84e68a4b1e5420744a5894a14923cbc63b07291e56265851a861f0f9c01d830e899714b4265431986020c6218dc301063517661cd85d881d7106421740e781ce03ac00c4793880a1e46180831e8a4f0c04204831e8973149c25c478f8a5a140a26bc53309ad1e36281852d0a351e2e1ff842e87770eec1e0842e8f130ec41d9842e8a430ba429c44a7894e148228bc2b90a2d054616082f2829f053c0a882a88f0f12041648421092512ae23f84aa8a6313dc261c5330985138e26e82e486ab14cc271430586060c141ca434f869e0d5228bc39b083a122a27ec225038a0b1415444e1873604da26ec2eb09ed12ae1cd8488886f04040a044358a5613321dcc435077210da24fc4ab09f90ebe24f8517075d131e29184e0895314f426e42eb8a6614c2143c287057e0bca174c4a9098d0a3e175828f05d1) (ReplayFast.packedGroup 6 0x76c0b44011800e1bf4008832700970d1c3bd4031805e0592008c0110e1200c40b787bf0eea012c00281230e36097c128859480971efc3ba80110e1206140db81ab0efa1d4c1f7802707aa149200dc2510035012623a87848063031404b401180621dec02b802d024e0c9c04781b50eea06dc3be84d10e4610fc3bf831d06ca1c6c08880108063001c1a386fc80571d8c1a4834b0efd004607b81a3036a0204042876304be1dd412885aa800f00440c280c300a200c43ba800702560222003c0490ec600ac00880c300a2001c017875303161df4194877b068a02fc0fc877e809300c43ba8011030a030c02881f502561f32018c011030a014435880310ea600bc024877d031e1d8c0f381f5076205f40b4816b044a07640eb82d905510126197802a806306540c3877d034a1d8a015c05100220614061808d005e1d4c00280310efa06943b18187005500c60ca802b82561dd2008c01100561de2008c04b03561d4c0db877d07aa034c0da877503461d8c06180510062021c191877b0162013c0bb851904a2012438d8011099900c602581b50eea06dc3be80510186068c3b180310116042c1f184d102460342025c0c300a200ac3bc8031065a0232015c04b005a00ac056c709012f1b6c09787228097030c028804b0efa06dc197808c809702cc04b83d30db6009409581230eea1c6c05687630096129426780d58f1e1e6a056c097034602b2069c3e907de079c3b140b38186014404481b70efa025c36d81a30ec60fbc059878f0a3602c2068c71b0e120a5c3c140b183561d4c1ea840e812f01443b7843f0efe07e404b40ad860e014c3b780c30b2101f61f7819102e9014e19d83870681013621a80490f820044026404987ee013c21a833502e9011e0fd85168037034c08680fa8007006c0d386ed00061e7c1a486e680370d1c00d404586fa022200dc00300aa006c001804500aa14ac0d38130808b01540d1801b8a4e1cca001c01b00061b9a00dc34700061ccc02b834b0f22100439c400380360cbc001801b034e011c37286ef0dda0354024832d0dd60f4c1be8045018a1b5405680b2808b0f4c05680b30daa01f428c843509ca0c5c02280530dc212941b082550dd101f622087b90de2063c0ef86f900fa1ba2056c78f0a3611c43dc4047834e000c00d832d03060d1c06a87470e8a011c125407d85e2087a023c3d3031e103c28d85190f1e011c0598053024601141ae4047808e10d4252834280eb012c252404580561442001c01b0826000c00d83270f9d000e00d80030dde0d1c3a386ef00ea04ca001c003036a061402286e50dd2012c128817707a20f4c37a83e30dd50116001801b008a060c03a829c808b0cb402281b50e7a0f4c03a818506c61d0c1a387930e7d0116022818504a20d1c19380d70e89000e00d8075010e061400186e10dca1bbc19386ed00920cb437583d302ee093408480db06121b7a001c01b00060d0c0da807506461e4c18c4003803601d404381a7000601f40c180d5008e06140588109049a02b43e540b1808e061406880db015a05d40238149068e06143a2870505f60f4c014840f0a3602c425040ad886a14641a3874500ff0f4c2074003834e000c00d807d030601d40438185015a093403f8108815b011c0bb837f07a20d1c3a687b1091a1d3a03fc08500fe004405683470f850dfe0238177079e0d1c3a442fd849a05da14ec34b0f2210043974003803601d40438185034e01f4196835d030605241a3800305f61d12001c095008e03541a38745004a000a0d3c327003504ce1a5879108021d4206bc3d302ed000e0598501086a000c3e580d1009b0934084401b809a006c02a84ff0dda164c06b404d8036015427f804d0266023c015802d053903e61e8840e81670094251401b81f21b9c00d80f90dc21b9402581a701661bb402681b7000a031436a879f09da0f341ed86eb004a1e6c28086f909ca118c17e86f681f30d1c07c413f87b20c2a07cc1a701f202cc39940f9834e02cc026801b036e0d1c38a872b0e3a03e409f811108f61cfa0d3c37f0dce0dfc37286ef00361b8402681a701f211c60c787d10dd1095623586f6834f1b8437281a70dda06d4374825502221b8a12ac18504aa1bdc3cf83ff08e2163225dc359062111c6106879508821bc21bfc04d026603b400d83470e2a1d1c39580f9031e092e299873e827f143409e817105b216aa07cc38b01f104ce076813301da013400d81b506860d1c39f871d022204fc2d740f98b3e171407c85bc834f015c18e843f0de5060e1a3872a81ab0fbc1fb8746809b03540c1804d018a1b9a026c18301da006c06a802b009a01542c9808c809b1b8437286e702161bb409386df02561ba402686ef0f3e13b423883db048e1bd41bf86ea809b01342528297099e1bd43c783e30dd600a4251418381da0354015801b030612ec09581a7068e1c5439f872b04a20e2c2ca41838256049c1a387150e8e1c1438e873f008a034c125872b00aa060c20187ac89770314099438b85b204f20d3c1a700aa02321c1c52d0e610dfe119835306ee17c21aec3470db10d260d180550a550d0e1a3871486331c5c38887130e321c3c1e9804700dd035618c86d5024e035218cc0ed024e0a761a3829c827f0e9409f429d8db2169438e4133868e1cca098c34b068e1d2a076c0570631)) (q (ReplayFast.packedGroup 6 0x74a11cc24307c208e2183c4dd05cd0b861d0833684bb0b3c2fd4195832a1d6a02dc05b04b90b4636386bd032a1b2214ec1c5040a078a14bc3990539048e14b873502461b2a14bc2970322065c393429f87320abc14ec0e1026d0a5e35f818b0d890a4e070834e84f3100c218425f857a13820bfc6170ce2066433b405b880e016c0bf405580aa060212ac4f705f109461588488814f14840534147870a051a127c0ff0a290236028808c849710740e181d283bf077c01042398486091401b8168844715842b183ca843f10742ea421b859a086a10ec531051d086e16585e080af08e41544035806a015a0f6c45908b60f2a0dac3d10369034615a80d0814f0af40f64047809e011a014c397014d0086014802084070b543d9402b807600aa025c1b3009507fe01d87b483f70e5c07082bd026d017616b805c83e7040416c825883db0e6c09c40938842024a03ec04100f907ae200842e83cf06a412241d9806a07620b2c03b02c907862398479091d077e1fa844c83b30f840f0816882cb07740b241d787360af424541a7806e069a0e8c3f9085d019e2578066836f10643d441b587d6103a0d3c24102d9068e17f8303066d041e16c83a7020e05020c1c2d9020204f209fc2d9020a04f201cc039027d05b61f2816c82e7080c14f81fe82d7016c0be416785a6083c179416587c205a2058c1c30161056e27484d503a5028614580a082b30f840b340d382aa070c0694157838614bc29b84a909b2129c0f881d30316110a09dc4db05d204ea053c2b708961222051c0a7014600620a3c38d067904fe1ef831082671374245412383121d6a07ac2d105060bca076c3a5086d034e20e84eb0a46074a056c2db0159034606f81368167088c27440ad817a1eca050c217012101fe05e820080bb05e40fe404b87ba00bc0b4404787ee05d201ec43501a1004624e84df03e5001e00880070a261dba013c05d0a1500861a9813e8037016c0234007800e1b3c0768763003600840c480ad006e1d4a010c0070d9e1bf401e80210ef2008c03584b30a3a012c013807f0ef9009e23d80268097009c076876307de11ec3be4027800e1b3c37e803d00421de4011806b095a10d40768763004e093412f87cb0f820282013c027009602cc0a1801b01b6001c36786fd007a00843bc802300d612b421a80ed0ec600441d3810900c21dec1fb80d18a3e05d2059c01b023e012e09e802789220042010c01b01da1d8c00386cf0dfa00f43578039004e02b429e877d00961d4c010806b07aa00841f7803d095e12b42658435028e056c03e87cb04460acc0f581ed016313a426a81d48097006c01c86fd07ce048c02540ad803603b43b180070d9e06240c681910ea61dd4059877c804f03b43b180070d9e009c3be83ef0dfa064406984ad086a00f43e584b30a3a02c40568774816303b43b183ef000e1b3c0c8801b0072094438d840f01b60f541e887530f0609041ad80f4815b03b43b180070d9e1bf4013877d07de0644069876f0966147406840278a7a006e0768763000e1b3c37e803d0e12007c0588775031a045c033801b0e36009c1fb80a187de1dec192877c804f1bf400386cf007a03b43b18709003e02c43ba818d022e019c00d871b004e05943be402781da1d8c0588775000e1b3c37e803d0e12007c0c6811700ce1dbc25884e7095e132c013875302661de401d83e7015a09e411380a102d902b600386cf0dfa1c24058877501da1d8c0c6803d003e045c03384ad086a1f2c3b784af0996009c3a981330ef20f9c01d824f02ea07b40f584b30a3a1abc20783d101421e0c0b680ad01361c8c170829309d2136429781d1090e113c2ee40ad800e0324056413381da1d8c00386cf01621dd40c68709003e1bf401e811700ce12cc28e807e803712b425e801a815b1dbc38480ad02660b7400386cf01621dd408b80ed0ec6063400f86fd007a019c25884b309ce14740ac875302ae1de413c822704661e0c1f28167035a1df41f7807e82af00ec0ab87b482b312c427380070d9e045c117827882af089c13c40ad8e12001c36780b10eea045c0768763031a007c37e803d03961dbc03384af0996055c3a981db015904ce38480070d9e02c43ba811701da1d8c0c6801f0dfa00f409983ab00ce12bc25684cb086a05d43b781e90436072c05081570ea5028600386cf0e12007c076876301621dd40c686fd007a045c03384af096e072c0ed86db012b02540504157845e055a099c76f01621dd40768763000e1b3c0c68709003e1bf401e811700ce12b421a84af099604cc3be815903d205cc128871b02cb0d1c192877a82b3087410d81ad039605643a94133800e1b3c384801f01da1d8c0588775031a1bf401e811700ce12cc28e813187de103a058c70901621df43b780ed0ec60fbc00386cf0322007c37e803d00d612cc28e807f0ef2034620783cd07aa0f443a9878300760342024c3e7009103b6076876e824f00dc0594123864212ea088c3d1003e045c3d3410d87ce00ec18940fb804601b2076c01103ee0ee206bc0630f220dbc18d40d3803a00f403540d1835208fc0b5404980760c42008c77f00920042059c1b107ba08f40b540b188ee1e1204bc36501d90116022808c811302ac0294007800e1dba043c3e702d500ae1f38168802310fc3be4007800e1bf4008802a80af) (q (ReplayFast.packedGroup 6 0xa940d7831b003e013402781bd0cca0dfc12d86a700da1a5c004803b00c20354038864280c31204108832100920d5c1b981aa80130dfc353825307260e2400481dd03b60cfc2fc400980c21a9c241848101aa190c1f980710d4a00240ae816108aa0ddc1b5810881ab036c1b2811f055101c608b83f304ee1a94113816c80db061418d801f009e1994026837f0d4e01c426984b300820354346802300d90356027801f009a0c6c02381bd0cca0dfc18a836f0816035410283b881ab1a9c0ff822701aa09da036c06d01ab046432a404f8822052c1ee81ad06361214241804f079501be23a869e809f0a84152846904b619fc209856904a611d4337404d803e011c30e81ad0c2d00f6242848306020ca200fc31b035e011c20681bd003e00f430a8619009a186c1b28061008e09843c8404d808e061411983d3009e01bc31283ef0a3210d427281750f960c5c0f4824d06be0f041a28620807b007c023840d037a0c6c0c2803d009a025e01183d301aa08ca026c3ed012e147425986510232000201ec01f008e10340de831b035e06140a5804d0cc2010401e8071086a14641f780978f7a06cc347403d8d16120c34a803d06d210141e682fd08b9013618d81af030a0f4c07c8111009a1e3c28d840f02620d8c18f866c809b06140d7831b01f204441e987c706a20134259851d081e04c41d6866b02be077c31e404d830a06bc18d80f90222069c02680970cd6008431e409787a6120c020817701f6093408b80970c81069e1e987c706a206140d7831b01f2044406d815f008205dc07d824d0216046432983650551057e06d8037090a0e4c1c783890296198c33683010f4a0d241be815f01e504461e982a1054a115c1f5825b081e146c28c878f086a01c4331866b00c2008431e836501b6047c08440f987a6008c0c280f907d6103c06ac0d50a3503e61f283d3090a0e4c241838f071212040a580f906020f2c1a483e9081e146c28e878f09661f1c02683510482115207cc45f0d39013633686490082045c07d403d890a0e4c1c783890d2a1a2c1808348803f0e54023840d037a007c01e83470a2618c201ec3450cd1007e1d5839506de011c20681bd063606bc01e83ff06ce117c1b783e9030a0a6c15281a703ce07fc0ee81db042603e400f811102160132088c42d097d007e00e801f0c5103e635981110c8d01361a683b101f2146428e804d096618bc08b8000876310ec35641a786de0fa406d811f034e146407c83450d65069e21a87c1068e09341a2810900b218ea01ec3950756010c18a836f07d2011c20681bd0636061420581a707621adc01e80f8876311b435c41a7808601bc1e783d103660ee4356820503fe069c1138645022e09da1d5c395008e0c6c30a83ab08da189a1d5c36f008e188c1e8804f00de18941a283ff0c410e561b78047081a06f41ca861b04c310041308620872b0c6c023840d037a0dbc0d983950cc61a6402083cf08761a6c1ff806f0d390e561b783e705fe12141c9838f0712052c1a48401072a1ad421d8006872b0dbc200843f0d5619a41e7804100dd00f601e85188637011c18d81bd0d0a06cc2208686863706b433841b3890a12040d94261890a120421d861f0367077418d41ab893611f2023c1b30356011c33b41af871e0a840a04047830a067c0d581af008e0e5204bc40506d2117203ac4010871011e21a865f0ce201d432580470cfe094c3e08675064e025a023c4350ce201d4325843504c20d9c33a80470f8207a412683c1072f0d1433d43958356067c0d981850a3219dc32f83ef01f219f420783d307c619ca1c3c43f0cea100433d437f88ca1aa21b7c4850906052c17f83e707950d8e1f683ef0cc50d861e983d10d2508ce1e987b883bf08cc0ef430981c20c2414b435d874a0b540a0435b830e1d7a1a9c1db00550c1e1fb87aa85c307a402342d18562107409983108247113c091404d80b2013209cc2af02710a8e0a6879882730b8c09c423b86b20b820dcc4090795048e163849280af048c02b86770c2e064432f40f181e2091a0cbc14b032d02a60548018833302140664197829a06e2046c02f0119015e11d80568327064c0cc82a30316065c1684199832606640c782d085471b040c8872883270a8c183818703260b42183c76103121b32151c7410e5a0634361426989ba0a3a128c2b1060e09420acc02b02b210ac0294267850a05e4151805c846309a42df85bb04ce1702090c121028107ce15981cd046208a40f941ef83de1d7a1a7c5df04ce17821a4c40507290b261dc840a845b135c24e822d03a5087e0e182bb08fe135c24e82290495087610f860a81270b2404940d184e2087406842cf87c2108a059c2cf01650d0e236878681c7038c2908028868309c417180d08377052c0a681ba84d70ee43b9425584d6095219dc42d0bd10b2e16585fa866b060c2d0432987f60f2a192c41303790c2618484c484d70af4135432386ee175a0f9c4f10a76121a02dc1830202016c0f9426b89860bac27082330955038e15a839901c604da043c03b010d09a613485eb04de17d2134c26904d617b20f3c1e7049108e6163823909250c76291848686370f842124319890a1f12082c10502060062189c18100be07f20c0c20103fa100c0c04311855a0b9a184c4c102350aa603081088383090c15481530382) (ReplayFast.packedGroup 6 0x93a023c007036d011600381ec8087001c0734041800e028a00cc007003100f60618142806f10b42f24035800e0294054402f8686024a003c0070b15009e05e8182800f0dec003401f817a0b6c0e282090401003616d807e80130e9c0154007801a162c1bc8009000e15ca006c58b001a0de42b581450a91005e37d81ef0ee5004e1c1802f030e0652006c58b09320032007c2a7004d00360078013001a0a2c0508091041600da006c37b06da005c007800d050604241ae400d80760dec1bc801f073a0ef41da8017001e0034009809105aa0bd41608169006a02b415184150326156201ac20305aa0de41de83b5001e004c3d781f5082a00d201dc3a5075100de05f8202806b003c0068045032614fa017c75903161da2015c0bd0a05009e00081e2803b081c00e400382aa000a012c0df0235008e0a280d080430adc271802880130e7c2408008803f003c006808b0142023a00ec2d30a51006e00d825e800f15dc00e800706e2007c2bc40078b0215ec1d08006803b15dc15e83c3077a0ed41e382ff06f20df42bd85430a9e007414b401f873a001a00ec4c90a76075c275841b0112088a00dc52103ad00261d28304800f0c0c17f81a30672106c04d8005814e075a000c0070002021c015803b05360a94004801b065a0f8c1ac830f00b20914095808f000a014405580ca8037001c1f384470013002400380010036007401a801f009a0594350401d8002001c00d8009003a1a640b28674803b001c010800706de100401b401b800e0094242800705fe120c1f3801d0f520dbc1fe80370035007630b80430012001c1b78001010e19e432f81d90c5600740138677006e008c03584ad086a0b841dc402787f20e5a012c03d021a0dd402c402186420162004c00700120084220800700120cac33b402380ca0a9c150805702fd008601e83750219006e1a286a2801306bc14d800700920d5c0008087054a0e4c20d830f047609140928373000e0a6c02483570002021c152839308360c3c11d824500560e2419e80ab00b20a24030864e800f006c003840901ad001e003801b003e002422086768013001c00d801f004e052c004868d0cca008c1eb814900821e6c2808509096a01ac0c6868508e61a9401786a3004a0fc4010402f8602121424184010f120f2a012c63706961a8a010c68d07ae0bec01086a3082e0ebc222846b0d4d00860fc802080131104003c06d000e1a3c07c8672800f006c00f806d0096009c011806d094614243c784b50a3603541e9802f000e04c43334007805e006c013814b008e0f9435681b5000e11ac00480250d0d00be00d802700da0004017819101f2199c031852b087e1aaa017c01b003e009c0a586770cf206441f080470cbd006e036801b005e1a6407c8674805f006c0178697004e0194198806d000212142e181910cea198c038843b0d3500be00d806e804f006c013801f0cea009c00d801f00da121407c8699087a00ba013c01b004e1a5c03484410d31009e013804f087e01a424281eb0d5501a603680d4809f009c036804b8d4203e433b4027887a012c22086a3071e0a8419380270285012e220861c806b1a640d98674805f074434d4025809e193200dc4850036074400d802f0cee144c012402f803600d403a806d01aa01f422086670322063c30f8687005e025a01ac06d01aa110433c4025868e18da00dc345003601f403680f30d4619ec1ee80d50d560f5c00080350c5a009406d85050a1212e425a804b0c42010c03483470c760694334818d0d12049c32381150cb1012e00083dd006a18b41c9838f07120e4402581cb011a02543cb408d8002030c197808c81e70d1403680d508821aaa00dc06d090a120400d868d07ba03cc00d868d090a10f40e8869081f3121424083e103ba10a2017c02f025613ba00dc07d00020e3c1508345068e1a4431a801b0cc2063c0c886830c3219cc017812109dd03ce211868e81b700943cd40d5890a12041674097868e18e203ec06d0002170c1bc85c880eb1214038c1f704f101b6000839307120ce40ec833680c3163c0a2859680b300f4187404d803e19da01ec00107260e240b283530679007e0a583dd00790006000801f009a066c33a404f807e044c07d404d8296000402383e10812066c0d086770cf2121421d842f0cf5011e2428483060206e200fc047003e00040cd861680130d9c004401f8002066c0d0801f0ced00de21f867a803f000400f848509060f9c17f87a903360e5a00fc185012e00040cd86728013120c203825708b9000600481a90cbe011c00481a90c2e007c01b8001086a146400481a9030a11cc3e4867c806f007c00481a9006e0e1c1b74037801211cc00084350a32007c1f78361030a103a010c48500e900060c280090352007c00083ef008219cc01183d3009a19f420783d30a3614743c784b30f8e008407d83510c7e042c01b823d01e6036c325810f0c9d01361e98483090208fc1f2845506a20c2c3c681308003007c00481b1035206142428393071e0e240a582ff07ce000402683490cfe06d433e846f0d010136000836f00fa07a433a87c90cfa1184164400186de0fbc02087cb049a146428e84b3087e19ec20083ff0cea19fc3dd864b00020d1c319400189ca0c1c1af8059023a193c31f81150001007e00481b1035219da004c0470542)))) (q (q (ReplayFast.packedGroup 6 0x1672021c2b90276075201ac213006900ae1bd801509360044021801500ce015c05e802b01fa03fc063800b043a0ecc3b84043867609aa020c04100910076044801c80630e84018403d87320a4a019c0270065004e0268012800300040e0402b80ae03fc07e802b071a009c05e82db00ee02040218045007901360e380b70666029404c40138026033406780bb001500060008242807f0a24026403d812e060201cc085082606fa01ac079019d00ce16c8225030609fc080805b00ca0252016c427006600b406340118be6004410b820f042a00542ed86130bd2172c014c2b501a5004630085f3005e18340088213015600a4132826f04e208c42d08183086e040405a80b901860e141c6812d007a051c19c837d007100a6008860d0052051400a849b0b6e02ac10483b906761ddc36e812f02521c2a014c01104120054010c49b07720cec392401180220084106802904e200d411840298bb60514024803f0595008600880210bb60b7c13882ab0082014c2d3402180521734166814500420c8c2d14029855617a416687a300c613da008c02904de09c4008820d017a0cd41184011802209542e6401184e2004416682f9043e13da008c011069d00a614784f705d600a400a80590bae176401183770b4501060e1841d08fe0102031c41d038601a2020c041045201fc058404188fe056c115831d03a500be00a8612802701ec0398012802b0054017860c8063002c0204017885600c40634015802a0b5430683a30586005a012c5e90bf605c42e54017892e078417a40158c02176c0318015028a0b2c18884f70986023c30783750c11005603181450c1a0e8c00b82d9004a0b1c112812306320052012c063002e17cc138828f0be613e42608025017a0e2a00bc063028a018c30683a305b20abc24085e9059a0c4427b84c309ae005c04782c7044a048c20d860f08a60a040e0401780c617cc13885e9059a0c4427c84c109ee13d425481c307720b6415780df01160884216807103e202bc0b782dd002e009607b8024802f0964131828508ce086400b4015883e0a0400a405d8106032201fc0bd007d00d605e81830b5209bc2d0820d02f20174133803503921e2a031c5b700a70df4304403f830616da008c2af05ba16dc08081830bd20ee405782cd0386161421686570e3e1c3400882190182030c06c81850dae1aec04e809f007e018a020c053067a0c341998012802b113c11280410029022e1aa84c3026e04d411a82370702073c0e6808a812b02d404080a10259019e0e2820900ae009c16d80bd01fa03fc04a801901020834063406380c6019a050c0e501d2004a02ec20d00b9025e0e38012804b09c4012401d817a083c16a82c1038a054417b801d012a0eec3c48047033a0a7204ac0bd0626015a049c085019d015602a80c68123055439b4015802a08e2046c285041a05e4042832481130b0410a80f4810f085c143401585ae005203fc47f011101f60b1824880e310b43db406b84da04e2031c063094101a6175847f01161e8202fc16b02fa017c283404989d61374024406380c61622032c0b9027d018e1bc857480c3051403f4049855a0b92022c0c5038e026201ac0bd02e5002e0058034800f002c003404380160122020c00b008900f600580428033002c02040138032002e0308479007a0534005814b002611d4030c00b007a01a423d807c80171574005803d010e00f4390400b801615742b8828b001615c401e806a8017157401e82dd00ca002c031403d8a8a0f141df83b70142083c10a8433011a00f403080a7012a109421e809680c302341e283bf0a8a02841078433042a085c1db85550aae10b403084250122156a01ec08d078a0efc2a280a1041e10cc10a83b701860184212803d0f020d2c37f403d81420b542a28093014208540308071018a0edc1e28425067a0e3401e40938a8a02840618294811b0f141df85450142083c2198215042e0edc17882ef05da01840498425019602fc062814f076e0f14212814d072602a404640cb8ab615542ab841d085a1aac0a740bf829a052c23a819281530cf403840a780c20282051c39b004502862b8800b0b0d025e0a6814b0eca1d540c486d0812b05340a587670eae062436940938712053a046c08d0cce061c3434091883a1e02047c145053d003e14d800e811b000432e408b856608b2044c1cf03e501b615d824a80cb002c2a0406380ca018a034c14d00da1d7c0c5876c80c31204034405984d213aa00ac27d00b1002e1bd82dd00c215fc00580150296012c23c837308da03c2043c47908ea06ea031c0630a9901fe15782e3053d01f60a6814b0e760d6c3b5407180e2157a03ac28905e501c620e857c80df02f40fe406d82961cea035c14d029601ac0dd80130ab901ae23a809080d30b54161814e80c705142b6406180c201a41bd803b076e002c00a83c901de0dcc22a80630ace037c381844b0b050186034801506f6002c077803b00c215942a880df0e0201ac23c804a80d700ec2be406980d205142b8406986f6154a031c37b00c6152a032c28d0102065a031c03b0a8e038c2a8403b892a0e7c01d40618aa21594138856e80b305e43ce4055833e0152025c3a50095015e16d80bd02790146158813305cd013e0a282ab07360d02026c2bf02cd012e1ce83a8800f001c0824049800e) (q (ReplayFast.packedGroup 4 0xb540228035000e02242e685cf017a015c013802d0206168c141808d0026037c2dc821d076609cc383401783d2003404485da801b0b5423f833b057a003420e84eb0a5e17a412e81c30bf6055c05985cb010e17ca006c3b906760b542ed802105820bcc145805f004a1d72000c10705aa107415e84eb0a6a143c0068033057e09ec1128001089211443078611007a16da006c01101ea0a641418007083a072c16a85f3007217a405e808d00de003400b85cb02f603ac048403989d614dc26c806d0052054c01c85ca8043082410a803b002a008401d80370b6e085401d81450c0100ee1bc8006806f0df40034035857e01d2018c49b0ee500660a282d0800f001c304804900620b342fb80190b6609b403083730c0d001e304804900620b3405682d90f6600dc05780070ba61edc26384fb055a03b42d982cd028a0b9a003c0070063182402585fc80330dec30440078c1203b403283a505b205040818031009a00643d980b5000e03dc01a8373028a0abc01d804f0b8e09d4184404f80761812026c03b0b6100c63048065074a0b640a081030f6602d400380ed009216cc1cd82af059a051402782f900a2094427b841b0892130c14b825f01ba00c411282c500f900c62f780310be1012e1bc84990096180a024c0ad06f21792022c5e9041e) (ReplayFast.packedGroup 3 0xb6c05e802f0042007c03381c50f120eec03780470806003c00584fd0b6e0e6c01185f280170e6c2fd82cb0016026c05585b5028a01aa005c02100aa0792004c0010c0100160008601000a05140038057017a16dc07f80fd0c1a002c02e4005805e107415d8005073613ac00d805905a214dc06e826505220b2c26c81d3004e054c11785b70be6038412384510c1d0016017841d000202f427580050a72026c17480030bfe07ec2d6805d000d000e1ba8006800300543098013000613ac29b84d90001000e006803f017a00241078013000e17cc0e5860d033203340ac80030b95004e00b8013001a00742ed4013802a))) (q (ReplayFast.packedGroup 2 0x62000c02f001e10740088001000a00ac009800b0bc617b40e1839b01be00a402185c10136024c003400b883a051400540138576169c2d485ad059a0102007c001001a00bc2e785d10056028c2d1400d80420014000801506760ee4018400b87360ac4245801b0a76037c24f82f90bbd001600285db0012) (q (ReplayFast.packedGroup 1 0x2c01b85b6800700342ed4001800a00342e6802f0002002c01b85a6800300bc002800d0b9a13ac29c82e90002086c01985a7011e000c2f3400b8736) (ReplayFast.packedGroup 0 0x60de4000859c8007001c2cd4001801200bc00082cd0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12336 : (runProg 5 (evenMask 217) (s12336,get4 s12336 0) p12336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h63 h64 h79 h80 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u38 := (R u56 (R u40 (R u39 Z2033 39) 40) 56)
  have u36 := (R u56 (R u40 (R u39 Z2036 39) 40) 56)
  have u48 := (R u56 (R u40 (R u39 Z2038 39) 40) 56)
  have u8 := (R u56 (R u40 (R u39 Z2040 39) 40) 56)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s12336 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1198,(R u113 Z2613 113),(R (R (R Z5746 u48 48) u63 63) u127 127)⟩,⟨Z184,(R u124 Z1443 124),(R u109 (R u93 Z3141 93) 109),(R (R Z6492 u24 24) u64 64)⟩,⟨(R u79 Z544 79),(R u113 (R u65 Z1701 65) 113),Z3632,(R Z7191 u80 80)⟩,⟨Z986,(R u45 Z2300 45),(R Z4656 u48 48),(R Z7845 u64 64)⟩⟩,⟨⟨(R u1 Z38 1),Z1254,Z2780,Z6016⟩,⟨(R (R Z270 u8 8) u38 38),(R u93 Z1492 93),Z3319,Z6656⟩,⟨Z599,(R u108 Z1846 108),Z3829,(R (R (R Z7433 u24 24) u64 64) u80 80)⟩,⟨Z1019,(R u109 Z2360 109),(R Z4947 u48 48),Z1019⟩⟩,⟨⟨(R u1 Z91 1),Z1353,(R u56 (R u40 Z2852 40) 56),Z6200⟩,⟨Z382,(R u93 Z1528 93),Z3434,Z6795⟩,⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z1976 u104 104),(R (R Z4030 u8 8) u48 48),Z7516⟩,⟨Z1042,(R u113 Z2515 113),(R Z5368 u48 48),Z1042⟩⟩,⟨⟨(R u65 Z129 65),Z1411,(R u124 Z3082 124),Z6412⟩,⟨(R u14 Z472 14),Z1618,Z3540,Z7054⟩,⟨Z925,Z2209,(R Z4350 u48 48),Z7582⟩,⟨Z1140,(R u113 Z2555 113),(R Z5527 u48 48),Z1140⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1230,(R u113 Z2617 113),(R (R (R (R Z5782 u36 36) u48 48) u63 63) u127 127)⟩,⟨Z188,(R u124 Z1452 124),(R Z3181 u64 64),Z6520⟩,⟨Z562,(R (R Z1735 u36 36) u38 38),Z3641,Z7285⟩,⟨Z992,(R u109 Z2316 109),(R (R (R Z4707 u48 48) u63 63) u127 127),Z992⟩⟩,⟨⟨(R u1 Z44 1),Z1309,Z2785,Z6036⟩,⟨Z286,(R u93 (R Z1499 u77 77) 93),Z3337,(R Z6672 u64 64)⟩,⟨(R u108 Z607 108),Z1854,Z3861,Z7490⟩,⟨Z1026,(R (R Z2485 u80 80) u104 104),(R Z4986 u48 48),Z1026⟩⟩,⟨⟨(R u1 Z101 1),Z1358,Z2946,Z6228⟩,⟨(R (R Z401 u80 80) u104 104),(R u93 Z1535 93),Z3458,Z6812⟩,⟨(R u49 (R u1 Z846 1) 49),(R u40 (R u39 Z1986 39) 40),(R Z4084 u36 36),Z7534⟩,⟨(R u93 Z1083 93),(R u113 Z2519 113),(R (R Z5385 u38 38) u48 48),(R u93 Z1083 93)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z1415,(R u124 (R u108 Z3086 108) 124),Z6436⟩,⟨Z499,(R (R Z1631 u24 24) u64 64),Z3589,Z7084⟩,⟨Z932,Z2235,(R Z4476 u36 36),(R Z7637 u24 24)⟩,⟨Z1148,Z2575,(R (R (R Z5580 u48 48) u63 63) u127 127),Z1148⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1238,(R u124 Z2663 124),(R (R (R Z5856 u48 48) u63 63) u127 127)⟩,⟨Z192,(R u29 Z1474 29),Z3208,Z6556⟩,⟨Z571,Z1762,Z3739,Z7309⟩,⟨Z999,(R u109 Z2323 109),(R (R Z4790 u8 8) u38 38),Z999⟩⟩,⟨⟨(R u65 Z65 65),Z1322,(R (R Z2835 u120 120) u127 127),Z6120⟩,⟨(R u39 Z316 39),(R u29 Z1504 29),Z3355,Z6684⟩,⟨(R u14 Z688 14),(R Z1867 u104 104),Z3874,(R Z7501 u24 24)⟩,⟨Z1030,(R u113 Z2506 113),(R Z5019 u36 36),Z1030⟩⟩,⟨⟨(R u65 Z115 65),Z1368,(R u124 Z2988 124),(R Z6312 u80 80)⟩,⟨Z406,(R u93 Z1580 93),Z3503,(R Z6877 u64 64)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2136,Z4114,Z7553⟩,⟨(R Z1116 u24 24),(R u49 Z2524 49),(R Z5459 u48 48),(R Z1116 u24 24)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z1425,(R u124 (R u108 Z3092 108) 124),(R Z6452 u24 24)⟩,⟨(R Z507 u78 78),Z1650,Z3596,Z7090⟩,⟨Z941,(R u108 Z2279 108),(R (R Z4550 u63 63) u127 127),(R (R Z7681 u24 24) u64 64)⟩,⟨(R Z1170 u24 24),(R u49 Z2588 49),(R Z5610 u36 36),(R Z1170 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z1249 u120 120),(R u113 Z2708 113),Z5992⟩,⟨(R Z244 u77 77),(R u93 Z1486 93),(R u124 Z3309 124),Z6584⟩,⟨Z582,(R Z1813 u103 103),Z3793,Z7318⟩,⟨Z1009,(R u45 (R u14 Z2336 14) 45),(R (R Z4861 u8 8) u36 36),Z1009⟩⟩,⟨⟨(R u65 Z70 65),Z1335,(R (R Z2839 u103 103) u127 127),Z6152⟩,⟨(R u79 Z331 79),(R u29 (R u14 Z1508 14) 29),Z3375,(R Z6712 u64 64)⟩,⟨(R u14 (R Z695 u13 13) 14),(R Z1972 u104 104),Z3878,(R Z7508 u24 24)⟩,⟨Z1036,(R u113 Z2511 113),(R Z5322 u48 48),Z1036⟩⟩,⟨⟨(R u65 Z125 65),Z1407,(R u124 Z3029 124),(R Z6336 u80 80)⟩,⟨(R u1 Z420 1),(R u93 (R u79 Z1591 79) 93),Z3531,Z6950⟩,⟨Z906,(R u108 Z2177 108),(R Z4280 u38 38),(R Z7567 u24 24)⟩,⟨Z1132,(R u49 Z2530 49),(R Z5501 u48 48),Z1132⟩⟩,⟨⟨Z179,(R Z1439 u60 60),(R u124 (R u108 Z3097 108) 124),(R Z6476 u24 24)⟩,⟨Z522,(R Z1658 u80 80),Z3616,(R Z7094 u64 64)⟩,⟨Z967,(R u124 (R u108 Z2285 108) 124),(R Z4596 u38 38),Z7761⟩,⟨Z1184,(R u113 Z2602 113),(R (R (R Z5679 u38 38) u63 63) u127 127),Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1199,(R u113 Z2614 113),(R (R (R (R Z5760 u36 36) u38 38) u63 63) u127 127)⟩,⟨Z185,(R u124 Z1446 124),(R u109 (R u93 Z3150 93) 109),Z6496⟩,⟨(R u79 Z550 79),(R u113 (R u65 Z1704 65) 113),Z3633,(R Z7199 u80 80)⟩,⟨Z988,(R u45 (R Z2312 u13 13) 45),(R (R Z4670 u63 63) u127 127),Z7846⟩⟩,⟨⟨(R u1 Z39 1),(R u29 Z1255 29),(R Z2781 u120 120),Z6020⟩,⟨Z276,(R u93 Z1493 93),Z3320,Z6660⟩,⟨(R u108 Z600 108),Z1848,Z3830,(R Z7481 u80 80)⟩,⟨Z1021,(R u109 Z2363 109),(R Z4961 u48 48),Z1021⟩⟩,⟨⟨(R u1 Z92 1),Z1355,(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6212⟩,⟨Z385,(R u93 Z1530 93),Z3452,Z6800⟩,⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R u40 (R u39 Z1981 39) 40),(R (R Z4032 u8 8) u48 48),Z7520⟩,⟨(R u29 Z1044 29),(R u113 Z2516 113),(R (R Z5373 u36 36) u38 38),(R u29 Z1044 29)⟩⟩,⟨⟨(R u65 Z130 65),Z1412,(R u124 Z3083 124),Z6416⟩,⟨(R u14 Z478 14),(R Z1627 u24 24),Z3564,(R Z7068 u80 80)⟩,⟨Z926,(R u108 Z2223 108),(R Z4352 u48 48),Z7625⟩,⟨Z1143,(R u113 Z2556 113),(R Z5537 u48 48),Z1143⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1232,Z2626,(R (R Z5809 u38 38) u48 48)⟩,⟨Z189,(R u124 Z1457 124),(R Z3182 u64 64),Z6536⟩,⟨Z565,(R Z1736 u36 36),Z3642,(R Z7289 u64 64)⟩,⟨Z993,(R u109 Z2318 109),(R (R (R Z4708 u48 48) u63 63) u127 127),Z993⟩⟩,⟨⟨(R u65 Z62 65),Z1311,(R Z2786 u120 120),(R Z6056 u24 24)⟩,⟨Z289,(R u29 Z1501 29),Z3339,Z6676⟩,⟨(R u108 Z611 108),(R u108 Z1858 108),Z3866,Z7492⟩,⟨Z1027,(R u49 Z2490 49),(R Z4992 u36 36),Z1027⟩⟩,⟨⟨(R u1 Z102 1),Z1359,Z2965,(R Z6248 u24 24)⟩,⟨(R (R Z403 u80 80) u104 104),(R u29 Z1554 29),Z3489,(R Z6823 u24 24)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u40 (R u39 Z1987 39) 40),Z4094,Z7535⟩,⟨Z1095,(R u113 Z2521 113),(R (R (R Z5411 u48 48) u63 63) u127 127),Z1095⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z1418,(R u124 (R u108 Z3088 108) 124),Z6440⟩,⟨Z500,(R (R Z1632 u24 24) u64 64),Z3591,Z7085⟩,⟨Z933,(R u124 (R u108 Z2271 108) 124),(R Z4516 u36 36),(R (R Z7642 u24 24) u64 64)⟩,⟨Z1160,(R u49 Z2577 49),(R Z5593 u48 48),Z1160⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1239,(R u124 Z2674 124),(R (R (R Z5868 u48 48) u63 63) u127 127)⟩,⟨Z193,(R u29 (R Z1483 u13 13) 29),Z3209,Z6560⟩,⟨Z573,Z1763,Z3756,Z7310⟩,⟨Z1003,(R u109 Z2325 109),(R (R Z4828 u8 8) u36 36),Z1003⟩⟩,⟨⟨(R u65 Z66 65),Z1323,(R (R Z2836 u103 103) u120 120),(R Z6124 u24 24)⟩,⟨(R (R Z321 u8 8) u15 15),(R u29 Z1505 29),Z3357,Z6692⟩,⟨(R u14 Z689 14),(R u109 Z1906 109),Z3875,(R Z7503 u24 24)⟩,⟨Z1031,(R u113 Z2507 113),(R (R (R Z5020 u36 36) u63 63) u127 127),Z1031⟩⟩,⟨⟨(R u65 Z116 65),Z1369,Z2991,(R Z6316 u80 80)⟩,⟨(R u1 Z408 1),(R u93 Z1581 93),Z3505,(R Z6880 u64 64)⟩,⟨Z883,Z2156,(R (R Z4118 u63 63) u127 127),Z7559⟩,⟨(R Z1117 u24 24),(R u49 Z2525 49),(R (R (R Z5472 u36 36) u63 63) u127 127),(R Z1117 u24 24)⟩⟩,⟨⟨Z174,Z1427,(R u124 (R u108 Z3094 108) 124),(R Z6456 u24 24)⟩,⟨Z509,(R Z1653 u80 80),Z3613,Z7091⟩,⟨Z957,(R u124 (R u108 Z2280 108) 124),(R Z4584 u36 36),(R (R Z7684 u24 24) u64 64)⟩,⟨(R Z1172 u24 24),(R u49 Z2589 49),(R (R (R Z5646 u48 48) u63 63) u127 127),(R Z1172 u24 24)⟩⟩⟩,⟨⟨⟨Z35,(R Z1251 u120 120),Z2734,Z5996⟩,⟨Z247,(R u93 Z1488 93),(R (R Z3314 u120 120) u127 127),Z6588⟩,⟨(R Z588 u44 44),(R Z1814 u103 103),Z3794,Z7390⟩,⟨Z1016,(R u45 (R u14 Z2339 14) 45),(R (R (R (R Z4867 u8 8) u36 36) u63 63) u127 127),Z1016⟩⟩,⟨⟨(R u65 Z71 65),Z1344,(R u56 Z2841 56),Z6156⟩,⟨Z332,(R u29 Z1509 29),Z3382,(R Z6789 u80 80)⟩,⟨(R u14 (R Z696 u13 13) 14),(R Z1973 u104 104),Z3879,(R (R Z7511 u24 24) u64 64)⟩,⟨Z1037,(R u113 Z2512 113),(R Z5347 u48 48),Z1037⟩⟩,⟨⟨(R u65 Z126 65),Z1408,(R u124 Z3034 124),Z6367⟩,⟨(R u65 Z434 65),(R u93 (R u79 Z1593 79) 93),Z3533,Z7029⟩,⟨Z907,Z2182,Z4306,(R Z7572 u24 24)⟩,⟨Z1133,(R u113 Z2551 113),(R (R (R Z5502 u48 48) u63 63) u127 127),Z1133⟩⟩,⟨⟨Z180,Z1440,(R u124 (R u108 Z3098 108) 124),(R Z6480 u24 24)⟩,⟨(R Z533 u15 15),(R u49 (R u1 Z1669 1) 49),Z3617,(R (R Z7117 u24 24) u64 64)⟩,⟨Z980,(R u124 (R u108 Z2287 108) 124),(R (R Z4604 u38 38) u48 48),Z7789⟩,⟨Z1193,(R u113 Z2604 113),(R (R (R Z5701 u48 48) u63 63) u127 127),Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1228,(R u113 Z2615 113),(R Z5772 u36 36)⟩,⟨Z186,(R u124 Z1448 124),(R u109 (R u93 Z3151 93) 109),Z6512⟩,⟨(R u79 Z555 79),(R u113 (R u65 Z1705 65) 113),Z3635,Z7206⟩,⟨Z989,(R u109 Z2313 109),(R (R (R Z4705 u48 48) u63 63) u127 127),(R Z7848 u64 64)⟩⟩,⟨⟨(R u1 Z42 1),(R u93 Z1281 93),(R Z2782 u120 120),Z6024⟩,⟨Z277,(R u93 Z1495 93),Z3326,Z6664⟩,⟨(R u108 Z601 108),(R u108 Z1852 108),Z3848,(R (R Z7485 u64 64) u80 80)⟩,⟨Z1022,(R u109 (R u79 Z2412 79) 109),(R Z4969 u36 36),Z1022⟩⟩,⟨⟨(R u1 Z99 1),Z1356,(R u49 Z2895 49),Z6216⟩,⟨Z391,(R u93 Z1531 93),Z3454,(R Z6806 u24 24)⟩,⟨(R u14 Z789 14),(R u40 (R u39 Z1983 39) 40),(R (R (R Z4046 u8 8) u63 63) u127 127),Z7522⟩,⟨(R u93 Z1070 93),(R u113 Z2517 113),(R Z5376 u36 36),(R u93 Z1070 93)⟩⟩,⟨⟨Z141,Z1413,(R u124 (R u108 Z3084 108) 124),Z6428⟩,⟨Z488,(R (R Z1628 u24 24) u64 64),Z3581,Z7082⟩,⟨Z930,(R u108 Z2224 108),Z4462,(R Z7626 u64 64)⟩,⟨Z1144,(R u113 Z2557 113),(R (R (R Z5550 u36 36) u63 63) u127 127),Z1144⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1233,Z2628,(R (R (R (R Z5810 u38 38) u48 48) u63 63) u127 127)⟩,⟨Z190,(R u124 Z1459 124),Z3195,Z6548⟩,⟨Z568,Z1756,Z3649,(R Z7303 u80 80)⟩,⟨Z997,(R u109 Z2319 109),(R (R Z4741 u8 8) u36 36),Z997⟩⟩,⟨⟨(R u65 Z63 65),Z1316,(R u56 (R u39 Z2797 39) 56),Z6088⟩,⟨Z296,(R u29 Z1502 29),Z3351,Z6680⟩,⟨(R Z612 u80 80),(R u108 Z1859 108),Z3868,Z7495⟩,⟨Z1028,(R u49 Z2496 49),(R Z5007 u48 48),Z1028⟩⟩,⟨⟨(R u1 Z103 1),Z1360,(R Z2970 u60 60),Z6276⟩,⟨(R (R Z404 u80 80) u104 104),(R u29 Z1555 29),Z3498,Z6833⟩,⟨(R u113 (R u65 Z872 65) 113),(R u39 Z1996 39),(R Z4102 u48 48),Z7536⟩,⟨Z1101,Z2522,(R Z5426 u48 48),Z1101⟩⟩,⟨⟨(R Z165 u36 36),Z1419,(R u124 (R u108 Z3090 108) 124),Z6444⟩,⟨Z505,Z1641,Z3594,Z7086⟩,⟨Z934,(R u124 (R u108 Z2274 108) 124),(R Z4534 u48 48),(R (R Z7677 u24 24) u64 64)⟩,⟨Z1165,(R u49 Z2578 49),(R Z5603 u48 48),Z1165⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1241,(R Z2677 u120 120),Z5980⟩,⟨(R u1 Z195 1),(R u93 Z1484 93),(R u124 Z3302 124),Z6564⟩,⟨Z576,Z1765,Z3763,Z7311⟩,⟨Z1004,(R u109 (R Z2328 u77 77) 109),(R (R Z4839 u8 8) u36 36),Z1004⟩⟩,⟨⟨(R u65 Z67 65),Z1328,(R (R (R Z2837 u103 103) u120 120) u127 127),Z6132⟩,⟨(R u79 Z328 79),(R u29 (R u14 Z1506 14) 29),Z3359,Z6696⟩,⟨(R u14 (R Z692 u13 13) 14),Z1969,Z3876,(R Z7506 u24 24)⟩,⟨Z1032,(R u113 Z2509 113),(R (R (R Z5028 u38 38) u63 63) u127 127),Z1032⟩⟩,⟨⟨(R u65 Z117 65),Z1380,Z2997,(R Z6328 u80 80)⟩,⟨(R u1 Z414 1),(R u93 (R u79 Z1582 79) 93),Z3527,Z6887⟩,⟨Z894,(R Z2159 u44 44),Z4254,(R Z7560 u64 64)⟩,⟨(R Z1119 u24 24),(R u49 Z2526 49),(R (R Z5476 u38 38) u48 48),(R Z1119 u24 24)⟩⟩,⟨⟨Z177,Z1430,(R u124 (R u108 Z3095 108) 124),(R Z6460 u24 24)⟩,⟨(R Z510 u78 78),(R Z1655 u80 80),Z3614,Z7092⟩,⟨Z959,(R u124 (R u108 Z2282 108) 124),(R (R (R Z4587 u36 36) u63 63) u127 127),Z7725⟩,⟨Z1180,(R u49 Z2590 49),(R Z5658 u48 48),Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1252 u120 120),(R u56 Z2749 56),Z6008⟩,⟨(R u14 Z255 14),(R u93 Z1489 93),Z3317,Z6596⟩,⟨Z594,Z1815,Z3799,(R Z7402 u80 80)⟩,⟨Z1017,(R u109 Z2357 109),(R (R (R (R Z4897 u8 8) u48 48) u63 63) u127 127),Z1017⟩⟩,⟨⟨(R u1 Z89 1),Z1347,(R u56 (R u40 Z2843 40) 56),Z6184⟩,⟨(R u79 Z334 79),(R u29 (R u14 Z1510 14) 29),Z3422,Z6793⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z1974 u104 104),Z3881,Z7512⟩,⟨Z1040,(R u113 Z2513 113),(R Z5353 u36 36),Z1040⟩⟩,⟨⟨(R u65 Z127 65),Z1409,(R Z3051 u127 127),Z6384⟩,⟨Z459,Z1606,Z3536,(R Z7033 u64 64)⟩,⟨Z923,Z2187,(R (R Z4310 u63 63) u127 127),(R Z7574 u24 24)⟩,⟨Z1134,(R u113 Z2552 113),(R (R Z5508 u63 63) u127 127),Z1134⟩⟩,⟨⟨Z181,Z1441,(R u124 Z3100 124),(R Z6484 u24 24)⟩,⟨(R u79 Z539 79),(R u49 (R u1 Z1675 1) 49),Z3619,Z7165⟩,⟨Z983,(R u124 (R u108 Z2288 108) 124),(R Z4614 u38 38),Z7835⟩,⟨Z1195,(R u113 Z2605 113),(R (R (R Z5716 u36 36) u63 63) u127 127),Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1229,(R u113 Z2616 113),(R (R (R Z5773 u36 36) u63 63) u127 127)⟩,⟨Z187,Z1450,(R Z3180 u64 64),Z6516⟩,⟨(R u79 Z557 79),Z1712,Z3639,Z7243⟩,⟨Z991,(R u109 Z2315 109),(R (R (R Z4706 u48 48) u63 63) u127 127),Z991⟩⟩,⟨⟨(R u1 Z43 1),Z1307,(R Z2784 u120 120),(R Z6028 u64 64)⟩,⟨Z285,(R u93 Z1497 93),Z3335,Z6668⟩,⟨(R u108 Z606 108),(R u108 Z1853 108),Z3854,(R Z7489 u24 24)⟩,⟨Z1025,(R u109 (R u79 Z2421 79) 109),(R Z4974 u48 48),Z1025⟩⟩,⟨⟨(R u1 Z100 1),Z1357,(R u113 Z2933 113),Z6220⟩,⟨(R Z400 u80 80),(R u93 Z1533 93),Z3456,Z6807⟩,⟨(R u49 (R u1 Z840 1) 49),(R u40 (R u39 Z1984 39) 40),Z4070,Z7533⟩,⟨(R u93 Z1082 93),(R u113 Z2518 113),(R Z5380 u36 36),(R u93 Z1082 93)⟩⟩,⟨⟨(R Z162 u8 8),Z1414,(R u124 Z3085 124),Z6432⟩,⟨Z489,(R (R Z1630 u24 24) u64 64),Z3585,(R Z7083 u24 24)⟩,⟨Z931,(R u108 Z2225 108),(R (R Z4466 u63 63) u127 127),(R Z7629 u64 64)⟩,⟨Z1147,(R u113 Z2558 113),(R Z5567 u48 48),Z1147⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,(R (R Z2652 u36 36) u60 60),(R (R (R Z5846 u48 48) u63 63) u127 127)⟩,⟨Z191,(R u29 Z1468 29),Z3207,Z6552⟩,⟨Z570,Z1761,Z3710,Z7307⟩,⟨Z998,(R u109 Z2320 109),(R (R Z4746 u8 8) u48 48),Z998⟩⟩,⟨⟨(R u65 Z64 65),Z1321,(R (R (R Z2834 u103 103) u120 120) u127 127),Z6104⟩,⟨Z300,(R u29 (R u14 Z1503 14) 29),Z3352,Z6683⟩,⟨(R u14 Z682 14),(R u108 Z1864 108),Z3873,Z7497⟩,⟨Z1029,(R u49 Z2505 49),(R (R Z5016 u36 36) u48 48),Z1029⟩⟩,⟨⟨(R u1 Z104 1),Z1362,(R u124 Z2985 124),(R (R Z6304 u24 24) u80 80)⟩,⟨(R (R Z405 u80 80) u104 104),(R u29 Z1564 29),Z3500,Z6876⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2084 45),(R Z4104 u48 48),(R Z7538 u64 64)⟩,⟨Z1114,(R u49 Z2523 49),(R Z5438 u48 48),Z1114⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z1424,(R u124 Z3091 124),(R Z6448 u64 64)⟩,⟨(R Z506 u78 78),Z1647,Z3595,Z7089⟩,⟨Z936,(R u124 (R u108 Z2276 108) 124),Z4546,(R Z7680 u24 24)⟩,⟨Z1167,(R u49 Z2579 49),(R (R Z5608 u36 36) u38 38),Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1244,(R u49 Z2682 49),(R Z5984 u24 24)⟩,⟨(R u65 Z221 65),(R u93 Z1485 93),(R u124 Z3303 124),Z6580⟩,⟨Z579,(R Z1789 u36 36),Z3765,Z7314⟩,⟨Z1005,(R u45 Z2335 45),(R (R Z4854 u8 8) u48 48),Z1005⟩⟩,⟨⟨(R u65 Z69 65),Z1330,(R (R (R Z2838 u103 103) u120 120) u127 127),Z6148⟩,⟨Z329,(R u29 Z1507 29),Z3373,Z6704⟩,⟨(R u14 (R Z694 u13 13) 14),(R Z1971 u104 104),Z3877,(R Z7507 u24 24)⟩,⟨Z1034,(R u113 Z2510 113),(R (R (R Z5050 u48 48) u63 63) u127 127),Z1034⟩⟩,⟨⟨(R u65 Z118 65),Z1406,Z2999,(R Z6335 u80 80)⟩,⟨(R u1 Z415 1),(R u93 Z1590 93),Z3528,(R Z6942 u80 80)⟩,⟨Z904,(R u108 Z2176 108),Z4258,(R Z7563 u64 64)⟩,⟨Z1122,(R u49 Z2528 49),(R Z5489 u48 48),Z1122⟩⟩,⟨⟨Z178,(R Z1437 u60 60),(R u124 Z3096 124),(R Z6472 u24 24)⟩,⟨Z512,(R Z1657 u80 80),Z3615,Z7093⟩,⟨Z960,(R u124 (R u108 Z2284 108) 124),(R (R (R Z4588 u36 36) u63 63) u127 127),(R Z7729 u64 64)⟩,⟨Z1181,(R u49 Z2591 49),(R (R (R Z5671 u36 36) u63 63) u127 127),Z1181⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1253 u120 120),Z2777,Z6012⟩,⟨(R u14 Z264 14),(R u93 Z1490 93),Z3318,(R Z6600 u64 64)⟩,⟨(R u108 Z595 108),(R Z1817 u103 103),Z3823,(R (R Z7430 u24 24) u80 80)⟩,⟨Z1018,(R u109 Z2358 109),(R Z4942 u36 36),Z1018⟩⟩,⟨⟨(R u1 Z90 1),Z1348,(R u56 (R u40 Z2846 40) 56),(R Z6188 u24 24)⟩,⟨(R Z349 u103 103),(R u93 Z1527 93),Z3427,(R Z6794 u24 24)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z1975,(R Z3988 u8 8),Z7513⟩,⟨Z1041,(R u113 Z2514 113),(R Z5358 u48 48),Z1041⟩⟩,⟨⟨(R u65 Z128 65),Z1410,(R u124 (R u108 Z3081 108) 124),(R Z6404 u24 24)⟩,⟨(R u14 Z471 14),Z1612,Z3538,Z7039⟩,⟨Z924,Z2189,(R Z4334 u38 38),(R (R Z7577 u24 24) u64 64)⟩,⟨Z1137,(R u113 Z2554 113),(R Z5516 u48 48),Z1137⟩⟩,⟨⟨Z183,Z1442,(R u45 (R u29 Z3115 29) 45),(R Z6488 u24 24)⟩,⟨(R u79 Z543 79),(R u113 (R u65 Z1695 65) 113),Z3620,(R Z7166 u64 64)⟩,⟨Z985,(R u108 Z2290 108),(R (R (R Z4618 u38 38) u63 63) u127 127),Z7844⟩,⟨Z1197,(R u113 Z2612 113),(R Z5733 u48 48),Z1197⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12336 ok12336)
