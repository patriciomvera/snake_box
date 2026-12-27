import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s38392 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913529384468508) (lf 936830091722784788) (lf 57349)) (node (lf 8486285992611741450374) (lf 900805692616146972) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 8265060178308352278580) (lf 13758980235) (lf 13758980235)) (node (lf 1144045712696983726) (lf 140748495478820) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13490266249) (lf 954857684640227372) (lf 1044925280483311652) (lf 13490266249)) (node (lf 855780147877691534) (lf 7822320294045380313118) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 9298122889031309770816) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310323415) (lf 1098992668690514000) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7748434236364146507923) (lf 954868679756505152) (lf 1062968266563715140) (lf 7748434236364146507923)) (node (lf 434217) (lf 9298059825442386935848) (lf 434217) (lf 434217)) (node (lf 15101321375) (lf 1071941932593037320) (lf 15101321375) (lf 15101321375)) (node (lf 3227913) (lf 7969732104954111623176) (lf 3227913) (lf 3227913))) (node (node (lf 1288063580368977934) (lf 1144052856904466556) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 581699) (lf 9372080991117006307372) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 1130493676355878932) (lf 7986798663) (lf 7986798663)) (node (lf 3162467) (lf 8707754992490189996044) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1335443) (lf 878307491057238046) (lf 8781623037976501747732) (lf 1335443)) (node (lf 7046766629) (lf 9371900838335818137628) (lf 7046766629) (lf 7046766629)) (node (lf 61028331806791) (lf 7527136373262611120182) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880275) (lf 1098969578946330662) (lf 16577880275) (lf 16577880275))) (node (node (lf 11610988683) (lf 900815593925050414) (lf 9076734923155465437220) (lf 11610988683)) (node (lf 12282405043) (lf 6420241649148895789096) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 9371954905720602493000) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135256306680024) (lf 1062977065811017832) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 954848892909928580) (lf 963880277192015939) (lf 9076734941847163109446) (lf 954848892909928580)) (node (lf 1400987) (lf 7822203208151649861676) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 747682759690207244) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 140746615717896) (lf 3440927) (lf 3440927))) (node (node (lf 1843393) (lf 7379454319987958022172) (lf 1843393) (lf 1843393)) (node (lf 98531217821732469624815622) (lf 864786791201767470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 1130534358286712852) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277175) (lf 7674521152677973508110) (lf 3277175) (lf 3277175)))) (node (node (node (lf 10000375941) (lf 878297596123529256) (lf 891795194289618966) (lf 10000375941)) (node (lf 1400875) (lf 7379472335485979164702) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 9298077847537477845046) (lf 6510223437) (lf 6510223437)) (node (lf 16980549861) (lf 130852286480452) (lf 16980549861) (lf 16980549861))) (node (node (lf 25840603750411) (lf 98961281540148) (lf 1044926379994939430) (lf 25840603750411)) (node (lf 846776247694688404) (lf 7822203205952626606120) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311441764553) (lf 1144037459110920270) (lf 119311441764553) (lf 119311441764553)) (node (lf 2089087) (lf 1108016360619688046) (lf 2089087) (lf 2089087))) (node (node (lf 100615985488007) (lf 1135019269370642508) (lf 8781623070961850581072) (lf 100615985488007)) (node (lf 16980123837) (lf 8264961094718503436332) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 1130537656284774412) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 8707908112678497615880) (lf 3457327) (lf 3457327))) (node (node (lf 99517413531813) (lf 7084333436405832597532) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874311) (lf 9371864819434403758126) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389501035) (lf 972862741730230294) (lf 8389501035) (lf 8389501035)) (node (lf 878288799225069596) (lf 891790796243107854) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 10134560903) (lf 1008913530189774888) (lf 8781623039076013375510) (lf 10134560903)) (node (lf 130303739076749) (lf 9297969747952281223198) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973385285) (lf 918839882334961728) (lf 5973385285) (lf 5973385285)) (node (lf 13798732086116386390070) (lf 1071965573368102982) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 14026924173) (lf 878307492667850806) (lf 1153055656166457382) (lf 14026924173)) (node (lf 135802505322647) (lf 7822239234749645635624) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728667) (lf 738675560167014408) (lf 1728667) (lf 1728667)) (node (lf 17249050849) (lf 7969660047360073564168) (lf 17249050849) (lf 17249050849))) (node (node (lf 5972860937) (lf 1135023662652096579) (lf 9003074076237361938520) (lf 5972860937)) (node (lf 12953575607) (lf 9371846803936382615596) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 936833944174329870) (lf 6778560549) (lf 6778560549)) (node (lf 3227975) (lf 6125057699778824273932) (lf 3227975) (lf 3227975))) (node (node (lf 88859811120685952419553314) (lf 9297969746852769595420) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107132035271) (lf 7527136372163099492404) (lf 128107132035271) (lf 128107132035271)) (node (lf 9298226494919463764140) (lf 137999715696676) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 864780749122306076) (lf 6124994653782087483412) (lf 864780749122306076) (lf 864780749122306076))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144000075715338268) (lf 140747421024276) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 9371846795140289593372) (lf 2751782949) (lf 2751782949)) (node (lf 59928820162629) (lf 1008905279020580916) (lf 59928820162629) (lf 59928820162629)) (node (lf 909417) (lf 891803996086911014) (lf 909417) (lf 909417))) (node (node (lf 9597722763) (lf 1008913530458210348) (lf 7969885242734605287460) (lf 9597722763)) (node (lf 1071961176664227982) (lf 7822338308443889827870) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1540295949653041174) (lf 9372081002112122585152) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 16577896681) (lf 140754334384208) (lf 16577896681) (lf 16577896681))) (node (node (lf 3557007381) (lf 1008913531800387648) (lf 140751984590916) (lf 3557007381)) (node (lf 1564861) (lf 8265060171711282511912) (lf 1564861) (lf 1564861)) (node (lf 1144037465621446814) (lf 1107970729612066824) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3195149) (lf 747672309497905160) (lf 3195149) (lf 3195149))) (node (node (lf 1288063580368977934) (lf 6641539521041959993372) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 46734412161093) (lf 7527082325669036064814) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 137998641954836) (lf 16577798375) (lf 16577798375)) (node (lf 3211625) (lf 9076734909961325903884) (lf 3211625) (lf 3211625)))) (node (node (node (lf 872488965) (lf 86866653634590) (lf 1153055654958497812) (lf 872488965)) (node (lf 7046766601) (lf 9372080982320913285148) (lf 7046766601) (lf 7046766601)) (node (lf 1504262754050629702) (lf 8265006136212335362102) (lf 1504262754050629702) (lf 1504262754050629702)) (node (lf 68727329300565) (lf 140748629696550) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10537246853) (lf 918829986596020270) (lf 9076770951952484466724) (lf 10537246853)) (node (lf 16308953267) (lf 7527046293573482151976) (lf 16308953267) (lf 16308953267)) (node (lf 1777753) (lf 1135019264605536332) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 1099005862830047336) (lf 2089211) (lf 2089211))) (node (node (lf 954862087519248516) (lf 1144024264971190339) (lf 8781623065464292442182) (lf 954862087519248516)) (node (lf 1548349) (lf 6715425585324827770924) (lf 1548349) (lf 1548349)) (node (lf 843811) (lf 891797947766325260) (lf 843811) (lf 843811)) (node (lf 3178789) (lf 9002902895471056437256) (lf 3178789) (lf 3178789))) (node (node (lf 417827) (lf 8264898035527627112476) (lf 417827) (lf 417827)) (node (lf 127008023044231) (lf 9298023799943902789678) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241449) (lf 1130538756333289492) (lf 15638241449) (lf 15638241449)) (node (lf 3187075) (lf 6125057700878335901710) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 864783498371137576) (lf 140747555242006) (lf 1105927)) (node (lf 15772000427) (lf 8264916051025648255006) (lf 15772000427) (lf 15772000427)) (node (lf 14027432137) (lf 8265096208204882935862) (lf 14027432137) (lf 14027432137)) (node (lf 16443547829) (lf 135250333057092) (lf 16443547829) (lf 16443547829))) (node (node (lf 9961593105863866925062) (lf 963869282075697204) (lf 8560181054193896308774) (lf 9961593105863866925062)) (node (lf 9002857884217955877012) (lf 9371729708147047514152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 9372081013107238862932) (lf 14564384969) (lf 14564384969)) (node (lf 141304358953199) (lf 1108019659154571380) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 819742003734659206) (lf 116561319460942) (lf 8707908152260916215888) (lf 819742003734659206)) (node (lf 12684992669) (lf 864785691690139692) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 698139315632504846) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 1153052355618258952) (lf 3359035) (lf 3359035))) (node (node (lf 125906229469349) (lf 7822203199355556839452) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 7896161322331974303790) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 1062934734277804054) (lf 68726792233005) (lf 68726792233005)) (node (lf 774708756574732316) (lf 7674737325460087685134) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 11208351879) (lf 810742501865848876) (lf 9076870023447705403414) (lf 11208351879)) (node (lf 1062952877763674252) (lf 7527091324072197799966) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5704818709) (lf 9298077853035035983936) (lf 5704818709) (lf 5704818709)) (node (lf 113039213249465437307715638) (lf 1107994370387132486) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1155209) (lf 963877534855512118) (lf 1062958370958917700) (lf 1155209)) (node (lf 1107989974220161174) (lf 7379562412976084877352) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794709) (lf 85221278515208) (lf 794709) (lf 794709)) (node (lf 3162371) (lf 6051207670890045292552) (lf 3162371) (lf 3162371))) (node (node (lf 1286299) (lf 1008923970718318659) (lf 8781713156148537688168) (lf 1286299)) (node (lf 12819292335) (lf 9298077842039919706156) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 1130531059349127182) (lf 16443613413) (lf 16443613413)) (node (lf 3359055) (lf 7969732107153134878732) (lf 3359055) (lf 3359055))) (node (node (lf 100617059377319) (lf 7527091322972686172188) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147913) (lf 8265006135112823734324) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735119) (lf 1130517866685792292) (lf 8523735119) (lf 8523735119)) (node (lf 900809546141335580) (lf 1153003977911222292) (lf 900809546141335580) (lf 900809546141335580))))) (node (node (node (node (lf 1335429) (lf 774706001822973982) (lf 1153030366190682132) (lf 1335429)) (node (lf 7046766631) (lf 9298077833243826683932) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323595) (lf 9298113875234985246772) (lf 130306155323595) (lf 130306155323595)) (node (lf 893009) (lf 972868789379727398) (lf 893009) (lf 893009))) (node (node (lf 1155085) (lf 810743601377476654) (lf 9002902910864219226148) (lf 1155085)) (node (lf 385065) (lf 1144001175227056158) (lf 385065) (lf 385065)) (node (lf 135804250415303) (lf 1008916274136858696) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577798361) (lf 1130533263338471512) (lf 16577798361) (lf 16577798361))) (node (node (lf 99516339626131) (lf 1144019866924638272) (lf 140753058463812) (lf 99516339626131)) (node (lf 2056381) (lf 9298113868637915480104) (lf 2056381) (lf 2056381)) (node (lf 15101321425) (lf 698136016963354636) (lf 15101321425) (lf 15101321425)) (node (lf 3211535) (lf 8707610875103090622472) (lf 3211535) (lf 3211535))) (node (node (lf 1302685) (lf 7526983236581629083676) (lf 1302685) (lf 1302685)) (node (lf 97926090784102505085681668) (lf 7084369475098456277038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 1130517865612050452) (lf 16040911047) (lf 16040911047)) (node (lf 3375473) (lf 1153049057351761932) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1409392645) (lf 1008893184392585246) (lf 7674584207470803320854) (lf 1409392645)) (node (lf 128104447402121) (lf 7084306415907579953182) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712209) (lf 7896107283534492270646) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 114359611818052) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13758603405) (lf 1008901980485607470) (lf 9076843009546522525732) (lf 13758603405)) (node (lf 7852171301) (lf 8264916056523206393896) (lf 7852171301) (lf 7852171301)) (node (lf 53332287348809) (lf 9298113888429124780108) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436585663037500) (lf 140753058881640) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 5838725143) (lf 112163272900684) (lf 8707908146763358076998) (lf 5838725143)) (node (lf 4094074925) (lf 7822230229749414133804) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 972862741059141644) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 8707800026287440527368) (lf 3309861) (lf 3309861))) (node (node (lf 1466531) (lf 6715389547731715719196) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 7822320302841473335342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 747682760361295894) (lf 7449976939) (lf 7449976939)) (node (lf 3416479) (lf 7969732108252646506510) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764803079) (lf 918826693899681832) (lf 1153030366324899862) (lf 4764803079)) (node (lf 1417261) (lf 783713201815928862) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 9371954895824997842998) (lf 14430150867) (lf 14430150867)) (node (lf 139104664330421) (lf 936857584546742342) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11745222795) (lf 1008913530995081268) (lf 8781587019075087368230) (lf 11745222795)) (node (lf 7986405415) (lf 7527082322370501181480) (lf 7986405415) (lf 7986405415)) (node (lf 15101272265) (lf 698134917183275016) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099733975230) (lf 140753998405750) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 963870386419851398) (lf 123158389325902) (lf 8781713142954398154832) (lf 963870386419851398)) (node (lf 4362592287) (lf 9298023798844391161900) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 738675560569667598) (lf 7852597349) (lf 7852597349)) (node (lf 3178821) (lf 5534689831825006821388) (lf 3178821) (lf 3178821))) (node (node (lf 125906229436549) (lf 9371729701549977747484) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745221) (lf 9298167915131978907694) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127590605) (lf 1130537656955863062) (lf 139104127590605) (lf 139104127590605)) (node (lf 783712101566103580) (lf 8560226076996030562318) (lf 783712101566103580) (lf 783712101566103580)))) (node (node (node (lf 13356032135) (lf 900814488306475052) (lf 7674593222366639472676) (lf 13356032135)) (node (lf 3154436111) (lf 7379562407478526738462) (lf 3154436111) (lf 3154436111)) (node (lf 134704738771093) (lf 1008911876090347584) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783975) (lf 972891879123910736) (lf 17114783975) (lf 17114783975))) (node (node (lf 114358739894408) (lf 1135014320695902262) (lf 140750776483908) (lf 114358739894408)) (node (lf 4362526773) (lf 8265006128515753967656) (lf 4362526773) (lf 4362526773)) (node (lf 696397) (lf 936833943771676680) (lf 696397) (lf 696397)) (node (lf 3293443) (lf 8559964864919107715080) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 1144031961552699459) (lf 1153055660864077932) (lf 1286173)) (node (lf 17114325167) (lf 7896161321232462676012) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 1098963530759962638) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 1153011673955860492) (lf 3424599) (lf 3424599))) (node (node (lf 127005875314855) (lf 7527136358968959959068) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906121) (lf 900818886755680308) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438094895) (lf 1130531060825522212) (lf 69826438094895) (lf 69826438094895)) (node (lf 85767142006812) (lf 7674584206371291693076) (lf 85767142006812) (lf 85767142006812))))) (node (node (node (node (lf 1335431) (lf 878300893987373086) (lf 8781587009179482718228) (lf 1335431)) (node (lf 335909) (lf 1134992876326469660) (lf 335909) (lf 335909)) (node (lf 114362968260748) (lf 9298167918430513791028) (lf 114362968260748) (lf 114362968260748)) (node (lf 7986913395) (lf 1062940781927301158) (lf 7986913395) (lf 7986913395))) (node (node (lf 9887652997285959254020) (lf 864786796906020910) (lf 8560226089090658467876) (lf 9887652997285959254020)) (node (lf 532525) (lf 8265105202209998159902) (lf 532525) (lf 532525)) (node (lf 122609976533143) (lf 8265096218100487585864) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248887001) (lf 1108004265991782488) (lf 17248887001) (lf 17248887001))) (node (node (lf 117108525670533) (lf 109956397858883) (lf 8560226107782356140102) (lf 117108525670533)) (node (lf 2056383) (lf 6641611587432091074604) (lf 2056383) (lf 2056383)) (node (lf 17248821465) (lf 698140415009931276) (lf 17248821465) (lf 17248821465)) (node (lf 3375389) (lf 972852292208853000) (lf 3375389) (lf 3375389))) (node (node (lf 1843359) (lf 6346436651858344083484) (lf 1843359) (lf 1843359)) (node (lf 1630279) (lf 8264961095818015064110) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1130531059751780372) (lf 15503777959) (lf 15503777959)) (node (lf 3309941) (lf 8781316789903305113614) (lf 3309941) (lf 3309941)))) (node (node (node (lf 4630814725) (lf 774711505823563816) (lf 747680006079299606) (lf 4630814725)) (node (lf 1044928033423917192) (lf 8264898036627138740254) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750412361) (lf 918834384776822838) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662549) (lf 127553751547972) (lf 16443662549) (lf 16443662549))) (node (node (lf 112711552835717) (lf 878307492533633076) (lf 1153055656032239652) (lf 112711552835717)) (node (lf 134702322573477) (lf 7084333443002902364200) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288981) (lf 9372081008709192351820) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345131196) (lf 1130537662727225452) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 47832447049751) (lf 963882483530252364) (lf 1153052359779008582) (lf 47832447049751)) (node (lf 8389107741) (lf 7379517379178834346028) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 1130533258238197772) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 8707836055084459556872) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414894044227608610) (lf 8264916049926136627228) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933166964805) (lf 9371846805035894243374) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 891797948437413910) (lf 16040943819) (lf 16040943819)) (node (lf 3473791) (lf 9076536752677232869390) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2617434119) (lf 954870334661230632) (lf 9076734915458884042774) (lf 2617434119)) (node (lf 59926403915789) (lf 7379508364282998194206) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 7896107289032050409536) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260759) (lf 1044943975603830854) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 96217938911367) (lf 1144013272338382900) (lf 1153040263003439142) (lf 96217938911367)) (node (lf 65424633159703) (lf 9297969753449839362088) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 698139315229851656) (lf 2056415) (lf 2056415)) (node (lf 141304359002337) (lf 5534689829625983565832) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 188425) (lf 963886881576763476) (lf 1153055658985029712) (lf 188425)) (node (lf 8523341879) (lf 7822320301741961707564) (lf 8523341879) (lf 8523341879)) (node (lf 7315693637) (lf 85221681168398) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 6051207673089068548108) (lf 3293509) (lf 3293509))) (node (node (lf 8412526037914533249156) (lf 810733700068573212) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852041) (lf 7527091336166825705524) (lf 48933703852041) (lf 48933703852041)) (node (lf 1135037413930598604) (lf 140754333909014) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 878300893853155356) (lf 8781623034677966864398) (lf 878300893853155356) (lf 878300893853155356)))) (node (node (node (lf 11342520455) (lf 918841537910636588) (lf 1153012775078117412) (lf 11342520455)) (node (lf 61026049777679) (lf 7896071241543333707806) (lf 61026049777679) (lf 61026049777679)) (node (lf 134154714497172) (lf 8265096213702441074752) (lf 134154714497172) (lf 134154714497172)) (node (lf 16577781943) (lf 1062963871671484496) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 918839882200670272) (lf 1098992666072973380) (lf 12013707411)) (node (lf 532535) (lf 900812289685913640) (lf 532535) (lf 532535)) (node (lf 630813) (lf 1044920334828765192) (lf 630813) (lf 630813)) (node (lf 3449251) (lf 6125057697579801018376) (lf 3449251) (lf 3449251))) (node (node (lf 12684861589) (lf 1135030264486920288) (lf 12684861589) (lf 12684861589)) (node (lf 17248559295) (lf 9298122878036193493036) (lf 17248559295) (lf 17248559295)) (node (lf 7047274535) (lf 140754333843470) (lf 7047274535) (lf 7047274535)) (node (lf 3375457) (lf 1044912086343778316) (lf 3375457) (lf 3375457))) (node (node (lf 127005338427527) (lf 8265006121918684200988) (lf 127005338427527) (lf 127005338427527)) (node (lf 1044953874296258696) (lf 9371846808334429126708) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1144045712696983726) (lf 1130534359360454692) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 963856087936163868) (lf 9076536755975767752724) (lf 963856087936163868) (lf 963856087936163868)))))) (node (node (node (node (node (lf 155653) (lf 1134996726765027356) (lf 972858889278619668) (lf 155653)) (node (lf 8486322021408760414342) (lf 7896107269240841109532) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772246155) (lf 9298077846437966217268) (lf 15772246155) (lf 15772246155)) (node (lf 7449976913) (lf 140754334023716) (lf 7449976913) (lf 7449976913))) (node (node (lf 900812293645844612) (lf 954870334929666092) (lf 1107975676206022692) (lf 900812293645844612)) (node (lf 1071961176664260774) (lf 8265042151815214858270) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 9371909865326282195008) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310192311) (lf 1130537660848177232) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1220629) (lf 954870336271843392) (lf 1071975465952673860) (lf 1220629)) (node (lf 532521) (lf 9371846801737359360040) (lf 532521) (lf 532521)) (node (lf 17114587351) (lf 1130534357481406472) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 8560027915313891016712) (lf 3293449) (lf 3293449))) (node (node (lf 157232243326990) (lf 6198817663272125448220) (lf 157232243326990) (lf 157232243326990)) (node (lf 1630403) (lf 6715425586424339398702) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 747682760227078164) (lf 7986798631) (lf 7986798631)) (node (lf 3195235) (lf 7969930265536739541004) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1597587) (lf 900806791725080606) (lf 1153040261795479572) (lf 1597587)) (node (lf 57727112224777) (lf 9298122869240100470812) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523106831) (lf 864791189248278582) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224480056519836713138) (lf 1130537658029604902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13758472331) (lf 900815587818102830) (lf 1153035864822644772) (lf 13758472331)) (node (lf 12148170899) (lf 6641602578033813061672) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 9372081006510169096264) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753999036632) (lf 1130533264412213352) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 954862087519248530) (lf 963880284506996808) (lf 1153035867104346182) (lf 954862087519248530)) (node (lf 2056363) (lf 7895990184446622285868) (lf 2056363) (lf 2056363)) (node (lf 827427) (lf 1130494775330652172) (lf 827427) (lf 827427)) (node (lf 3473695) (lf 7674737322161552801800) (lf 3473695) (lf 3473695))) (node (node (lf 123158188507292) (lf 7527028272577902870556) (lf 123158188507292) (lf 123158188507292)) (node (lf 98531217821735768159698950) (lf 7822284274044454305838) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257865) (lf 1098963531162615828) (lf 15638257865) (lf 15638257865)) (node (lf 3309943) (lf 7969669057857863204878) (lf 3309943) (lf 3309943)))) (node (node (node (lf 11074117765) (lf 810740302842593320) (lf 936831191234412566) (lf 11074117765)) (node (lf 3154485291) (lf 7527046288075924013086) (lf 3154485291) (lf 3154485291)) (node (lf 6510223433) (lf 9371864823832450269238) (lf 6510223433) (lf 6510223433)) (node (lf 16980549845) (lf 138004682096708) (lf 16980549845) (lf 16980549845))) (node (node (lf 43433863667727) (lf 107214463942708) (lf 140748628983846) (lf 43433863667727)) (node (lf 1098981675319574692) (lf 7895990182247599030312) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14564384981) (lf 8265105231896812109908) (lf 14564384981) (lf 14564384981)) (node (lf 210015244697662) (lf 1130538762373087342) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 118208171532423) (lf 1144026463994478659) (lf 9002983999846767853648) (lf 118208171532423)) (node (lf 12685058221) (lf 9297978762848117375020) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 1107970729880502284) (lf 1925315) (lf 1925315)) (node (lf 3211569) (lf 9076842994153359736840) (lf 3211569) (lf 3211569))) (node (node (lf 95119098552453) (lf 7379481341585722294300) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453641) (lf 954858784151945262) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389501005) (lf 1130522263792844822) (lf 8389501005) (lf 8389501005)) (node (lf 756694358065217564) (lf 936826793187901454) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 11208302727) (lf 1134999476013858856) (lf 1153040261929697302) (lf 11208302727)) (node (lf 846771849111306380) (lf 9371756724247253647390) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610181) (lf 7822338327135587500096) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798732086116386258998) (lf 1130534361642156102) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1171593) (lf 900819991971561526) (lf 936857579513495620) (lf 1171593)) (node (lf 135801968320663) (lf 7896026211044618059816) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 1130493675550572552) (lf 2056395) (lf 2056395)) (node (lf 17249050817) (lf 8559955857719852957704) (lf 17249050817) (lf 17249050817))) (node (node (lf 729109) (lf 1135023667417153620) (lf 1153051261475323992) (lf 729109)) (node (lf 12953575599) (lf 918828887218683948) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 1130517865209397262) (lf 15906709733) (lf 15906709733)) (node (lf 3260743) (lf 738667309266403340) (lf 3260743) (lf 3260743))) (node (node (lf 88859811084653856798556166) (lf 9371756723147742019612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 864790089736650804) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413527748780) (lf 891802896575283236) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 864776894858919964) (lf 675621312529612820) (lf 864776894858919964) (lf 864776894858919964))))) (node (node (node (node (lf 1106053) (lf 1144021518205829148) (lf 7674737328758622568468) (lf 1106053)) (node (lf 2751782949) (lf 7822338307344378200092) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 1135006070466002996) (lf 44535388872717) (lf 44535388872717)) (node (lf 909393) (lf 1130512369261789222) (lf 909393) (lf 909393))) (node (node (lf 13624254603) (lf 1135001675037114412) (lf 8560181053094384680996) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 7896125284738862252062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1540295949585793046) (lf 918844280381472840) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16577896665) (lf 1044953871208480856) (lf 16577896665) (lf 16577896665))) (node (node (lf 5704491029) (lf 1135012670153392192) (lf 1062977062656868420) (lf 5704491029)) (node (lf 1548467) (lf 9298077839840896450600) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 1130538755527983112) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 7674593206973476683784) (lf 3244301) (lf 3244301))) (node (node (lf 10671546511) (lf 6715326497336932417564) (lf 10671546511) (lf 10671546511)) (node (lf 55531042086981) (lf 7822230230848925761582) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 891797948303196180) (lf 15638257863) (lf 15638257863)) (node (lf 3309929) (lf 8560262104693537964044) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409359877) (lf 954849988058832926) (lf 6125057705276382412822) (lf 1409359877)) (node (lf 7046766601) (lf 6346436652957855711262) (lf 7046766601) (lf 7046766601)) (node (lf 1504246261309030414) (lf 9298023804341949300790) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 68727329169461) (lf 140754334040102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11610988677) (lf 918841538044854318) (lf 1153040262869221412) (lf 11610988677)) (node (lf 16308920467) (lf 774711500119310376) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348821) (lf 1144026463994495052) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056435) (lf 1130537662458789992) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 1144024269602144328) (lf 9002983994349209714758) (lf 1237015)) (node (lf 4362575917) (lf 7084360466799689891884) (lf 4362575917) (lf 4362575917)) (node (lf 942147) (lf 1130512367516958732) (lf 942147) (lf 942147)) (node (lf 3195173) (lf 1153030365385375752) (lf 3195173) (lf 3195173))) (node (node (lf 1351843) (lf 9297915703657241051164) (lf 1351843) (lf 1351843)) (node (lf 1035945575462789314) (lf 9371810776238875213870) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638012073) (lf 140747891441684) (lf 15638012073) (lf 15638012073)) (node (lf 3219847) (lf 738668408778031118) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 878307491728326696) (lf 7674737329858134196246) (lf 1006706695)) (node (lf 11745452171) (lf 9297933719155262193694) (lf 11745452171) (lf 11745452171)) (node (lf 15101206733) (lf 9298113876334496874550) (lf 15101206733) (lf 15101206733)) (node (lf 16443416757) (lf 138005219033156) (lf 16443416757) (lf 16443416757))) (node (node (lf 9961593105864873598986) (lf 963877534721294388) (lf 1153030367398641702) (lf 9961593105864873598986)) (node (lf 1098981675319459988) (lf 6715425583125804515368) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123709622493385) (lf 9298167937122211463254) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304358887615) (lf 1130538762775740532) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 963857191810515078) (lf 117653516173379) (lf 8781695128555888640080) (lf 963857191810515078)) (node (lf 16980091053) (lf 7822284272944942678060) (lf 16980091053) (lf 16980091053)) (node (lf 1597603) (lf 1130484879860072462) (lf 1597603) (lf 1597603)) (node (lf 3391803) (lf 1153055654153191432) (lf 3391803) (lf 3391803))) (node (node (lf 125905424130181) (lf 7895990175650529263644) (lf 125905424130181) (lf 125905424130181)) (node (lf 48933703852101) (lf 9298113871936450363438) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104127639757) (lf 1130533258909286422) (lf 139104127639757) (lf 139104127639757)) (node (lf 774704902311346204) (lf 7969885230639977381902) (lf 774704902311346204) (lf 774704902311346204)))) (node (node (node (lf 13355835527) (lf 819749701120606252) (lf 1153052356557783062) (lf 13355835527)) (node (lf 1062952877763625100) (lf 7822239229252087496734) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 9371864829330008408128) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 1130538759688732742) (lf 17114783987) (lf 17114783987))) (node (node (lf 14026907785) (lf 1008906378532118582) (lf 1071965570347876420) (lf 14026907785)) (node (lf 1107986125593821334) (lf 7527136365566029725736) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794701) (lf 137997836648456) (lf 794701) (lf 794701)) (node (lf 3187075) (lf 675614715459846152) (lf 3187075) (lf 3187075))) (node (node (lf 1302683) (lf 1008923977362178134) (lf 1153051262549065832) (lf 1302683)) (node (lf 12819292319) (lf 9371864818334892130348) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 1062934733740933134) (lf 15906676901) (lf 15906676901)) (node (lf 3457359) (lf 8560027917512914272268) (lf 3457359) (lf 3457359))) (node (node (lf 96218610196615) (lf 8264961085922410414108) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668971721) (lf 9298023803242437673012) (lf 128107668971721) (lf 128107668971721)) (node (lf 8523735087) (lf 972867689868099620) (lf 8523735087) (lf 8523735087)) (node (lf 900805692213452828) (lf 6125057704176870785044) (lf 900805692213452828) (lf 900805692213452828))))) (node (node (node (node (lf 1597573) (lf 878296495940796446) (lf 7969930269934786052116) (lf 1597573)) (node (lf 2751782921) (lf 9371864809538799108124) (lf 2751782921) (lf 2751782921)) (node (lf 130305886871693) (lf 9371900851529957670964) (lf 130305886871693) (lf 130305886871693)) (node (lf 860241) (lf 1130522264866586662) (lf 860241) (lf 860241))) (node (node (lf 24740957888523) (lf 878300895061114926) (lf 9076689887159191650340) (lf 24740957888523)) (node (lf 532527) (lf 8265096195010743402526) (lf 532527) (lf 532527)) (node (lf 119311441649815) (lf 1135017065582280776) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248985321) (lf 1071975468972752984) (lf 17248985321) (lf 17248985321))) (node (node (lf 117108525670547) (lf 918844280247222307) (lf 140753326932036) (lf 117108525670547)) (node (lf 1564851) (lf 9298167911833444024360) (lf 1564851) (lf 1564851)) (node (lf 17248821471) (lf 1130481581190922252) (lf 17248821471) (lf 17248821471)) (node (lf 3244303) (lf 1153012773199069192) (lf 3244303) (lf 3244303))) (node (node (lf 12953313437) (lf 7822131141761518780444) (lf 12953313437) (lf 12953313437)) (node (lf 97926681079912863791333380) (lf 7379517380278345973806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 972862741596012564) (lf 16040911015) (lf 16040911015)) (node (lf 3482023) (lf 1153051256375050252) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 1134993975838007326) (lf 7969732112650693017622) (lf 2483134469)) (node (lf 128104447385737) (lf 7379454321087469649950) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523156041) (lf 8265042165009354391606) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434676543674628493180980) (lf 138002668585028) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13758734477) (lf 1135002771931029550) (lf 1153049058962374692) (lf 13758734477)) (node (lf 7852171285) (lf 9297933724652820332584) (lf 7852171285) (lf 7852171285)) (node (lf 6510288983) (lf 9371900864724097204300) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719085) (lf 140754334580840) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838921751) (lf 954875276826345539) (lf 9076843028238220197958) (lf 5838921751)) (node (lf 8389107765) (lf 8264952087519248678956) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 1044920335097200652) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 9076734907762302648328) (lf 3326245) (lf 3326245))) (node (node (lf 1351717) (lf 7084324429206577840156) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 7896107279136445759534) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 1130494776001740822) (lf 16040960235) (lf 16040960235)) (node (lf 3359103) (lf 8560027918612425900046) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1543626759) (lf 918826688061136936) (lf 7969930271034297679894) (lf 1543626759)) (node (lf 3020201997) (lf 9297942726354516951070) (lf 3020201997) (lf 3020201997)) (node (lf 16309199059) (lf 7527172407557188288576) (lf 16309199059) (lf 16309199059)) (node (lf 134705544077493) (lf 1130517868967493702) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11745222791) (lf 1135006073083625524) (lf 9002947947960004640806) (lf 11745222791)) (node (lf 7986405399) (lf 7822230227550390878248) (lf 7986405399) (lf 7986405399)) (node (lf 1008925627905638600) (lf 1130480481410842632) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 9445881521099197104318) (lf 140754334695542) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1543675913) (lf 138546787237955) (lf 1153051260938453072) (lf 1543675913)) (node (lf 8523358271) (lf 9371810775139363586092) (lf 8523358271) (lf 8523358271)) (node (lf 7047258181) (lf 1130493675953225742) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 6051198665889813790732) (lf 3195205) (lf 3195205))) (node (node (lf 6641602578041397330052) (lf 7084360458003596869660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166948361) (lf 9371954891426951331886) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127590573) (lf 1107970730551590934) (lf 139104127590573) (lf 139104127590573)) (node (lf 878297595318222876) (lf 8781587005880947834894) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 7305658333200028598407) (lf 900827139401121836) (lf 7969741127546529169444) (lf 7305658333200028598407)) (node (lf 7449468967) (lf 7527136360068471586846) (lf 7449468967) (lf 7449468967)) (node (lf 134154915848402) (lf 1135012667535769664) (lf 134154915848402) (lf 134154915848402)) (node (lf 17114783959) (lf 1130522267685158992) (lf 17114783959) (lf 17114783959))) (node (node (lf 1204243) (lf 900825483422752832) (lf 972891874627551300) (lf 1204243)) (node (lf 3691421737) (lf 9298023796645367906344) (lf 3691421737) (lf 3691421737)) (node (lf 1024085) (lf 1130517864806744072) (lf 1024085) (lf 1024085)) (node (lf 3318163) (lf 8707538817509052563464) (lf 3318163) (lf 3318163))) (node (node (lf 33537050976269) (lf 1144031966183538774) (lf 1153055660998295662) (lf 33537050976269)) (node (lf 17114325151) (lf 8265096202707324796972) (lf 17114325151) (lf 17114325151)) (node (lf 7449944167) (lf 1107970730014720014) (lf 7449944167) (lf 7449944167)) (node (lf 3490135) (lf 7674593209172499939340) (lf 3490135) (lf 3490135))) (node (node (lf 127004935774343) (lf 864776895597117468) (lf 127004935774343) (lf 127004935774343)) (node (lf 1044953874766045382) (lf 7822320306140008218676) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 140203773485231) (lf 1062939682415673380) (lf 140203773485231) (lf 140203773485231)) (node (lf 107212853329948) (lf 7969732111551181389844) (lf 107212853329948) (lf 107212853329948))))) (node (node (node (node (lf 1597575) (lf 819741998096760862) (lf 9002947938064399990804) (lf 1597575)) (node (lf 2751766537) (lf 7896161312436369653788) (lf 2751766537) (lf 2751766537)) (node (lf 1062963875027697804) (lf 9371954894725486215220) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577896691) (lf 1130533259983028262) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887797112474035109892) (lf 864786790463569966) (lf 8707800041680603316260) (lf 9887797112474035109892)) (node (lf 532521) (lf 9298122870339612098590) (lf 532521) (lf 532521)) (node (lf 135804116066455) (lf 9371900862525073948744) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913527000) (lf 1130538760896692312) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 117110136348821) (lf 109964249645128) (lf 8707800060372300988486) (lf 117110136348821)) (node (lf 1466539) (lf 6715398563727063498796) (lf 1466539) (lf 1466539)) (node (lf 17248821457) (lf 1130485979237498892) (lf 17248821457) (lf 17248821457)) (node (lf 3391773) (lf 1044909887320522760) (lf 3391773) (lf 3391773))) (node (node (lf 1581213) (lf 6420223628153316507676) (lf 1581213) (lf 1581213)) (node (lf 47834058006599) (lf 9371765740242601426990) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 1062934734143586324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162487) (lf 1153002877996924942) (lf 3162487) (lf 3162487)))) (node (node (node (lf 9463472261) (lf 878296496611885096) (lf 7674593214670058078230) (lf 9463472261)) (node (lf 1044928033423917192) (lf 9297915704756752678942) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465225) (lf 7822338321638029361206) (lf 5436465225) (lf 5436465225)) (node (lf 16443662517) (lf 138004279394372) (lf 16443662517) (lf 16443662517))) (node (node (lf 112711552966797) (lf 900818892459933748) (lf 891803990382641190) (lf 112711552966797)) (node (lf 103915996881045) (lf 7379481348182792060968) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385289) (lf 963886874261880910) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609606975676) (lf 140754334613612) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 100615985488019) (lf 1008918473160097859) (lf 1153055658313941062) (lf 100615985488019)) (node (lf 12953559221) (lf 7527091331768779194412) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 1071941932861472780) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 8781623031379431981064) (lf 3260711) (lf 3260711))) (node (node (lf 88255274378863047984037892) (lf 9371720694350722990108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 918829986730311726) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 1130512368188047382) (lf 16040943787) (lf 16040943787)) (node (lf 3506559) (lf 1153011674090078222) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4764917767) (lf 963877533915988008) (lf 1153035863883120662) (lf 4764917767)) (node (lf 95119232770189) (lf 7527082316872943042590) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309182611) (lf 8265042170506912530496) (lf 16309182611) (lf 16309182611)) (node (lf 69826975260727) (lf 1130531063107223622) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 783713206178758790) (lf 1144013269854871604) (lf 1153049059096592422) (lf 783713206178758790)) (node (lf 100617327796375) (lf 7084369471799921393704) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826971) (lf 1130484879457419272) (lf 1826971) (lf 1826971)) (node (lf 141304359002305) (lf 666607516205088776) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 5972877321) (lf 1008922875703066708) (lf 8707908156658962727000) (lf 5972877321)) (node (lf 4228243487) (lf 7896107278036934131756) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 137998239301646) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 7674521151578461880332) (lf 3342661) (lf 3342661))) (node (node (lf 8412526040113556504708) (lf 7822230220953321111580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 8264961099116549947444) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598572) (lf 747687708499165220) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 819744752848519196) (lf 1153040261392826382) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 13490004103) (lf 94568939372588) (lf 891802890871013412) (lf 13490004103)) (node (lf 91277957943849737030778894) (lf 8265006123018195828766) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134154915848340) (lf 9298113881832055013440) (lf 134154915848340) (lf 134154915848340)) (node (lf 16577650871) (lf 1130533262801600592) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 918841539252813888) (lf 1107999865461932100) (lf 14161191059)) (node (lf 450601) (lf 7822320299542938452008) (lf 450601) (lf 450601)) (node (lf 1024029) (lf 1130531058946473992) (lf 1024029) (lf 1024029)) (node (lf 3482023) (lf 738665110243147784) (lf 3482023) (lf 3482023))) (node (node (lf 103914386137229) (lf 1144037459110920259) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248559293) (lf 9371909854331165917228) (lf 17248559293) (lf 17248559293)) (node (lf 7986864231) (lf 698140415546802196) (lf 7986864231) (lf 7986864231)) (node (lf 3440993) (lf 140746884153356) (lf 3440993) (lf 3440993))) (node (node (lf 127005875298439) (lf 9298023790048298139676) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262142083443769480) (lf 918833285265195060) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131407344877742) (lf 1130537657895387172) (lf 131407344877742) (lf 131407344877742)) (node (lf 963877533110681628) (lf 747678906567671828) (lf 963877533110681628) (lf 963877533110681628)))))) (node (node (node (node (node (lf 90119) (lf 1134992876326379548) (lf 1044916484390289428) (lf 90119)) (node (lf 8486322024707295297670) (lf 8265042150715703230492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 9371864822732938641460) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 909421) (lf 91269867536422) (lf 909421) (lf 909421))) (node (node (lf 1138699) (lf 963864884029186092) (lf 140748494766116) (lf 1138699)) (node (lf 1071952929991475342) (lf 9298059819944828796958) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 9298167925027583557696) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 1107999867945271376) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1946329107) (lf 963875879145463872) (lf 1098997064119550020) (lf 1946329107)) (node (lf 1405158271735988264) (lf 918826688195428392) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 14967038111) (lf 1098963530357309448) (lf 14967038111) (lf 14967038111)) (node (lf 3326217) (lf 8707601867903835865096) (lf 3326217) (lf 3326217))) (node (node (lf 157234323775510) (lf 6346391615862070296604) (lf 157234323775510) (lf 157234323775510)) (node (lf 1663171) (lf 7084360467899201519662) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1130494775867523092) (lf 6912794663) (lf 6912794663)) (node (lf 3342691) (lf 8707800028486463782924) (lf 3342691) (lf 3342691)))) (node (node (node (lf 7158066364012550996100) (lf 900827138461597726) (lf 1153049057888632852) (lf 7158066364012550996100)) (node (lf 335881) (lf 9298167905236374257692) (lf 335881) (lf 335881)) (node (lf 61028331806735) (lf 7822284278442500816950) (lf 61028331806735) (lf 61028331806735)) (node (lf 2007157) (lf 1107976778201088038) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049483) (lf 900827139535339566) (lf 8560262117887677497380) (lf 95118293049483)) (node (lf 16308936883) (lf 7084324435803647606824) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061472918) (lf 954875276826361932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140753864818904) (lf 1071984265065775208) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 954862087049461892) (lf 1135017065582231619) (lf 8560262136579375169606) (lf 954862087049461892)) (node (lf 2056347) (lf 8264925065921484406828) (lf 2056347) (lf 2056347)) (node (lf 942183) (lf 85221546950668) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 7969885227341442498568) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 7822176177757792567324) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 7896071250339426730030) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 1130537656821645332) (lf 15638257833) (lf 15638257833)) (node (lf 3342711) (lf 8781325797102559870990) (lf 3342711) (lf 3342711)))) (node (node (node (lf 11074183301) (lf 819747494782369827) (lf 972859988790247446) (lf 11074183301)) (node (lf 11745468587) (lf 7822194193255813709854) (lf 11745468587) (lf 11745468587)) (node (lf 12396644407632502292552) (lf 1008906378532208694) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980549813) (lf 134150821412932) (lf 16980549813) (lf 16980549813))) (node (node (lf 9961448981879698046982) (lf 954862087988478004) (lf 7674737338654227218470) (lf 9961448981879698046982)) (node (lf 1098981675319574676) (lf 8264925063722461151272) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123709622509769) (lf 9298122900026426048596) (lf 123709622509769) (lf 123709622509769)) (node (lf 210015244632126) (lf 140753461534830) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 118209782210711) (lf 1144026468625399884) (lf 9076770976141740277840) (lf 118209782210711)) (node (lf 12685058205) (lf 7379562415175108132908) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 140747891376140) (lf 1925283) (lf 1925283)) (node (lf 3244337) (lf 1153049057083326472) (lf 3244337) (lf 3244337))) (node (node (lf 125905692598437) (lf 7527055294175667142684) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745223) (lf 963865983540903982) (lf 57730333745223) (lf 57730333745223)) (node (lf 8389500973) (lf 1044920335768289302) (lf 8389500973) (lf 8389500973)) (node (lf 756690503801831452) (lf 972855590743736334) (lf 756690503801831452) (lf 756690503801831452)))) (node (node (node (lf 13355786375) (lf 783720904101576748) (lf 1153049058022850582) (lf 13355786375)) (node (lf 1062952877763674276) (lf 7084369466302363254814) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972254741) (lf 7896125303430559924288) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798700558169410289718) (lf 1098987171132375110) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14026924169) (lf 900827140072210486) (lf 972886377069330500) (lf 14026924169)) (node (lf 855784546461073558) (lf 8264961092519480180776) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 747682759421771784) (lf 1663131) (lf 1663131)) (node (lf 17248821441) (lf 8781316786604770230280) (lf 17248821441) (lf 17248821441))) (node (node (lf 729097) (lf 1144030862041055299) (lf 1153052360986968152) (lf 729097)) (node (lf 12953575583) (lf 7822338316140471222316) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 972862741193359374) (lf 16443580645) (lf 16443580645)) (node (lf 3293511) (lf 7305649320498383061004) (lf 3293511) (lf 3293511))) (node (node (lf 88859811120682653817520134) (lf 7084369465202851627036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906183) (lf 7822284277342989189172) (lf 128107668906183) (lf 128107668906183)) (node (lf 1957999) (lf 1130512369127571492) (lf 1957999) (lf 1957999)) (node (lf 878307490923020316) (lf 7674521155976508391444) (lf 878307490923020316) (lf 878307490923020316))))) (node (node (node (node (lf 1138821) (lf 878294296917508126) (lf 7969885233938512265236) (lf 1138821)) (node (lf 335911) (lf 7896125283639350624284) (lf 335911) (lf 335911)) (node (lf 59928820162573) (lf 7896161325630509187124) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315726417) (lf 936839992360697894) (lf 7315726417) (lf 7315726417))) (node (node (lf 11476787339) (lf 1135001672419401772) (lf 8707755005684329529380) (lf 11476787339)) (node (lf 4362461229) (lf 9298077834343338311710) (lf 4362461229) (lf 4362461229)) (node (lf 119311441748167) (lf 9371864833728054919240) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249001705) (lf 1130531064315183192) (lf 17249001705) (lf 17249001705))) (node (node (lf 5704687637) (lf 1135012667535679552) (lf 1071984262045827140) (lf 5704687637)) (node (lf 1548459) (lf 9371864816135868874792) (lf 1548459) (lf 1548459)) (node (lf 193520556769360) (lf 140747891343368) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293453) (lf 7969741112153366380552) (lf 3293453) (lf 3293453))) (node (node (lf 14966579351) (lf 7084261378811794538524) (lf 14966579351) (lf 14966579351)) (node (lf 46734412128261) (lf 8264952088618760306734) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 1130512368053829652) (lf 15638257831) (lf 15638257831)) (node (lf 3342697) (lf 8707836057283482812428) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483101701) (lf 954870333990141982) (lf 738672806824542230) (lf 2483101701)) (node (lf 92919941079177) (lf 6420223629252828135454) (lf 92919941079177) (lf 92919941079177)) (node (lf 1504262754050629646) (lf 9371810780636921724982) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 13724936101522781798452) (lf 108862053597252) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13758472325) (lf 95668451000366) (lf 8781695104366632828964) (lf 13758472325)) (node (lf 1482805) (lf 7822194198753371848744) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 7896161338824648720460) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056427) (lf 1108013062084804712) (lf 2056427) (lf 2056427))) (node (node (lf 2080563219) (lf 112161125417036) (lf 9076770970644182138950) (lf 2080563219)) (node (lf 4362575901) (lf 7379508371979579588652) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 936833944040112140) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 7969930263337716285448) (lf 3227941) (lf 3227941))) (node (node (lf 1368227) (lf 6420241642551826022428) (lf 1368227) (lf 1368227)) (node (lf 963880284776317062) (lf 7527172397661583638574) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1049465172316979368) (lf 140754333892628) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375485) (lf 7305649321597894688782) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1543577607) (lf 900827139132686376) (lf 7969885235038023893014) (lf 1543577607)) (node (lf 15772016811) (lf 7084333437505344225310) (lf 15772016811) (lf 15772016811)) (node (lf 15101206729) (lf 8265105215404137693238) (lf 15101206729) (lf 15101206729)) (node (lf 139104664461525) (lf 17181139012) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9961593105864873598982) (lf 1008905283517022260) (lf 7969930279830390702118) (lf 9961593105864873598982)) (node (lf 1499191) (lf 7084360464600666636328) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 9372081014206750490710) (lf 15101272277) (lf 15101272277)) (node (lf 9445881521099734106334) (lf 140753864188020) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 963870386419851410) (lf 117660831105102) (lf 9076843033735778336848) (lf 963870386419851410)) (node (lf 16980091037) (lf 7896071249239915102252) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 698140415144149006) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 6051171644292049518604) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499013) (lf 8264925057125391384604) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 8265105211006091182126) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639725) (lf 1071941933532561430) (lf 139104127639725) (lf 139104127639725)) (node (lf 878296495806578716) (lf 1153030365788028942) (lf 878296495806578716) (lf 878296495806578716)))) (node (node (node (lf 11208417415) (lf 864785697394393132) (lf 747687702660694052) (lf 11208417415)) (node (lf 1433647) (lf 8264961087021922041886) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 954868679756595264) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880279) (lf 140750777180230) (lf 16577880279) (lf 16577880279))) (node (node (lf 1712269) (lf 1008913531129298998) (lf 1098987168514752580) (lf 1712269)) (node (lf 1107989974220062870) (lf 7822284270745919422504) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1024097) (lf 891797947497889800) (lf 1024097) (lf 1024097)) (node (lf 3195139) (lf 7674521149379438624776) (lf 3195139) (lf 3195139))) (node (node (lf 1269907) (lf 1135024762163740739) (lf 1153052362060709992) (lf 1269907)) (node (lf 17114325175) (lf 963864884029276204) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 1071941932995690510) (lf 16443547813) (lf 16443547813)) (node (lf 3539279) (lf 8707601870102859120652) (lf 3539279) (lf 3539279))) (node (node (lf 127005338443943) (lf 9297978754052024352796) (lf 127005338443943) (lf 127005338443943)) (node (lf 119311039013001) (lf 9371810779537410097204) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449731119) (lf 1130522264732368932) (lf 7449731119) (lf 7449731119)) (node (lf 900827138327379996) (lf 738671707312914452) (lf 900827138327379996) (lf 900827138327379996))))) (node (node (node (node (lf 1138823) (lf 810737553727979550) (lf 8560226080294565445652) (lf 1138823)) (node (lf 7046766631) (lf 954848888547295260) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 8265105214304626065460) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260479568) (lf 1044926383417786406) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 42333143932933) (lf 819750800632234030) (lf 1153030367264423972) (lf 42333143932933)) (node (lf 4362444841) (lf 9298113863140357341214) (lf 4362444841) (lf 4362444841)) (node (lf 135804250415255) (lf 1144024264971239496) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248985305) (lf 1130534362850115672) (lf 17248985305) (lf 17248985305))) (node (node (lf 117110136283283) (lf 918844280247222339) (lf 140753461166148) (lf 117110136283283)) (node (lf 1564843) (lf 9371954888128416448552) (lf 1564843) (lf 1564843)) (node (lf 141302345441489) (lf 698139315498287116) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375385) (lf 891787497708224520) (lf 3375385) (lf 3375385))) (node (node (lf 15100797085) (lf 8264852999531353325596) (lf 15100797085) (lf 15100797085)) (node (lf 97926681115941660810297348) (lf 819750794927980590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 1130522263658627092) (lf 16577781959) (lf 16577781959)) (node (lf 3195253) (lf 6051198666989325418510) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4630618117) (lf 1135014319085289502) (lf 8560027923010472411158) (lf 4630618117)) (node (lf 92919873962120) (lf 7527028273677414498334) (lf 92919873962120) (lf 92919873962120)) (node (lf 53331750412365) (lf 9298059833138968330294) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724936101521842143284) (lf 118757658394692) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 95118293049477) (lf 819754099167117364) (lf 1153051257985663012) (lf 95118293049477)) (node (lf 64324987297813) (lf 6641611585233067819048) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 9298122895628379537484) (lf 5973401673) (lf 5973401673)) (node (lf 141304224653501) (lf 1071986464089030764) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 30238650327059) (lf 954875284275494988) (lf 1153049061244076102) (lf 30238650327059)) (node (lf 4094009373) (lf 9297969755648862617644) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 1130531059214909452) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 1153035862943596552) (lf 3162407) (lf 3162407))) (node (node (lf 29140078370853) (lf 7527046286976412385308) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 8265042160611307880494) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 85222218039318) (lf 15906726091) (lf 15906726091)) (node (lf 3383707) (lf 8781388847497343172622) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617368583) (lf 918841537642201128) (lf 8560226081394077073430) (lf 2617368583)) (node (lf 7315234853) (lf 9371729702649489375262) (lf 7315234853) (lf 7315234853)) (node (lf 14295916691) (lf 900825483825446976) (lf 14295916691) (lf 14295916691)) (node (lf 9298262528114529304756) (lf 972886381565771846) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11745353871) (lf 1135006070465912884) (lf 9076734924254977064998) (lf 11745353871)) (node (lf 65424633258023) (lf 7896017203845363302440) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827027) (lf 698136016694919176) (lf 1827027) (lf 1827027)) (node (lf 9408965512754617893054) (lf 639585918440816648) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 188437) (lf 138551552344142) (lf 9076870055333542608976) (lf 188437)) (node (lf 4228309039) (lf 7527172396562072010796) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 747682759824424974) (lf 7047258149) (lf 7047258149)) (node (lf 3227973) (lf 666609715228344332) (lf 3227973) (lf 3227973))) (node (node (lf 8412526040113757855906) (lf 7379508363183486566428) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 7084369478396991160372) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497500845) (lf 1130538756467507222) (lf 130307497500845) (lf 130307497500845)) (node (lf 810737553593761820) (lf 9002947934765865107470) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 1122313) (lf 918828892922937388) (lf 8560036937906308562980) (lf 1122313)) (node (lf 4228243471) (lf 864777995108745246) (lf 4228243471) (lf 4228243471)) (node (lf 118761551708308) (lf 1144019866924728384) (lf 118761551708308) (lf 118761551708308)) (node (lf 17114783927) (lf 1044949473161969744) (lf 17114783927) (lf 17114783927))) (node (node (lf 1543675923) (lf 900827140743299136) (lf 1044949469739221060) (lf 1543675923)) (node (lf 450613) (lf 9371810772940340330536) (lf 450613) (lf 450613)) (node (lf 696349) (lf 972862740790706184) (lf 696349) (lf 696349)) (node (lf 3326211) (lf 8781325793804024987656) (lf 3326211) (lf 3326211))) (node (node (lf 1279055281468375052) (lf 1135030262339436640) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 9371810785588483047582) (lf 9298113870836938735660) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7986815079) (lf 1130538755930636302) (lf 7986815079) (lf 7986815079)) (node (lf 3539287) (lf 936825693676273676) (lf 3539287) (lf 3539287))) (node (node (lf 100617059360903) (lf 7822284264148849655836) (lf 100617059360903) (lf 100617059360903)) (node (lf 972891882211819656) (lf 8265042163909842763828) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203773452463) (lf 1130533259848810532) (lf 140203773452463) (lf 140203773452463)) (node (lf 954848888547205148) (lf 8560027921910960783380) (lf 954848888547205148) (lf 954848888547205148))))) (node (node (node (node (lf 1204363) (lf 878301993499017246) (lf 9076734914359372414996) (lf 1204363)) (node (lf 7046766629) (lf 8265096193911231774748) (lf 7046766629) (lf 7046766629)) (node (lf 129756131049612) (lf 9372080995515052818484) (lf 129756131049612) (lf 129756131049612)) (node (lf 16443662547) (lf 1071947981182058534) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887797121270128132100) (lf 878307492130979886) (lf 8781587017975575740452) (lf 9887797121270128132100)) (node (lf 1369129474180087848) (lf 9298167906335885885470) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9076798002144061571270) (lf 9298122893429356281928) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140753999134952) (lf 140751985139800) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 117110136283269) (lf 954873077803057219) (lf 8781587036667273412678) (lf 117110136283269)) (node (lf 1466523) (lf 7527055302971760164908) (lf 1466523) (lf 1466523)) (node (lf 1153045214564909264) (lf 738675560435449868) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359007) (lf 1062924286098440200) (lf 3359007) (lf 3359007))) (node (node (lf 1843357) (lf 6641584557038233780252) (lf 1843357) (lf 1843357)) (node (lf 98530627489893313900199942) (lf 7379562416274619760686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1130533258775068692) (lf 1908841) (lf 1908841)) (node (lf 3211639) (lf 6051207674188580175886) (lf 3211639) (lf 3211639)))) (node (node (node (lf 10000343173) (lf 783718697226534947) (lf 8781397859094644441110) (lf 10000343173)) (node (lf 127554691580040) (lf 6420241643651337650206) (lf 127554691580040) (lf 127554691580040)) (node (lf 6510223439) (lf 7896125297933001785398) (lf 6510223439) (lf 6510223439)) (node (lf 139104664576213) (lf 129752774836292) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7527046286980775231620) (lf 900827139937992756) (lf 936839987327434790) (lf 7527046286980775231620)) (node (lf 134702859460757) (lf 7527055300772736909352) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288969) (lf 1144031961552699470) (lf 6510288969) (lf 6510288969)) (node (lf 1153060609606910140) (lf 1099009161364930670) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 118208171532435) (lf 1008918479804039244) (lf 8560262142076933308496) (lf 118208171532435)) (node (lf 12953559213) (lf 7822239236948668891180) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 1130534357749841932) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 9002983960264349253640) (lf 3309863) (lf 3309863))) (node (node (lf 88255274414891845003001860) (lf 6641611578635998052380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 7822338317239982850094) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 936833944711200790) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 13086867491) (lf 7674593210272011567118) (lf 13086867491) (lf 13086867491)))) (node (node (node (lf 4765048839) (lf 1008898686447255592) (lf 8560262110191096102934) (lf 4765048839)) (node (lf 130303739125925) (lf 7822230222052832739358) (lf 130303739125925) (lf 130303739125925)) (node (lf 8929188018558074372242) (lf 9298059838636526469184) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 1062958374113345606) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9597722761) (lf 864791194952532022) (lf 1153051258119880742) (lf 9597722761)) (node (lf 135801968418967) (lf 7379517376979811090472) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 698140414741495816) (lf 1728715) (lf 1728715)) (node (lf 17249067233) (lf 7305577260705321746440) (lf 17249067233) (lf 17249067233))) (node (node (lf 729111) (lf 1008922871206674499) (lf 8781695132953935151192) (lf 729111)) (node (lf 8523341871) (lf 8265042159511796252716) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 891797947900542990) (lf 7852564549) (lf 7852564549)) (node (lf 3162439) (lf 7969669056758351577100) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 7896017197248293535772) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 9297978767246163886132) (lf 57730333745161) (lf 57730333745161)) (node (lf 1067481769849749676) (lf 1130494776941264932) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 819740898585133084) (lf 1153049057485979662) (lf 819740898585133084) (lf 819740898585133084)))) (node (node (node (lf 11342520453) (lf 94563235029036) (lf 936838887815807012) (lf 11342520453)) (node (lf 131403384971431) (lf 9298023791147809767454) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 9371900858127027437632) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 1071971070926241872) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12013723795) (lf 105558351306816) (lf 140751447654468) (lf 12013723795)) (node (lf 4362510377) (lf 7896107275837910876200) (lf 4362510377) (lf 4362510377)) (node (lf 15101321431) (lf 1062934733338279944) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 7305649318299359805448) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 1144037463741677664) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441922748) (lf 9298167914032467279916) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927751) (lf 1130485979774369812) (lf 7449927751) (lf 7449927751)) (node (lf 3490145) (lf 7674737324360576057356) (lf 3490145) (lf 3490145))) (node (node (lf 6715398561535624495238) (lf 9371810766343270563868) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044953874766045320) (lf 7822338320538517733428) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 139654017663150) (lf 1107975678689460260) (lf 139654017663150) (lf 139654017663150)) (node (lf 1008895937198424092) (lf 7674593213570546450452) (lf 1008895937198424092) (lf 1008895937198424092)))))) (node (node (node (node (node (lf 548871) (lf 1135014318951071772) (lf 1107966880113000468) (lf 548871)) (node (lf 1384489) (lf 9298059818845317169180) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 954862082686828596) (lf 1679437) (lf 1679437)) (node (lf 7449944145) (lf 137999849914406) (lf 7449944145) (lf 7449944145))) (node (node (lf 1006739467) (lf 1008900880973979692) (lf 7674737337554715590692) (lf 1006739467)) (node (lf 1071961176664260750) (lf 918821190637289502) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1540279456911376406) (lf 9371954901322555981888) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 17249001717) (lf 140751448268880) (lf 17249001717) (lf 17249001717))) (node (node (lf 46731190509587) (lf 1008911876090257472) (lf 1108004263508508740) (lf 46731190509587)) (node (lf 1414164371881738282) (lf 7822338313941447966760) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 17114587295) (lf 1130537656016338952) (lf 17114587295) (lf 17114587295)) (node (lf 3178765) (lf 1153011673687425032) (lf 3178765) (lf 3178765))) (node (node (lf 157234323775502) (lf 6420178592157042720796) (lf 157234323775502) (lf 157234323775502)) (node (lf 1728707) (lf 7379508373079091216430) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 85222083821588) (lf 16040927463) (lf 16040927463)) (node (lf 3178857) (lf 9002947933666353479692) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1089541) (lf 918821190502998046) (lf 1153052356423565332) (lf 1089541)) (node (lf 860201) (lf 9371954881531346681884) (lf 860201) (lf 860201)) (node (lf 61028197523471) (lf 7896071254737473241142) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329415253) (lf 1130538757541249062) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 112711552835723) (lf 918829992434565166) (lf 8707836070477622345764) (lf 112711552835723)) (node (lf 12282388627) (lf 7379472340983537303592) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 1008918473160114252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 1130534363923857512) (lf 2072827) (lf 2072827))) (node (node (lf 7822230220957683957892) (lf 1135017070347386952) (lf 8707836089169320017990) (lf 7822230220957683957892)) (node (lf 9224227824150015983770) (lf 9297942734051098345516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843843) (lf 137998105083916) (lf 843843) (lf 843843)) (node (lf 3522847) (lf 8560181037701221892104) (lf 3522847) (lf 3522847))) (node (node (lf 319523) (lf 7895963154052764991516) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 8265006131814288850990) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 1107970730417373204) (lf 15638241481) (lf 15638241481)) (node (lf 3449251) (lf 1153003977508569102) (lf 3449251) (lf 3449251)))) (node (node (node (lf 738671712145571973) (lf 819747502097350696) (lf 1044917583901917206) (lf 738671712145571973)) (node (lf 11611234443) (lf 7895981169550786134046) (lf 11611234443) (lf 11611234443)) (node (lf 123709085556937) (lf 7896161326730020814902) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443547861) (lf 138005084799044) (lf 16443547861) (lf 16443547861))) (node (node (lf 9961593097067773902854) (lf 954862082686738484) (lf 7969885243834116915238) (lf 9961593097067773902854)) (node (lf 1098977826827436180) (lf 9297942731852075089960) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272279) (lf 9371909876321398472788) (lf 15101272279) (lf 15101272279)) (node (lf 1720444884563640382) (lf 140754334629998) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118209782145159) (lf 116553870327875) (lf 1153040265822011472) (lf 118209782145159)) (node (lf 16980091061) (lf 7527136367765052981292) (lf 16980091061) (lf 16980091061)) (node (lf 1990851) (lf 140754333827084) (lf 1990851) (lf 1990851)) (node (lf 3277113) (lf 1153051256106614792) (lf 3277113) (lf 3277113))) (node (node (lf 99517145063557) (lf 783712102304301084) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166964745) (lf 1008901980485697582) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315497005) (lf 1130531059885998102) (lf 7315497005) (lf 7315497005)) (node (lf 878294296783290396) (lf 1044913185855406094) (lf 878294296783290396) (lf 878294296783290396)))) (node (node (node (lf 10134610055) (lf 878297596391964716) (lf 1153051257046138902) (lf 10134610055)) (node (lf 1062944631225090188) (lf 7379517371482252951582) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7852433477) (lf 8265060184905422045248) (lf 7852433477) (lf 7852433477)) (node (lf 13798732086115580952630) (lf 1130537660177088582) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1712271) (lf 918834384642531382) (lf 1044943972181000260) (lf 1712271)) (node (lf 1107989974220161190) (lf 9297978760649094119464) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1126021966727823514) (lf 1130494775062216712) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 1157564759124213952) (lf 1153002877594271752) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1261056275651919880) (lf 1144030866671910996) (lf 1153055659521900632) (lf 1261056275651919880)) (node (lf 17114341567) (lf 8265060173910305767468) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 1044920335231418382) (lf 15638241445) (lf 15638241445)) (node (lf 3342663) (lf 7674584201973245181964) (lf 3342663) (lf 3342663))) (node (node (lf 88859811120685952352403462) (lf 7379517370382741323804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125705) (lf 7896071253637961613364) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523735147) (lf 936838892849070116) (lf 8523735147) (lf 8523735147)) (node (lf 900805692213190684) (lf 7969669061156398088212) (lf 900805692213190684) (lf 900805692213190684))))) (node (node (node (node (lf 1204357) (lf 774708756708950046) (lf 8560181044298291658772) (lf 1204357)) (node (lf 2751782921) (lf 8265060165114212745244) (lf 2751782921) (lf 2751782921)) (node (lf 59928551661581) (lf 8265096207105371308084) (lf 59928551661581) (lf 59928551661581)) (node (lf 893033) (lf 1130517866820010022) (lf 893033) (lf 893033))) (node (node (lf 7453250302387237781643) (lf 1135014320024813612) (lf 8781541981979301953572) (lf 7453250302387237781643)) (node (lf 385069) (lf 9371864810638310735902) (lf 385069) (lf 385069)) (node (lf 122610110881991) (lf 963880277192065096) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249001689) (lf 1062968269717995608) (lf 17249001689) (lf 17249001689))) (node (node (lf 46732801187861) (lf 1135014321366990912) (lf 1108013059601662020) (lf 46732801187861)) (node (lf 1548443) (lf 1008898681950814248) (lf 1548443) (lf 1548443)) (node (lf 15101321433) (lf 140754333794312) (lf 15101321433) (lf 15101321433)) (node (lf 3162383) (lf 8560036922513145774088) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140077751713934) (lf 7379409283991684235292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943860034904130) (lf 9297969756748374245422) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577847527) (lf 936833944576983060) (lf 16577847527) (lf 16577847527)) (node (lf 3285391) (lf 1153040261258608652) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 963877533244899358) (lf 7305649325995941199894) (lf 4630585349)) (node (lf 128104447402149) (lf 6715371534432717832222) (lf 128104447402149) (lf 128104447402149)) (node (lf 12322920481182758518798) (lf 900819986267308086) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13724936101522781667380) (lf 138001997414468) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 11611119757) (lf 107214061289518) (lf 9003056033251550101540) (lf 11611119757)) (node (lf 3557072917) (lf 7895981175048344272936) (lf 3557072917) (lf 3557072917)) (node (lf 5973401685) (lf 8265096220299510841420) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 1130538761970434152) (lf 2072701) (lf 2072701))) (node (node (lf 3691241495) (lf 112155421147203) (lf 1153040265150922822) (lf 3691241495)) (node (lf 8389140541) (lf 7527082324569524437036) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 1130517865075179532) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 8560226073697495678984) (lf 3260709) (lf 3260709))) (node (node (lf 1400995) (lf 6641602571436743295004) (lf 1400995) (lf 1400995)) (node (lf 1035937878814244998) (lf 900815588220796974) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 738675561106538518) (lf 1925227) (lf 1925227)) (node (lf 3391869) (lf 7674584203072756809742) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2617319431) (lf 918826688060915747) (lf 8560181045397803286550) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 7379481342685233922078) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123159329734856) (lf 9298167919530025418806) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664461493) (lf 17181925444) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671480971) (lf 1008905279020490804) (lf 8560226090190170095654) (lf 10671480971)) (node (lf 3691307031) (lf 7379508369780556333096) (lf 3691307031) (lf 3691307031)) (node (lf 14564368585) (lf 9372081019704308629600) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099734106302) (lf 140754334679156) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 963870385950048390) (lf 123151745400899) (lf 1153049061915164752) (lf 963870385950048390)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1130485979371716622) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 7674485122781442850828) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 9297942725255005323292) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 9371909855430677545006) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900154029) (lf 1130534358420930582) (lf 130307900154029) (lf 130307900154029)) (node (lf 783715955829489692) (lf 7969930266636251168782) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 13355901063) (lf 864785690951942188) (lf 7305658340891777351716) (lf 13355901063)) (node (lf 3154468879) (lf 9297978755151535980574) (lf 3154468879) (lf 3154468879)) (node (lf 134704470319253) (lf 963875879145553984) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880247) (lf 140754334302278) (lf 16577880247) (lf 16577880247))) (node (node (lf 1712265) (lf 1135007169977540662) (lf 1107994367903711300) (lf 1712265)) (node (lf 9076653868811560468630) (lf 7896071247040891846696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794653) (lf 1130512367248523272) (lf 794653) (lf 794653)) (node (lf 3219847) (lf 7969669054559328321544) (lf 3219847) (lf 3219847))) (node (node (lf 1269899) (lf 1135024766928781398) (lf 1153052362329145452) (lf 1269899)) (node (lf 12819226783) (lf 1008900880974069804) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611172) (lf 1130534357884059662) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178833) (lf 9076536751577721241612) (lf 3178833) (lf 3178833))) (node (node (lf 100616656707719) (lf 7379562406379015110684) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035209) (lf 7527172400960118521908) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438324303) (lf 1044925283906158628) (lf 69826438324303) (lf 69826438324303)) (node (lf 918820090991370268) (lf 7305649324896429572116) (lf 918820090991370268) (lf 918820090991370268))))) (node (node (node (node (lf 1204359) (lf 810734798842003486) (lf 8707800032884510294036) (lf 1204359)) (node (lf 57727112241161) (lf 1008892084881047580) (lf 57727112241161) (lf 57727112241161)) (node (lf 129756332400842) (lf 9298122882434240004148) (lf 129756332400842) (lf 129756332400842)) (node (lf 1990771) (lf 1130531060959739942) (lf 1990771) (lf 1990771))) (node (node (lf 42334217805837) (lf 878301994572759086) (lf 7969930278730879074340) (lf 42334217805837)) (node (lf 368681) (lf 9371900839435329765406) (lf 368681) (lf 368681)) (node (lf 118211661586583) (lf 7896161336625625464904) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443580633) (lf 1130537661385048152) (lf 16443580633) (lf 16443580633))) (node (node (lf 99516339626117) (lf 918844288233209928) (lf 7969930297422576746566) (lf 99516339626117)) (node (lf 1564827) (lf 9372080988917983051816) (lf 1564827) (lf 1564827)) (node (lf 15101272273) (lf 1130484879725854732) (lf 15101272273) (lf 15101272273)) (node (lf 3424537) (lf 936823494653018120) (lf 3424537) (lf 3424537))) (node (node (lf 1581215) (lf 9297870667660967264284) (lf 1581215) (lf 1581215)) (node (lf 97926681115943859833552900) (lf 7896026214343152943150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 1044920335634071572) (lf 16577781927) (lf 16577781927)) (node (lf 3277173) (lf 7674512145478718750734) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4630683653) (lf 1144001175226966046) (lf 1153011674626949142) (lf 4630683653)) (node (lf 127554691580068) (lf 7895963155152276619294) (lf 127554691580068) (lf 127554691580068)) (node (lf 5436465229) (lf 9371846809433940754486) (lf 5436465229) (lf 5436465229)) (node (lf 16980549875) (lf 138003205521476) (lf 16980549875) (lf 16980549875))) (node (node (lf 112710479093893) (lf 864790095440904244) (lf 1153052357497307172) (lf 112710479093893)) (node (lf 99517816152213) (lf 6715398561528040243240) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332425) (lf 9298167931624653324364) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153060609606975724) (lf 1130534364192292972) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 47830836371475) (lf 963882476215304259) (lf 1153051260267364422) (lf 47830836371475)) (node (lf 8389107757) (lf 7084369473998944649260) (lf 8389107757) (lf 8389107757)) (node (lf 1876131) (lf 1062934733606715404) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 8560262102494514708488) (lf 3211559) (lf 3211559))) (node (node (lf 88253503491431971867082756) (lf 7822194192156302082076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453701) (lf 9298059828740921819182) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 137998776172566) (lf 15906726059) (lf 15906726059)) (node (lf 3441023) (lf 9002749776382260445198) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4764852231) (lf 107213658636328) (lf 8781587010278994346006) (lf 4764852231)) (node (lf 7315234829) (lf 7084360459103108497438) (lf 7315234829) (lf 7315234829)) (node (lf 16309215443) (lf 7822320312737077985344) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 1130522267014070342) (lf 2023543) (lf 2023543))) (node (node (lf 96217938911371) (lf 1135014320561684532) (lf 8560262118987189125158) (lf 96217938911371)) (node (lf 65424633258007) (lf 8264952085320225423400) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827019) (lf 1130481580922486792) (lf 1827019) (lf 1827019)) (node (lf 17249067261) (lf 7969633025762309292040) (lf 17249067261) (lf 17249067261))) (node (node (lf 5972877333) (lf 963886874261880899) (lf 1153052360450097232) (lf 5972877333)) (node (lf 4228309023) (lf 900814488709169196) (lf 4228309023) (lf 4228309023)) (node (lf 7852630117) (lf 1130494775464869902) (lf 7852630117) (lf 7852630117)) (node (lf 3260741) (lf 1153002877862707212) (lf 3260741) (lf 3260741))) (node (node (lf 8412490009117514285188) (lf 7527082315773431414812) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333810761) (lf 7379517383576880857140) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127393965) (lf 140747891458070) (lf 139104127393965) (lf 139104127393965)) (node (lf 810733699330375708) (lf 8560262105793049591822) (lf 810733699330375708) (lf 810733699330375708)))) (node (node (node (lf 9740205152082650513412) (lf 918828887084392492) (lf 8707610890496253411364) (lf 9740205152082650513412)) (node (lf 7449468943) (lf 7822284265248361283614) (lf 7449468943) (lf 7449468943)) (node (lf 1098997070630109332) (lf 7896161332227578953792) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781975) (lf 1130531063778312272) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 918839888039215168) (lf 1062963868517138500) (lf 10134659219)) (node (lf 4362526761) (lf 7527172394363048755240) (lf 4362526761) (lf 4362526761)) (node (lf 1024077) (lf 1130522262853320712) (lf 1024077) (lf 1024077)) (node (lf 3350935) (lf 1153003977105915912) (lf 3350935) (lf 3350935))) (node (node (lf 10537312397) (lf 1135030259721961539) (lf 10537312397) (lf 10537312397)) (node (lf 1581121) (lf 8265105209906579554348) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 140747891392526) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 972854491232108556) (lf 3318163) (lf 3318163))) (node (node (lf 127005875364007) (lf 7896071240443822080028) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249747592) (lf 9298059832039456702516) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139654017663206) (lf 1071946881670430756) (lf 139654017663206) (lf 139654017663206)) (node (lf 954870333855924252) (lf 8707601874500905631764) (lf 954870333855924252) (lf 954870333855924252))))) (node (node (node (node (lf 1597579) (lf 864777994370547742) (lf 1153035863748902932) (lf 1597579)) (node (lf 2751766537) (lf 9298113862040845713436) (lf 2751766537) (lf 2751766537)) (node (lf 129756332400780) (lf 7379562420672666271798) (lf 129756332400780) (lf 129756332400780)) (node (lf 16443662515) (lf 1130534359494672422) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246859) (lf 900815587817930787) (lf 9002947946860493013028) (lf 10537246859)) (node (lf 3691421747) (lf 9372080983420424912926) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 9298167929425630068808) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140753999134936) (lf 140754334449752) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 810733704834072708) (lf 954873085252239432) (lf 9002947965552190685254) (lf 810733704834072708)) (node (lf 2056371) (lf 783720898397323308) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 1130493675819008012) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 1107960283043233800) (lf 3408159) (lf 3408159))) (node (node (lf 15101075613) (lf 7084306414808068325404) (lf 15101075613) (lf 15101075613)) (node (lf 98531217785703672605851654) (lf 7527136368864564609070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047028777) (lf 1071941933398343700) (lf 7047028777) (lf 7047028777)) (node (lf 3252619) (lf 6124994650483552600078) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 783718705078321192) (lf 1153012774138593302) (lf 11074084997)) (node (lf 127554691563656) (lf 7084324430306089467934) (lf 127554691563656) (lf 127554691563656)) (node (lf 5436448841) (lf 8265060179407863906358) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 138004547862596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1171471) (lf 918833285130903604) (lf 972868784883269670) (lf 1171471)) (node (lf 134702322458773) (lf 783718699374067752) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509781) (lf 1135030259721961550) (lf 123709622509781) (lf 123709622509781)) (node (lf 1139548161054703804) (lf 1130537662861443182) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 118209782145171) (lf 1135019264605519939) (lf 8707836094666878156880) (lf 118209782145171)) (node (lf 12953559197) (lf 7896026213243641315372) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 1098963530625744908) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 1153040260990173192) (lf 3326247) (lf 3326247))) (node (node (lf 88255274414894044026257412) (lf 6715398554930970476572) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852103) (lf 9298077843139431333934) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941613) (lf 1130517865746268182) (lf 1941613) (lf 1941613)) (node (lf 711654507528044572) (lf 1153012773601722382) (lf 711654507528044572) (lf 711654507528044572)))) (node (node (node (lf 9597689991) (lf 1008898681950724136) (lf 8707836062781040951318) (lf 9597689991)) (node (lf 130304812884133) (lf 8264952079822667284510) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 9371846814931498893376) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386390102) (lf 1130533262130511942) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1171597) (lf 864791188510081078) (lf 1153052357631524902) (lf 1171597)) (node (lf 105015642742935) (lf 7527091329569755938856) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 1130485978969063432) (lf 2056403) (lf 2056403)) (node (lf 17249067201) (lf 7674512142180183867400) (lf 17249067201) (lf 17249067201))) (node (node (lf 172041) (lf 1008922877850550356) (lf 1153049062452035672) (lf 172041)) (node (lf 8523341855) (lf 9298059827641410191404) (lf 8523341855) (lf 8523341855)) (node (lf 7852564517) (lf 1130512367651176462) (lf 7852564517) (lf 7852564517)) (node (lf 3211591) (lf 1153003977374351372) (lf 3211591) (lf 3211591))) (node (node (lf 88858040197222780681601030) (lf 8264952078723155656732) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013063) (lf 7379562419573154644020) (lf 119311039013063) (lf 119311039013063)) (node (lf 1135037413930401964) (lf 90170355908644) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 878301993364799516) (lf 1153052356020912142) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 13490004101) (lf 107213927071788) (lf 972867685371641892) (lf 13490004101)) (node (lf 131403384938639) (lf 9371810767442782191646) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 8265105220901695832128) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310421687) (lf 1130534362313244752) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14161207443) (lf 954868685058244672) (lf 1044953867785797700) (lf 14161207443)) (node (lf 532533) (lf 8265042157312772997160) (lf 532533) (lf 532533)) (node (lf 17114603743) (lf 1130533257969762312) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 7674584199774221926408) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 1144052852273938499) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 9371954890327439704108) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 738675560972320788) (lf 7449927719) (lf 7449927719)) (node (lf 3514795) (lf 7969885229540465754124) (lf 3514795) (lf 3514795))) (node (node (lf 8486322024707362447522) (lf 7527172387765978988572) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772262603) (lf 7896125296833490157620) (lf 15772262603) (lf 15772262603)) (node (lf 139654017630382) (lf 1130538757407031332) (lf 139654017630382) (lf 139654017630382)) (node (lf 1008892084880957468) (lf 891794094777991188) (lf 1008892084880957468) (lf 1008892084880957468)))))))
set_option maxRecDepth 524288 in
private def p38392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b7483852f58cf6128a376c20d0dd94b6e959909b059a4b6c85052f3873e4bc606492ef8e261d82976c5310bf54bae26e84d709391bb62c2805d034e0e04138808703c649ec39b873f02fe1eac3a686ed0ece0e8423e926102963fc4079803100114ba683880e31f5e08341388add1576498c1b4831b05014b9e0718faea5cb0c3414052e3859e079296cc47125b241f2928d2a32532426e0d3925087270e4c207909aa4f3162c1c183e524f14b8622a84e6a5bf14f429f8024a5bb0e0416c928125664a6694c8764a5b712540a751fb870616241f291faa5b3157484f52d78bee4b56335854ca5a7014495147a38e9a1e923c1c7ab0f0614b2334c58107024a0424287650cd21ddc3d14759835a080a379c6f30eb14b463d4879aa59f1eac3a9928f213e1a4c85152cd82b6425a965c01d01794b260d3804f24a3160c92852c78b661772962c37f005e0e52961c5b30bf54ab602892ad0d2201dc850870305a21ddc39e92b2a583161c2fd52bf88fa0b340a752a1a542428295ec6c90bf94aee1268326a47748ec3a9466782f6049a331c6670a4a198a95cc02f251d4ade2c5838307ca0eba95ad09925624a2a959c1a70b0a0792958c69921454abe03b92ad805e41f2955c27103c54aa613680daa54f1d9494c81e2a54b05dc0209218a5470e042c0847f07414a8634690a2a53f1864332529da3621d7a94dc15920614a663bb873ca52f135c20b52958b1e1a142a08600a52716841cf922b0f0d4a4613981e2a51f0dfc2ae846307294a360c5814ca517059484b44a582f2178a251c4a309aa1292944c0710c3d4a1e22884a0a50b11941ca527385b249ca941c02d00523d9a940c581090a0e820c6c18d24c149fe3bb8702a4fb018404142ed8b2a01941d842eb85d60c4c1765273834e49ca93dc1a704e2078c062879f8e721c4e3cf8712a4f3124c1d85277801e002c0a452758016052a939c57900b207921d5c38307550b2e03583ae858f0b2c18582c6a4e30d7c937c6c324db460c0c2477380e21dca0a8c491075505360a88017029947f633a91fca4d706ac02181d28bc703dc08f45df8bc614c42ef5269888e107a933c5770b4149961718236a4c70da4172526181ee052a12cc74d0f1906ee0d2803304b206ea92fc0f70249497608d82c4a4b706b4102c597040949661b191c2a4af114c31152558f561e52929c1af048e009291bc051246d494616881e4a49f09b42fd524d80321532925c585073f0e041cf5249870201741d046338abe06fc31992478e5e1e5e3c78796a48b0a841935243861e0c841315241835a164c2a650c9809e0144864523f8bfe1bf291ec0770e571cac91dc7ab0dfd1d163cf8744a47317fc3c3476fa4561dba91bc381073e48d603b875d0f521bf2919c3db078233ba918c245050148be1578da48c431534355862109cd1ac60d291af037d0cbe19786b0a45b0dfc1c9522b8f521d72914c4e50831489e1688adca44b06940dd5223850217ea199c3330d611876355861ca4430dfc2a983cd0725487e385872c8c3b1874273521d8aa60f442d0521b8ca21aea90cc0f70241485e28383730da5485635485030d061b42909c357025e0612908c35b0186061a907c6a70c861afa906c3670da5482e24486bd8df21c82094c6a70d761af430d85690a99048e091800f02511bbe00486ef0dd948262dc8404a40b01bc90252078d5219ac36884d50c451e9e8c087788e2f1e9c38b52058706126c2ca83b2a4070dc436a52018ace08bc2d651ff8aaa06ea8f1c38323c547f61b686cea3f712441d851f985520c9a8fbc64b0d4147d615082e6a3e700740a551df82d2477a8f8c0f7029d1b5635486d48e8f1e3c3a343ad87060eb23ccc45109cd1bce3798798a3df35bc6b684e6a3db47a43c451eb8eee1d628f4c7ab0e550eb624983df0759479e1f091e58b16476a8f1c49307be0ec28f0c0f9064d1cce07b8045057e049237bc6f70e65023e0b7808ea3bf139c188817ca3bb0e0c1d651db87060eba8ecc591239f166414151c7835a471a30fc383239d0ae615c856d0c3e19528e3c2030b1a16641fc471da38e1c728ebc42b23ab1bec39147938ad617723b5c7930ed5474e2d985f6a3a31aa410285930b2e1b528e7c599075d47362cb8202a39706b410251c981ee05223b4c769238f1ed43bc51c58232044c01251c3848a0a1a8e0c383076546fe1c18599076546f60d68599040946ee2238418a3731b7436f86d7190946de3aa870b8f3e1c2a8dac7b50ed146ce35386bca3631eac3a947738b32080a37dc6fb0ed51dc63bf87728df31be43b851af8eb21ddc39851ad867a466a8d5c5ab07f91b3e35486cea3531d4c3d58788a34f16cc2ed51a58b1e17da8d1c2450505071612285d5038a0992237c46f09cd468629d85410bed467e29785310bed1ece3d987b50f2146760d781b1064d466e1228268a3331cd43d48750a32f1a9c1a585d70d7d1c6e3d8871aa32b07041a18262a3270e141c384e6a3230a848c7c24506860c9a3c0c7290bff1ea439a45fd8bfa14e42ff46eb8dd61e0429647938f261ee23a0c7930e81463622884768f5f1ec43d7518b8f6a1c728c4c5e9230f0d7c8c2c6c5030e460e3dd87258efe1c928c0c7b50f6545fe18582e6a2fb1ee437d876b085945ee1a282c2a2f30d0c132517786a206128bac3ff082d) (ReplayFast.packedGroup 6 0x22296c7850a590c1e3a5830680131ba400446f18de2002237ac6f50011427e2a085daa133161402e8423073d425e2c883aaa10f015c980507d80ba4aca176c38305d93fc61e392d285970e0c1654faf8d56495a0ddc55b03753d9e02e924a9bd30e149044de78d5248321d6c06f07591e6e03791e28ea71634900410182da0402311c6ab0c45093e0d7824e8d9b1aa436646d18d521b42369c6a90da508060d6820083ff06b40ff4405870a10120bec16902f9076e0d581da83b306ac0ec41d5835607520ebc1ab03ad07f60d681fc8b7b1ab42de46bb8d4e1aea35cc6a70d711ade35386b687630e0c1d841d38356074a0c7c16b031d1afe35386be894b01b48e644998b2a42621d9c36d24290ebe3549216872b01c48de439380ae01747d4426b86360c54173408b8116421c1ca80571f5d080e228849c8117080c113878d04d601841d792f90406481485085750b320e0c1d9847d20fa154c1da85a10f121e1c3d587a90ea61e6c0458665059a02043b9408b84d60ebc2cc83830f1a01841d98499092e481485092f907ce425c0b18ff101ee06b401e8025040641f42a9837f076a379c6f486170c32427c2738403011615347b38569006a0e4a15ec2bd094941c696d8750875f0ebc83882030f1a41f42a983b50af209ac90290a1250a015497343af87061e34135806126420eba7d7d3291f5d11a61e88468a063190c37341e58af2069c91c81e484d71e3481892fb00c609ac0718faf00a6187c1ca426ba062057484b878d07ce4a7402d908684cf099c186826aa5f740c48388059253a4c2484b52f98b321e34971c06523b54b3604380c89dff00dc77f529d8f1a0e54101931707ce464603290a38b22476a3dac3e70706124417647358b661762387d29d073d0e561ca909725f61e34387820304221ed48188061210e15dc1ca9097078a03dc39a87a90f0e4cc23dac39525f11d761b49190872b080c843875d04061c3c10a932b210e1ed49338ff1072a41f2387c203210e1c3c3aec3bb20f91c3e838870f1fe21d7484b815d265e40c23aed31f0eb9427607b932c8ebb42843ae90a28f2b0ab4092475da10e0e047f8932b0406089c93387870f521d7494090310aee0e8423e878d00c603dc0a782db059a1e6c01e8695213e18643308795255e133c90c917b02491e5610190870aee0e047f8932b044e499c3c387a90eba0e8423e878d00c640c407b814f03d21b04843878d01c63ebc98085fd21391c3e838878d00c6421c101815502c640c484b932b0f2a08148e682e3092a09b4103814d24ce05fc0c587871f5e1ea4074870f259a3d9a3cad0a10406089c8518163212e080c8438695213e0acc98e86190f121eac3ca930520f91cfe3a6873ea57f08549714735834e0e0439a875d03ca4afc1d0533388fa053a997d097210e03dc99787650eee1e2c1018577044e4cc690e907ca65f1e340318203078a15dc1c083a1254611f4850932d85c6053a3dad32b0f1a080c2bb82150b421e1c3d4873525c640c403080f70f694cae101855320f94ca6071878ca64f140c9014469806e48748d48efe872b00dc1c087890f561d4c2348394a50b085484d9239a47216828e6c1ad05c64732618c2d3090a30c20a8c59502a13bfe1bf8553250918761c08efe88bb187427380ff08b94c961bf8394a647069c0f252e3834e15e497152a7834e4c0413c92a6840b01b40d682e304094a6e0bb811e9dff12041d0478d9dfe05943c65291834e4a423c6c78d212e3bfc94d878d07063bfc0ac903100de0ecc990c2030b224c5e304909ca5b315e4955529b89264a6a941c06b23811e3677f815f212e3bfc84381592062014410183c904523fc496c92a5250601dc382874d0f1a4c7484f869521454b660288203079208a496c907d262e499a98fc68f21454c762a89266a63716cc36485f6a63316d42735317805e080c11493158f161c0e3bb870300ed4c4e03891bea62346a4933530f8b664c3635985d884b30964382530b8e7e14b43a68784a4f301bc93c52b58b164ac61c1930aa1330e0c037849b0761080e95890990b16080c1da8383256a01941d7530b876a0eba95ad2b51dfd1e8e109804f0b061e8a984c15d20614ac684392b10406425c1dc907ca60f08c404152b1a5624262982c55d08d618c2974c17f02954b6e3d4870ea59b021c06252af807a020a945c18b02951ed602e92da8e931ed43a4830684074264101928b00d63ebc0328eff00de40c403890710092006c96683e50b16083c95787030eee1cf4955858302a24282956c5a90a994a2e101928b21314aae0d3820f25554a2e945806120624be4031806107e201e48389031059e4ba2945ceff210e4a2c94d806d20e2084c95653038ac64b1a980c57d084e0e7a97fc5410bf54bf62358ad2a5ef0b3c9594203a56a3bfc84c8203259f0e0c2c583e9075d1dce0d68772a5431e7c06447a3a136186433287a30e7d1bb633d82ea84074ad477f9099210e4bdc95085ab0b460fc484b907d040641c40748f6701c61bb47d74203835a080c17190a101d23d9c01a80e31f5e015c95192cf0ebd4a8684392b1212e4bfc83892fd2562425c10392a124a3017492852ffa12e08c497ec083007a4bee0b18ff0a5ef40c497b83f125f3057484b52f7a10e40c402d815d02aa425c7f88691007a428404182070462)) (q (ReplayFast.packedGroup 6 0x18c8e691e3253a014c30992a1216616043bf848505a61a543b190af0e124a7a94ec15d25394be608a8100a543184c858868f216549962a885a0a47300d4950426f8de205cc137926525f23ea47ce820d2472057417586911f614be699a8fad1f5216147ce8059040e1df439e874b07421204998526584de05cc97c902b02ba499483952f9811605cc37892f908464d3497d90990ece1cfc2c28057025e09c40f353538aba4c929a6d0990ec21c4c02b842304e20324043934581d23d6297cc17325f209ba98bc12d01894be699a902f212a1a649a64a67826604c4533426f811609bc95552dd82660e82137c6f102e6022c99b823704de03a496e8423211641bc7b292f90af2021c57e909d8262427296ed20915f14b66043935084df40bc211826e991f323c0998c2ea50b2bf40988a32a4732bf40998adc9fe709c40f14fb582aa05747f946f18de2022c7da933525b947fe0aa8f949f6b48e47d98065250a181c7da46f1a5b205cc04586f100c647348ff8231255e4d1434c931702aa3fba8ffc6f100c6473437ac6f501151e7e2c2827123fd1bc604592d9266e1bc490683b720da4b6499b86f1241a022c211820d0d3205cc81b8053212a16143be873d0e960e8c098879e8de34cdc0b9808b26aa4824378935700a603a49a9808708764d429abc5790b0a422a9aad06f078241d29a9cf6b07823d929a8c27124294b6696c808aa69f04c41d1534d82ba42229a5c613206909be8158055205e40d4108826ea6932f1409c8b94a68f147c9165345a05e0edc816534388ea4d0626e8418a67f1204647533d8902120c84952d9a40201948de92d920fe0f34852533b846216b299cc4250846423a99bc06523b94cd603291bca63f141c0c753098802023a97bcde31bca139a378d035078240ba194c6f10e7905ce045806102e6003c013803b007a0ca498f814b02fe4bdc984932f1f2a058c998cfb10d323eea997c42300ae4bec99584a50b1a080413680cd0e221c4c8d88761073e147c2c090831ede4cb6205922ca657015c2118f6120da4b9c04380c726531c4438991b10ec248b428f839ea6134bdc0b9800f00c2052c0bf814f263e0ca48de803d0076009c0458fad1eca41ec7f7808708160664236858d26120e443aa870b013a095c84693218ac616b2984c45f08ca134c844446d859a4c247d68f6508da41ba98fc061065246f404592010d32022c84a9317876e4212984c20d20dd11b6043805504e211b296ecfad076e3eaa194c08b25ba0ca4955842323c50ca697b806102e6003c0a5808b06522be40cb830318a94c0657f844115ed4bee02b90990ec21c4c13880cca5f3422c108906ea5ef01f40b952e79ec2102c83652dd80c2477237ac6f521160f3483d52d987ae0f2c84052d38aee0e7a959c05504e215e40f152858b220ec291ccfb307823eb23cfc05504e2078c3cf80cc84eb184c30590ac82e7022c0b9923904e93d9e7b39281a53241f291cc69900c24774906923908463eea91cd27d00c24774118920d07261a647dd80e90462081c91c517fa2fe0df291cd23924cb1a6483c52398b0a09c40f187390e26032404386991ee1483634c909484eb022c0b9806123ba020c074820704624994906827508463ec47d492511f721a347dd4275991e09d42598163192248e40cc9260a41b47749065265811648341df83931f623da4839842304e2021c2c29214a41b3eb48378f6500aa09c4043920d01ee49840a7817f059a11b6062879f03bd05ce030808300c24a0411b81ad08da018494091dd0652478c0b99265250a108c3478fba82e701848ee832923c603a40b984232557184c7d952a188164882940c32900c2477411b9281254249843d48191254f48648fb85e2a54348342118fb102c63e52940cc8f250249840cc8c9109664a7630990a4a50b0534617819705f23152906d08902c63fba3f3c2f917b511b607b92610f5206340a7816b0332064416d81f109a6178c238846d1f5e0b0c1888343068e464c2738025080610042a685df0add0ca619486f587820edc840432980c247748f1427587263ec4839826f8b0a09c40d4d20d1ecd05ce309838102563ecc8588f6b1fea015c2c0808700620e7c3b087670e260324063826f04ea05fc0a580f30dea06a40c2871f060e0ca40b9817d0fcd4a0630990a502c63fd293dc5a90d221a5c311854ca4af0da4173524b813e009291cc3931f2a3fac90dd0990b0a09c490652178b0e474a90ac0c90f3e078a906c7670e7e078a904c227041a41d2902c593040148069009089076e41fa900c3cb077e41ea8ffd2a103cd478e309908aa3a30b340a651cd8b320ec28dec58b076111768c9845ca143017c8ed509d80aa49ea319c1a50c653bfe2bc92848f6315f4953466980b619a23d5c1ad23a11ea6036909c8f47012c96c47a185a21e8a3c7c04f25551e1602e92dc8eff0e04940477d80ba4bda3bbc1a523fd1d96353921a837306940dc41bf834a06fa0dbc1a5036d06f60d281bc871f0dfc1c7439186fe0e421cbc37f072d079e0d381e683bf069c0ef43a187020e820f1c1a703c507860d381e0873b0e041ce43a387020e8a3a7c3d11dfd1c9e3a787268e9b1dfc3be46f58e9a1bd2382c74d0e091bc63bb86f08e971ddc3b2470d8eee1c32183c7b1060d1c263c787a08dd31eac38440098f52) (q (ReplayFast.packedGroup 6 0x423e158908ea15301bc8f25093880e42462b0922c9fdf162c7f7502f8afe00a4817508f8abe06f2841c56126593fe62be80291ff116f61ff85bca0e30a84174475ba64a1c163ad870500ed1e561da8794a0db01ac8f2502f84f240b603b923f03c540ae2be8ff9884248da7f7c3e105953fae03687569f7316641004fb780aa4b627d8c03304a648927d6c3f1007e08cc93e43a388fa0e8a7d5c059059e4c8a7cec493266d3e5601c83bb037a47b49334f6f85420da41744f6b8a5e476a7b1c03f01053d8629781d69eb302cc20f4f5380c6020a7a6c233007e018c3ab4de58b0e16b26a9c56703ad2fc601c85610f3a0abc37bc75b0dee06f23cec46526491e562b09225235e4c923abc58d0ace1ad63ac820103b21d740eb466380ca4b3a0e9c03f03a5187603291e48a530bac1678ae288db00e499281bd08be1e5210bc579042e078a0d4c58500ba09cc21081a8857b00dc97d418d8aa64c4491c417984fe164c8e5417384fe4812066c05b0c39032e31b854c818f032c0638f9d019a05747d840cd819605cc1f88178818f032c7b08fad1aa63544063806302e60ed40458bf1094a03a47dc8f4d0b0214a47d8847f031a163410087591f560b341b482db006a01fc2308fb702c63e5406682bd2055118630c928f0cca1c243ab418d819605e6955808a8197031c7b5823100c603a42c6820104da05cc1f483f1076a022c0bc842300ae032c0c684611ed2021c20580352539118603182310b1a080413680e908460634230815d1eb1118602b8423010e00d4064929f0e2612043b0839c831b015c816906d25de0e72065c17900ae022c21180c71ed608c403180e90b1a0804136817307e20ed425280cb1ed242a4043858125e5032e02b8423031a1184930817f01964cbc38980350ec24a8c7b7446188c2015c2118087006a0324838871308ca1d849518ff8831b015c7b19083010e4bc495140cd80c606b401e80f7031a49840b58191050e178c186832304960b0c0128385019911860b18f5282f3031c7b5823100c603a42c68759059a08040b983e90b3a0ed4045846d20f63d94043840b006a1ad47f5827d0de242342d985f70d8219d48498179205e4cf4331879d236211841c841798ac608c403180e91eca37946f1858d04021d641b482db064e3fbc0bc803d0bc61d741a385da8d6b0fa483d823100c603a47b280350116102c043859d08da1634100826d076a423c13e86f1211a16cc35a902f00a641c423190910d26425235ac5630462018c07483e91eca41ec6f28de30b3a11b42c682010eb20da41f883b50116129416d832700fe3fbc15e80f702f21a7c08f86b50eba176a7f7c03508163fbc23283910eaa425438586b5013a09442ed508f8116182c847502da0fe12048165071810e102c950506f86c20df27b5c08b02e60ed4063806320de42b4309908100ae108c13a85932166020407482011ed609b4043803508160324838922d0aba1a5485750ada0de015c0458423018e018c0b983b52526429404080e91ed6021c96690ad0b2608043ac826d01921c4c3b0839d2546120485882e320694b3602b908704ee4bc2949c6130115478e15082c0a36f165c100508b85523eba837c08b1ec2478a836d02d1ec6014c966502b84fa0c9a237c24d0a990336237845c8197033400280ca9fd746fc99c4fb38aee154c9494fa98a7217627b0c0c700c646fa236c46d21160fc4844446d87ce0fa485240c7818e022c0b9846d1f6214a61f892aa88db031c7d4808b02e611b47d683b50c263ecc7dd868d1f720834928446d87d24aaa063c173076a022c236842300ae41bc063907307e241d42bb8529073d031e045906f08da015c2118173076a031c8158481073a14a63af87610dd21c4c07485288e1f192c2394529a0da3d849738087006a027414780c8818f0ed403080e91ec2015c211906d25ce00d4995817f24c23fac23280c7072214a4387506f88da015c0b983b5011642643b3873f0b0a09c40f384230ec21c4c066812f08da015c0b983b5011642643b3873f0b0a09c421187610e260324043906f268904b609686eea0df4cc4066446d82e6022c236906f07d2184c83a46f18ab2021c01a8257013a46dc916446d811605cc03d86f123c641ec1f8908904e201540d383b501d211b40ae902e9f6b4b6c98b446d9eca102c01a808706fe11b47f7846507221d4496d80091f6a0312236d26101ee05fc236814e8de30ed41f480e900ca184c13880550de242047b58087006a102c064871123621ba4916809d0a3e0a5c9a8535582fe4d3628581a2a69711cc092533182fe47440f35329a5b60312910c40924414bee2328390a5d30db419352bfa3421a1290dc06124c148362c891c0a3ff016495f40c786fe021c20580c70ea20e42063d2db0012031c7dac0f325d12fc604081728ec7015490d46f1884a47042c890ac84df154c0f24173811605cc13780630de23e743b18083007a47fa3b1c23125551bc61378063239a1bc40b9808b0ec608c42c680830402009c01d803d04da4a7c5f884231fde055c906908897e3022c0b986f104de018c8e687630462020c013803b0b1a0804136929f007a2be47da8697058e2fc2950c0c920e20e425f8c30117e14a7e817902d1eb2108c02b808708164a7699480c89feb05547fa4763811605cc378826f2696) (ReplayFast.packedGroup 6 0x367c2078257136a50440e3941382122cbaa08caa9041e08a49ffce1d1d4a4ff62c682009027057c6c3480f89220ba204ac30f064209a40b6816f101e02540d5887f004a204c9fe82570c0a34ea9fec4e5083a0c840b483171a6e3ad49fe82831c3209cc45580970fa54ff611788798c123a82409c30f064209a4272841d101e0c5c43a88131a6e3ad471e840b1cf221e443393f981ce0a1a43cc27701ce35aa409c30f064209a4272816f02da025420e81ab004a06cc407831727f20a0c4094095901e0c3c190826902da0c5c0b7941327ea21d4a088287050606b4012887927ea05a43e68d371be638f404a840b27fe39e475080e527fa086c67e5411a7ea05b40b788672822204c75a8df304e600cc70c81ad004a14f49ff82011d42081c9fe481390ce05bc0b580db02da05bca0681ad10260092a08c86702de05ac69d827701b634429fad41127ea34daa09c4e50839504612982571be55036a06827704e23872a06c4e509b613846aa827323dd4aa60b7816b01b5223e70282711ab121fe0b6816f10fd203e954830f064209a4447816d02de203c12a82571a3a06ac012853503ae081ca06940f8c2234b2a06c257070634a46928d21281a01742c280e519a200bc1de9408a81b150c29e940b86420c5c911540982de05ac06d826d205921fe0eb81ab0a6a0092407c30f064209a444792a909ca1074407887510f3039c43d487582da05bc43a8879004921ee43d840d0812349243dcd2d081e38c2407c32102da0c5c0b7816b0502219c409802510f6203ca048874902705ac43f8879102650260618d59081e3442a03d4070412086c67254079bb6083c6705405a80a08741088ddaa80b37bc1048e14a5530c3c1908269111e05b40b79405004a38f4187832104d238640d58df3041234dc12988390a7e13949af841d0e5221d42ff840b1cf24aa472e91db23ce020411c52a982de05ac2c2805d25515016187832104d2223c70c8d3702de05ac1c18e3d1cba00d42c2805d280a37cc129856104124894a038728a80b38641c18e5d00ba161471e80350a6a05bc0b581d7040e5014750823319fa0ef403b86fd280f17fc954cff303c64aa46b55405840e38641c18e5d1c7a00d41dd8553280250148f591eca80b1cf495986131ad6039473c54018b3a08f2447c4e502da05bc0d68025070614d420e888f1a6e38f472e8035280237cc0eb8207045a08bc67e8ea107aa500e028929ea80338f401a85350b26094c43c840b1cf24ffc75093fd040e086c2d683ef19f94ff671e856104a600d41c18e5d107608c467e83bd27f94ffe1c18e5d1c7a0eec10e877710e620ec398808124fe33f40288076911f139420e93f904aa21e49ff93f709ca107412a887927fe0c3c2e1888f1a894ffe12a830f081e183c71c85c31c9a223e44786930d7d4ff60289330a7f314d49fc825710f2103c6ef81d7045e4fee3078e38a7f334740eb822f27ef183c699486782da05bc433886500494fd612a8d1c830704c40c14765868e1d929f9c56908e54fc6282867b028a12829f7c6ad0b72139a9f6c1af035a0a029f5c11d0c9611ea9f4c13d028600929f3c451098211d29e5c2bf27954f9612582868c9f0e1420b463f8c7e193c2a653e387fa0fd42c591c0a7c31c7428640b7816e05f29efc4dd09ae12829eed0f51e5e0ef488c53db879e0f347a253d9a1fa3c841ed9110a7af1b8432193d0a7ab07a414253d38b6a10129e8c34d0d754f3e0f48234a71b0c3418481eb27194f3603584a6a79715b40ed53c986e20a2633985030da10a16144831505094f1e0f482eaa78b0da40f493c384d60a0a9e0c56703b54efe1b1828283ff165c0ff53bd88b204029ddc34123654ee62f593b786be1b128bec5e922fa4e2a9dac56b03ad4ece2b581d4a76319d436853af8ada15ac35f53ad869a46ca9d5c6e12753191435d53a78ad24b1a9d2c5bf0d7d4e8e0fa92628ee30d4c36144898ee212229ccc0ab27314e861228371050d4e7e1af938aa73b0704160539b8bd61b129ccc0a100494e5e0e08234a72b190c9c9c34b0dc21aea3d9c7b30c294e462c981fea71f07d49c6c0d305014e2e2f486c48313030c0c4538984c64e1e2b581d8a70b0704161538380d200929b3c53326cd4e060598268a6ff475421652bf8b1e4afa3b5c76b08514df62f886c4a6f70c6c132537988a211ca9bbc31504c94dd632e86c2a6e703541435371a33e37929b7c58d03fd1dc63b887baa6db1654971536b84c64da612485d8a6cf15042ec536583d20a029b1c56703a94d8603791dca6bf15847d8535d84324d129adc56726b300fc0eb535784323ec299ac3e926694d1601c908f235e4a3a99ec0fb00494ce62c281e2a66348f47d8417980d205e2945c06725154cbe099907ca65b00b491e929ca65713fc368531780d6428a97fc46b26a51c0e381873c82e701a40b9521d8af2487297dc08703be4bbe06281350ddd4b9e37e85ff0f45096612c85a0a5b314ec97f402b80560f4c3ce52cf8e7a0ed4381446d8ac211b2955c22f03b1199e0208666a54301142b682bf03b14a7e2a9807724fe1e2c933529d8aaa3ec2247c029009601da246c48f091a139a948c40724591bde0208177254a178c22f82ad0dee4c92902c55323db4c94859c4f124591d5e1178756a16315fc94850af88fa4702856c57f0f1d)))) (q (q (ReplayFast.packedGroup 6 0x89c2b985a108d21e248d891e902ca334466c803526be4c949478ce108be341402282bf024d15ce2b885730aea3b240b28ec49d9305946804ec59a124c6c686461b8c363af4764931b1d99186e2b4861b1d824c3c768461b8ad2186c3438ec51c5251062d99240a87f39a473686871cc950f607783f2a87715d42d054398a721772a1bc16d02d6124c0a55435839a098aa19c22b00ed50c60b68169024150be1319412a85b0b44472455b8d2e156aa0ec4190bb9504e91485dca7ff0b4445a53f7876a16b296fc16d02de4b7a99dc4490b59428614180da9d6b11945834b698b1a4cea43cc5b324f616b22adc6990d7502561688aca800b0254187832104d213940028d37083a38f42ad8cfd007e4fd443c807f1cba2da46b580e51cf2102c1db8b5496d303bc72e8e79076e108c5ab4879800a02542ad8cfd10f201fc8514879800a3ad443c8005012a156c67e803f1be638f469b90a1004e4ad45b450a186420c5c1038209043a3864750858d04020fa4850828696d34d7c39891eb210626d60778e788ab7001404a8e3d004e34dc2ad8df3008a030243dc3df2145156e10d935f0e6249fc43d8ea10ab6397402883bd00ed21ee10d935f0e6249fc1ea848f00ee18246b5804f1d6a4aa413f8e188ab7086c9af873123d649fc95a848f210635ac7f78e788183057c6cd402b82c23a3a002c095061e0c8413480c1000a2da42ad807f09c200f423a84e5083a00ac12b887b081e2d944da8d932826428c6c549b582d2042c4da487b89c200f423a82571c6a03bc43d8b5509762d922adc30f064209a404a80050056156c2078ce88ab700140608095061e0c84134802b16d2503c9fb90a319da33d412b8027282650742ad872d0e164ffca0fc0870139504e27283b9083a2d529fbc3b5012a0014187832104d200aca0780e719aa1bc46744b69861e0c841348095018200145b493f7281f184467853f7800a0c3c1908269012a00ac12b84e502d24fdc207841d136a145c2778b66a7ef0c3c1908269012a03040028b6919d1156e2ad935696d300ac272841d16d203bc01e8d8704ae21ec6a24b6989ca107401e803f04ae103c6a28b690c22363a5b4c40f09ca1074187831d07da428c5aa8d8b0776365c34b82c916d135160b489b5007a00fc187831d0582504a015ccd1007e00f49fa860f1a6600ac3498d448057345468e8d25061e0c742708d3f059211e4a0f4005800a4fdc002802b1a52479ca07402b800a02543078d33044a00ac1e38d310d323512015c0270c1e34cc02880770dfe46c48f4802b1a3a156ca16402b804e01146928d150ab200ac97f8d310d2e34faa16d3f5244a3472a12c05102de05ac06d827f1a424fee10788138b0a5022002c0c1012a009c002881327f60144a12860f1ace4aa413f8e15041e1614a049427877a38e2a12c60f1c720ef437853fba7f6183c72c53fb8b22476c1da93fb01ce183c6b353fb8de24fea58ec3b507b64c5c72c4813800a18443078e74800b030404a80271026156c10d8b1d000a014499883bd28230f0c718400580ea009c00283b501e24c5ca1340058436156c7d8872d0e16095c998800510f6027258ec8130436156c7d8873124fe030404a802702de05ac8f38b1d2662123c028804f1aba50447044b1d861e2c7412b832104d2509c1de9424a857057c6c954259c8a0c3c35f81b309ca0c7416182b1284a10745975427a82a508e34c8e6ca82b39541e98e2c963b1a4c34b81651d39204e12b8095061e0c8413484e5163a5054a118045038e10745b49427081e204aa13c169136a2cbc0848d870b561a5c5aa83d31b252da6272841d061e05a427086bf08f2509c59789b516d22d94a14c62b021e368aa13c40f1c8a361c15994258b862cd2a11c07504691c16382922ca82b2c7412b8075061e0c841349415280e508c3498e00a847139418786bf1566170c20e8aa8a82b0254187832104d213940229363083a095c187831d044a508a58ec25701820254187832104d2139418e8225163a50540229363083a508e1628aa90d26103c726541582e635440439414963b03041178b1d282f05bc0b5941184fe036a58ec257012a009c6a88087163a012c1128027282201daa0ac22504ae009ca0a8b1d8dfe1ba404e840f1bbd1bc620786f081832c741128321062e03041438605282d50860718286a83f11ac15a8b30a82f038c6804b1d864202541878269282e181458e541d99d200fc6ef4b1d89ca34ec6808257083a2c74720541786420c5c0608287012a009ca0e94170ab6183c30286111d4a34ec7628e7d1fde39840289331078e1a64749541d86420c5c0608283061e09a4272841d0c0a34ec7208257081e2aa4117860f1d49506e0af8d8aa83305946c954178c0a37daa0ac02709ca136c270941100ee0144026816525ee36bc93c8deaa82305940ac8deb1b5e49e46ef83bd1bc54ffe0738cd481830254187832104d2504430280c0963b103c03e8aa881834fd42728d3b1bee030420e8e41081e2aa410e820927fd03062ad8d3b040e06ec39687310e1647ac0604a4381b647ba060cd3b004e13940b4816b083a39042078b1d136a290c91683970182340401e810b1b3d030627284db09c20ef41e783d5013a398473e8ea501823fbc8f75411812a0c3c190826909ca05a401f8045083a18147208d3b1a02) (q (ReplayFast.packedGroup 6 0xc3c18e935f0e5234343598e811a0a0b0c37582b10afa18cc676838907c22cb2740c6b31a0a18643468d088e0315849ab856104a600d439687310e1647aca0f922d19aa3fbc676855b077233d2093c0050b66049c74087009d6350541e383bd1c69156e187855a9d5300b40148d1c9d3317dc36b93b09d03158c2ed8587061e136c18b85f70dae1aec34486d090f7086c9af4701800a049c12c8d3319f238e401482250e0237bc9af85610e6249fc43d9331091e013c6b394171c2921ee1da83bd21463962380ccf9044a3a0438085710b22164c8648e1500ee1bf4a0487048e0315ac963822510f61c0402594171acd1c062b592c7080e16cc2ed82251c72136c18b80770dfe46c4916855d1d521acc6068d97057a3a2c2fb87010da1303602293ca90f73854224804f214601dc72c86fd01ce1614382c5ff0f1e359a093c00504b20c841878263181a049c69982251d021c14014887b0b1e4c6c758487b9d1615ac0d585b309b60c5c18e84e11d5a1d1472c83830b22428c2a685f70c461b4435984490bb11d1602892351fe11c1671c856b10f6396401487051d5a08942c0805102da05ac03b86fd24561dfc76694491b891c1643d8e5900a200a42d98701861e1a3c3458ea90d7615742ec8225080e1c12093cc0d04b20c3c19082631d02094409387010d224cea380d1e7000a16cc21885bf09b60c5ca1186d10d32161c6988e551d3200a40288581044a01dc37e87010bfe48ac96d87450efe493c2f281e3053a384430a822f02e61e446b2918b010e45dc06254238b0e17da093c58704b200142d98e8109b60c5c254933b288a13842548587061e0c8413180050ad606ac2d9831d0d2611cc311854d0bee004c3498587000a0c3c19082630ad616cc36b81270bb14cee2c38259000a16cc187832104c615ac740816f02da06ac270868d0d1211cc35d85d928460094093c127232a4cea093c16d02d2076409385ab123e249c45e94290fd9508e2c381ab00264b5a606c259000a0c3c19082631d0205bc0b681ab09c233a467c91e7284633d4a168025008a073466c847508ca517c67a8ced02d2136c2708d09093a11fc6068109143550b6a1191e70b0e50b4672822f0eb2516ca2fc68d1a19516e0b684db062e0c74270816b28b31274a2bc14b05d150b6a118cf519da136c270942d28ae342424e847f041a216aa2bccf519d2138434484731a0a08342318858a85b508c67a820724a23424a238d0ca847161c2b581ab0b660c5c18e84e107d61a442d687531a120b9c93d942d19c93a061da90a31d0233b46748cf9077233d4986c6991a193a0674083bd07a63964a118e549d0338b471c83c71c6a1a64726425984b23a0498683b5214651341ee83d507925172a26cced077633a2986ce8104b20ed49868cf10782516c676530d84b23a041da83db0792516c72851cfa39e0f541ed8e30a39f33c41e68ce89d030964a2683d51bd71824720457386420c5c0b7816b01b6473c16542598ae64c341148e8128ae00a412c8deb0cfa50ae2bb805100ee49fc3c58609289e39026f5c2590ae63a046f5832102d20c5c0b7816b07be476c2cc828301b6503428b8bb509de270a6f5c6091d2519f63048e6084b315cc7408deb28b25174986945700520014114867d285621ec12c85710b263824027940900ee4b9c6ae42598aa616cc2fd931b1cd215d412c8029091e01dc6ae804f04fe3822a15c573261a37aca2c816f02da06ac72a8383004a0114a15467d8b6615ac0d584db062e517c72a83830b2215348e085f70cfa1b42a2fc87b1cd9517671a887b1c59516698685731d02515c014822900a201dc93f878b28b238d493385511c8a1a547265459a61a15cc7409457045200a4a0154579a6234943048d3b005e21eca2b8d289bd73a0498685730c1237ac6988d1d1a7600b443d8d291a4a515e028822928ab01dc37f9451a36248126f5c6091d024c341148573005237aca2b857700a24cb403b927f0f16377ca27c5530b4137ae11484e509b613846f5887b1bee4cb402580e723dd37aea2a8dea9d033a043098d2c9d034c3411480291d02184c72894031c613a062729459083200142b5930d005208a42b9838328ba16cc2ec945f289e1bfc8d894510c2638c474392ff0d663a02a30c26d2551517e3098e70a8bb184c3048e7ca8b34c34114857328b2515c949929d0c125154398927f0c26513c73e545ba62e03c2a2cc029045205bc0b5857700a248dc996808b1ff2108c6fb8d512812036c13f8ddaa8af08a42ce84e509b6138497b932d0c12013c0258e611c12357411f8172a8ab08a49968609009e012c7498e11282e3592a29cd87286e054c6da545182da05bc0d58025008a363c91c8d86a89f00a42478077009e0134a1b8db1282e3532986d30d289b1824680544b81ce33c2966c087084e4b32986c227000a3434674857319ea334498785b302de05ac43d8ced0aee511c684930d289a036c66a805728955136a25805d00ae339413f8cd4a89705b40b5877f07423374a24c47d02954c3601a85530ebe1d2c8d891e90f1648b4a21931d080e3384682856b2619511e2c7931aa88b1b442fb5443843a4a72987c61319e115ce2b9816519d115ce2b980049da33b442c9858f1c493b4676085971c393b3602883a09d9305b40b48045024115ce2a9816d02d2) (ReplayFast.packedGroup 6 0x142b1838309ca05b4270816f1a7e16cc74581ab004a106467480450c3e17742058cd907ca070c67a84751d693a2e00281271a7e16cc023856309ca0c841878263283934fe15e80471a6333c45e4c60b1a01227615e820d19c90af61128047024e162c002856307061394190830f057a3484027889d083216bc69280770dfe1bf48d885ff216234ec2d9861f0bba17641f282631a6206ac947854d0c6e34fa560c077247e42c244ec2bd008e34b41e78d24857b049c95a82bc912f38341e78e04912739f41e78e408c3f00142b1832102da0c3c0b785b30bba16b413181c30356009215ec047024e162c002856307061394190830f063a138420c82bd0b6617742ec82630356153431b86230d1a1aea15ec029070605b40b7861f035600940228893009e01dc37f86fd236217fc8588e7d1c82367c20582bd256e3a4a449c61f02de05b41c181ab004a01146c1815302c236c493c8e108c3f00a430f8e0d1c0a376c9af8633a35e420a30fc029009e01dc37f86fd23d217fc8588df726be39022b9ce0d1c0a376c205825316a9049e02382591a6633e473a8e151c72013c107802908160f3c03b86ff0dfa46c42ff922d0a3e1e3c0f194611acd011e12c8127008e34cc7528cf90052224c30f86331c2a083c02790b10e6e1cf48f4927f00ee0ed42b98d67112e4b7c0228e3910f637ba319c38302da05bc0d68599004a011471c8def04364d7c398927f0c66225e958848e8c3f09640238cf911260c840938317112e15cc143889d1a66359c7528d971c722b0430f8e1495830dfc043804b0052069c81790b107a61cdc74586ef075a03d46e2489d840e083c7dc8e14912f365c1ef81611d15224e12c80471cb209640238cf9024e3a946998e39077a4b34319c0e71acd011e093800506420c3c18b8563008e098c3198cd11a0233a4449889d19da225c11782831a1a2b041dc869919e92b0696692a919a9225e680857d19d200d419083170b5a0ed41f592cd19ea335495482830eb20b3444b945f1a11225e2d683b508fe118468292a102c63362449cd0106420c5c2c6858b0b124b7c6728283008a09cc9868cd91a1233b467484db09c233d424e847508ca11fc5e44633861e0c840238263000a158c093831701ce0a1c44b863307d6224c3a985ad281a162c55d820f249d18ce44b80e70642049c18b82870b5e139426d84e1158215c42c6858b0b1250349278ec10daa083c3198ac9157e17a48f74ac1912e039c1908127062e0a1c0b7816d061e011c13185af035600142b1816909c222747608201281a48d401281cd008a11d4927820f009e266c55a807715821bf408785ff1b3e42b46a4524f9a42387470492cd1aa948d6a068841115e083c70e8e09084e3552760c12701ce225c1908317050e05bc0b6830f008e098c0d581c3045e0094a068d438b56229244ec1ab02da05bc1c183e11139225e0b7816d061e0c840238263035600142b183b5112e3ac41c1858b113b00940e185ac912f049c073830f0642011c1318005076a1d4ca068317050e158c18e88930b5a162496f869905ce07341be822515722ad41788ab691270c3c190804704c6049c0738753281a0c5c14381ab02da0c740b781c30382009444986990d220df4173889d05e2225a5c3c28325512c6e2b1830f0b5a14e434b86990d761762380cd251a5234c495c92a31a7e1a246a145af805200bc6924047824e0c8418b93f90e024aa409385af23ce2c6c112940d008d2c6e0b6830f09b60c5c18e84e102d616348e5837d0d1a1a64a2c40478b5e011c224844b23ce2e1c58d8eb1046a2aea5c3c16d02d213840b781ab16363ac445289c3176a2aec01281c7008a2e1c23a8109176212e46c94b1b861e0c5c34c837c8e03011c0b4816b0896068a023c0050bbe0c3c76086bb02de05b42b185dd0a861514012812706420c5c18e84e1008e3a040228701038e0a0c23c868d0dc6039c173940d16362e7c2788ba296370a6458d82f1163143260b28e349ae3399475e90871ae1011e187831d1d820b0c002816f02da158c2ee85430a8a009402385df02d213842ad847302453b0618b8ec1000a177c359830f02d205ac226837d034537f66a18e4910f637f2760c0050bbe1acc0b7816d0ac617742a18545004a009c29c81690b5a1a5c10386890c8a190c7608e810246011a760c5af024e039c8648ec11c3a35b42c18632a19338a42bf8d770c67012c3c7873d24fe479c75880768b5f049c002856319a218cc2ef85db0b5e14e40b7816d0a8a150c01290c90d2634328bbd21f013943266748d0106420c5c864923519aa0a1c13b9176a46b101c7f78ced0afa48d41178700a46b34142ae803506fe0c3c18e8ce10586069412982b126ae2cd439487310dd647ac3138396a2ef3414187831d040208bc67082c304a60ac458c50c999d234142ae8d0106420c3c18b831d09c2339414182732552335402a90c9008a336423c82c522ed43266728ce1280e3ec43c090b08c6733a46808321062e18cc74082831d0233941398d0d0d6606ac674830f09c2341435d8701219201140e38cd908f245de23582b3171543260b6816f004a219c14c86e311391c06187831d26c61c0443f4e81861e0c74117936310fe1914380c045058918ce6808ce10432158c6708701080e17742d7856104a60694357803506fe))) (q (ReplayFast.packedGroup 6 0x22b418b832105020e4c187886704c6011c272816d02de10642b98259076a00944559405170e094c6ef83cd1bdd2e1e03e8aa09157139426d84e1115647945e44573824e22b418b832105020e4c187886704c6011c272816d09b613840b7841904b200945c394050ae60fa45e4cbc91c1115cea0284e509b613848f285731793082497b4b8780fe01f455d48ad862e0c84140839310ce049c0238d291a42344468e820904e222b2496c6d70d7522b61c1816d02de22ac96f802523b6020441f48ab89ca106403f807d157e2aec2198abc8727219c0938047064205b418b816f1156204c14083931a42344468e8209084609c455f88ad10eb01f40124393862e0c84409828109ca22ac187886704c6049c0238bc908322e1c20588750726094c03f8b548727376c1c98d510b0a108c043827125e521d60b6816f004a21d44968253084635425e4c3b7170f377c6ac8e0504a6108c1388b1e94870edc71c491386420c5c5c348af84a6377a455c543061e0c844338263000a14d4a094867824e011c00284e5064205b418b816f035600fc20c92df004a0964409828110ce22ac961940c915722ac457840b08463562433cd211a2220ee2118271115d204e071804684b30e0c0238d291c5a102c07183831c120c8418b82811aba09c44554127808e05b40b781271ca20e0c12c861f835600fc01242599c1a34b40238321061e0c5c131808b04a6082407182811ac209c4550807d10cd049e7068047024e0834696804704b2001215ec16d02de20e441d802484b3161402e816f02d6036c6b080871fe64d4439b842723d239f42d985fb0b0e4b7c73a803f253a022a093c321062e024e0718280808f0c8418b816f02d6011c409861f008e024c67881271ca201442d78d2d044a09640458913057927fe1588aa2857b4cc42b08e3084b3011c12c8127057a024c6788e510b5e08942c688131cfa15f4028822f1c621d641de80770dfa48ac766847d13fe12946de80cd0d2239c24ffc16d062e0c740b594569027011c0498cf1044a27fc00285b304b2011c09382bd0b0e17ec0498cf11ca201442d78321062e290c14088131c19290e00285b304b2011c09382bd0b0e17ec13f80f093ff011c09380931ca233c4489c3bd1c6122761078585246d06ce71680510842108c7208d590b66161c2fd827f27f63812049c093036616bc21b889c87230e44694489d8366049c44e8d290786011c489857d1a7650940784913844a48da44ec259008e049c15e80930816101c00285630c16390472685b30b0e17dc36b85d88367024c668840b19d1024e0028259008e049c15e84e5012606cc67084191792161c0d58563113a16cc2fb85d9063a138421e8d0d0d664c6c36c8623127a153244ecced19d20edc645930d07e906ce18783210366098c0498cd104a6001412c8047024e0af44898ced1a0210849148b628c3f428407841078ac6041a049c12701260f0c1e78e2c820f16cc2ad85da8127049c0498d29044a041a1c8c4211a75041e02885af1a4a01dc37f91b1245a182c28f8d3b246e108ca128d10812709640238127057a00142728321061e00a404981b30436187c13184191c5a4c0c7fc8e408127011c12c8127057a00142728321061e136c270809304c64bdc1128ff913fd024e0498029008e001412c8127057a139420c8391113a081c1178e09009e01dc37f86fd0dd217fca0f90b1020d22760b7816d035605a41128aa9134621540128045039a362c0848ad08723014427280470832024c0148259024e0af4002822500ee3fe437f86e9283e0e44083c22f035605b40b781072606070c01285ab122d0e4627280470832049c57b83f5160a10f42688b08820f139419084db062e13840b7816b0506290a049c3910dfa17fc37f825304a200a4023800504b2049c15e8225113a041c7fc809313ff37dc489d2292605024e7fc83812362094401484e502d2136c270841926063904916851f0a46157491b8ebd084630348f78d9f281238741178092820f46c4129825109ca05a46f184191c5a4c0c1bf922d1cc2148c2ae90b11cca3824606822f1b16024e4d18093020d22760238259024e227415e439184a609440238259024e0af41c8889d80a2013c7048de3045e21fc022941a872300a41c842bd89ca05b40b4816f1a6633e473a8e5900520f0c1c08051057a22741298def035610641fb8e3913fe244c48b8093004a01146cb81070dfe0e461128076820f46c43778107072122766998cf91cea396415e83c309ca05b40b4816f113a37bc0d5841907ee27fc5aa8917004a01140e68d9702122fba44ec2bd00a20f0c014816f02d6086c7fc807726623a9437f851f0dd2507c6b3940901b609fc70a42bd881638e2093c259008e0af467c81271c7205bc0b68383035a00940138d331cea187c6f780450c67057c6cb461f879e18cc43d42bd824e011c0028321061e158c15e85b30c3e08bca17461f8ac60e0c2d9924109ca0c7427087730cde106431186370bb10af695a82bc8af715ec71a83cf1ce115ee1e983d91c6111860b4816b03450af615e91e507ca011c23081651ce1118615e91e507ca05943058e92857b47940938d0119d234341f28cf502de05b41c181ad004a009c2d5868d0d261dcc8df8d091a0a0b3423e857b08c1049e44e8047057a33c466881270b16) (q (ReplayFast.packedGroup 6 0xe04d8099000609dc680859304da21d467a8cd101ea08bc67c839919d2513440640f599a21394190830f063a098c6708253047e33a434b81071a0a0b0c67e841d0562103c597409b80063344190830f02d6026c1318ce104a6086451580c31555026e04c800304ee34041369391013633e41668593008e01b466e839919a2006c674944d0de233f42d9856b0bf2490436086170cfe19a4684409b808e01b4005801b06420c3c6a988a704d1000e6688ce9006a011c668887519ea02640368cdd074607ac19080bf062e0a1c3cf804903f20064005801b01361124001409b99d2145c22783b507d61bc467c8cfd0aa616cc07a87290ea2510c04d8ce108be15aca1885d903b2336431f92ff1a0903d6915877f1d89000e674804719a20e6443a8cf5013201b466e83a303d61e7c02480030702021c00584e5080e107407a88ad283e1c1c0048523034a48b44558ce0915b094459140f58ea21d54004870b034a027467082512769000e28b80870092002c00180f519b250c4238845f19d234142ae809b1f6a1d42455c753289a33e23cfc0bf01e10e8e05f80f1008e02640368cdd19a2021c024816b0746032438987610f3e34042be934f14a11e7e04c859325863344190830f04d233f412b8b1e874721d467a8047013201b466e8cd1084e34042c983a302aa33621d1c517001650c4238845f19d2341401a855d01361d5438592c319fa095c082c40f283d026e6749325072e0ed4203844e813321d467a83990702334404380bf008e0124005832102d20c5c0b58ce5050201cc0d3858504e203c428b83a3084e34042fe879f029a0b340f38737236222ac1cd809919b250c4238845f19d2341401a935281331ba401886ef020a026404d825104ae094c2038cfd19c215ac96348ab939613bc5e6479f82d605a428b81a309b60c5c24a86df0da10e8e13885850f3e03241668713029a1d841d14875808e22ac672806d19ba120425484db09c20e6424f8cd106420c3c0b5887504da09dc68088ad04d233f412b8a4701862db2456c5932585229e2d98317063a158c920866f05d121d602388ab19ca01b466e84a909b613841cc849f10ea07d4453848119a20c84187816b04d233f412b8b3f025e291a453c321017e0c5c143804703d601b46688049001622b44538b2384a64ed467048a799d20ee466e84810952136c2708399093e2d6c453930307f122b619080bf062e0a1c2d9804703f207ac0368cdd0902334402480190016006c187831d09c20944131856b2482076445385d90c7e188c98d86ba914f101c67480350772507c383870b24561d549a383a090eb011c0368cdd090212a426d84e10732127c43a8d01084e2f1243ac5930952136c2708399008e01b424f8cdd09022f1466888a710e922ae10680bf008e077418b8321050209c42c28cd1010e01247f993510e7a109c3a58d01114e4a8c68485fd0d923432453c4a907323344190830f09b613841e2839b19f2161c2fe92c304d233f412b8b23111f19cc24e487599d2203696186f119f90af601c856116c64d7a13ac51b0d75011e09380ef008d049e023800509ca049c20c82750b2621d415e8e75046222ac3ac42bd808e049c0d688751c6205b40b7859d114e0af401f8025070639441dd8227070605b40b4816b0f8e203442683f3111e2164260814b10b604c46de488f88be042c7648d8e857b21d413a88a7008e38c400285b309ca1064190830f09c2098c447808b043a0af4554803d00fe2a9c1c485dd155a15a423c48a7808e049c0d6800504ea16cc2728419064205b4187816f045a098c03e80250a6a177243ac047024e06b40b6816f114e22b41038231045a2f241c188749793184c71c8def1cb2102c01a82530ac248941db8b63a35e48b2457c3c1079a38b2456c613000a049c2728047035a106413a85930eb222ac0b988a7064205b4187816f1c72102c4568383004a00fc01e82631bde365c1298d44915b359c71c816d02de39641db8423126222b464548ab8b2616cc26d8317115d229e09382750b2600142d984e50832136c18b88a70eb222ac69988af8ac63a642ec48ab824e09d445381731a22011c0d6816d02de22ac01f8025070634a4211822710ad22ae0d68d25079a34440b6816f1a3a08744558025070634a421188569157347410e803d1a2a3474187831d05820abc03f8ace914f011c0938231115d0e463048d3a84eb13940238127035a106413a830f064208b4131800500fa2f2213ac8ab04ea39f43048e7484eb011c0938321062e09d401f92df114d09d60238127115609d427281ad08320014190830f04c62f241c8859900fe476a1c8c4e508320e445b18aab181a102c68e821d1a65303671c821d1bbd0e461c88c0d081601fc5aa83b7079a3962606ce2d084239025e4c16d02de009429a85430bb909d61288bc904ea223a5e4c03f10fd2e1e69982531bdd09d6457825304e922be3098d32915b01fc01248ab808e049c190831704621634453d4210401223e696886784a6022a409c8af1a49049e409812684b3139426d84e11a52094c97b41278642219c0938005062e0a044568259281a0e4c2b987cf28861cc48f59239111d1f3e6b382711c2915ce6ed82711aa10e4e2d992c084b322b418b832105020c3c433826302d2096443287cf012e48a44534259824e) (ReplayFast.packedGroup 6 0x266a645ce150c123872606cd6707aa35625e6c06b01e1266e023800b000a15ac0eb831700d60c840388281044605a45e6940d1336303427c8abc981b175c27d8ac6979b0c5c023806b064201c41408005179316cc5b6c5910bf5088e0028223040e2db45b1822500052d8e0218b6296db088c112821919c11bce37993048c3f187c73a4b638ad609840eb42238446018404c4b1f80f60262111cb1f040e088c5b680ef07e2020c02f806300ca0e8c0748b63041a383470283b7249d2db6074804700c62db40ae820d1b612db61068e1096c708347044b1f844e2c7c1068e14963f018c04c4a4381ba011a4dad34914a1187e5218e588447002c01d8046826b0c3c2ef85dd0ad21aea093c16d02de150c2a28024813303bc07481268057163c2fd4005800a39e409a802b1be6026467e83ef1d42087409a80051cf2026467e83e31cba0fbc7508e3d005637cc2b083b5262204d40028e79013233f41f68e8f1c7a00ac6f9856100720ed40b68169264a1e7422f8d9b043700f409040999c7a00ac6f98561026a0ed40028e790132397410d927f0f16187c1f58ea10446499a10dc0991cba014471e802b1be600e409a83b5043601da015c135000a39e458f803f008a33f46cd89b51cba0f7c01549b5963e00fc67e8135076a001473c89b51d1e0fac750857716da1bf49158ecd08fa2c7c0228d9b007e33f4005816d02d62d8a5b6c135000a39e44da8e8f07d63a8458f803f19fa014401383b528652d8e0a9814b1b9126d658f803f19fa01144da4b1f826a001473c8b1f1d420fbc1f5861f19f92c7e09a80051cf2138458f8cfd07da2d8c2398ec9000a39e409a8b1f19fa0fb47478b631c7a0f8c72e85770aa606ac1da816d061e0c740b78d9b006e1e742348751040e48ac0668dc900c2009429a82c503b12d8e09a80051cf22c7c67e83ed1d1e2d8c0b18d9a96c705b40b482bf023d2c7e0d58135000a39e40b6816f163e39741c183df004a3a3c0378b62963f08a409a80511c7a00bc1da9454963b014401780770dfe46c48f649b582c2366a30fc1651d1d04d671e861f026a018c67e82250c3e04d40318cfd005e01c472e8b1d0092002c190830f02d205bc03b86ff236247a44da851f0aee48b475084070ea637cc1329225017a4fd24dac61f026a01c472e8b1d00c633f4017804900ee1bf4915806d1b92001473c84e5019a3a3c28b844f01da107209acb1d0c3e012470c89b519fa00bc10781351cba161458f80051cf204ac0738072826b38644da8cfd041e00bc58e861f0092001473c806b00de35ac6e4827100ee1bf40768135010e34da58fcdc900ce35ac381878e963b26d467e83bd1cba026630f806f013126d600289b48c3f001473c841b81da011a060c16d02de06b40388024800b187c6f98e3d0862139420b841b1ad6001469b816902de2c7c67e83cf00962c7441d8251017a01040604b1f86420c3c0b4816f0076099405e4b1d8c3e087c6f9483b8ac200e491e92248c3f001469b816d02de06ac021861f1c322c7458f80251c7a0e0c72e805d0b0a20ec06e8cfd005e083ca04483b800a34dc0b7804302da2c7c0d580250706397430f8e1906420c5c6b5828110752c7e58f8bc91b912c7e58f8e5d163a187c70c812b08362db46b54bc9963e397458e861f1c32019c0308d6b19fa083c3b14b6d86420c5c05f842304e201cc140807b175d2c7e0378065163d2c7658e8b6d19f92c7658e806517992c760028d37008606ac0b6816f181a009230fcb1d179233f4031861f181b0e0c5e6ce3d076e39725e4cb1d16db0f3c71e4b1d963a018c0368b1f9b92056467e4b1d800a34dc02181ab086205b40b780250706397420d8d6b0846246c58e822d045e0fda58ec16f02da06ac0028d37008600941c18e5d1ad6108c42b80e9044a33f220dc00501be34da002cb1d19fa106c6b58091000a019c04c4b1d883635ac0488b1c8c3f05b40b7861e883702445b68cfd0836108c72e80650009106e5e48e19017e10c4272809108360c841878169062e09a41408271138e2eec04b8b1e97932db467e809100c600125b6c0bf0862024403a80f096c7056c6e44b3f84f215fc2129214826b069c96d85ff03c6077c0628527026a0022591c0d3008d2c7602f800495570f0c58e487f808a21fa523c595076122b673e90b11c1922ae09c865d1ba5229e1ea83dd1c6921e657c8abb018628ca43acd6707823572406c617084a108c730466980e23ee230bc4e509b613846b091ef0842357207ac5170345026e1e18ff8813305646e440038006335404c80e7281e33f204cc09b008e000c66a806b00d233940338321062e03d4680828304e6517c04c40f58136011c00180f519a9148e98d812881eb161c07a43a38ac6006400d831d09c2161c43c40f58b66034c2fd409b8006335467c86132895026666e8ce519da136c18b831d09c2342417784a7090a0b645cb4003808e000c676807100de0c5c05f832105023394138809919ba339418b831d05ca08341678ab68133011c0018ced00e20c5c05f8321050201bc26d84e10132162c07a8cfd01e20f843028d011a1a17f41d586c9013503d60018ced0132162c0238071062e02fc190828101ea0f849618d3081eb02640018ced008e01bc2c584db09c20eac686868d01371a642504099808e000c67680710479))))) (q (q (q (ReplayFast.packedGroup 6 0x276026802b1c720f3c0768e74809b088c0268e39005e085c70a82b51cb202742c2804f00ee096438286fc813b013410b8e15009e00ac03a8005026a02746f742b5809a085c70a804f005638e40178223000a05a40b782b5001601ac09a8d6700ee37bc37f86fd04c246c42ff80bd1fe619f62039346856b0e0c026802b02da05bc15a8def0c6706ac0218024856b00ac10b804d1c2a088c0278e39005e01dc37f91e92362158409a9325037a01040868d96842f013401582b50706085c06042b59c7200bc111800502d205bc72c8051056a37bc1308043017a101c20a80771cea1bfc8d8922d01be147c6b38573884648da15ac051026a085e0208632826b38e42b0802f044605a40b7807710761bfc12891b1252202f2026c02b00ea001415a8383009a009c017802d018219f2026c613056a00ac002804d026a085c395813507060e6406080411c62361c0b0945c842f01346f5413584460124038806b00ee38149738d58809b184c15a802b044600141908169062e05bc02681350016012403582810f4610545e480bd04a2098403b883b0ae6085a3d1c7a31c1904d60268613056a00ac00281350e572aac706804f0e552aae190831717920384140472b8af21caa3d1cd610e061e8a395c223000a0c8418b8bc928120a0209ac04d0c2600ac111872b281a04d40258077042f1bf42ff821719151cae05f81358c121caa026c02b056a0e0c06080430082166403885530c26088c002804d02be35fc6c78609082a367c2d994171a92012ca1d883b1b4e094498d81348e57139426d84e123de038473e404d80161e2c93f8077009a057c6bd9437283119f604e8dde856b00ac33e82b5004e00bc0168613000a05a40b7899b017a09846ef42b58c260ad411180050e56014403b86ff23622aac203881313352aae111805100ee1bfc8f491b1000a05a40b780bd04a209843bb92051bbd1cae111800502d205bc728841501c202f46ae825104c2012c6f180770e561dda422c04b01be357215ac0050b6602ac05680430082088c15a86ff00ee0144a0d42b5844600148f494511b0e377c2aa81bd0bba0ad42b48e448cfb211433e8223285528ae12880bc933710547184845805e37aa30dc26101790966027800b004e502204ec23d16c500ae023809d00d200ac6458223008e0274034802b1336334430d806704b2011c024822300ee1bf42ff821704e6011c03386e982b2373230dc047009234cc70a8ea500522b02015c09d01ce00142d98047013a019c034899b0446186c59186e91cb238546e2878500563ab2374c99b013a186c023804904461ba439e927f0b5e01da374c2231336027430d8b23000a16cc023806700d200ac3748e091b7249cc73446e9808e027403380690446184c7068dbd0f0a3a1230dcaab1cea0f247284259805228aa09bd2dd20f902764cd813704b2027472c448f89b60c5c18e84e10c461acc368409d9aba088c6948005181a123c37e85ff2566382437f86e90052021c2b580470032002c00d831d09c219f42d98593248217ec2fb81eb03b2075c128809d080e176458e8e6c84b3001409b856b1336011c024822304b20f242bb884500da28ac0148077246e1bfc37e927f23621ba4915878b170e186c3048d6c8c3701b46a685e50c352e1e023806d000a15ac00c800b00360c742708087084e186c6e685b30b2649042fd85f703d607640eb8251013a101c2ec8dd7163b18fc36486228c3701243bf861b03ba3b440028e411c924c6c726461b83ba15dc00d8553245a101c7688223000a499430d4a2b82b23462422c5af00ea011c039857707920124111816b00ee1bf42ff922b074211f44228a2b1aa90e466b9858f072235da422c3c9008e012411180770dfa49fc3c585ff0dfe46c418b832105022112515d1d120f9211611183c9000a136c18b92b3249e16cc2fe802b0da24c7471086b30bb2381420388138aa648b212cc0470092088c6998d6700522e1c03b86fd0bfe09646e2806d1c2a16143c742599ace34cc0238137133601d4095825900e50e462d986c90bf10966002800b170e4b3475285930b6601242b580190036096412881d703d617ea12cc0050b66021c0148223061e01dc37f86fd0dd248ac04e877f080e3ab429185d8826f266c023804904460c8418b816b24863aa466880770dfe1bf48f4922b04b20e041c8826d050207d403681eb102637bc6998d671b8a06949988253010e1bbc28f8a2b026e0e82409c381008e01241118ea900ee1bf496d922b0aee0e844098d511a3a36bc04380c5026e04e442280089027011c024855504464cb458e8d2484b3396412c87771bc50e46023881300ea08e40f9804904463aa44cd8cd100ee1bf49158cfd1a0a2a9499683909a0b4b0c0024cfd808e01241118ea91336334403b86ff23d237bc699935f1c7133465c38e59181b0f547164b878792509a552cd51210e37da550c427246d204e03a899b01e2490c1118aa5154209644098299077a2ae455d81a108922b142758abc954b490c149828f154a0684558816909de26624cdc075008e01c44cd8239062e01ac19082810092088c0028bc9170e38546ed8d21181a38125c3c04700922e1c7528df71a763904606c3d526592e1e7549243008e0124858873d24fe01dc60682791542204c1ea8b869337011c0388075047a) (ReplayFast.packedGroup 6 0x12c1da831d01da225c2bd889302a20bbc2b983cf1ab236d47248425009b0b645ca404b804e00140158223064205b418b816f0a4606cc025838301820f847f78281179250344508025009201bc076831706420a04a06889f11460c7403b86ff0dfa17fc96d804d216234846aa8db1056a0b945c9404d89ca136c2708d3b1c3a47bc97d8dcc8097001401580270a4606cc09b8563044638b402580470036006402480770dfe1bf48d885ff009a01a470490b11cc216cc2c385f70a9a17ec247826d0bb219f40f1404d89b604dc27284e1000a00ac01385231c5a012c69481b30446011c02480770dfe47a443d92f70dfa4b6c2ff837f06420c5c6ae866b010e398414390b104ee3824062822f00da20f40968db88097088c002816902de105407080bd1aba0984025804d1bc5148e2d78137000a00ac291861b0a92378c01382231c5a2114026461b826e16bc2918027000a088c0b4816f1c12013c30d82611c5a02f4017840700ee1bfc37e91b10bfe48b484d855d287d186e2d781371c12013c29180050056088c6f1802d00ee1bf42ff90b11cc216cc2c380df2815013601680770dfe46c40b4816f1076013484845af8a46037c1c18027018216bc027804b1aa916be18b8383004e0304190828102de05b430d80250356049c291802b0b16088c2fd85ae8c37148c01580050706009c0608223064205a418b816f009201bc03582810c2e50342d78261017a101c374802f00ee1bfc37e91b10bfe48b430d851f0d26078c71446e982b236d230dc02f245a147c2ae81e31c41185e2c592c28b5f16bc3058e31115a00bc38145af82d205bc6fb8e41005a20ec03b82510dfe02f48d890928a4704dc02385231ca201bc2b9c1591b79148e0238075179a011c09b802b000a04d43058e60826f04dc2d78137005a00bc6ef80050056009c09b802f044605a40b782610a9202f44cd8e050ec6037c6ac41b3805a00bc0b4816f0b5e377c20a861a826f01440138223000a05a40b781370366148c20a80e1017a094413080770dfa48ac552883b1ab2421c7204523836604dc0288399004e00ac11180050a46152406f80770dfa48ac55285730c2e20348438e7c8ae7014411180770dfe46c40b4816f246e1e8c2be8251017a101c8488e408a9308bc5b1452381be1c041cc92370c2e20343828e0c836704dc002802b0ac616cc0d985d90166176a0d9c02b0b0e00142d9813700a2009c2b1807504460c840b4831702de148c2a380770dfe46c42fd80df050249042a480bd1d02101c20a81b3212248b46a8878d0a3e15ca0d9c223000a158c2d985870a8e0e6471881b3123616ac42b4549800a04dc12882610bae03b41cc802b00ea15246a8878d0846246c4988e0107ea110428c89508a93014411180770dfe47a41cc8005244a20ec28f8e31036648da2a3c01b2499148e2c385b30a8e1524291448f8b660c3c2474137808e00140158027026e19ac03380690b0e16cc028822300ee1bf491585ff0bf617dc13693391b621dfc71286c91c5119ae2c385b306420c5c91180470032158c2c3801b0b66153418e84e10cd6188c31d86372556490c2ed466b8032158c2c3801b0b664b5a15ac08725dd04de09b8051044601dc37e85ff008e00ac15a866b00da1d142be86e88e8b014403b86fd2456139426d84e1246e0e843a291ef1b9a108c2408e7d07d63a4a3a2c421084e35846a683eb0902359215ac05100ee1bf491585ff008e01a403382b50e020e843a28421216238346d883eb090238423a2c05100ee1bf4915804700d21c041d080670bfe38749978dcc8e0315f42c28e1c826f014411180770dfa17fc023802b00ea001409a870101e201a403388ad205648ac2ff80511c3a37342c281368e0300140158047026a014411180770dfa17fc073866b00a201dc37e922b0ea62a9437f91e923620e648478d710d2e1a243808dfd26be1d1471a466b8732493ca069338856b227491b857d1c3904d600c801b0ac616cc2c3854d0bee136c18b831d09c219ac36886930c4501362038a2a804f002c02380410056088c002804d026a0ad43bb941b02be002c0238041004e367c6a4857d15411e8e37f86fd23d248ac1cf851f0afa48946fb477780161cae06f8046856b002c0238eb1042e10542ad80ab0bbd04d601582b50b1a002c0238013000a158c2d9813524810ad615a804d0016011c0088013000a00ac2b182230eee002c7028e09077a009c70e89130afa2a846aa42b5809a002c0158223000a077402782b51d621cac489940d0f461bf42ff90b103c6161473047a3804e01da3c7c4db062e1b64369472b8016011c00880130ac61dda15ac1dd009a002c023801100260014015856300ea088c15a82590e561dde2d985870a9a04d609a85b30022004c291c30f0bee123e291848e8e570774013800b12261c146ae8d61035235b2382c04f03ba01dc37e85ff245642c445690991cc109660058047008610541f58258856b002c023804300ea0ed410b841504b308d458d4217842e0ef41e78e50842f504471641358bb202e42ed404d82be00ac005804700820134a0c409d80164792026c00b256d00ae03a80050056013404e83c907b60f548e788a7133638b409a800b0082514a09ac383044600140b4816f018202f470280e104a209842bc8d591bbe1e3c01687810eed)) (q (ReplayFast.packedGroup 6 0xb0a670c16d0546463a66cc5a70c921a8266ac117016d334603682009917044408b8024989b0d1492e47ab86860c6c15b8262840b08143d5806904b1303629792ec82f305e43d5806d031d2f3618d830d064211ba5e1c31b061a0b0a5c3cc4d026229b25b4c2a50c451bce37986c2967f0b0c162804503ad2c8e2e28b66963f0a9431d9206963b13dc27d8a0e96370d0c08d817d04c20b1a564c673264d2b0615180249557192434e4aa58686463c8ce82a50a9921e643c8472954307ac06c828488df46742378326948701a43ac4a2d854a0c9a515c327233a09242a6499b839e099a489c01d029d22be1fe83f300ca4702046c08d049d22b628383730da922ae08d817c914f17d42a648a388a611ca450c2490b79227e267847a913b0d2405d8268912f17cc2de489386d60c9a43dc139030921e626e841690eb0d0c08d8845817605f2420c4cf023611ea41ec1c9047d20ee2a6880d03ee0b9a3c1c2a10ec5189e3138782901b19bc33c854c8f9f070411f417b877605ea3d8c3ef16d103062c280c08f47015459f479d8ac23e520c6c3c103191e361178fea81c30f44070477f87763eca30bc64b0c2d187e1ae939a842f085c30f4777842a48723b1c34327091d1601b879c8e0b01547f9470186b24dd21efc34707bd1bfe01c90908dd3017499c46c3806e4bfa33ec211256519ae02d877e8ccf08cc9ad463380e2473230dc11902f9185e150925c8b5f0d7c361457b83d2498a2b9c4ff06da1b42247c43d091d156e90581848a9346043624523862a0c2413244e582620612247c4b30a1911b61b4936487c3141c1b986d087bf191435c43a386360c2c0e0826481130a0c143808927050e461a1937b05850ad62eb91b284df19c496a425986e64c7a111c569288105ee2bb855324ce00bc3c48787236248ac9928151895e3b3209bc04102f64b2c3334107a36247a423640e1842a09ba06dc06123e1030606692991f5501360b6816f0c65012e2c885f680570b3c0f240278c861aea002c06701b5000e0028321062e009c015804d19ea012c66a810719e204dc0a88ced0b1633a41e580c119ca0a0413880e100062eba070c42525863402001c027009a012c66a80c119ca09c418b8321050205446768383005605b418e816f02d6000c07081ab004a01bc1d38cdd05ca26d2070c027005601340a88ced062e012c19080c10502335467282710006088c0b580e100de0e9c66e8a5102622f12070c31706420a0411a80e0800733546728271062e0c84140800319d233d4270804119b211d42328bc2818300ac013804d19ea041c6788137000600140a88ced19d20f2c1c18223018215240208ce117e233620a8c137009a009c0838cf1009633540158cf50006088c0028423077e1d8c672854919c233a467a8cf1077e0e6426d84e10ac200e41fa8bf119b21bdc66e849f267d04de0268027020e04d6678861319f1041e02681348097009c025804d809a017c521404d809a026403280ef005603d607a8e551ca20f2c71640f581ea38d41df8e3081eb0ee41db8e70809b00ac11180990642136c18b84e102d6019403d806300c201e4140849f15764a146d882711a9900ae026802b00ca026204ec0b30bb10136013802b009a0f9467c83df261d01360138003000a05a40b7809d19f20134670804304c202f408384151a610136013800301be009c002802b013a33e407a8cf124f23374001838306420c5c18e8cd5026e041c6808287084a09dc8f2815100e23424177804d19c904de93c8cdd00a6001467480390ac20e0c111825101564894060872919ca17fc7f990b10b06340468483a323f502760138003013a03b48e7409d804e000c0158005026e33e406f809d19aa000c0768cf107060c840b6831702de0304672828104e2228401283a31a0210945d74137804e000c076930e8057009c09b800301da04dc013930f005504de09b8098842f22bc72883bb1c6104de077802b026e184c7284137844600ac077831700c60c8402f828109b61394030800509c204dc6b08d551a9a0f040d48785072247ba09bc223026e00ac077831700c60c8402f828102d6085c1dd83c11c61085e03c8878805700ac0138cf901de00ac72c802719f2088c19083171cea0264031805f042e21d414087cf084601e455f4137963e04da10bc06300be38543b18d66836701743d8413780560fdc09ac02701eb03b4001404b81be000a015c02700560fc4986402b800a158c013802b0b1a16b4118930c805700142b1802b0b0e04d408385ad008e0984074823480570014111832109b60c5c18e84e10506012c00580490056017c030940d00f24c842c486d505ce129c07a402b804e088c002816902de000c6808ce5216233a40158737082a47a405e825104c23384096c0390ac24892025c223004e0014023804b00760964015404b800a011c2b180270446049c2ad85d9082a012a07ac16b145a2b2456188ab156d012e025804681c305b40b7883f10820092025c0e9005733b46788d0119d233941db81a8804f012c0138eb10096009c10b80e10055009e03a8027008e01ac078802b0096009c023806f01c203d41e990c881eb05646e040e1861e0c5c34c837d02d205ac07a402781be00141c18027018200ac19083170502185c02583b5005642a41c180270182503418b83210502) (q (ReplayFast.packedGroup 6 0x22ae1a288aaa5f3115497c535987aa43ca449c16b1125365e1128d96a6a71a541625347a68e43fc1de9124a6a306bc132534fa68e3c649a4c3bb1e494d1e1e483d521c94cfe27584e918c52ef627584e917794cee27684e912c54ce61a28c8b02f94cc62df8002a65f2d141c48b4a9f0b09541298f84a65b15942b382c2a64f13b42748c7aa63f12e42598c76a63713bc27584e914154c4627584e9126918fe1a3863f0d7d3c3e1138225041a3c3a987c3451a120b1416181ab19154bbe0d592ee815b02b401252f985464be2986c4ed09de26aa981c56b26b14bfe32982c2942313b427784eb14214bee23a82bf08e528ae1a18a2a943f13b427784e9143d4bce18486d490f730ac43d8c80a5df06b411a52e9a22e44f41e48f2c8cff0db433f923ca0eb1aa415092e89bef41d411582151bed41d683a820b043e37da83ad07504263c0a976c06700d2367a973c4ed09d62a3296fc4ed09d631a296ec34502d22b068ce8ac1064d4b5e10886e8996313b427584e919614b563a6850c92270054489502f8c7240ba714c3731c514b2e0cd89dea5830d6c272526ba7a24e9c9d64b87a76649ac20f4a9995322e1a95dc563234d4ae60f4826b08d9472e03691caa417482c60c420586e605a4354834d233a081295bc5d30c821ae2714c16b0d52467471448458692211230dc349016a186a95ac17d2542098a72cc3591cb14ace33d814aa5630d041b09204a5570d0401352a9808a098a94ec2a70af54a660d3930b03c11f9e17f87e68c431654310529186ae0d7c628433184860cc4183528584621a8a6ebc36903d20d7c2bd8dd705cd49fe8cf8734a4f32c8c65b85c716f92c8e2e18b22856b0d2c15a40b9838602e2937c34b0c6e1aea936c34b064d497613185b3249f15ac2ec524d8e12198205cc0b904c5490e1b386df06f948fe27d89a8a47b0aa4173523983d20da46ae523583d20da48d1445b88b6188a914c6ab05560c9a911c53f0a8a17da90ec5ab099e0ff290ac643232d482e1788c4e998306ac0d68236978f2f1c6608bd2a40b1b8c1be4bc78bd617a45e35203854e0ba28e6c381239947ee13791ed8ba2190435b4d3186da34c2065d1b30d76172c2e880caa3a3162c2a651cf8c861ada6a2c6d71a8905161b58144a39b017419486e8a37f16ac11e4eb586d207a475a87250f7616bc9db86570bca4f0a75ac35f1d6a061405f812b236f46dc236517f86c21b7c33a917ea36f0c6c2bd518d83d209ac9e3818b08d942662b59098a30b07d414050c9854e0c9a856c2452336099402190a18ace07627d7c6391f5d426601f81d8a127159c1334a438b1a290a323c6470d4921ee1ab887a8ce319c42d6509186b24e2a841c36306f940be323854c9ff320343478ff3870e11ca31ac04300820b02317c6350a4218ba1a9c3532715229e2f988a69fd7164c2fb4fb98aaa06f27dac00b02413ece1a38e110d7d3e5690c8e689da30b1402282c29d8b00f411a4ec186be061275ec3470ca21afa75ac35f030d3ab608e84749d53107426e847892fb25f42f489509d4b39a401f82c09d430ed437f4d3b9a7630a417d8af09d3308547894e93874a0fea54cc133025e2a62747c45108e905060a093a29d1715a42ed4e85822e3a060e882c69cf306bc0d682829ceb07d49d18067050939a61608e1903ad39968cf81d69a9335249094e5d8ad6176a72cc65d0d8d395615086490c7620ea6e6c6ad25751d2622884c108e50b5e29c85da848346046e68357231646040c382d7017e1d2412082869ca3050409d80249c9338f403682809c8b17a45b742d786b216bc16b8184945b1aac5164e418082010c1634e3d850e0a042c987589c730d1c71ac645125908160b493ad040a16cc1d74e2d8c8a1b5c9e84e29a366172c1024cd5868a3352712c45909cd31363288c4c9c43040c0b341ff86d607fa70ac64b1c2938761b693b09c330b042b682c491270a844494e1582363822708c2c30ad62cfa706c7bb0d8d3826261918c9c0b14140c74e018cea0ba20a2c505028a063a6fec68320e137de77c82211e1d37ce26f84748a0f141c8c94def80be018c14042058d4e0f841d785070b1e08126f5d37706f9378e29e85430bed35861a181cd1ac1377e00980230241375e32b812b24dd37362f293b69b93115c336863b16d136d61af926d276d33e6112822719f1369e1dd8f229abb0d7c6ae4d9f85420b926cdc1571dcd365e1138cfa9b1f01840a44d8b8636098a6c3ceb30456343a6bbc7250f7616ba6b9c35f0e0204e49364cc18bda33026b8c2b7064d35b6789821f20f135ae83181591e7d359e150867505cd3596030814e9ac300ec1314d5d848a0a048d180bf0bca46126acc1cf0721355603191b69aa3018c3ac4d4d847e08dc031925a8def00e437b4d49a3064eda552c3711549351633a83e09a7f0c0c43041ff8cf6051417441fd83fe0e540fe806d094534961508cfd0eba1aac6924d29820634a269dc30305f22b9269bd2470c6105e6283837302f134ce15180f7058134c634186d49a5b4e940014d29812205d2692c2a10eba0da4356883a9a43163c3424d1d8382099a68cc5f524052a962fa85f31549345632481c9058d08168c9812882f308140bc88ac9a2307a41734d0d89ba1072684c1b11581341618982c09a031ab4124832699fb0d0c0e78ce58c92) (ReplayFast.packedGroup 6 0x25c2b1868d0c3a04dc88983b9226d04de30e8105037e04dc04b85670a9e1a24346909516aa0ee401c913b211e18bc23187310b86506a5aad0f1077e03bc87e472d82ba412230ec589037e169c9714105837e1874082868d0d2244ba082c68d0d22159c2b18097037e44245aa872d0e16458c85583b7007209548a380eb01ca3e3c0828fda96ab1a3434886890ace158c09b910916aa429c8b08039211d2d568558255025906fe348868d037e44243468691037e3cfc34686910b4e025ca0b81bf826e025c2b185670a9e1a2434681bf02ca2d547a58f070c5f00e423182b10c5e423a5aac68d0d63059479043dfa48e06f20dfc1bf1e8e0f4c88941bf82ca17142e18f071e963c84231812d007246ba09bc0970b52159c2d385890d221a3409b8b5528260f4c1dc940b1e0e19ec1058d6d1e5601c43ac41378d1a1a44a0485670d1a04dc10c9084826f04dc6f585c50b86025c2d485670b4e153c34485890d221a341e583b928521ac433d8d5116ba06fc83c849900ca03ac7f790a307be3dc47dd903700b242dc01a82cf04f215fc1cb919903cd1ac61dc854f266a432c358913a9bd7025c2d485630ace1624346911321ba0ee40318759226e19ec99a4b23873631ca09bc303026e025c59185a90ac6159c2d386890d220a5c148822504322d445d4839104ce42b45f580b305e631a4615843f0cf6022c6f580eb1df63c0230ec5a70c39316603291e687bf421485c8463215504de2b186890d1a1ada04bcb230b52158c2b385a70d121a3462c8f0518ba2ba49d683df239e39e435c91ed13de2f7c62b8b4518a6043c0da80970b8e3fdc09b8f6c9e0b31642d485630b4e1a24348868d22e62c048e78e7923da2bec5538f0515ed45ce34686910d12169c2b18c590b520bf48b983df06062c028b9cbf7239e39e48f68bf3165a2fbc782c5c71e09316634686910d12169c2b385630b522c8c62c917328220a4c14c829b15762a9c1a490aca8230a6c27d89a0a2e72f7ca08867518be31548cf85e9216e0ac48b9541195d22f7c1798c1e98b3504462c8c1f05f62ba262ccae90cf60a8462c8cfd05862d146f585c522c644dc86e8481094a419aa08c29905360e4455354098ace5042986d4171e7d432e2b390ab210a42541e993351e0d37ae184830b093218cc1724b238ac6159c344868d261a2c8c6f54efda1960ee48614deb9bd65024a06829706022cd277dcefb07723bf25aacb551e41502ea05820b1e0d502e6b68f210c660ee4795517189ba11ca870c4731e23135428e4f05a81645c25accb591e0a082c7884b59843e084c83b4b23a61a158c2b3868d16462d64a0e8f4701de03a420f41bf8072082c0df90e10e62118ca0dd1eb072d2d66346869116461a242d385670ac62d64a0d41bf837e082c15890e096bb425410590ca96b31714a0c9297284a2d7425984b916b64de45ac5425897a12ec25a8b7326f22dda358c03908c60ac43584b55843e4212591d41b0ac6159c2d3868d284a06842e285c3164637ac25e8b54964737ac5915429811643f48ac94290072118c358c6b1072d50a604582b122b1509698685630ace1a34a12542780c6080286ed0b504164372a12c2192169507610f90b4a8374c342b386910d1a5042a09d0ab043e3cfaa08c21921554c362d485630ace169c34486910d1a4c34a08929728253ed600b8fb49bd70cf46f5541582ca3c841dc815d1e56126477b54138d1a1a4434485a70ace158c2d4930d2822153ca0a94130b8a506c25c94130b8a506ca0c8aa7155a12c49bc8aaea8372ac4a0cc0b304cd5056203910922ce505422f91090c5611ac8558407007206f439891eb0dfe408ca0b8f3f007a020c00b819b0241505e1de8159225e12648315415a156459c01c908f235f46bc1cb5411834250442e191630b86504e8b890b522264d141dc913709320574833541195ee2c2425e91632156459c2e282b115520e44568540ba2c6118c889530d8d12158c34685a90ace169c348930d034250245808b13097a50245858b01089e502aa07c5c71565502e21f808b227e450c87985c705620e24096862fa48e18ba986c5a90d12158c34694090d22502c589940f162211ec23984dd083a05dc986540fa81213a4589540d86764d941be540b8ac61a34348929788964a5c28e5095a12a0ee4842540986821ae2a02c6e127a14c669f985d90d5a4c629bac6e3277547ee322937487c31b5c8e783e10b9647ea955c6e325554fee1b886cea7f3162c1d553f58f4e14329bec5a307e516f62e585bc8c9b174432686bea56f030c9bf48418c96210273cc34b256d225e1268896963b13b458e461786ba4df222dc3450c2d0c86155845a861f0c8400185bf061e09a2044ce79011114a60958528a4f7169493d53eb897a12e462b522982da48a26acc5651ab14f2e2499382a67b192c7f993eb0e1e4cf423d53c3896612f425c8c96a5d34d1c974856f9e320f3479b41d183a215ba781c227044a086478153b58f4e4eda9d8c30905d112ae9d389230956247a9d3c4b1096e25629d2c9e91ae626429cdc4ef09d6268a9c8c35109c94e160369260a70701bc1d8537b8b3215329bbc4eb09d22c1a9a4d3471e324d2479b5375868e1afa9b2c31306120b0a07dc0fb02414d460d59350a6bf13b42758b0a940f13b42778a06a6b7003c15181151cd1)))) (q (q (ReplayFast.packedGroup 6 0x430c8424001840e062c2ff86ab0d520004042867d26460b3406280cf0b2a126e24d8684819f48ac10385ff21624c8c166867d09c61aac26c86a909be033c342858f01c647ba067c47d0742038c6af40c5840e062c2ff909b01c635d2042c001045a062c9158319063e021470583a108fa033c04982e70189024e356832306321aa42c780930c01033e7b68f9c818b08b406d8d851c16081c0c58fcd0f1246c49158e272546384c0a680811c0e154c01b932508be06642694085845a0004103818b1f9a1e248d892db007e0c6418f81ab185e0b9c86180851b0a381c23487851c2502162c88e1f0706018406d91c927d205fc04280cf1aae09dc06250c3863e0c641168c2f05ce0e0c01f86ad0d56137c0d5854d1c0e15b40e48e230d86361406d80f709264d2a617c3830d5a138c19284d903561ed424c86211c260f8c2b5856d1c0e383c70d838f1c4500060008c2f01021262617c18b0bfe430c0718c2ea18708b470580571f3b038c6ab4001845a062c2ff800101c630bc70580571aad30be33e805d1abd000607180008aaf020498b4001800208b40c585ff0aae19f41688d748aaf184c0778e0e80030c7c18c822d05ce00040c585ff0d5a0c8c3548557050230bc7ce867d04e62ec46b74f9d8d5a1aa46ab82771762387a2abc383063e0c6411682e7040e062c7e68789236217fc35683230d5606ac2ab81e1185e0a0c2c893170a9a0f8c703856b1c1e488470d4c2f81022e4a5d8c5910c01155e18f8319045a0b9c3548bb101024c5c61b85571c3d2ec6040822d04e60c7c18c82e7017e0e643548c37185e185c3dc86fb0c2610ba3c2c3e71f39155e2f88c2e83171e1c3a8822d0466081c18c831f1f9a385c5d88e5b00ba155c32b878505a2426c1738dc71ece1cf43a581bf08fa05340c58d6908463fe60778e768aaf08cc11682070f0e3f3470b87511762396c2c2805d03563abc2ab81e30e7a1d2c0df847d2196163c71d90c31ff1432e70b8ea7036606a46b480e51ced3fe635686ab0d521a142a690af1d1a3acc3438ff91d56118c040891ea18708cc103822d0f0e3f3471d8e170ea22ec472d858500ba155c0f1873d0e9606fc23e8eaf007e1aac18c86a9063e137c297856d03921a1475582e50d86366407b812508e642be3478eb28aaf08cc757822d1c2e1ab4354826d04e63a9c2c78600871f155c2318409071d2ec6119822d1c2e1ab419184e3064a136418c84df03560e0c71d90af1d5e18843da854f0ad615b474684731d463aac231928f071e00d42048d351cee03741f182811ad209c45d850af846608b471d837f0706385c10386ad0d560c64354831f0356195c2c182d105ce430c2a6854f0ad615b47518eab0c32432c75390af21b309b430050af9c2e0b442c18065040e078439d8709215e1992865c2730b624a62861ce1705a20c8c18c859105063a9c1398b93074a0f9c5cb8e8d0906058c6e380db1b313f367e6909587061ab435581ab212a15342b88591289e42e63048e42a157182475b50958ad615b481b85790c1e386a81bc60f24ca3ae27e6cfcd210a40dc93290951c5e399c3bb8e570d2a39ba84ad2651dfa391c35686a90bee393c2c786951c96494471b50858aee15e470550379c163bf47034fcd9f9a40a63048e629f9b15dc3048e1f24ca3afc7e68e429fdf184c73f4fcd8eee3a5434a8ec69edb48ac2ff867d1c3e421c7054f699cb638ec1de8cfa9e97154c2a88e469e0f161410487050f0204b2782c2551ed13bf62a983bb24cd3836231855d0c6137ae23f85810cc91bce15986f29adb4d0423c435d86ba48442f887251c192a963548aa4812f025c2c485ac98b30d1c9d540c1841603025aac343231e34042fd472d80c24aba292c6910d1a0ed45aa85250e5a08c486c8efd0932057481f472d876a1a443469415261a4422386cdeb1eda3caa292c68d0d221a245aa870d0e5a149438690fd076a03bca0a45258d1a1a443448b550e1a1cb410383b507a60ee462c8499026e3cac89d82330aba118c6b680390562423c394872f0bfe1e5c31885250e0a03947e64c598d1a1a443448b550e1a1cb41da8c591e0a08cca0a4c598d1a1a443448b550e1a1cb41dc83d32276456462c8f4a9e0b1a34348868916aa1c3439683b91e0a05748284f058d1a1a443448b550e1a1cb4231855d07a6081c78280390562423c0ae87290e5e416c2ff87971fde18c47d385250e093c1634683b50b124b8c783472d876a44248b39147261a081c11990ab0072423c39485ff0e5a126489785850e0a03947ed472da11e1ca42ff90630efa0b3c02c912f03be3fbc13890288e1b081c1da84311e0a04dc119823109321c34396910922ce42ac8318039059e016484787290bfe42c40ef916504e24c5c7ed472d87961cb2386d0c30796436228fc03304a6507c39c870d0a3e1cc49ab50299fb605747d347398e0a507c38587389fef3fdc79f81631dcd3fde0b2815f204504de09b912321e20f2c8974fbb855e0ac48144f6da1e20f4c8974f059e0a3c8479f83cb1e693c1678283d907a643f2782d109079e451a77dc15d1ded37ae6f58f3f077a44226f5c3b9078e3c8209bc13722120edc8a3413787320efc09b4d6da12a42aa5aec0b1083d2d56082858927ed18be0ae905a8c3b013c1078076837f16149244137a1fa0ee48914105820a) (q (ReplayFast.packedGroup 6 0x69c30c82d90a5a1cfc0f347338002020a0e5c0010e06072c67d83b500ca3d8a381c1ab0ace43720e5c3d3079e39dc0e58e8c892309cc55b41cb875a2ec203bc6ab0d521654248400180ee0004381822f1cb61ab435486091fd6398a000c1ab0e06459c2b585990d5a1aa48b98703045e000439981ab22ce15ac2b68599039607245d8879b1cee183c73d46c3a3521b0a3cdc4df0f3611cc86151738c1e18242fb8eb6a187497c86151678d5a1aac1c1937a8e67184430980770e0608bc3558e5b1d46182c1c1856b28823a9a000c0770e0608bc00086ad0d5606ac67d8cef070616642a6856b0c1e33fa03bc00100ee1c0c1178cfb0d5a1aa43048feb1a0501de1cc8703045e00043998f690e0608bc3998051073238ec01780770dfa48ac8b08ea70afa421c1cf8d690842039c73b50afa15e3aba03bc703045e01da8b0c6ad0d523faa399c3c9040e1ccc01794029ff3117c7fc4db79dfa1ea68d48ff88e671ea4723816502be056471b8d891b6e11c43994d5b8d561aa42cb82e30d091ea61e4857700a21c0c103916124ca1e1c9158ecd073e11f435686a902be05646c48db70f5201b407b9261029e4a2c8c681f11ab618042138e42a2c3081c1e48051005e4c5498e5159879215dc8d8878924c944ee1dd86c29ff3154c1ea92c49a871ab419183190d52164498b82810c01248e0738d688e070004381823c80ef00041038f6900ed23960b28e8c8e07169438148a58a3639ca381c1ab0ace43746a180010d5a1aac2a688a51c5e00bc38180850d3239ba381c2070e061a3473747039c16013c73587032591229626c83190d520c7c26f8ff9077a44ec17388a50b5624ac47282d10cba38ac4918699093922967138323063216ac81482831d8609cc452513b9ff20ef426f868d0d121a442d58473123e3a7c2318ece9ff33fe4725868d1c9d3fe6703820725921cf43a58ff11c6e1a647274d439ff200040d58cfb0ace169486e86ad0d56350c2a64f6d9a161a346874d4399ce1ab4354913b1a863db289dc0850d32343a86ec6ad0d560e0c8e850cb82ca3a5a861c16502be3652842c58b04792ee62f48bb8a0531aa46f14d4386460c642f282730506350a7fcc00128013f36207922c9edb17dc6814bb182b2371a248c4910d0919ae1e4841587aa38ba1cbce6f0653393c1de8d0e8317197471382cf1ba902160428cf71cae0ef471b4085810a33ac1e38e2e810b0ee41e98cee800308b400083b5010a19ac194936d03150e3e5d88e37079a39ca0c5c18b063e0c6417286ab09b21aa426f849f0d0a163c81483c50f09062e3da838f0776062a194c66b010a00041da822d0d5a136435384df06524214253849b0aae3db47e68e0b1b7638bc8ff85530e6e46c43078e6f1cbe14542b585d9082a101c6958035072e117c2694fcd876a0eec6db8e0723fe0b3c24285170e76055426987091b12199423886191c8d3db673583bb1c952ec61e883d71c650ca63358085000208b410380ef00ca0e0c01f86ad0646138c18c86a9035603a40718281011e0094079832917623db2194c37f079a36fc7078d2f1ac601648ff81a7006a021c1944f6d9c0e349c7198d5b1c86021c3d1466b80020ed43358f6d1f3b124c9b04f6d80020ed433584990706021411986ad0d5606ac350856d0a9a1644617d0b907a21e163048e948cfb182473f466b810a00042bfc0ef0aaf155c1e083cd1c5d155e72983bb1c65126e24d83bb078a38da24dce5707a238ba1c7c68f1cdd062e3478e4e810b000411980851cb638ec1db8ff8810b08cc1168e1700020ed4042818b04e609c475393171ad1062e0718e171b8e0b3c18f831905ca0c8c14081df01de062a0efc6ad0d522ec2042c233045a385c00083b50d5a0c8c18c86a9063e126475782e705a20214071828101de2ec40c5ce771ad23a9c062c42517290216119822d1c2e09cc1388ea70aae35a2000c233000203140428e5a818b00041198207031617fc1168e1724561aa402e85850dd241f40df90b10e0a09b416680c508fa4a547534085800208cc103818b0bfe08b470b80851b8e1aac354838f1ad209c402a870503be426c2b882cd09363aba1c7c233045a00041c18207031617fc70b86ad09c60c9426c81ab0aae3a9c2bf827303c20e3c16886211d5d0e3e753856b019f181475140858d5a1aa402c8fab059e42c42b881df21b23a9a000c18b245617fc116820706320c7c7e687892362000417280850af219f40678fab0d56136435484df1a9e370c02f866b1baa0e3c6dd849f00ba1a14858858f1b9d0e3e35684e3064a13640d583830b2a18842b5856d1b6e372c6e8838f1b7e0f8c165466b9b86136426f865705a2494425081e11b7609cc9068dce819f19f42bc80cf1a9e19ac6ea82d120fa07846dd827307ce4c5c6e7466b8d521ed46dd805d0dd206fc858826d08fa4a546e740cf8af23eaa042c22d063e0c6400082e5031648ac35586a91b6602148428e0b00b619ac1d0839f1c4e11f4342858f1eda387c6ab842101ca383a042c001045a36cc18f831905ca062c9688323019e16542c88e270506387c169808507ce2e4c13b8f9c819f1e1403283830d5a1aac0d5854d0ada388c0678e2705a61864332847d09060ec41f38e128f0b15d471380cf8f6a02160ae8e128003081c1168fcd0f1246c400085710af2) (ReplayFast.packedGroup 6 0x118c1f64515882e38ec0f380cf09520e640628001254237cc6cc846507db2bec07783f883cf105c0778d9683cb08a467f40cf818a033c0f385e707da38dc1138e9b0aa215dc93287890f0e46c42ff922b227625346ca8cf703ca384c2cb86ad0d5217dc3c241e580ba47fc0f281bf1b860b3423e80da87db179c0f380c50a2a0fb431387391a1e15442bb92650f1246c431447398c4e14541f684171b0d18a64a68e4e8c4f14541f681e70bce154406780c50d1e392c3148d0b1dfa1e248d8894c8a2b179c06780c500021a9c313851512c61a3c314c22b042a342c39c8e268c4f179c20b8627042a361c39c8e2a8c4f179c0f38e4f0aa215dc06285a10f1246c44a680ef1a1d179e0678417215e3a320f3c0cf082e079c7468eab0d163aba0f3c5e70aa6079a2f3c0cf018a000431487890f0e46c42ff87451246391c113894d1a0e189c6e8877d0bce388a4a6c02f21664b12491c0cf0d2a1a2c76947459d363a5c3438e9e8c5315dc31447398002179a314c0c5044e16822f7cb0115f618ac56740cf818a1ab435480cf0bde25343148e371c861a547a58feb124518a64a687450bde033c20b80c5000203bc31487390a2a1a9c6cb896396021bce2768afe8c53154c06286a70d523a5468185150d2a08ac31486e71d7e387c37991591ff125363a280cf0cae105c1cc80c50002136418c831f09be3a34753894d0c4e371c25382e91861253632b8319063e33ec8b08e170f7b0b9c10992268e8b17bc0678657082e000418c86a70d520c7c3a285150d2a0fb437384cf06ee1ef47538eab19f6458470b82e704262514168873b15ce2b843a3862b06091ef63a285ef099e1aa435385150dce0fb434a80cf0d5a1ef43798feb1c851bce35686a91fd6031475f8d030c321bcc6d0804502b2373c0cd92188f7b17bc3a286951e9613241f680cf018a1ef44a686291c3d253635485fc924718a470347bd863e0c6432b82e7064618a467381591b664a341404745819e105c7468e371d2a1ce62a980c50d5a1aa43148feb1c2518a602e8efe8c4f00fc1f6927c8bdf033c20b8eb31d8e393c2f7860f1d7517be2a980c500021ab435386a916c615ac2ec8e5d1a8e101c1288035245a1d443aa85ff0e16507c6bc81730bfa38ac13692d6819f182406745e7807e0fb47a940cf882e033c062800116c634d49668922882f000435686ab0356159c20b80510bde0fac22483970b4615342a3801f0026428499e86270bce3a5c3498e9e8bcf1aa435685f71d2a06ac35585e70a99189e0d586ab0d5a159c2a6801f0a8e000400990a1267a1aa42fb80510e8a25344b185e78afa0e0406286a70e7217a42f3839f12aa25243de875f0c52189a4b1c6a71c863adc23189350b86258a4a6c94d0d1a1a24767494d9d961a4c76947458732136435484df0cae11fc24e874512e617a44a6494584264b223a2c0c50002390c74a8eb71d8600bc2ac8ff10ebe46c494787450f373afc9508da08e73000435386a9128a26044b385c31c7e3a4423284631b3a4a8475c466b960617ac55d45ef81ce17ba32cc5ed0bd632522f7c0ed0002159c6f2831906460a1c06285ef1a7a344c13b8427175d17be00085671bca0c641918287082e0314271831109b2137c32c82691aa6002c9fe85ef23de390c3788eb68cb300a400085671bca0c641918287018a1ab427184d90d4e137c1cb85ad1cba1d4c203857104a217bc70f91ef041e1ce22f7d2cd1aae083c1398aba882f03bc20b42d986460c4416c4417882e3db46838ceb0ace0e6406286ad0d56136426f81ab0cae343c34c847319ee1274231847f192e25642bcc5a30a99105e00092a10d2e336c0b18cf6872f1ab435385d885df000427181cb88322d8c20b40c5818a072c04282ef0d320e5a177c2ef018a072c7b444158cd61054677452da46633cc1e48e5285df031417783c9082b0eec67542ef8396031420a8cee85b303ac13440c58a5a017c0e580ef00c2018c00d86ad06461aac18c831f03560a0414585570af2394c6af8e0b1b76396c13885670d2215341778e6b0b0e0b640628e628af314b40e580ef0aae0184031805f0036000435686ab035615e42b3854d06320c8c14086a90bfa17bc32c8dbf0c16373a32cc31906460a0435485fd0cb2383c3058e1e8cb3136435485fd0632063c32c8d630c1635ba32cc6a90bfa136418c831f09be09c432c8ea71cfe162421182ef094e26d232cc271084e083455f45ef878219f22d8ce5b0af338ec1db8e768a5b0ed42bc41a7834e4732145c28b0a5a395c1db8e728a5b0f2c1dc8e52851738bc71983bf1c6d072e0e587031c76072c1da828b1c0e01c485190b8851707746a190b883cf38dc7a586951c9d072e1c186ad0646138c355832509b20c64354831f03560dfc0e5855307aa14b48b386210a9a15c42c885b1009201bc03580650752337c177828b19ae339c6858d0305b209e40d38b97172a2e6c0f385ef0cb24c2a2d8c1cb07aa06ac2969167076a0f441e6857919ce1aac35683830a9a164426c84e3064a18846858cf319ee000418c831f075a337c17782d90923340c673832306320a0c10884908af300047b1452d83960f441ea83b50ada15ac297855306fe0c6418f82cb1ed60124037807100ca337c6738cf719fe341c66b85791a86340c2d882790a5a342c17280768a5b))) (q (ReplayFast.packedGroup 6 0x3a8a0dfc0cf05de079c04d802b00020c8c18886a9071606fc0488269071a00fc732438d8c1a07921c5c6ad06460c6435485f70bfa164c14041bf805600040b981bf071608a406e8ce68717084401541bf8422348a0d4c5930c01026e30580cf05de079c3088eb6806f015c21192d28057033c01582ef0d5a1a9c01b924f1c7d00de067802b1c6600dc3068e3a806f159c067802b1c661ab435581ab0c06390c2c390290a9900ae06782ef018a000435686ab0356026c01b8567005610242a88af6805700dc2b3809b0056033c17780c5000206ac0d4869702c639ca0d4c1030d5a1aac35384df08f23a0c28a846b0aa2170c5884037813600ac08180cf05de000435384df006e15b423c81a90c1a3a0c2358b110b862c1a0d4ce771d5610242358b06806f026c2ac802b006e033c1778381018a000435686ab0d4e1aa40d581a91cee10245858855109e2c3491685c10a9a1d4430185710bfe3a9c37592410b1e385c757865b20f906a6307809b819e0bbc35686a70136027e9278e7a813700ac08180cf05de0e6406280010d5a1aac0d5809b1be6027c2b681a908ca2bec42c81be83531ab435385d91d21027e0158103013637cc06782ef07320314000838d0bce11ac57d83f507e6079c0d4409b8056033c177809b013e0e2c1c685e70aba11ac0f38ea3035211a21c6c10300020c44048840b02fa2c1c08589a2871700ac04f80c5031a3bf436185e6813f1a5434b8eb3031a3aec0008b631a8d026e06782ef018a00042bc8001018a027c21a809a813f133c2668afe8137133c57c402b819e0bbc062800109be026c950809f08e60e34015840b0af100ae1c6800101364a8426f809f08e6033c17780c50b42000495085e70716154c22f83ed099e00aa1f6c3ed19fe36dc75143ed818a00045b18cd307da34d22f3c0011d722d8c6a045538aa61574755438b88be000495083990bce189c1c5846916c6157475c4627818a000426c83190d520c7c26f83f11f5a2c0c9578691094e017c1748afd031e2b74533865d1ba911a6062800107162d8c2348cfe8bcf031400085a1881215e62678af6871b000404d92a1013e117c06782ef018a3a0c2ae838d19e611a6028802f0eb50fb63d4931c813f026c06782ef018a027c1f68cf300a200bc2348d2f0af24a7c73b457980024a8474180c50d5a1aac0d585670af239ec20785510a2915e62b383968aa321542bc446980024a840678e83073203145b18e7b082e145423483f48a2b2bec2318e7308d31a6474444178c1e39da1f6c09f0136033c177838d83ce00049508045018a0c8c188838d1cee354c0748268871b39ec741855d0aee40dc3c491b1071a03a4697438d806a3f320f3c6ad0d4e493a04fc00101364a8406782ef0d5a1a9c0f384090816027c2b3838d0bb206a62b380c500021ab435581ab1d720fb42a6858d0b0e386c0d48eb687db213442c83f108c63a421c6c0450002354c2b380c50d5a1aac0d5838b16c633fc017902b1d6e161c2a68023015e04821c5c5670d5a1a9c2ec8d38813f102c2048001018a027c57d838b071a00ac1f68d352806334a1f6c00116c633fc0ac92a51b9500ae00080c50e5a03a469a802b1a35027e204840b00024a8402280cf073203141fb83ed013e48640748d411a6a346c2ae802b80b600ac30384171a4605cc69e44179a6a344c211877e813f102c00092a1008a027c29a81d7033a02bc43080e31a6a344c21a80570efd0fb6022800103b215ac0748d3883cf033c1778001160e026c06782ef000221543538b0b018a2bdc950804507321ab435581ab07da18ac56884fb1346105c0f383f6882f215404fc32309c601ec987809f01c6023a1f6c09b0002033c17786a725421ab41f68eab0c1a493c75c43ed8002215435686ab06320c7c0d585670a9a16342c482e71c463b2c1688ade83cf159c2bc409b8136033c6c882ef09be11e46f9856d0d2e366435686a70c1a17646ce41518c1e367204dc0cf05de36440f381511b2a026c34a8dac8137033c6c88399018a000435686ab06221a9c18f81ab1b4a0b142f781d9002600fc021854d19b60fdc68b809b0b0e36820f3c00106221a9c18f84df0ad615b470c8d9d1b4a11e42048b07161618ac5684151819e0e64062800106221a9c18f81ab095237cc0a8856d0ace38646d283f30bdd054625483990d5a1aac26c84df02a212746d4847f10b62bf40dfd37d0a9905460df848102a235f42c284a51b0906fe2548df307321ab435584d909be079c24f84a51b0a0fb40df8d990e961e2c3bb43ed8d5a1aac2c4854d10b21a242318da483cf216c57e854d0b120fca0a8c6ab0d5211f42408d7d094a361402e8151073e3d9c3a582cd0f161a143bb85891b3105466c886ad0d5210848d28da0819f031400086ab06221a9c18f80cf0952079c28a857702a215b49508df30caa0fb40bd846919b63a9420b8da90d0e36b220bc4a90732136426f865708fe127420b8afc87db054406780012542362407783ec882f1ab435384490bb20b621f6c16119d5054628a857703ce033c20b8399018a3d2c2a885a10f0e48ac1f680ef02a233aa1f6c4a909be11cc1f645518a2a079c067817b0aa2118c0778d068aa3033c25484df08e6079c20b839907db031400083ec8a2b079c06784a9082e0e64062800109be38ec28a84731d56) (q (ReplayFast.packedGroup 6 0xb3482281210dfb064c0a446f1805a423c2af82b10e5e1e5c31646eb88ce057c256838303ca0ef480644b7825e04cc41744b1895a119c1c1904d077a4112256c38308ce1b0c1ef83b50a7a14d41e383d30b5a1c34292869321de43b425884ad0a8614f41c1849312fa17dc87544b18c32081c1e983c7070612c425b87a1217608bc83d802d0abe423c1588d368d874d1c1e383dd07a6439a335c3830e1918a61dc83c51e35189e3218ff288cf0e0c2338627269e19ac79b462788ce18a41c183b907a219ac793446787be119c23e8627095b3fcc256462787063c94233862707363fcc4a446278706119c792839b07be13a44a844679fe6119c4ac83df09d225aa233cff30a7a189c1c18f3d0c52150c1c386c3093a140c2fb8f3b08ce25242f489668d87189c1c1934f0a4a3cda313c3830c520ee4794838708e618a423183df0c4d12b69d3896b095a257a314cf1907063c541e28f1b0c5219ae349870c8c533c6425d8f1907be3fcc313c4bd12bd124e281849287bf0e0c042862707be18a41dc83c719d20fb232dc3d11e4d18a631383df070602143148ced07d918a631383df0706021475883ec8c4f0e0c042862707da0e0c3148f191e4a0edc7964629870618a41e183cf21c918a61c190f3077a445a313c3831d6233d22a8c43d0fe51456495891b104a108c210918681eb0fbc1c18385070e03d42a985190a1e0edc7368e6f09cd03d61f783830a2a189c07a84310a3615441dc8e6c8a2b0fbc1c1828b0862146c28a83b91cdd189e1c18385070e119409b851109cd0fbe1c18385070e0fbc2188627026e144c14580f509cd189e28c850f1c9e39348c9461d8f02423a306d36523e90af61ef8383040e438c1e891190466022c1c190e307a2446425481370d26149488f91210562186415e45c1a1360b4439d87091bd50f7e1ef83830b81147e07480e31efe147c7e5460387aa369a300c05d0d26149488291070abe426c39b91e91f62179e0748f768b83168478a83bf1e2d16861e583b91e450f7e1e983de8b130a841a1939c8af30bfc4844559867a490a2a9c5170a32143c7438e8923251546738851b1d3914564528e9e89270e0c1c3888e8923112420f43ef8922146c1f74491a1fa38cc718846488d7146487e446989e6257a232c513232510d621e84411261105e35484ff23250fbe7268e4f07db14448c943df87060f641e390e2875b03bc07488671f050e5e2d985b7050d0e36297943885df0b4413981e0857b157c01c83df1c1908a608681091349079e569810b133907960af900283bf471c1b493fc8377094c019840d0376487ca0f41bf88160af2062c0392649026e57582f915bd012e1738d0b05a21242015c1710345000601580c500021dcc03885990e06012c03a809b08620c6418f928923820ff4249880e818b06fc01587030096026c062860d1c76385c01785590812079491641bf872e00ac3818ea30c26026a015c04b00ea026c21882ef005603140008e2f037e396c1fb81e71cbe2d8c695840b03bd079e0158e2f037e396c04d8431009601d41fb82ef018a000420481df84522bda0dfc04b005638bc03a809b08620bbc06286ad0d5606ac2b383971cbe10243018e630b0e153448b8e6f0d320fd2025c02b00961c0c04d843105de18440f38e5e8097012c015809b1cb60e5c3068e5e809706fc0ef838d072e1ab40258eb6872f026c21882ef03cd0e36303809a83bf06fc1c1809b08620bbc00086ad06461aac18c81ab1d4638ec5b1856b1a6a459c2a6840b1c2e1644753828304e6083455e41bf818a06fc0ef8e3b01c635a407486f11a690b660748d2683bf183404d41bf8136183467d409f84da077a04dc02b0136027c2df838d072e0b6472d81bf19f50b663818cef05b2199a1cbc38d013600ac1cb8e5b00560eb42d1802b013e1ab435486050bee398a1d6c567018a000435686ab03560eb42a6822510990eb618c831f0b12163473587bd1c150e5e381838d072e3a9c04d8605013d0e5e356804b8d52012a1c6c09b0c1e027a0dfc03f00ca0f8c39940e582ca3a7a04fc02b013e38bc72f8001071a33bc981825116c634ac01a81bf1cb603140f3840710261d54385941f01ca357a1c6c00116c634ac01a81bf1cb6031435686a90c12398c0f38feb080e382c40981e5a47618720dfc56b018a0e5c0df8cef03ca382c224875283cb1ab4354820f009e187437e85ff2162508c73141bf818a000419183190d520fbc3d88de51c16398c141820d0cd5027e06280010d5a1aac0d583830e06027c71d8ea316c615ac69a91670a9a00d470b85710b223a9c13981bf01de33ea0dfc20f009e40b204fc6ad0d52012c04f40cfa512350a04fc1ab013e033c8b3856b25120f8c0f240cf842208a40778ce6813f42e406281ab013e42ac2b591672129027e3c385ff0f1246c41c180c500021ab4271832509b206ac3048eb716c615ac69e91670c4200d470f8ec324e6373c1d68e950e9e4a3c3cd409b8d5a1a9c177809f0056394c38184168057026c067802b037e089c73b41bf819e0bbc2b383970ace026c01580cf0d5a1aac0d581bf0a9a16341068e0e837f00040098d530136033c0df802b06460c44134800100360c8c18c8225041a33cc70780dd050e4ff20dfc6ad0b0e1aa42fb409b8d5a1aa404d9423019e0bbc0f381bf0c22) (ReplayFast.packedGroup 6 0x186442b884b0a6a216a30cc3011172232c46185358e3a4e42249c7550dae124c29a84ed0efa243a29ac6d709da20d2249c7550d52142c28186190345093e3aa850b049e0d140d1424f8eaa008c00d87d90dae1fdc35485430a7a14d4011801b0026007c1b686750dd647d4150814b0926130c34a82c505863b2435a824f20e91fde0a487df0f611f663aa802300361f64189836d02921f7c3d88e2d0eca377c37847df87060e1c2818673094d12de25b88e9026220723ecc2890eaa142c3d887bd9c5a068a3d8c4ed121e20d43bec95512de1df438ec71d091d1e8690987a106a223823aac3670dbe1d1c1b386df03360df41a0875509da201a255c383095212ac3cdc44907e91d5636f836706fa0d04011801b0512052c3cd84fb0ea91ea636f83670e8d1e8690984e511d11e6e1b3867505d20c2c3cbc6df20dd15e61a485788f1713bc27487f68f0b0ebc34788ac8f030f2478b477f8dae0ad23bed39112dd141e0b585068eef0dcc144475b89da13ac4a0475591e20bd446b474f86ce0df23a3c33b06f91d1619e837c8e7334141be4733a0c241347d192cd1eb919ae32286e327a115e6057919a8a0f1aa42834469816210620b8c1711002066c0b88801121211a41a6857911a2191439980af02fa0a6c3d5876310c111a648482ff12f205c440088d109ee24f405888ab08d1147e05888aa82e305c428f84fb0cd625e20b8c1710a3e242427d89790e72191417c88ed054234fc3b1873385322222335c90905f20bfc47688d105421bc228fc51f12f20d0439988d10cd60df41b082f511d9147e357851e8e73008c009811e8e671ccc19d81710046004c090866b0a3e1bc4189837c8e6713ec95589788e5f02c40be470b870e11d2381c34d02f91bf61b891a28de319141a382c48dd70a841b68e008cd71b8c28f4661870a175c059841c8c631a9c30cc1692325136e150846786c20b9220dc1c1058d03d607a84cb08cd0fbe3ef880b0e021fea127c1c103d2093a1f6c36d1acd0c1611981d885fb0fbc09b801b070a0e1c18286a70dc2189c62c841b09ce13f41f681a1033a136c2d593e301d246ec17e460d90320bfc41042fd8c1a1f943ec82fd0f8d183627a84f91269136e48f84f50fd90fb600d83050dc20fb420dc4db083614721f6c6a707d9180688e914122aa4944868455f89fe1b6428e4305860a1aa400d855f060a145627f86dd0a3911960b48416860b150c29e85f7026e14543008465123624ac48b85e9086e39fc18244658c0204dc1f785150a8614f42fb860d128225544c084370bd239fc73e84648c1b13ec0d085ab033a1f9414d87c68c0304dc28a864f0a6a150c2ed83850b8302cc20c446588ca455a28ac5430a6a145422585d88a2b006c28a855f88360fb228ac00106460c440d0844d04ca23d414c887287df0e0c1f78501a87a0fe21f7c13707de14041f686a7124e13ec0ce87ec8a03006c20d44b189fa12721f7c13707de24ac27f84170a3a05a436c8467924e13ec3f643ef9236150c29e86c10bd217dc1828e7f0c263a9a182c3050706464c232850122ae145489c4305870605ac73e85151cc10af610e820921ad07961b19230826f0c140f283b50a7a14d409b82bd07de0efc31884b10b5a1a4c10382310d1a43e485e90fb0c3201742e043ef8c620af409b830503ca0ed429e8535070612c487183ef0b5a1a4c11982310d1a43b423390bb21de0ac4168844311a2183447642bd860a07941da801b00260ee41e58631057a020a28fc4fb12f104de3188383026d12c61c184b121ce0f5c87144b1878a0efc87a430583ca12c428f8631060a08c42af90bf0466119c10386012211157e28f863109620794182823308ce08c41038383076e00e4866805d026e149434991450abe450a30ec0e31f9d157e30e909a8a3f0e0c0f290e50962147c86382310abd18b60748f7e8a3f0e0c872862d211212c410381e50c62445c074851f08163dfa318c0ef03c918b61c190e509620794119855fa24a0f340779116896307941da801b0026020a256c20d2199119e1c1920101150f7e1298f8c860b0c1487983bb22790c161e083b721fd07961da853d0a6a0e0c23386c30b5a0e0c23386c30cd61a4c34681e50d820f7c117820709260c1437543df895a119c1c184b1225a44ac8638619128a0b442c183de89630ef48839105217e160430c894505a20f7e926873a860b157c36084ad08ce008c00d8bc3060a0ef4883910520fe160430c802d211e1ca4968865f0cc21214166814f20890c162af82ad095a0e0c2338eb10046006c00990e5225a44ac844802f0aba1864847872f0f2e18c422f8121068a41d40a78159096107961c184670d8619ac3468693040e12b41ef80230036004c0f2802f077a44b4895855d0c3218b4863822f2112423c15886f10e5e1abc3a387970dce4c143188377201a117c182812102b20b3437e84b08c5b0e0c8958619128a0b440af87370e76403492a87470abe0ab431683050d5e0ddc373455f8046004c1c3934a83cb0e0c23386c30d1a1a4c2568eb1010a008c00d8013070e4394883910503ca41fc3ab90bf0f42057c23e8485200641140a7814b06d647d49a541e5895a0e0c23386c30d1a441c34991050c320f7c011801b002600b4847855f05621bc439786af0e8e1e5c373863106ee117c182815903ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38ac0498ed302fa39bc03780770c42376474f8105059e03820bece2b0b0a024c76980011c060164687821f005a1aac35481651d3e1a2c767908f0e5217fc3748fab1bb2019c24a8d790d0a09e42c78ec6812738ac0008e0300b2343c10f86ad0d52024c033806f1af239bc19481b308723b1ca11823a81270164687805f82b2376202cc0011c060c8c26c8319063e137c10c805900be018c03280611af20a047158e6f1bb20b9413882cf08ca3b4c2538485172d01660008e0304320c4418c831f09be016404982ef03c21a4434b82e705d20b0c118927d255e00ec6d6847902fa079a177c0011c060ac434b8ece83c3024c02c80011c060864188831f09be1a5c76782c303c24abc6d68e4f08f24bf20f0c0130d223b4c356831f09be08c493d93ff1c55027e0008e0305621a2c76740939d66016404f87b51cde024c3098e88813f3acc02c80011c060864188831906fa0c7c769869d1c9e027c0f082e905de1e74737859927950bbe0008e03055a0abc6d6803d08e2497a0f0ce4f0002380c10c83230d560c4435382ef1b5a00f423881e1055a1954092856901ee3aec1328dd904aa0b4c17f8b3683c300040f08e0285df00047018219055e07863ce80eba51239ba04fced30002380c10c831106320c7c715823705ce0b449578dad05820abc56540938002380c10c809323d21e2477e8e4e81270004701944301d6351a02cc0591c564a2400981ad1d3e0004701821906220c641be86ad06461aac26c84df1cde11a4049809f093a165c25282e30a9a08c435285691d663aec1328e4f04aa1e7459c82f11689027e74f8e6f08d2024c0008e030432356c769847f250a2bf2049ce9f02ba376202cce9f0002380c0498dd900b239bc23480c080b3004c6ec8059059e0c6418f81dd05ca1ab4355809f0b2a0784292810511c615320f0ce9f01c33acc0708e4e813f37640ee8e9f0002380c10c84d909be3b4c2508483237a08dc2944093813e1cdc39d91e90e12024c24c8ed30b060b4435180011c0646f423e86650a424d5c0748d4681273a7c04f873d0e9639bc17780931d8e11a484381e088d30ee4727446580022adc5c985251a990bbe0ee8e9f09b20c6418f84df05ce127406d81631b59024e0ee8092813f00047018219013e39bc2c2870503c3038c6bc409f8002380c10c84991da6160c16882ef03c2027c763443986320c7c32b82e7244d105e22884bf08e5103e122846d06d20c9c2bd800300ce16fc1f78264881b004c1b4824505421d74670816f061e18d401292ed230908a618d830d058102b600980a3015902a600980a92495079e11481e682e34c7c0b84409802615aca2043ef802601340234387801e49d21c2c0130cfe229a1c1cf3102be405a17ec2fd07063e0c2048f768707103420790f285fb44fc7c6840b2201093e06a81a282e331e42578c7e826f285c8c48a2681eb185c8c1921080370ad434a919680270e14009801b033206440b8824f01ea12a426784c3026e03541b791c309de1f7c1c287f30fca1fb43e684390a1a1de48c083ef052a4f543e34137802603d426784a9003606640b88191049e04dc3f9877d0fda1eec21c92d4826f006c0cc84ef02e103d600d819100260e1c2558474804703541b791c28037006c232801b00261f7c0d182fd004603d200dc3830026130c3ef82fd034605c409b801b11ea11a427588fa8037004c385811b05fa05c409b801b05fe22f21c1c41700260e0c266817087071f7c2858382882f1f7c17e81710707068c28486310f61004e1c280130cc20bf428c850f082e0c5c3694023870a1e3c20b4013870a0e0c01180130cc20bf40cc819d0a32143c090878b0f82189c085882d0aa625223e0c2fd070a0e0c40587c10fe6154e2f485532312108c89c478b9b5a36ac8c946618fbe05c433084e912051d6e1b793728cc31d6c0b884e92622198414c88828eb74cec0b846278216259a2a5c4ff0d99007e07484188037152c011801b00260e1c00f878b099e4cf423a8627023e11a43ad478ba62211a43c54627899e189a234c44908d1204e1af880f89ca12cc9f0480786c241c2400c36323451fee05782628fef1b6c6f347df834205c427781a102e2066c3ef84ed2556201a3efc1a102e2066c3c547d986be13923e9c21924111e861a092048efb1fcc40586170fa51d5606f82868e9f00046f68de108c637ea35ac3230d691d161e083db1e291b3e06a81448c9f3d442058fe28aa30cec83744b784aa3dc221acf210e8a3caa1c2c3850d9e10c425b8171086a106405884ef0aa110d625b8171086a1b3a234c38508d112de36784311bc612dc3279331082d12de25b84d10d9e1d3c21d843f12611d3e3678917086e246a3a2c3bb1e891196232824e8e3b02bc0be46cf9bc6093c2a984b68d6b0004132461986c61d12306d0fd22460eec8a74543a7b64f6229ec347275114d620a8f688a0f1b6c1a0874e849f093c0b844b785fa05c41278de28957008c00983871bbe1c3c08f424f8a0e093a249c15f1fcd093e00d8023092605243ef824f0eaa1ec436b84ab103a0bd440c44ab8f6212ac47082f5117112ae25582ff118512ae21e801b0046052428584b70f42416c8c581a301de1de41a684eb0a1a123c01384ab1271124e12787550a8614f4011801b06da19d424982890d9e052c2fd93c70c1a) (ReplayFast.packedGroup 6 0x499c3c487872456063401b80dd1a36345c083c0f7007a041a06ec0dd1a9e1bdc6a5410f8002138c26c84df1bc24bdc9498001044e05ec0778ce2813f4a240164095805a0024944849a805b00240168095013e33dc1e88cea813f0f741ea8e36812b00242ce8001005a08ec1138311063e02541618acf013e0ac410f409fa196341a04ac0090b3a0004016823b044e0c7c18c80490d0e0b9c56e809505f22ba204ac6a71602012437286f2805b0124004802d0002167411b8227012a1a1c04f849b019e30ba04fc6a916060c6418f82e515ba136426f84a103162bf204ac319063e002401682e50002167411b822706221a9c26f82c308e6025456e85ef1c460b3c6e84095801203bc1c7402d8002167411b822706220c7c26f872d058211d404a81e1159e2b4c24d84990059025639684df08ea000418f831105820c8c27186ab09b21a9c32a856904ca49f401d8077083a477c5518aad15522a9c4cc8389021e362202cc2b11d2d014e1698db2805b0c7c18c82e700020c44161874f00a601642318e23005a3b2a02cc31f06320b9c709802d1d35014e18f831905ce381c725802d84160252004c0090092014c34c86ab0092087434980010d5a0c8c188802d00b2158c13284df08e600043538085013e09e46f68dfb1bc20f4c2f7427984f209547488e3f1d720f4c9ae4279954e2a8c1588e4707a63a5a04fc0850002338c04f89ff1a0d0216000808480b31aac356802d00b214fc2d6408584320894671405980261aac356802d21ba15342c6832306323794141869300021aa404280591bf23a5475f935d1c8500b600992ef0059087e67181651bd908760008311063e07ee34982c283c300040f08dfb056636020f0c2b1245d05f62b185da80a70024191831900a605f42c6823119a2038c1c58286837f28240dbc4f5193505f6024805306320c7c0be868d05cd06ce4c784f5150105f600980610d5a1aac0d981b7010616942d4819902fa15320dbc19924ed06ce35686ab0d4e1aa40d99277032e1b9a0d9c01300c2020c2d285a90dce15340cb817d80420522029c0490d32014a072c06304624aba029c0490d1a0c6418f82e900a603062c682311aa1014e07184df09b21284000805301de0864063405389b2137c250800101d203bc06393350182158c02940c1a66a0c8c188800104c61ab435385db00a70a2c26c84e306460c6414086a909be0e2c02c860123de34f40dd8eb6805b1694956400980920004188831f005a039400482c101d200046f8832309c60c4426c86a709be34d413191df04a62cd427d89ae801303940168001018208dc0318cc11be20864009803d000237c40d2832309c6038c0748d69011e34d404380250066094c07980f7036e371c394805300120dfc71d40e5805a00040608237198237c410c82b11d5638ec0be80e301d203bc6b48d351cee03940dd91670ad23a8a0bec0011be203a40778d35037e39da060c02d000237c410c8e3b02fa06cc56782b1055e3aac6cc803d0e5a371c04180630182385a0d9c17d005a0004188831f05860b0401e808300c607820bec17d005a03bc072417d805a00046f88065036605f415792af1b3106ce032800106220c7c95782c082fb00b40008df104324a240be87b50d0e3a3471d84df1d5611cc2318ad282fb385c18c831f1d5e0b9c04a402d800237c410c8311063e33ec11f802d03660b0c75582b1211e2b3c39485ff02fa4a2429a417d99f600046f882190d5a1aa470b804f213642c47578ea702fa163c72d90d90dd107860008df10432385c21c86871d5d06ce67d869511c905f624c8bb0818300f40008df1002e01940928e5b08e23a341dc80c081d7000410e82111bb903962ab85b081c308741048e16813f0004671825519fd01de000809f00ee37d204fc25504a634e2049c0e904c501de12b8d1e80bf017c2f685e9179d017e65e85eb1789016632c8bb9175d012602c8d0f01263acc02480771cde126402f40778002380c2aa821f005a0f2493381650f123a7c8f4809e8093000470180931d66155403b804900b2343c10f8ed30aea03849448e6f0792499c0ac815f0f0e37646d6922b01ee4ccc76640e181263b4c75980011c060164687821f1c5608ec21c83d51c9d024e02c8d0f01ca024c3488ed28127004c03b80490002380c02c8d0f043e00b4356831f09be1a5c767908f0e5217fc4a28e2b035a163493d875880ef01dc075801300ee06b402c80011c061ab419186ab06220c7c0498eb30b1a15342b28563265a3b3c1948ebb04ca0ac412a8b2c81270164687809300bd027e04f81bc812715dc0008e030aaa016468783c90092087c016926702ca057c3c487871d3e36b48f4922b01ee423c0de8ecd1d9e0ab423e84710296134c0ca812280ef0b340008e0300b2343c10f802d06320c7c71582e705ca126407040498002380c02c8d0f043e00b418c831f00920b3403b80931c560b9403780e19cde41f439b91e9211e05947678e9f0d12027c7dc8eb2812701240008e0300b2343c10f802d0d5a1aac26c83190d5201a40f7807100da07ec0fa818f1cde151c0498eb3079215dc5818abb146603d491b40938002380c02c8d0f043e0c4418f8565265a3b3c19482b1159d01de18c831f05ce01b4174404980b2343c024806d00bd0126009804900321ab4271832509b2)) (q (ReplayFast.packedGroup 6 0x23746d18d930d2a0df214ec31702d606b400c802103620a7215bc011004206c40d582c30582192c090429d85ca098695982e684470c24172421786d20914143816906920c9c15382a90956029405a8024839f10dc21641358b164a0a035c1e923e901a60b6816f004a1cac9f6404d86c60cec1be8245026a01a418e8169061e0b0416281c1009a1a4c6f78cf9034202cc06f80ed050201b4113939b161210dc587406980d202cc2948363048a085c8bc81cf00d23384021808904461794035875d032e098421e844118722a1c6a48caa84c30914294806906c60cec8ce8ce1026a03a406f80ed021e0a040368227844e3bb40af8fe4844f05540ac8ede842f01a41b18245067628b409a8261058e15a406f81b9850e062c140406b86c60cec1be86e300d20d8c294918f06764674670824506fa06e48bc83a3039e010c04482171bca1a6407480ed021e01ac1fa4217848a01a4294836319c20cec8ce821701d203b4087806b07ed085e03480df06c60914294875d231e01a40dc83a303420a0471e806300e2066c0768227042e48fc5894227993e13ec5024217844a089c9ee8f27076e3c6a0dcc069016604d40348261058e15a41b185d901be0e5a034c5290eba0d8c8c782450676465413181cd00d20c140688e3c80d30cec1228363145a01a406984aa80d349640348800826b0914294833b06c604d43d5830f064d01ae0358071050104d61b18245037245e419d8529056e0c9c0268def03820afc69684e126a210340208ce102ee037c0d080ed05020484239877306c60cec1be84cf0d32085c4b18225026906e607685290b7e000c3ae826106c60914296852f0ba6158c06f828103720a746a8877307f23c0c0d089630a771b0c97485a10a6b18a478a429d8a5a158c14e41b9848a0d8c19d852d0baa037c14085630a5e153c29485bf00061d741be826104a20ab413681b9053b03a43e741b98a320ddc6a8877307ee3c0c14e874323d206e437a9301011514b61b185290b7e000c122833b145a010467080890b66033406f81e48a530cec18f80010586192c1b1833b06fa06840cd8529063e000416186ad06461a9c34a86930d0e14b435a809d04c514b618f800105820b0c35683230d4e3a2c29680770c6a4a9407480df024241c411f80171c7914b6353852d0a6a13ec5be84b916e914d6746860f1d2114b64db84e9137114a618f800119c91486150840d0d56000435a817b058514262c8844d23b5138e12685bc89bf194458d8ebc818b031436840b7869a046405b44ab848a12aa26cc245238612ae140919b0812098a24dc4ff0da20314369446fa56e484212fc25d04be0c9a234c20f2161119629c82a10a7614bc0b94439a606107a212c34b24de39e48d985cd013d03162c791b30b66031220ac6750ae50f8603591dc871f16cc2c8809e840713f4101401380260f821c5c013261d0ca60098a2a8633004c31f430580263422178c01326710bbe0098ac085b3004c96e42cd8026322a159c013205d0a2e0098e508197004c065427980263952137c013114d088e0098aa4843f004c237421d80262f320d4c0131a4902260098088831b004c137404d802601320c5c013288105ee009822282e7004c41d415180262032096c01327d104a600991c4821f004c9cc4107802649ea06ec01324a503360099240818b004c094409f80261532012c0130049025619d873880b3140c33986cc80a7014c7ec84232251014e21084251f95012e01f830480930b44029402d800237fc1588eca801300b4004868f0091002604a80c50012016404f80cd01c614b498b804b07b619f2025c0010b3a08dc18f83190095033670783db01c6339a04fc0e7012b002402c8227005a1674024800106460c6418f868f0d2a0b9c11b8281013e0254000831f06220b0c06e8acb05fe2b6a04ac001063e0c4416186a71bba388c15885190129027e1918319050200042ce8237063e0c4416182e7044e1b9406681071bba388c158809e820f000418f83110586037600082d11bfe3b2c6ba82b104e22ad2066c6a715ce13b457240c580b200242ce8001046e002411380cd00590166004859d0002016411f802d018a365c066c6a71602012428c86f280b3002402c80ef0c123fba02cc059019903160628009251215fa066c6ad0d5206a2062c0092512105204fc6a7012b2b642768ad680b3016404a81730715025601680490a32016400492890b3a0c8c18c86a7050e038c6cb80e70a5a258a02cc0090b3a00041918319047e508400986ab0d5a06b40f6854d0d52467a01bc0f7253500b604a802d001200dc71b9289000237b411085550d561a9c72b879d24ce0ab402c8789236247a4062812d08be19542b482551d2100de04a80090092027c0878555006e38bc11092670f1247a40b28ceb28860b6201bc55504424d1401b80cd02f6399c06e80390aaa1aac35391b123d2031409681bd08be0ab432a856904aa397a066c5550d56136435384df19de341c3ce9267055a1e248d891e9018a1bfc096845f0caa15a43438cff093a342c2e4847f193900de11093450aaa00dc73380cd01bb1e24a1d86871cd503365f88d8d020e05746dd403784422fc49a285550d561a9c2bb879d24ce0ab43c48787236248ac06280cd08be00dc06e8da50caa15a40a840dd820e03bc6df40378aaa) (q (ReplayFast.packedGroup 6 0x2c0a744d9807e3d4a14ac16d021e0c3a10bc36927da091414081f509b218a432c830f064e0cf410b862708da18c41b493ed048a0a048e185210c4e11b414a836927da091414081f50c52085c8e1852108da18fa32cc36927da091414081f509b218a4087816d064e0cf410b91c30a42189c2368631052a18c431fc4fb05fe2672318caf309f6267a314c3690d561aa48e186ad048a0a048cf80cc89b30da418582a70552043c26c462786d2091414081f50d4e0d2c313810f02da4322313c34b0d4e0da4122830f23f21362290c3430a41188628186730dae0dc43684603815e22aa2aac55509d64e6c9bb8299155202bc45582ff15a115562aa84e909de269418e80bb05322ab205dc0bb108a175c8cb92a104cd15561bb855484bf000412f4601878e18a22ffc3cd0c0517be000878c897f00043ab4469809e11a2101c4bf040517261b091f4806f010401b40e587e2039210ec315043916f60008f4c882b1b7420a404b8ace012a2d8c3110d6916862e788a08b070f8c8c8417386d205ca2bbc349256909e61b482788647158c6ac421d864608722aac31d26aa0d34321919705fe0a64551811b0e5d153622884b7898611ca24dc503018b0d041b380c4892b0aa431140c58db603143fb440f8dae009a1d1c3670dbe0a2218ec4ed09d22c449af84ef135602c40cd88ab15e60a5617f8ad884c31b6424d40e18696175c9c040998aee151429f81ad035e06c40d580e104c20cf49a882630b7e000c14a809d08ce17e41b08379063a037c04c8fdf04e2437a18ec33d035e06ac44a857f06390a560d781b10d520d9c193409d867a0272130c577035e06ac14a935122f20d2c1a483a304c24d4214ac0e10aee06bc0d5840f052a0c2413180e905260a6c977883e852b16fc00181af03620a54233c6a724d90a560d581af0afe02741a182ff0529103e2bb840f08ce242c27d80af0fc1119e0d781ab0a9e23dc2bf84f90fc1103e2bb81af0356098c130c34b0692242c27d87e081c303842bb81ad035e06ac130833d053b160c0f24261835606bc2bf829d0fc215342aa81a281c315dc0d581af0afe038418185a081c306ac0d7857f053a0ddc0d68011003200840d88cc125de020400484b704c2047c207846724c60d2c07086890296125423d45a185fe12dc421459786e20c9a2c1c0df04c515fe1a487fa8aef07ec41c802d060621b204ec5450a6e06bc0d58263013a4d422b9c03322ee48922abc4ff0da5155662c82e486cb05ac35383648aa717ac6da4295852a22da1d1c2ff052b0adc1d1829481c30a5427782b701c20a521a7c6dd05110ade17282b706860d3c18181fb10c50d3e27d8295869e0b9414a84b786860ada1a7c57310050a563e4829503f61f0a19fcf3f20c6054c81142f389fa12fc28e429d835a06bc1b7857483f74bbc01681ad035e07ec0718281050a0dc49114261869e22d417f88dc83f707ec4328299113107ee147829310d900b60168361061207ec0cd831c83f700b41b0886b06c60a3c44a40e189ea256a04cc27704e63efa016c1fb05ca026418886a706fa00b40708cc1010b218c024c4ed10b900b62a285370d4e176c00481ad002206c4349868d0b560b9c1308077010a210c42381e1005a00dc024408581d20212130c86910720bcc43541fb81320c440d881ab04c207ec1be42619982026407086a701d7218c0cd855281c306b40d580eb01c237c204cc1af036202641a08327000616fc9ba409984c2026414e888b067e13ec3e4429d84c20a7404cc1af003206c404c8326853b0dec130855701d206ac12b84b684c30a7419d92ef04c2155214ec37d035e06c41bd829d064d155e0018557233915d606a8280842341cc10890a48aaf0cec2ab82618602065c13082fb1169155e2ab8555067e0cec2a2853706f6330417285ab0bb615d43fe85770fd115d627d85748aef03bc22191528aeb13bc4ba457389da1ff22abc1ad035608d42aac863067e154e27d87c28a9f175c1a5935086cb0d941a0919c88cf06b40d8925684c306b400c802103620d8413081ad0362119a2a3c6dd0eed10b623a817708310b960ce81a10a8e068421682e505fe153627d890a85cb0b94216c42d033a068427a85478a8e1f52294c5290a9a402c1e78ffe8a9b0ef41e190008a533b7476d83b71dbd10b621684cd0a9e2312216c19d085a0044010811f0a52153427a854f83420bfc47f454d8a9a10b2294c6e10a5115360d0854785fe1f82294c64308ee14a4788452d888e1472216c19d0faa10b427a88c4885b004401093d7023e10b2294c6e10a8a14dc35b939308961772270c6431c1110b632184cd08f50c7601082b700320c740a48197069f0bd417c88b6863b008400882b7023e0a740d681af03620c742168327069e0bd417c88b706c60d941b38891102a236409792131fc21c9416887bb04e61b1a216cd85059e35f21d1c4ef11990c7617a82b70faa0be408588b7118a4aac172c4fb11a50a760d68011003200840b58169056e047c14e814905ca0c7440a87d5025e36c46bd82d102be058c0858dd319ba370446287b501de1a442678db91b7a37141e088ba863b008400c816b053a05240d681ab063a0abc6d782cf1bb50c766c182cf1af50b96010801902d60a740a4801102d20adc08f831703561f6c45a81091afe35ec17f82b102ba) (ReplayFast.packedGroup 6 0x1b842a2897e8da320dc40484f50d7a25944b882f30dc213ec4bf46b58dfe1b0437a819d013e1ca435a86d10dd213f4263851d0dc21bdc36984fb0fe11ba635e895709ea1ba235ac7290dfe1b0437a819d013e1c2c17986e105321c2427d829b05f20a4c35a470b8d7a027c38589208e53066404f88230dee20a237fc19d013e1bfc27d87eb0dee1fc237fc09f0d821bd4254819d0dfe13f428e86e10e13249437b89528dff1b0429f809f0dfe1cac27d872d0dc20ad439487088e5b25b425a89248e571fe425a87ea8e5312d44b8870b8dee252a384c29910e11bfe48a84b5126d1bde21d84248deb14fc218844b1286109449746d18da22472379c6e1056910961c08424835b14fc0d688268dd31af43fc46d9910a1af440846478c8e1efa368c4f50fd514fe36884cd09e21b44254853f0d7a131c4ab46d1880e14fc0ce81ac8d7b103435e93908d6310a48ea92128a970be43ee453f833214fc0ce87be8a7f13ec0cc86d08937030c36641ad893606b427c88050a7e152c404466585fe236a2a5c55f0db20dfc07786b1221106b624d893f052622a414d829910a621dc1a581ad128648e417c88e6835b0dc40d6409f8a96027c0cc86650da31b4441946d3900a13d44b046d198b20bfc40b464789ea20aa0ffc2a103fd152e0d0809f09b3066440f409f8c8e152c04f84d1089a157c26c4647813e1344323844d0abd1b361c091d7030d191e1a8844d0a96027c268864709ca25c427e86c78dc21472323c54b033a2024196844d013e134438f871b09ea2594370851d0c8e13e44a1454b813e1b842a546b58f961f443e292390fb9152e22684d1013e147427e854b06be1ad4497894b056a067443e87f1066a139438f84f50e36191c4a346b589a2147427e835f033a1b1c27a87f909ca12bc35a46c789a2068428e84fd06be1b1c38c918b230213941a989048d8f13440ce81a1013e147427e854b06be1b1c39287bb0da21b341a987e28da30d4c47c46cd89a2027c1af854b0a3a13f40d0819d0d8e1c943dd82b50d9a191c196833510dd1b360d0835312011b1e36384e5056a24143fc888512ae0cac32346c789ca24da2a5c09f0a9606840ce853d09f21f8c345c2ff0fad152e370809e884b10941a9453f87021fc421b842da73e10962f4876a824f1bec214409f889a049c04f84d1084a14fc28e84d509ae13fc27d84f7101210b44a1453f8a3a13fc2798964884b1a2c29f8131024e13ec212453f8d82049c760872509f61eec29f809f09a2049c27b851d09aa135c2a5819f085a23e417f8841117d152e09384f309f6152a345c09f09a213f428e448b8e4e0612093c09f09a2049c4b684fd0915049e093897f09fe027c268848b889a1472093c1310d8e36d204fc17f0702199436e897f0d1625b409886e5121a4e4417f8d731b6a1c8446a88ef0bd61be415088b30916103414c83690cae12bc44691f505d225840838cfd00da0e1c7d78127013d1a2e33286dd12fe1a2c39287bb276e1b1e2f489528d1713f433286dd12fe13447609213025623bc33d928712c213d434546b58e421be4206468b833a2012332c1a109f6189c0ce84f709e61fbc3fa844706061f14318c0812439189e27d819d0fc5153e2f487f08a9706743fa45499d8206141a889108a8b13ec404453f90124e7c3f8453788e61fd226cc1a11221126e27d84f70fdd11963ba87270fb110960ce87f8881b0e04098848687230cec922438f82ee4aa409242bd813a41c2108c2bd04210e162c6802084273d1410990da86f30de488883bd22690de61ea83c921e10d96321847a8647172c01043198b4a07048bc83230722092431d802085e3092c04742e581aa0a12166c6dd0a950ade05f918915f10ace2a48790852b10dc1a985e90f650a2e11684d884f315a42da80208023004433240d78022035a137c0110c4d09860088294818b004406241fb8022126a0d8c011071d06be0088424835b004413041ab802211920d4c011081902a600880a8815b0044056419580220e12009c0110025064e0088318831b0044178417380220b320a8c011056504b6008828a819700440654129802209e2087c01104dd041e00881a881d700440c6409f802205ca04ec01102a10216008812c80930044094402d8022043a012c011020d0086008809e80330094008c19301d606b40d8801105ce021401686e3013900460d6804903561f4c075869303260064010830926ca0b940ca808506d60db4175814b034606bc0d5857f05ca06b402487d301d61a4c10385450a7e14dc00880210b5a1b9c31885dd0e5e1d24092419586f203aa0c9c1ad009206ac3e9868d01d701240d681ab041a086483c4099841a086477c408580920c0c17d88dc809301240fd8251013101260c98849010a03ac43181950091064e042836510c613ec0c987c2810b0214075c0eb109200b42a781a110a213ac42e40eb85320262042c0eb033a0212075c0eb10920adc0d1467d8c861d222b9c0870ae5150e9ec8543229e0f5479a4195832a0ada2abc3710aad199615981291c11073637086b681b3073418240d781b2035c012828b25390b7e11e803f046d0b6e16f82db064d19860d58025049603747b082008cb30a9c9de42a98cde0aa4174464789ae135420c8d2908e918fe08286468a4b1a7c29286a48c630d3435f4521801e)))) (q (q (ReplayFast.packedGroup 6 0x158c9b446b58382465413386b317851ac600b800b02491a962c382848d1705a4122838f01f2119a33bc5cb013919b622384cb07e9009e1a580268937126c140466b81d64fea332c4e909d632b205ac0b50031197e1538018835b11540d6464789de13ac50646278ba61734010455784be0b0a2a7c6450f05073e2f681ce8a4b14cc84f40978d3e149404b86a4845708ac74c454b888e132c43c45498d5647e2003c0070ddd151628b8f3e8a6f146c28b91088a570c0c17f8ad48a0b13bc51144df900e4e142e444b78bda030c90891d5039d126e07e806d029d06b60898474813f06b40104007813e13bc00344718c961d22062c6770cda008204fc09f0936027c23880c512ed11c604f84b7127611c44838643232e155a25bc4f9000d11c604f847112ba0314955897689372574238c4f5000d10961c692c2835b115c5b440c589f6001e04f80c5000e25740d684f312ed06b604f80c50c4e1ffa08dc3490e39001e062809f000e25dc2a5809f018a1ffc08d872f068a152208dc09f018a1ffc08d81ac86ff112420c43658a0a02140c7411b813e03143ff811b096d001e04f80c50ffe001c25483650236153c46740c5818a001c25c87f509661fe422884a909da20143218536818b0dfc06280070336109425c8470884b12e4480437f818a001c1bf84b912c90dfe00384ed018a10941bf8381097212cc4ab438187021b5c02c82890b660dc45b643818dae4eb21bfc6d706fe0e04878442589722582062c4ed000e0314212897f096625b424d8e1509bd10961a6840f0c8612f425989290e9225c2062c4ed000e031425984bd0952190c955852b0e922414212894a8a574de449044e1889210368b88418818b0314259896c818b385446a819b05fe2432003c52b09da14ac062840d000e25b41a684eb126e13a40cd872f12ae241408d82ff119110b621e8215a7ea4e7a003c0c50336001c29580c5042a243436084e912c210b408d84df85fe2352216d3e70a890856003852b018a10b426f84e10c8e13a410a8471884a251a10ac43106fe11c421284430429191e32385270a1a1de48c082ff06a62302323c50d09d21de48c08353128d138627584e91266149c17f88be89bf001c29588fd0bd210f426f442d818a0d34397852b09c210b2295c007018a10342958627813e153c467866b0c8a241c17c830311d6217c15087630aaf0a64443454f813e0bfc17a8907256223aa2a4c8cf05fe06b2295c09f12d2027c4bb852b119e0bd418084f311d6217c4ae845109864fc44a7883101ea3ad4458452b813e3854295452788a2194408d847889bf137c2a442d186da37f210ac9470e922462003c0c5081a027c003821505a2126c27689690746241a24dc96d07462432168c52712da189c1a88953013e25dc21e850d09361de445991b5159217941684527813e13b4293854b89ee24ea293c09f0526149c1b888b08a5713cc4ae452781621aa40b4809f0532221c1a48845052622c412283270f5612de17f88ce85a30e042144215881a0314003897f013e13b44bd4007800e1b5c10a82d112e110ae2288643096d0b4616889651c2a1992168c09f09d225ea003c34d013e009c003897b09d22592003c34d004e027c003896909d2255a003d3d1000e4eb210ac6e30dae2442003c6370ad214ac1bf80070a4e0e04339828900b20dc40d8817b072643bc85d90e70cbe1e9439f82d1042a4c8a062c09f0ffe03142a587bf0a9e10aa2a5c0c506be152a2a7c4250fe1152e2a580c48a930e042a4454b813e1ffc1c0854f0d8a1ee437d87f10a9310f4214442b832e1f8a062c40d0ff22024281842b0fc6027c3ff84ed018a2012215c80908561efc1a8809f0ffe0e043f8843d0da6143436687d10ef202fc1b891b508520a642f291c30f9510ae3f8842b013e10f43ff442b881a1fe40cb87e3013e1ffc28687f10ef246d421580bf028a152a26fc7690a1910ae1c0842a885b13a42758932881b137c098840d0d6a137c20681330fba04ac21687f1084a2024375868a884b10f4212440d8322103426f819b026604c4415881f10360bfc22d881688e311c45ae86b32211137e206842d0aae152426f81910336207a26fc42d09da13ac20684df1266258417f88c70c8a465c14c888089bf10b4276840d0aae152426f8627832220ca26fc42d09d610342ab847d069a0a6417f920f0c4e137c2eb88be8c4f064436c45578a921fd432387e309da201427586430fde465c14c87ca8a930e0424387750e4e1af427685490fea1f8c95588048a9315240cd89008a93155c0cd85488aaf066c48684d9869a103a216c09f0ffe027c216809f0d7a06b2206c40d013e136427487fe89b313a404f842d832220c2206c09f0d7a13a43ff81ad8336241a04fc1ad034213642ab81ad034224142168911013e23cc25a840d0eea1c9c909841511bd155e26381ad0702068421689110da2066440f88fd0da6226c313851b0766155c46f85e50d611b4e1ad849a8c4f06840d6842d1222157c313890c8da306840d6809f11e610ec47e442d835a027c0d088f30332207c47e8381087610b235ac7e30c8f065c3df45458e1225fa29fc2a11bad06b629f819d0d6a066432381ad0a2a15144a141ad889606b2323c4a9098e133437486468a8b112c0ce86b50332027c49486d1097612d44b2897105e6) (q (ReplayFast.packedGroup 6 0x12245348d73187622ac14c80af1675199652d8d7317b10dae4198c6484bf1c043ef825f06d6064427586470cca208436681311b6a0c0c2f585550a7e2ef2332c4eb05fe296c0988db50bd22fea323ca7302621f546da436b89d61f7c12f8701028a3194275814505fe2ffc410866484bf191c3ef87010d4e13ac3f5816b06d620d41a382a11126097c98d483589d620d23f5c83509de26444f881311b6a0c0c2f585550a7e1faa41ac4ef0f2720d44f84647828a191a12fcebd0ca216dc161825f0f251f7e0cb870109d605143ef883709d612cc2748839091229a241ccd73255630ea41bd2ab09d232b23efd2b10e031f7c275814509da4b9c65a81311b6a17a465444898e0204cc244483585fe275a419c2f9187920c61258018905f0bd4613482d868224b48fe8641258e4eea415c33d20dd20a6099813114c9209e17f8a60904b0a6451e482386062aca1b9c37309360962410c2a11899206636f8746902f0d0c71a47ff867a1e5a3f4c0af03824654114824702e601e40f793968fb71a9c0d44125a4be480c09244898cba1222369c8070b920e1c03692611cd10c960fa807904690ae6353834302d60dac15088931a02091c3228cfd1da20274096907083f701ec0784107820e0c940d4414589d6051436981fb05721fa43ff84e90fb51ffe70a87e28fd3051c17f8299165d1f8e17f87e8828f19ec1b48169068a06ac1508dc91ede051c6e68021027e04a470c8e8500320b0c12582ba857307ec0a282b90c422b242f98804857307ec1228145015e1b4c22084eb0572119c3f147ed8bd236d215cc245015e142c37387e3048a02bc1a48269100a16cc29c8801000205a41b4867b0eba48d419387ff05721a7434f84c926411f8e17f830305f22f648ca8ade8fab17a463046d3828a110427587d503f613ac22081450da630842748c631c2a1fb2369c67b103218846358c610fc64e7c2f487b91b6a4cfc37d812b0852130c36947d5832229ca0a2c1fb09d61f5440b80d5028a13bc40d481f89da31023eac4410fa9207617c8c4290370be44f4481989da31a240bc44126992056371853c8883066c22048118f4e4e7a406c1c7047d202e17c89b090130da49224805869202bc8cd85d910070d2412280af0ad52006122857e823301ac7d941138232044c345c0d101a6006232fc1e9010246fa233c467069a1a9c1b48169015e1d74345870288cf0da40b4824504de119c30d80d101a6197a3ffc349048a02bc30d857f233615ac9c385d90b6648d23fec36902d20d2412280af0af215242b581b88ff701f411c478393ae0bd44f444418ffe28420fdc4eb08821e0c3fd878309d611040cb84ed0ffa10f42f6846f151e07ec97347fd995207ec655478388821ff45de92ab0f051ff6275844109d213b43fe81970d9a4aac97347fd82fe03d43fe92ab19491ffe955931a8ffb32a407a8a8c8ff70e8c5e047f98336284a3fbc06d0291037606e827704e63ef23fac59319a11fce329811d1d011e3652885e914a9037686882711fa502d606e80b48dd718443c642bb85761baa1c8c36107211fc6122846c80d70da403541ab86d206aa034c31700d106a61a181a88fd30be45ec47db85f230ea220c4410fd21f6c21e82931775110622087da8fdf10f44f947ed85ea2f823f4c7db0fc710f42208c608fb71fa43c187e30fd21f6c2758bbd0a4e0bfc5c447db8fb64d323f5c4ef09d627123f4c2930fc71f8c2758b9e8fcb1b5c02c47e38fb613ac6308a730fc3484406185ed26fd1f6e3ed87df832228423eec2f917051f6e0c8842b263507fe17c81ff137d1f5e1a989d08fab13ac27789f08fa3042c5f247cd8b862e023e5c4ed19711f266e486490041076e34c82368087076c02280430e051f1e2609286871700fc3e340a583821f3c3e3823700c60e2c05287868f8f00f41148d608ddb089437645f982b23cb2115c0dd04c507162d985870bf102e612280b9048a07140f5810f245208aa3e2c1631dbd1f0e2b190928f833c3c33483fa8f7f0c6c08080dc8f6b100c04745fba58617ea3d9c5031a611c760ac90528bf71c742fd465984d215ac2ec4221827e1962105c08b0442082c86747b1848a0cf49c491ac8f4b372421a479d8a5e3ea23c8cd0d09391e3e3c691490c1245423c6c6050c1e452a3c5c16d23c11e269b582668f0f07045e19194872b0e5492d84a282a7404c796815320a51bb61068f128ad709a42b58262828f07d40a386ec816b006405a808e8f0713b42758bbe893f129c347849e8f030e5434c868d0b1a472c251477d87ba0f4478b477788a2130c38747698c8a1da43784775874a166a3b5c2a10cf60da483882c50ed33b4490c4757a4ee48623a7c451093a01bc94347438db2266a39dc5030dae387239cc4ed09de27ea396c4ef09d227d2395ccc909ea28a2394cc5709ea27ba393c16d1c4908ae11580a700310b3e16790cc8e3b092413445978d5209142cb470ba5124332384c26904ce011406e46ff828e04fc00c46d98baa173c010422b8db20062109c22b04251bde1ff841c8deb19148cb46ef8d0e0b12375c0011ae11ba69ee85ff0f02438a21ac5a30b4e00821bcc37908691b6606e930888af115c31140b5814a02d2362c4e90d891b4e1cc84a28da331a42798c628d9b13a42758a888d8b13ac65946c1874e0fd235ec26304ce) (ReplayFast.packedGroup 6 0x19d433f92b9278e4f14173810f01a2034c07e85a905be00620c4c35b03110a0e10e82828573022c9d9841e85234b0c29791a6849f133c20c83ff083e3a2c270412583b204920f9c3af0d1a22b20ecc1d90efa1f8a0ecc3cb07ae0f6478d400580ce47cc00241258ade3cb2070d2d9181a1952042c07f00f6006200dc30503e6006c2eb9374803707cc18286f5060a07cc8cb80b30bae099c2b680e1048e0924148812503220d2c8cd82b50036483c31b86930d0e17f45e38123049e008401f81d9010201e41168d0d0f7e166c0429360849f093c0b181651dc9093e810815f1e750496182834b03e602cc2eb919b056a465c14891fb0bfa40c45e3801b0d0e093c35881230e12227400780f7062a049420f80ef083a4f7c54c8ef502ca4182127c24f06090a46182877f03e5093e08d81a283e70a440cb81f3060a093c14882b91a750a46127853d0dc60a4469d81f3849e0c14322841b0ec61e1c15180af015604843b28ebd0ca21ad43b1802d054a01e431381f3272d0a4612783050fb64ac4148426f903a09ba148c24f060a153c1488a7b060628e2148c305049e153c40e881e84df2e9c1488af0849f09bc12783050dc61862137c24f032e09bc95882f517321edc53644678016047a137cc010cba2e32127c6db049e2fa46338647060a119c423424f8db620b43f38305049e09ba416c6db060a119c3f3465d8cba297a3dbcc3f096e311236dc7b70db6319c4168a7a8f6f207c36dc29305fe2e3232ec4b71811135626a8c8689d703449f242238616088a219ca0f142e10cc50244d581ea31c2182c8330db60c140cb8b4e860b1b6c0cb88490db620cc275819113f2214c4258837060a10ac27a8c78860b321c63885e923f617442e58c2906de03540c889f918fe04cc32e8e590f6e191438b84f518f234ec18291a10bee34840c581b90b0e0c6c350823d0de212a403a8e20860b14f46148c7f02660dbc06a84d512261484550814f060a045437844d5831e41a426a868f0e1d212e36d8853106621240c889f9068e1a9c449824d09f2319c42691fa90931b6c0cb883317d2211c4198be90db6214c4168c6709c619ac4284843899e138241bc6db1066319c416c1910c8d1b6e36d882d149220cc5a787a116fe20dc59247a186c61e82416c843102a20b2421c82d0682210c1b192049087210c42582f5051e2e62421d2b1105b1b6c4198a7b190e20b442488330db629ec4198c871086214e4198858909320cc36d8c8714f62124416cc29105a484a424c8330db6321c53d8853109121661478ba690a720cc5f48c870cf6214c63848578cf621560f492b901c608d2429c28f174e17a46da812b278e21461808af0909329ec63f87d9105b1c943dd882c8db720cc36d84eb8a0e13ac419828f174e21242718c66909320cc716864789f227e2275c83309d62d3c599864705ea2d02275c4eb1066212442884e31095214628388469093191c41984eb051e138c5d346db8a0e2d3a275c4eb10921b6c27c82f5187d212627c8c008db720cc32384f918cd13ae419884909d61b6c0cd884785ea30a236dc2f513d513ae419884713f21b6c275484790661abc4234849a5962fa2423d1b924d647f240fc81f18cd21062d2802090670a64424885310820a645b3884709c619ac419484790a60a645248851108e2dfa428c29910a1214e14c82931649214617f8e391665213e3288748909b174408c466b81aa07a423692b905ca14e612691a482331914150809d0231138e1b886d723da14e4065830b0cd6043c27180208cd71b5c31b92068a7314e42fa866a90970a3c5c641938ba2064a420c299108213e44dc484985f22d02420c29910822dfc4248b41109604bc7228db490930a644208b7f1092212e0c88a4890930a4c592884790860bfc59948438542191429f8fb290830d3420784f116e5010e1a693af008520fe189883b863620e615281b8906f03d45b748358d663842419c29b05322ac2416d39f18e1207e5d384b718e102261a5824523360dc43548ce1011217d42f98192839f030c0e747f586da47d483887f50da9207614d829315891fe61b481e9013a48f21f0c3e107551fae98982848fc743d489e83d31e5d0f861f087de8a6b4d2436185348fbf164494482848fab0ff42c583f48593159c164478382d20d242cb47018dba4f22332c673059913ae3ff882c88831b342208e3904bd110633284eb08824b7c17c881e8d9b199427586cd0322065c38087e317c11c0627782ff13e11b36380866504be13ac366834d0336103c3f1933e8d9b19940a2814d04be13ac28586d70d9a1f2c0d192ab02463fa408587828e031c0450847cb826604c453446cd987a0bd45ff46658d9a199412f8e2d0d9a199422d8cb08d9b13a4275825f0cca1f2c366834d125a190c63182ff17f91f2e332870189d6066c27692df05fe300a366c19b0ccb097c5088d450cc91b1608589d7021a282a085c10902162ff2332ca110a1619940d1825f0db61542332ca1104be13ac27789d705fe27c4323c3410db641ba1b5c675115a0fb42c982a102d60db43548b5484bf13ac12f836b18d6207412f84eb06d631ac3e582ff09de301450988210d890dae275825f09de1fe212fc7df04be13ac0a2836b0c8e1224277819113d1122625984888c8f12cc275864709de13a49d282ff0cca))) (q (ReplayFast.packedGroup 6 0xfae0748438872f373409441438d2e0b1a09ec0d506de38140a1813d06ca0dce056841a86d701f440640538322014a172c2850502161c10e41f386d607ca116c31b061a05f20e8c31b061a3b42029c0530a7a287a0bed32d167d053e2c392bb26e24afc2fb869f07d645d206dc15f203d014e156808d0a1606440cb805301b638e450f40db8542180c373834723f619ac41a405381b60ab404680d500a6096471c860303220dbc2ad83970bb639740be82e51786392206dc2ad011a014c44b80d504b2064428581d101b61a3434985a50b5208b401082a51b922da4290814f01f64e3416240db81aa096417280eb115a043c31d8dc906421a840a7938d01b50b9668a883d007a48620e8c2ad011a035402982590c0606441b78e49061a074418d86931da23e520e8c2ad011a0dbc06a805304b2392418681910c061ef444b825906de37245648143027a17d4087881f0f92074200fc0ef003d014e156808d0a16065c373882d0d0a0dbc8fd85d101aa20ec2e58645068e180c0c888350de21da41618ed10242014c116c68d0b4a0c84010405381aa20c49e1850b09a60dbc0c784d7032e06443508657288e0b94116934906e603b422d85f900a6323a22dd05d20c2181c8294373a7861064218850b09a614349a487790e66460422d813306e61dc461b4831889216ac04083f6905b0ab4046836f0a16065c373834723f6174406a883b03221da4702478598da17a463e40db86de05ac3548229064e09643c284d326a609f406d91be83af075c41a8bc31071208671e881f06363b4240fc8311c7920768298485222d0dce0998c1e85b3335416c422986360a841b941c7838e3b14114481789da26aa3dec5211f2a126e18d849a8f6f0cec841468581aa0dbc98982e5050246848cf85910439180e06a836f02d609141a18023016628b4255455b872e3a2a2aac245068650d2249cfdb225e108c8a3445b992e13d4501441b84964c221adc4511d590b46299852f0d0905162498eee811b0514046862705a20d6c27287250f7613bc27688150f52066c30f8a2885a30234009841b102a0b4422d852685a32054168441b811a004c0a288150f5213b45378489153d08fe3be8a1881770d14397408d8c4e023405d82930e72180c99340bb811a004c28581a301761102046c6270026023411f934c85ab110c62e423f8882147c27484ed264e0a345ba41878a3e0b42046c0130a16068c046862708360b54274882105261ae2046c2d5028a12cc313841b06b613948c587790a1a10c409887210e2e13a48fd825f0b96004c28f837508fa053429e8169068e1cbc0588103030e059c34c8075044a03c404682bb047e1554576441b8c4e004c3a142d58026142c3de418786b604c42728f5d0e42462c2ad87170df21de40b384870a1a00a411283c30b0210f491b4145828a061c40a819b0a09061e0a282d50c4e0e8c276819b030e030c40a87b6830f0d6c0c387250f76205c40a93b90835205e1ad81870e4a1eec8c58779102e143427787db0c3e213c2218a08902f061c8c587790a1a13bc21e8a188fcf17b42f58a9085ab0514009881505a23854293427b85aa09ea3edc4ef09d2288407a8a148d7331b407a8c7c8cab13bc2748992828b11040a2862705261952282c4ed0a09195635c86f50ca90516313829302891ede2778a188a4f13bc29342d189da13a454a414585a20512238d32d0d410b4600986270f6e11c4168850b264e147c0d142d185a213bc4f980f513f90b461a386450d7e17446e485cb018a385416884a927d610d435044719c724c9c281867308e21f5e22884c30e9e12748f291f68f6f1edc3dfc4ef13191ede70a87a789d229da3bed211087a4f82293c4ed132d0b4629382d10ef21976274865d0a190b461ad918b230248440c2861f18ea04ac09782d118451d0e149828f147d1c2621e8a748dc7273c95589c88d9b13bc27489c88c4f189c38486270d9a4aac37146cd8c4e2e1436687090c4e0a6458c84e9232e190c5c5470989da2e3a371c4e91715189e3138815033613b427789ce8c4f004c9a684410a3e189c28f86f509d22e8c14c8b208db74f84909462789da13a45e540bb8166175c68e80ba84bb0a644d6425b887a2e820bcc25d04b6107a009c01302f2065c0c8848f89de27020bcc19702f2004c0c884ef13a50dae0af81591fd1074e3e981d31e1d07ce77b81551dcd05e624780130322065c313817906d613bc4f282fb133d05e61b5817903e5189e0cb862703221ce235cc4ed19011ad6077841e8633072497f41f3838208dc0f983930631197621e8c6c8cab0a3c5a6448f802613bc0cb825f091e064437a8647851e26ca247c191084b13b44fd41ff8bda31d2009c1ff002613bc0c889bc802707fc366848f084a06440ff84ef0026191a212c4ef03fe1092247c4ef03fe10940c889e30caa27744ec848f0c2d19560ff81910856191e27489da884b064427689e083ff064414984ef03fe109427689ce83ff06440ff89cb138e1f5c247c7a7091d07fe0c881fe884b0d1c32286d7102e1092313c3470c8a1b5c212c6b9075e38a4212459b8892133c9a1413b82764be22b7c247261115b63a1802088ef192c22a811526a611da20dc4bd096612e4651841b1999153e2768a28883b13b427789e0883711c4664430589d2301a16fc1e906d2) (q (ReplayFast.packedGroup 6 0x10f4237423f811a004453182ff14fd06d600884ef09d22882008c0530021007e17c8b288023007c125841d0496007c00881910369004600f824b047e0ab4276801f0882305c00884e918210ab61c0843d05590e061a8880e847f007c11f824b049d02e61b886a90172032a125c24b09c6110215ac4e914b90ab62768c0a8497092c00f82930c4d092e00f8627047e1104046824b049f13b45f5424b8efe103a00fc4ef05fe110400f823f0496138c212424b847e007c39c801f047e1b5c15a40eb8f32130c1ff8b6d25d5007e17f801e81730dc405883490236186c40082452336044c9c3828101724e82065c349023609143c5824a803f110407580110322007a008c6730a0605a435484510f32130c24e83ff08021d3c00880490b224bcc397401f847e4c9c07586730a061104156823f0dae0d3439d87e50c420e04065877f0b26161c00f40eb832203aa0b8c449049d03ae27680eb09b208fc53e8c81096631cc3be843d175214343bc918b08ee0b7c1808af281d708fc2858171264e110411f86d709c603ac22d8a7888ef21ec53e445b98de1df45d241ad86fe10040d6445580ca03c20d6d3e7098206b404286c100910f8608d81130ff908fe283805303361074276819b047e13bc22a423f8a0e13b411f819b09de0e8c511423f89da13bc0cd89cf032e12cc11f899680c301840a5423b81c6031a00fc0430e5e1ac48e484a709ba007c11d8df707c22ae222ac43905be0c0440b443985ea27b215ac9c108820ad432343df86164ec2102c7d1021b042408689f481d70ad4046847d01d60f841ef40eb840a0d3439784d90d6249849d685cb27a215a4075863723fa062c17543e187c20bd4207c28f16550f861478b3687bf189c17a8b9082a30dfc26783ff02a245c21d7c43d071e13bc259845f0a1a1de48c081410c2e28a495589fc871f0bfc00943738166175c1a5919a86b71124318434785fe279218cc29b160907fe2f581fe85a327cc3f787e081131aa41b8828719c2022434585bf0ba620fc001918e81a3159c06840d38992034a0e9c20703a50ae601d86b483b312a40ec42a38a661fe2143c0ab0aa909763138b8c811b0ab404640a7814e15ba05cc27f0171092e1c78122845b081c3e042299f0a022a10fc7e70f1907ee0fd82571e0907ee1ef90a683f3171465c41d786e219d468841b589da29820d5c4b71691064e221843d18a9063e14c829b1545061e3a18824829f2d2c57681b50571051e82c9145090244820a0c6e3138104f6149825c8273320409c8c2a82331f345b54105887a31d2069cdc90ce62b2466c810e81a308bc17240978d520dc467083430166025c187859680a7041402986a9055a02341b88ce1088204643c180978686091405980a30aaa09a42b5814f0031014e28582ad011a0414026844100a6068c43a810508820ab40468343048a02cc13485cf0ad64654051850b009a1bd43738119108a15dc0688173012e134c0698dc9018a15b434e81f90d490466156808d020a142c026811881a3028c05d80b102e6034c068413b860626aa08cc0530345041622084ed028e04ec09e80bb0222147c0a08cd5068a05a408c818700a60ab4046850b06d20a846e68129023a0b0c125801903ea4e8c1f691f50256486c3738657013a0414109927103922c5a0a3c2ad011a046409d813d0a3e051c276818789d24c9c17c8c4a8283014c09d8119030d04f60cd813b80a6142c0d182ad011a106c08c813d0276063c08c8053055a02340c98eb50282195c27684ef24e204c4511419389da13bc282848913d904ee09d818e827b13bc2a7413b9b920ab40468193035619ec09d80210d5a04f20c9c119143e192c3a484ed09de281c4f684bd08861b6a0c7c11900a6149a09dc67b05420cec324932d0ed6130c8fb4119888204ec156808d068e191435f85cb0232205471c818f0a3e064c0eb82f909d20a6459e41d783ae07b62748c2483af04bc2748c7d03a31e146da419380a6147c3d382f909d229aa0c7c81500a64d32039c0d300e5034622481fa8147092c06884010146023a0a7c0d3107501ce1f0807282830a8419d86d2827b0a841b1833b0b92201c0fb81f5027e087c0568046827714bc2988192823b0a8440480010585014e22082ad011a180c029407380f207ac039405380a6110208ad3490a6a1b0c300865a80a70ab40468053027a0354325836f0a1604740e8813b028209641148913029e04541d78b1f021e0c6468a938d23e104561b7864b01aa04740c7801908aa045423c418fa71a2a8418c810f0d923eba0a7c2ad011a3924186822d26b620846b2806d1e1e0c720a0c36f0c96035408e813b03a204f40cb86e7029e050418d82a309360a040c781eb09ae0064056808e82830dbc32580d5023a04ec09e8141022a227c16382c5061a0a0414387530a41050606a8141271a075a0a0c36f02d6373416282c30576092c00c8079087104ee06a82a1027605040ebc3730031053e0a7875b06360c34168414f829e14820e8c36f0c96035408e816b0d4e0d1c3b28ebd081e193423b883b03ae0c9c125801900f22a840f691d2823b04743f981d108b611e422981b8827b130c1ad813c8a434afc34e42d1967e05f41688aaa88ef0a8c23b445b823a39047544439954207b42fb441b8dbe1eda0f6c1ed0b4a08f2029c0530881) (ReplayFast.packedGroup 6 0x39c3f841b5a00240541dd900a8367038c3f841ad836648e40df40df81be1fc20c1c24524ba466a09cc011190a06d409c84c7190104e60088c85035a0854615835708fa04e40da818318ba139439086f9164607b210ac18318ba2c8c0088c85036a1054644813108ca07b62548486836b060c62e81d9190231cc1cd81b514fa10ec0f68131042a445c9b0905283db060c62e84a9096a32040ecc011190a06744fd81d9002232140c18c5d082e085417981ed01d21a4c08241ed8022321410a845108ea066427e818318ba08fc20c841f08020ffc9f981ed018a128410190a92392041401e86fe847f00446348c85033a13e44fd4215802232140ce89fb089613e463441ed8022321427e80c50e9d07463408d1883070044642819d18e600440e8812b190a066453e81830fda32220e8c011190a0744262844d03da066453e84fd0f8e31cc28a8c890bd219ec6da812f1855060e0088c8503a213140c141ed93f6076627a8c7a83a300446428c81031e31cc64481b514fa04c43f641b58022066464241af8ac61cd20d6c19914f9064e35586ad0041063e2688183889a14520b8c4fb1381053e2b382330b5905060088a0509ea3262092c2931641041609281d9020a1f8c1e790fe820b0f6c9ac40cb8022482a05bc011174e135453d408d89ee1b42029c66f0929012637081ae808717142e18b46803f19ec68840138bd6096a008c05309de007c021841d0086007c00989d3032e007c021801313a601240088988809312e495589da8023007c008804313c610b44ec40138086007c009844106e60a644d7404389de0124021801f016e02340cb8526811b010c04640b7803e02340cb92ab0ca9023617a801f068d0126021801f09de012427684388093004c3d080b6808713bc024808d0086065c06540438092010c0098eb506020c72046c049003e0232065c01f0a4d023617f873880930124955844100260dcc008808d0cd60bfc00f89b3052e267a05bc01f26a9023600f934c80934ac400f824a808713bc00f80110a9e004400f82ff256227f200fc0cb0532010c00f808d00a613b459a40438086007c082801104be02c400980a3011a014c0c8811b10020f8430d80b7022601249c381eb050a13b42f28a611a922f72021c01f011a014c00884ed1839007e082801300a6023406582990022097c1b9801f06e6028c05887030092010c192818e820b014c046810509d213b4608410581960a64008825f00260dcc046805309d22cc2065c19b011a014c127819b011a014c008825f09d22f9406584b3097a2f9c0d68bde8197014c0cd808d0022097c2748be50322295c5f680b10c86210c5ef8443042a2f8a046c2ff033613b404640b78692466a046c191016e023408280cb028230ac53e812f1b6a17a46394141885620ba05bc08d05ea07b2046c191020a032c008825f00a6004c04680b107c202dc53e817118ba0b5425e850d102231ca05bc3e10162028c1a68043016e19343818643241e01242e58325013a422c010814109861bfc1d492f482832d3414b8aee811b004c1b4810500a602340a08a7d14f2010c42b81828283004c029801104be0da404680b1028212e49f584490cbe31b421e814e8283004406584e90f0a4ed432e41058196004412f801305ea04146158373032229942748141184904160c881050196004412f80530026028c05883e1028229f4021870300920c940c1c30114610506008825f0162204c0a0817105a9050605886431086064a082c191019600442748a7702620742065c4ed019600440cd810481970044065819b05ea30b2065c0cb00a6004412f8013033632246418373008619ec0a0885515e9050614b8b5281970044065819b032229fa065c4b30a1a1dec38b87792316014c008825f002604c40c180bf033602c43fe8c890e06010c0818167060201d49e78af4811b200400080ca802708fc046801305fe05040da848e84b717a45d0424b85fe1cb20dac08d032e06d404680130282096c277861f04961eec3a682ff0fde27dc2868739097a19f44f7425b811a0044277838f13e613b41d7872c849713a417f89f4847f065c04641b5811a065c046801302820bfc00884ef13f905060c8808d828202340da84ef130d06d60a0808d0c4e066c17f8a4c811b13b411f8141011a06d453092ab049506d60da814104b60bfc3df425b836a08fc0a092ab0a4d06d60cd808d028206d4125c29314ad06d611f81b502820bfc0cd844114ea185c38487bb0e9a143425984bd14f206b4538423f828219540a0808d056a066c17f87a6836b050400881b509da2a7a0dac141002213a454b92ab047d050627684ef049606d4156845f0c4e0bfc0a0424b836a092c156862705fe11040cd825b05a206b45d08b9d087a12f410a42d183360b4212dc62705fe096c40942ad855a189a168c62705fe2e92156c2ff09d21b340cd8ba2849706d4008824b09de2742125c1b50022189c0cd82ff175506d627684ef036a03d412582ad143203d404689d905fe4aac16842ad80221f6a0dac24b002228a40da8441242a0a3c4dd424b855a092c14980f5033611041828381035a17ac0c98c55276e12f49fa4381833631ba182c1310aa50ab612580f5055a0bfc0468304855b066c00884e90d71092e0cd8293049506b605884490359092e00881ff18ea))))) (q (q (q (ReplayFast.packedGroup 6 0x71c3f8875d068d1aae17f8464868f0bfc14d842c838f13ec0e34259853219c2096c02909f619c40968191038f0be4293412d805219c40c880d504b2032c27b8347014604b435581c706060b52355c2ff0649071e0f481c708d91a7618084768ce3065c0c88381019713ec014c029032e006c25980cb0ce2197c34e4671803619c2065c01b032e032a352c4b30d3b0c0c1d7467185f2141a32cc4fd098e1b1a152c343054a18ec16145d58baa49a2299c24b05f214ca322c0bb0345100e00d8403042918560ff84b28bff030c4e042cd831e19c416645c1889617022dcc3e7266d16761c3927c8913122437485ff0e89155609889f68a87415482783b7208d142676d8edf079a3b8a27fc7cb025e2a2a04dc09b06060bec61044898dd212241e783b71e4d122678d83c321cd07fe27b849a8027004c0ff8baa88070ab42aa84b70ab50d9612380a1011e100c32c435989fe199433985150e9e142410142e58526094617f825c843b191414d8297087106e601687c282ff13cc2714029805205fc0cb801b0966032c14d82df075d05fe0cb801b0a0e0be42594029832e006c01482e4819712cc149855a8053006c373821d0cd609b41b780d506b2467c8d08365048a0a040dc92890052113c29e91530c1e453c9b8801f0dce05fc06584b282ff113c29e91530912170c24d402984a219ac0bf84070166506414587530a863f7489a8f911e8a015c0144489889e14f48a985c305fe12221b2c01b06c90d660c8802300360d622b6c48f05fe10e210ec01b043a17942eb8023032e064434084fb09660a64221421d832e08742ce437986f215b414984388b3b006c172c19105ca163e149855b09f6093a1bcc28f0532092a10ec01b043a008c1b2c19106b30de414c82e589660ace27d838084cb4244285421d8036064433586e706de03548cf91a104ca0de48d3835904fa087417287df0b1e0d9407782130c8a150c14c806b05650d9614c84b304b6171421d915286b3006c0c8866b0dce0dbc06a919f234209941bc836506b10de61c784fb0ca90d968cf91a101aa0dbc14080cd0b7203a4047828b0036469c3358365052e19121b2c0ef01d203541b7807d08da0d9411d8f850876097e12d82f904bd0d6606a836f0502467c00d866b0dce468413283790b3a4dc4236863105320ace25981d704b6142c2e2843b06b20acc30a4379a5120de433540298052507c04393290e0d150e30791370c1e0f247a34265848a0d0c0dc84ab0502099407680e90ea6150a342c23105c91a0614a85e906ad14f621d843f0a7919f689f83c71e6119ae0cc801b03da064427d834c8cbb0bfc24a465b833a270a215c42b1566316455144d989b2195462c8b790cb60664525465b8caa31641498b271ae62d0c29f88228cab006c22144d989f60e3c0c884fb071e13640ce844089b313ec1c78293053613640ce856d0a7e10aa26cc19d09b235cc22d438f8caa26140cc838e8cab0e3c32a81a11365195632a89bb0cb60a4c17c89ad136214fc18189988cb70bfc4d74655871e13fc36e8e1d10150c7627d84f3063919361b1833b05420e5c16145c78ad20b0a16bc52f05ad07e628b8145828a05940b18ed8823304642e381f8863f0c7c00082c08c2f006c0cd8616847f097c17a823e8c8f13ec16a4645881e0a64215409f8392027a31bc115047a3c3c15a46318872189e17c845a85df0d0c19382ef01b202ac3014621963a153a219c4fb0865187e3ce93208c371bac3c7860b0c2645a230bc2150c0f13ec26046038616362a300c5c5087117e61d58633210917d61ab80f5052910ce27c85548173025c05c4011802210ca2ebc011178d09be008826e8037004400d4137802204da2e7c0111531172e00892908b2f004493c4577802234ea2b7c011237115b60088b248ab700445e84445802211122aac011196d153e0088a248a7b004465345358022330a299c0111731149e00889ea8a4300445ed451f802230fa286c0111865142e0088c288a0f0044627450580223142277c011195d13b60088a9289d3004462444e3802231e226cc01116ed13560088c7e89a7004466544cf80222a0a260c011132912f60088a5e8973004453d44b38022321224dc01118cd12560088c5a891f0044599448980223002243c011181d11e60088c1488ef00445f4446f80223062232c0111835116e0088b40888700445be44418022292221ec01116dd10e60088b4e885b004456b442b80222ac2212c011147110760088ae4881f004457843af80222c4a1c7c01113710e0600889f886af0044513434d802228121a3c011141d0c9600889de863b004450e430580222c5216ac01113510b460088b08856b004457f42ad802232fa14ac011142d097e0088c4484b70044638424f80222732125c011174d08fe0088c08842b004454e41ed8022327a0ebc011190d070e0088cce837f00445e941b380222dfa0d6c0111941042e0088c9081bf00445fa40d780222ed200fc65f01be48d40c18349067a0c2c12291950fe207a41b49317037e070c0d9859d035e099c0eb80d70af60b9c00f86910d1208cc2f1847b035a07b40858528835b0bf410a823f096a06b211fccbb198e31dc66285c30529085625d81ac836706cc0f4823c8217042c3c941ed98a60bfc5f741c3a46a037c0e1826703d21cd42b187fa837f) (ReplayFast.packedGroup 6 0x25e0e98097035a48e414d82b7042d025e0858293012e13e45d641ad8cd6042c06b84fb050e2a1204bc1ad036e0a64085866b0bd20d4c14d87bb05261c9414e91891b6a02fc09584fb012e1f645d94097854a2a9c5ad91b7012d0a961b98217193a025e6b98096853b2904527837309f62a120dbc2990cd60a6c14981b7148228cc52780b305fe09148ca8a58836f042c0d682930bd236d409584fb01ae0ddc17c82ff012e06dc5fb867b1ede2eda0d6c29902162d5c1498baf06e613ec649410b83aa035a06fc19d01af037c0d681d306060ad416f829301ad037e33584cf05f2025c1bb810b01ea035c06f83030a7e0ad2143c37705fe06de0cf8c5917e613d40ea419f98b24e540cf8b2d05322f7a0cfc6e1239e190c26693d7038e0bfc17a84f90d3e025c629863f0ced00260db81c7050e328c0cf8c5f035a00240e9419f836e071c0cf81ac850f06b462c8bf905fe0a1a0dbc4fb194606dc0d68c5917f24aac17f8c5e850f067c62f42838a120a0c80083db20090a0e1ea83cf202907860f381e104b228bc0998a3684b304c40978ae2840b0c0417d8bd483c3193c7f241b583c206d20fac1f506061a720fac40f05fe10b20f0c1e1201e0edc80241e1878207820a0c14120aa410c1dd904a83c30f347ff41d5833a071a0e6c1cd0035074e17c8096838f0d340e381a113dd071e0e38a0905f2025c1a681991402263c07a82ff13860c0c4ea853f1341071e1a681a985f2105404b4009801213ec149829905fe196c0d48b2d082a13645b041a9833a06a44ea4097838e025c60f41c78342143204bc50d05fe2f5c62c8c3509f606744f3408983820a92023c3430d520a1c1b88097048a0224670868b23860a041b285f3032a20140f581c70342074c023813b0271011e04b808906e20a1c3548ce10d16470c2f98805048a0d0c1b28195008e071c0d081d309ee206c4f841d389f6071c0d082870d520dc4670868b048a0a04044809706860d940ca804703d604e427c8b0b05ee31020e3c2870d520dc4670868b048a0a04044809706860d940ca804703d6470c2f98805009a2c74259850705ee0eba0cac26105dd05ee39a80b32329027e1b8810f050501de1a2816905420db483a86830f6609ac174859300ee16ec03682010f92027c16141418a860f341e09040826f13fc3e58c3c80230684008406b850214e4142401180d6065c0a0817b026e004432b86750cf6065423c84651aee1f620cac19b0602191a0bdc4bd060210920a0c197033604dc3038141033604dc75a8204828307a48bf41378036004409b83af032e085475a8675038504de00d806b060211ba084c245053900460cd806b0342006c06681a10036004408493c509f604da084c1a100224f140cd8108826f0c041d7410986020b52008c369033600441be81a106160d0417381e90566004430c806b0211047622b8321029504260d08301052e123a008c077008e0dec008406980d2503c58540698b8a170c554404786d24e3a008c1a1003601dc0cd806b00d2003c09b8047019a00440f4811c8023068400d85df00d60da40cd80cd00ee0a0407380e302f608f411a86930b0e01142cb8383237e1a64165801108f60424294814082f7177c0bd8f0f26c6165c5ac417b85aa13e4168407784fa09aa023c069001e02b4023813700d60da40ca828108da07dc0bd81d50a6201da0bdc46d06d20a042a481a10036066c0e380ef007a0ae403f92bb02f600241598d6d05b605042cf82191fea40d20e3c1a1003603c422482b31e061b7c9b8419580d2003c05681370342006c0cd806b01ce038c13f8195083e08d495d81d3056506565c3823d2576107a09bc1a10036065c2f2836903360914130802d0a92466c131856b095610240ca80bf0c2e461c09b84fb038501a60cd806b00d20c6c15380190d16028c23681a10036033408ec30105aa13e418082d0819b11bc27d832480ef1b7c2fb406980d2068400d81970bca0da40cd806b05ce0ba40f4827f04fa04ac2f183270a921aa40008629019a0784349807701d23c0c15940cd897a36d4232407782f601dc1a3406b86d2013419d82a1033615440d0801b0576071c2e4880700d607d412c827d023a4a8434982b31e0603a401e8047243237342a48653019909660e385c903ea065c15d84df100e0a8419d836909d61bfc31a8045008e19320e3c55104b20b8c19181c6868f110c27d838e8647096415d85510676013413e8687023b07a40fa82a1058621fc08e4259857606840cb855106d2367c33d9261243601bc347868d04b10c7633d926085770cec2a882a10dde0cec15082c523c60da42e481f507de0e5a159c647075d09661fc8636838f0a8473a81c7054215ec40384db0342066c19d83690dde1a1c1618ed107de0aec33092f90639081627d8356838f201c0d0801b032e08540e386df0385071e32b835f0b5e1eec33d872509ca134a086c205021a274a0c8c191038e45341db910e838f0f041dd90fa8323448487783cd2265062e0c5815d02ca3ba20c5d03302b23c020b5c47705ea142a06fc65d01bd04b627a80cb85ea149a014c5d10645008e014819703220acc065819100460a4c12740d585fe0be429040238ce209640cb812d004618c40d986cf09b215b2011c12d0ce20dbc06a802902d6008c0c88245233e46842ba818b0b62)) (q (ReplayFast.packedGroup 6 0x7b61e2800883b70f0c00441d9878200220e9c3bf001107461de8008839f0eec00441c9877200220c8c3b7001106261ee800882ff0f6c004417b87ae00220b9d1d903a505c6077823a82831504151412586220c7a08bcc59003504560c98328821f0c0c17f82f91595038601385dc80ef005c233405980ee067403b84c70dba140c28e811500ee131c1ac805902460d3c18b83150612151c38086650dba140c1d186730896113407780ed25b2303407080090e6a1a6c1348587030e00849f7810f092e0cfc25d81710532049208ac077069e0c2433284c70dba157c8d986bb0c82009c22592c6821f140c3548077098e19cc975872709461b742a38415031e363c075c70d001102d61e5800880ef01641d180d5016a0b7c03b40b5803602d41d1805901a711bc00d82ff096502d605a805904a20a4c05ac0b50a060e8c33986a901a61ecc0bf84c30e9e098407581fe81a701641d1816a816b0e8c1bc40a585fe123a03bc3a300b207d2033d21308b5016605a80a503b2016400d858f00ee02ec03340b583b2016400d8dc90a060e8c33980d315921f5c0878d150d4a13dc01184f30c8a13ba052c1d90746016400d80a5070202ec30a40a587460764015c023005501660ec83a30046068c0ec805909920e8c069867319b2140c03b80b50daa0c5405280230a1612e412d812f0496008c25c84c91b92062439186fb051e073c21c849b015e16848ca8021086a07f43ba40b583b2016426483a3004619cc03b80d302220d1429980a50a1612e412d812f03121c8c37d828f039e10e424d80af089217ec2c885871d26363c25140a5852614ca033c023080613dc17c851e80b3076401180671592372408783a303b2016405285a903d902960338ac9014a09f413f83a303b2016494485030ce61f5c05a846d03d902d62bb836b03d6472425384dd08b203ec00c80a905e1029603381d90a06074456485f30f9237240878673074601641f680a50d4215dc0e481da814b16a42bb406783b20e8c01181a303b201641d181410046002428186730d5201dc08880b1016a045418983150d96019c0778117014a1a4c1bc876304dd045e1a281691b920ea408b848d02e600842d0837882e719242384117882222741bc406788321374033845509ba4bac24f86991b1e042a08ac14107460764058834500b2006c03b81691b92140c33986d5181a045420f8419052206c497587ab0d2a155a08acc0d016200246e480ef022a029434c83930f2104562c88bc90dee0082052c1150aee0de434a80a4816b02c408b811102e6100420c80e7016a0de20a0c1d9089e002400d83a30ce6008c0fc817b00ee04440c8810b1b1e05020c8c44f001214f400d9289043e06449cb826e8323177c2cb90f722920f547984141804606440a082d3080613dc28f421fa5c61e742c8861a83f3076402c844f001214f400d83a30ce61a640bd807702221e040fc8663215205120fcc0230036128c6c78577272e177c2cb867d223505ee219862080b30a249e48059076607641d18577003605ec1bc41d98a061b74263851d0ce61b7426381d90d46063c3328587069e0c24189932d0b5a1a7c15f864b0a8e1c0420a819d01de1d5c7da83950469076633986dd098e0d3c18983090cca0764351818f0b0e16b432482c883b319cc36e84c7069e0c4c18486a30582063c11981ab80120434854870c82e307640b8828f03562d1a0c3c743030e29320f3c4bb0011019e03393cc83c31b8400d41498a4e0bd4192404981ee0c740a44027804e03bc024419980fa01e400c404980364e5402440c58d160a12024c01b004e144400d8027069609d400d80270a36006c013834b08960784024819d0d4e46cc2df85cd0332000c0f380c518b2048a0f3c45d080a00548f940c5853a07e2024c01b004e145c00d8027089a00241a5851b236617342e98049018a1a8c2c5870c83c3006c28b8026801f003c00b8082805b00b411541b58c7a228a0a9cb8514ae2f8c25b8be0828b09540b2871c820b054c082815702c23bb202fc21f0262017a086c29d028904168098fe502b63b7a04dc10507fa0022013c01b18b21b84013819d02461bcc1a591b30cb24e4c02481e7034206d42c586890b4616340cc8009021a4264074823b04c609ac0a6809b04320782086c10d0a5106d60ce8123036a4c4c2ca86a309a2002499b8287050506d609181b5001213441f941e78036316437085a503ce1a8c2ca812307e606d400441e78cb2316437084d1024600240da93370bf10436086829b03cd0ad621f8008854b057482a41b5836a1b1421f860c853b05540ae81591dc10a1e78781e68503105c35982f284ab3cb40ae8eec83db006c373826f008e08720eac0230345074e9899283050105ee0e08313062a148c67e817a838f0e6c00441b7836e3d9412a8f80836f094c12b908c835b0664011412982520b1a0d4c3fb0351067e0cf840e835314ec00440d581aa05aa0cfc2f90839042e1fb84890011037e08a800881af0e24004c0df0012035c0858c5d0e52002406f819f0929037e0d080de8217035c0d440df81ae071c00d84fb03d9035e0ce80090336125204bc451263100260858009012e323406b84f903a9002604b80d701be328c22586590011037e06f81a989f6071a085c1a901ad025e06b810b0532025c27d828716bd) (q (ReplayFast.packedGroup 6 0x4bc15380210332038c07487b48163032c011801b06a60cdc065801b047a195414c856f0652070a015c02b0196087400d80d1000a199c0588611051102c606580050cce006c05885632576176c2db93bf09f60892058c0cb00360ce405840d1843202c627d83ae8057066c10e400582be001410e800502be09bc0af8023034600ac1b4820f0696485c8d1400582be008c0d1802b0b5202c41a480af013a09a4002820f033d0016058815f0046068c0578349005616a404e8269272e16942d5801b000a1b9c0e282e5049612e40eb85530bd605647a440b780460b9405b40058046016433a867f05d61b64002844f01e102c60af8379005608d42d285ab02be006c1b4814105be034437380e705960a52015c15f005609bc1bc939701a900ae0af80670056032c10780730ac606fa039c02300ce01640a685cf00360b742cb80a30162008c0338059029a15dc06a85ab00e6063216ed0671de61a640b2905e841f006c1a580b90dfa200c39a402b8056057e011801b03360b740af8011066e0d5c1ac81c300b21b7c0a68747207e3bdc1a2820f075d0d660cd823c86af066c06580230652185a1aac02300360d4e27d82148653006c3f684fb0559057e0cd80cb065245fc0af868d05d604ac1a7c4fb04bd097601184bd08ca154c12e425f8046006c12f821485df08f4112415fa2fe006c2a8882b0dda0acc17785d70bfa409c0af8f4886530b74011832900b21b7c2e7814d0e8e40fc77b820f068a10b417a841c868b1b7c2ac82ef03e50ca60cd8305847a099216ec19b01960d8c1b3836105af13ec132c02300360854194825f8386154c2ad422580361954147855a837f006c16b8525013d067e90b92348133089404c412f8cde48f208fc0cb09ea138a08dc01b0689044e01180b681570e2c05580f08223470c089811a803f007c1818304803f019c08881bf003e0a640d9401f8036007c12280b3232a1aaa088c0f500ce0c0c182828d03660bfc23284fb0fd2032a05dd2b9236e0b746eb406780ce04bc01184b903ae1fb412f4019814602c405d818d022201e400c406781ea097c14d82930532047c0cf853304ca1eec3928067048a08f42bf81c101a908f627d80ca80cf008c0338440825f008c097850a81eb006c09c81c3055a034c011801b042a0be4181850701ea0ebc29f855a81a7006c0694019847a0dac00c411f83ae0be4282404585fe008c25e40418f16047c02280410c0509961a9826485df08d411e8045278100660f5801884ef09dc13f418985de062429b827522bd06260c4800922210bbe1778f3e85e3087c0e980b51e290a5614a82f0869b111c1f8851d01d2135c8dd434b835a15e40d1409d84920274135412f825e12e2139c2730a650d1627184f30965081667e811483ff079c0ff8534821f043c10243419552035c55642b986820ae405a81d321d10d0689f91010322449a19cc20d043241da027c20f009e4b3c2344317862e0ce4898819122910ce611581cf22350c5e88590e903b243da178c31721f907e630291652272072488a41d183a20bc40fc800921e107462a2853703a244ba189c31321050cc619890f31e2e07e48714331866200240e8911686633c8c0e48f2c865b4a24786432b8b2e417a193ca79025e309a192c4d916f5055e0e980b51e2a3b6c85481571dd50c1e4f985ff13190ade3288472853f415411d9046838f09540e34295852a06440ed8f20852b3cac11d90f084f709ec79c8f1d04c23d0213dc27b22020624885427b84ea00248ad424f84aa0ad46304043808604e2121c32d06560e3a0cbc5510345052615680f50385032e0d681a30292093c0d684c10682149c0658325025e0d8c3a386df06ae1a046da40cb8682032a0a4c3410a4e090c192829f02920e3c1aa819709820cc438f833884870d040cb84c104861d1c36f8357066e154a121c197098205241c782430682149c1aa801b0a9e0adc1b3835724261c7c39183070e820a5406185f104f60d720a4c33d0682065c260832702920134127855324860d5a0a4c14906830d04008824e8683065c26085f5051e1ffc1c74339a4220a5219bc023064e006c27d8329842a04bc28343278a4e04bc2604323809a008c00d82150a0e156c09785590aa6070a18ecd330fed04b600d831d025a13cc237412d825a0c7218fc2f50a0d0c7627482f5090d0c5e79a81d122450c4e18492e4828f051c40e848308fe412a188c2af20350bde09782ba840b081456d82f515990bc679081c91e550bbe7a282611e410b8e7e882611f850b6e11e86330215071e0e3842e85ab009c3ce42d1a5020a0a164c057084609dc13e428981de022a13bc76f051105de0bb8fb484e7173c139827704e240f2139cf9f04e63e92160cb6308310afe1d8810a857713b416084ed05760afa160c1a114ed0afe0ce899285770aec14c8a448577009c27d8a948573446c0e490f6856f0ce419b838e85473df47c184811eb50a4614882a321f207248a142a383a606448824291a25643b405a911e83f708a40fd81d3036d084634582f084170844105817b016a4304104908085130ed42224287876a4c92141c3b5074109fe1da839e84fb0ed41ce400987a6002213ac3d5001109861e8800884ab10ec004423b879e0022115c3cd0011087e1ec800883ff12d400441fd879200220fcc3c70011) (ReplayFast.packedGroup 6 0x1ce8878f1f02fe43ea022c0450bb5019e0ce8004808b158c2b486a0805b35ac0b28efa80570cfc0158d9b1ded00ae0b0815b1fd1008e28c8004803f145c002401b800a145c34884d1057d006601c8794801b19b4002c0190336032c00c800d0022001400d84fb063e11ba006c01b001a007c2ad400d803e008c00d8215001a052200fc3590033003403380f50032008c00d801f0972075c0ea8169069200ac12283691aba15e41f0854903ee1b64046402b801a044c00fc00d000a02dc0028045001a007c0338005003248e40fa400d8056006400687ff000a034a015c019001a1ffc00280230056011425c402b803200343ff8059000a00b401584d502364b0439186fb09ee126c12d85ed018607d41ad81c680570bfc015402d80560bfc00c800d0ffe0754057834906da006c125811b022202e40c1402b803200343ff800508ee0a4c0fa82df04a1003600c855901aa0016016802b04de006400281c10f9e03a4006402d80e600ac00c8005005a1544150836120e2136c34786870cde19e43b182051aaa19a418780ed035100b63d4819b005901ce3d4802b0256066c11e825e801b003400c83430036099c30185c70f110036006802b00320d0c00280b300e646540e0831500f21f3c0cd837d0332032c3c38d3309f61a1c403924304c901e600c8023016601cc00680050f9e01e40c681a280e700ac137802300e604ac0cd80cb00fa053402c802b05ad01f6015801906861e5c1a7407383360064039831b062a09243a38cfd0dbe0af4016407383360064059830f0686098c0008391248600b60158304801b00ac00c8343001a005400e816f048e00b400080730722066c06582d700e600641a1924280e7006412380a1232a01f2026c0e31e1d0106053836480570064026802b003300640658041003601cc044c4fb027101ce0498019013a01cc0028023003600441b180890dbe490c02c841b061a173c0a6809502e6419c83290510bbe184c1ad905b039e07f40778f208113022400c83370196006c2e581850e4a1eec27d82ad273e070a044c0190111024e05480198336024c10e804100e6001400c816b0082096c01184b900e60b7c32f81d704aa0d7c8be80bf01750276020801b013a066c3008138813b006c03980410046027410a8139055a004419b87ed0386001401180590ade05343079064813b01cc02080230b8a110421c843d00220d8c19b845b0fda0bd40d98819091d02560398041023e004409640938036010430a407386f2006c03983590ab501ce14780410872006c1ac844280830a64313837706f2087416f83770046019c00f821d06f20a64220853f01490016039819b0082006c00280cc8083032c27d804100360c7a044c355019501ce02080d5000b0104002858d012616a40c982310046006c04a80670112068c1bc81eb06e201cc2ef85db0146093416c4089800a163404a8093045e16a40118461034602bc2bf8603062a022408a40958082066c04a80cb09f60c8a04ac19b019613ec0028093045e0cec04e940d26ca0254081802300820c7432a82250336032c19a80410036141c0118215000a024c117823124861a640e1818b0482094c38c8174813b066c06584fb0d261edc1124095800a024c117802300820cec18e8231013e0252020c093000a010404e822f05420cec16186930aa102760208093000a07a4011809d032e1fa41bc409d80820a840028093045e1a4c8bd81d48083024c00281e900820de40208093000a07bc0f4858d045e008c00d809d069202bc2bf86bd04ce0c5439786d90162498415440b180b202da04ec1d50083024c0cd8361000a07a42c685a9032608c400d809d0d321a3436f835904be156c147812b053a110c1ef82e90636010204ec093033620ac00281e905dd024e002858d012602740089427040233440cd80b100ee07cc2c68cd1284e027a058c5510d1a201a04ec09303360274054c01b05660a5c1a3409f8d32043204ec0050b1a1d640058a4326de024c00d833d009a49643d890ad016606ba049c1f500fb09bc10e802b820e011c033400580fa024c2bb80050336032c01580e303ca0cf4049809d06fa0d9c16b409d805600140cd80cb01c6079404986df05ad024e00280e90056024c19e906f06c21a3413591f50096098a049c02b000a038c03e802303461ff4137407d8046001403e80b100b2053401585590b4a038c07481a3041e0d242fd827280fb001411985a9005601f4033833d03360424182407d804602742bf81a3067a024a015c0050cce008c015807d0152027c05880d1033641bc00883610aa20c2c11182e70256178c12e85d70bfa1a247dd90b681a3027c068836906f10346002802b013e16a4097837901c61a12058c67506da016406882ea813f02a401585a50b5202c4033837906e2027c58f80d4816302a4002802301de038c0cd8313060a016492193350b9e053419d90511f4e416c211823e815302c40cd800500561a3405880e70d2601e42d285ab0b52008c00d86e700b2173c0a68379013e0c84054837102821a343498699003614947d7862303fe34341954141800a00ac34680b101ce006c37381690b4a16a4185831b028228b406a4141813e0de2073c02300360bac0cd86e706da0164068c2e7054e0182058c68d0056169400285a9016209ac0ea836105ce)))) (q (q (ReplayFast.packedGroup 6 0x161c88b82852282109c0474069812e002c01d90f3002a00240a7808b013a01a488b409d812e198c00a4097801600ec00a818d25c6002c89e85910c124502047c00b0b4a12b455f4069875a3c1a00ac0bf00d2002c04d819b01e2023c00a817723c9023e005809b27f2066a034c10d0016026c854819a807702fc005803b013603c403180b5043e055c005809b033601a40ae8eea80c7002c04d819b01e2018c0a280698b164e0c00a92a480c7002c04d819b2152041201dc03b00c601a4005808e80d3072401d806300d2058c0058663201501a6031803b0016058c06140638076002c01e8063031a01a424c8067254d01a6005803b00d2002c01d806304c20a92031c00b0cc6057403190430392412a031c03d001606b403392192436047c3468114807702d40e9803b007a018c331815d208206b4033921924361ddc2f14063807600f40bd80b50012002c0c680650106081c0748f79010e1e8c851910c807705ec05a80cf03a602d40ae81631fc642a47ff4009817e002c04e803b0012018c05a817b03a6430485d9335002a019c04b81631ff5025e01e921902ba40e2031c00b001242f413081c9219e431499a801500ce058c7fe803d2432057481d400980c642f40048f0a80c702d410f8f088077002c01d9289033500ee051817b016a002c031828b03ce02a4067858d0462030404b85ad2642003c9fe8011007614c42b281b9083e04a423d806701623fb47aa82530175033e0b190048153002c01e8097019d028e00580a303ce02a4067d2890319030e8008261202902ee5a58303155902a614580630016163411880970b5a4c84007803b007a15940dc841f045211ec0e68b7509ee2d92051c00b0136066c0788633002a05140b18165254a3b7a04ec00b013a1c2c04e80a3045602a494490d681530274051823b0cc60cb2052c56104a6068a051c09d251242fa04ec00b031a066c05280a3217e1d4c2c68231012e41fc2d69321011a00ec3e1841f05720bf40fd809d168e0a6c0dd40a3814a002c0cd818d0322431c3a9858d0462025c2d69321011a00ec01e85650f86107c17e81b701450296005819b031a43cc86687530b1a08c404b818b0b5a4c84046803b007a3e142b287c3083e0bf4051c47b06820a6c5a340a19f8a3f2c0c88fce813b3e0c7bb81911efd025e0319306811f058c800406982ba410a015c1a92149005608f86930a99002e061800b003e029400a802b23ce4fe42a686890e9d00ae07780a9003e030c075401581be019c07780a5003e002c07680bb01864a240159097019e428c228801508ea37a403b84e725f60adc001830f280e08e4034402b814a02a400f800b0176030c0df8017000602748ed83ab002a025c22893d30d4e139a00bc1c1037e070a005c0670186002c00b8fb52146061200bc0c30142007c05480ef0355002e05080c3017606cc076800b011e02740518017004216dc00f80ef00ce00ac09181aa8057045c8ca85de802f02ec070400b8152030c005801f03f244dc88981c922c5002e05080c30cc6479c85480170016007c03381210055028600f80df035e067c05080a9038102860618583014107060df916a835f02ec04e81ae833f030c05d81b3038a023c04e81c7033e18240e041c781761cd401392c6838b030c30780ef003e09ea0e1c60922dd06ce0d9852f035d070688a81cf227106fe307860522d906ce05480ed0ac615943e185a90d6e06fc04681b2837f02342b180a9018616a407687c30ace02ec85a91131f26094c1a0829b265e2d1a0d9c0bb00860a6c03441af833e037e061801f01bd067e06192e3003e028206fc0ef01bd061600f80a901de0612070c54101c24d9a0c7c0d714d105c6824819120b5054e7768eeb04563bc2058c2b50d89023e01180a9014e067c0c785630d1a02c424e92eb08b2066c0f0861f0bb216dc07480e3011e0662058c023033e02a40cd819f031e1a340548023016e0784058869324fe187c2ef8291046608c40d680e901c605c435e87870c060a14158830905ce054c14987dc835308ac83f41a3881615ca0d0cf7704563e2a0cfc19f0152008c04d809d25c5067e05380230d261a3433193f90a9a4794854800b021a128403380fa831f02a4011818d831e06320cec1ad0b39066e19882f10662066c78c81911e49066e19881db047643920cbc2b10621064e04582af2025063e0c9817b031d064e0c981d3016a439a0c9d0f5039244620c7c18d03da0984871409781ce025a0c6c18d21e643940ec90fe831b063488b81cf227906360c8822b2249062e0458191211100161a680048313152c002418583a200120c1c281000905ce296800482d73c4400241698cb200120b0c2cd0009057e2ea800482b7063c00241498b8200120a0c46b000904be28a8004825b4cac002411f85e6001208dc4150009045610180048227157c0024111a1c20012084d297000903d6a02800481cf13f400240d5899a0012069c4cb000903462638004819b131400240cb89a20012061c44d000902ee22580048173111c00240b78dba0012058c6e5000902be28e80048153146c00240a78a260012052c5110009028e04e93208143001428d8188813b0b541c640958a1e0012049d2830fd502360d0800480fb10842be827680f312c4002407380e601e4799822b1e8501e613a823b2299) (q (ReplayFast.packedGroup 6 0x5c01e407d81a605ac23a403d803a00f4004807d07d201c203ec01d007a03a47af840b01c63e9c0048081011a414421180738632318201ec01d086201cc01e8663019d01ce1f880718c264192034d313207d01960078009010216ac005809a80c3003c0ad8008809b039c0668172808b01bc930403f815a104c97040138aaa2632000c05f0026003c000879a802f101c03e40138016017c000801300be002c07480170831008641483268027003c1f9400180be004c0108001007e16643e9403f80be004c2488021000200a436c837f07fe124405c8207001e22bc3e987730cf60112010c37f002f0ffc21a401380be004c074806100be004c07480b90135004e02f83e50b16198c00080b9040e169c01091750b6e16cc00980710cd2077c3aa40138cc60262000c20700be000405c858b0ace00841ff82c122e90006000805f0172081c0468073035a020c0138067016601340af822d00ca00fc03481791eb24e1c26b8401032a1b640d880e302e60e942ca82070cd2023c17587f524360c0c0098139002e13ec183408f816e0dd2041c3eb0135013602f80b90166107c0af86d903621664026828480e7017c1f38061819a4c4c03040698172072a030c0230425017e007800880a7003c097404387ea066a016c9fd09f231aa015c02b00f100964c184f91469007e214848b0ed90076007802c803703a403f82110109005e7cc81631fb1003e00f80d10196006c9fc8699001e06b400b859d0529005e00d8699001e034406593f9052a005c00d81ad01a2018407480ff01fa10641ff8024801f032c00d801d01a21a643488697002e023406a8067035a010c20c841f09ba0ffc2b180e300a60304034811716d200842ed85a50b0e02ac0078161018a086c9fc80cf02aa017c8134069810601a4087405385d6014c1c2404381d2007606880cb00364fe434c82948037032c068801b01aa02d4054810b0c6605540ac80df00ce06b47da8a4700e5006e06885b9019602ea00bc01f012a005c033801a802f025404e80cb01a2005c3198043035a01ca00dc09d003a005c06580d101aa0bb42ca801b1f6a05640aa80de80e7023c7878072812b032c0688094813b005c0658f9c812b4fe400b4043802e03442dc403da0b608ac832401d8196034400b80e10b72007c05440178196005c00f80950d32033c04a86990d221a5c00f80170196034406a809d00ce02940d680a3052a02c409180431f6a4abc01e821b0466169400e816d01f20c849b28205025a177c05e83252226095c7bd40b182aa4022051c6990d22032c06a81310266028c15d84f513160bac0728294814b06b406880a500ce025434c86910d2e005c06580d501620f7c35d80c701ae13d450640c7943613ec66240b1826e035c17b8c46814b032c06a8131026602940d6818f05750296098809d012a1a4400f801705d606b434c80cb01aa0aec06b8303052a08c451a40a3814a121405140a582aa401a04ec067035a025434c86910d2e005c04680d5014a04c441483df0d76027453e40a5811a03444fb80a189f2319204ec13109e60aea04ac0cb003e02ea021c0d5022e03d409140178196007c011829501a206b40a6811b012a008c00f812b011a032c071819d00c2486c0b680ff01fa027408b81251a2a162427380170466028418b811900860a6426c4017824a139c68a8143058e08dc31d81f1004209e49f78016813b03a403380230196027405282330161029600f80a4816301d408d808d0196035425486970d2208c495c82e704d602c4184826302ce1aec0c38715049e462c09e8ec109f61caa04ec067012a008c00f80cb013a08cc063409d8046007c04e40c781a2031c34b8691046200940cb92b905ce4fbc18480dd0d7626f427d8b8e81c3034406593f881bf089c76d822b1dc501ce05482eb00e609641698a2e819f05c482840c38f8a3cb205fc0d3022102be07380cd015d02ee01180a5013902d67ce80b5014b008c0528191045644d205acf9d004602760a0809d229d02a60a9829f04ea05fc82140a5828243c40ec9110814705547ff40a18b6a178204ec1cf2245025e16282c70686199a047c00b05b5020e033812280d3002c2d4841909ba10041ff819902020aac420406382c6407202ad2bf06d201aa01dcba505362b0a015c45101f50056037810c801300ac00a8009001600ec0718663014100ee0158009001600ec7e28fcf04763b5a01dc015001641b40cd402b802a00ac01d858b00aa0b2c0314055802a198c01dc02b0012002c0cd80e31f9207247e1402b802a002400580b5043e00ac0cd906d1da900ae0e980b5002a002407186631f810056004800b0136005401580b502f6038c7e3402b802a002c04d800901c60b8a00ac00b0136002430e800b013600240718fd704563f12004c0150016023c0c6806500d200ec004802b007e020c10380550342021c3d190a322ba08ac881405581d20052015c00900d200ec0478271002a002c02a81dd0056082c04b857103c61cdc8f4809d01d2068204ec0a5288643fa04bc00b011e0054971818c811f00543318015011e053c034803b0012025c83f90e50412108c2c28fb70bcd025e0058015011e053c034803b001206440c58209014a18b2047c0690076162c2c3860b225206448814069807600240ee80bf001609c404b80690b16) (ReplayFast.packedGroup 6 0xcbc31284e080230044181802a8007006c00a80030032008c6628dc9000200ae0328b108047008c325800b081a1534059829916f1006e0f080198006005408b800b00be02bc662864b017d000e00a80090b7e000c03381ad00be002c00c82bb01a6006c01780a700ee00ac54d86a70d6600fc206402b801206b40058183104d006602f801901a6006c053802f00561534228868700f212841d2803702a100be00d805f01a6002c2cd847b01d21a4c04d402b80be034c033800b00ee4f8c02f80810a55006e02f80d300ce002c00280af00fa01dc9f14019802a0064662802705322dc200cc05f0016033400c811305fe304200cc01900be033400d82ff1825006e033812300be1fb414d82ff053a0204569401985fe301a00ac0150032004403384fb00360bfc4ee401b80be034c1a880090b7e019c00580e7009a3a3c2a684510c4a1a1c19784a10f5a04ac2f180372316060403f879e8033019c0d684fb05fe262200ac067002213ec18180150eee269a00ac35b00bd004627d8067060601944d24009801e002c8ba805f092203a4008809b0f4a002c02f849101d2026c004804302124f8c0bb806f013d0046004800b00be1244074804300ce048c0088019003600549f1401b80be0e9c11080ac8033023408740118016017c24880e923550026005805f092203a404d81090d260622003c00b00e2010c027805100e20044041801b035a014c02f800b000a020403d807f01c6002425f93fd011609b4349802f0066001c87c8fd50ac2015c04380c90e221c4c8d88761050e12bc13e40078066069402f800b000e3f0c129846304320062003c05f0016015c04380c90e221c4c8d880070ec200ac079827d08fa12040a59042805f002c008808300be001404080e300121a4c03f805100a601ec25f808b01d2013c038801b1eea3d3c01c80571f0e00ac3a8922b04fe09f42c082a3094a3e22004c0e901c6017c0278011001600247a78f7300ae161413f87670e7e0834382400981c6017c0418005009e014403880110036002c0048fc31f7a00d42c2805d04fe1d7c8d8802b0d263f52004c05f0016015c017827f0d1a0022017c0870ebe1d848d8871301921a4c138805f001642f486980350057118c017401b80be002c79680e301d23f3c7c18057010e00ac00d90cc8057002c02f8f2d21e603a47c180e31f9e021c02b807f00f6020402984bf27fa022c136856101921c448f493568037161401e401180e2006c0058145002200ec02780e301d200ac0ae805b00be002c16790cd1f9e3e0c0398585010e4272015c0710036004401d805100d2013c02f800b1f4240ec02b84270b0a1c1482b873d0e960a0c23e81470d92015495e401b802200ec028806900e2013c020801b00be01ec005802b219a404c2c2805d035a038c0748fcf1f061c14138808700621cf40d3874b01e65124141402b80be002c0b18ffd0b0a01740d680e31f2e109c38290190e7a1d2c141847d08fe053403186c905c201ac95e401b835a017c03f807b24c2019c024802a802301c402f800b002202040214011809601b4041858d007601c40288053009e002c9fe8759094a06b400d8387270a17bc061800b0116017c00890f30326158401c81bd0e6247ac75084f1050d0046008800b00c611fc03a8046803701c400592eb027e010c00d805e8097020c01d807100be002c0a2808100f603049fe80110096002c0a2807581c6085a025c05f001601c40a2808100760144034868d0946051c023caaf05322bba01dc07100be002c1f9803b008301c4005804280770144034808f00ea014c02f800b00f601fc2de804b01c603a41a18047012a0374020808501b200ec34980968077014403482070d1a02340338071001603dc0158147007501060138040812b161c2fd404786860a1402392172335023e0058219011501d6046808306060a5c03a408380e2140402f407580a201a40f08b5106022cac17d8b370542081c346869302fa0c241ef91f500da06b427b811d00022d1a034c00b00d101ce2c282d080e30144005802300d3001479a405380be002c0b7816d010a33c2028c15900ea002c02180510046005a028c05f01a6033400581ad00ce008c1c3921901b5013e00580510016013c7918165222d01460119122809f0014011800b009e002c88b805f00fe0014346815d02c6412c80581ad00ce00ac90d402f8aba0a1a004c5850b024352002c00f00120014005800f005e451c317800b005e003c8a38067035a002403f8094807b09fc13892f0805f002c007800900fe019c0d6803d00a601440b1802e800b0fa400240518c264092002c009000a002c07180e900fe020403381ad011a020c0478099081601cc249807100a211f402980688133002403f800b00ce06b48a38051012b058c029901e811f002400580e900fe019c0d68f8f00a2058c0298f568107002403f800b00ce06b4884805102c6014c80440718016038c0d6849300a2058c90d901f1f36108c808406982c6402480f90111eae3e6c20582c880a7486c08f921880a3057400b403d807a013e1f9805e807b017c00b83e307d20574017d1470c26457a00bc0170016416a00bd04900e218448338431002e41ac0299216802f01c401e8051000a3bdc017804d002e013c034905080a301c4218823b019e198c77b401780a2))) (q (ReplayFast.packedGroup 4 0xe04681ad000229cc03384f913190006001808d001a04e427d8000801b003c006806700210006001808d00ce06b400080150026003c033808d035a2634005811313fa1fb44f940158002002c0b440098732108c00340018002000c0468139001216fc033800b001e04bc4fe80190f5a13cc19989f513a6192c00a401980ce023400181ad131a0d7c8c0938b13e50006001808d0272019c0d6898d00161894007812f13fa00544fa862b13a601944cf800113e6372400987ec802b003c001808d00ce017c239835b08a600044cf4003802a000c033830300ca006427989aa803313d400140158006117c033800f0023045c0f08123000a3fda001c0030d5e009c14c82ff06060194215400d8012017c00580d3036a00a43ea800501d21acc27040038006004400a847d001a4e4414c82ff0e3e1c6c18180190036052426e805f01a60d6c3878ad880370bfc3258b348033017c0698067001611ec2068103012202cc1218175071d003602f80d30012002c00c840d01d2026c2b1800c8033017c00481ad0ad200340408a3b0c720002006c05f01a600240d6800b001a1f5404d813501e202cc52591a7051a024c529401580be019c0d684fb002a0a4c17c8303130e262c32f8982802b017c06984fb001216fc033939105321c7c1c787af0166) (q (ReplayFast.packedGroup 3 0x244f940058006019c0028299071e009c032813a800b000c00080670606019427b89a2800700340008003001604c4002808d001e001c3f68c6a800f0014005800d001e00040018131011a019c0168437000e0e64001835f0bd2007a007c001011a13e4630400d800a0032005c0050016003c0b480108013000c2f4939f231210dc3dc8009024d0046002808d0111003e000808d0141003604681ad00b2046c05b8021029a005a002c005001605a40064005800a0784006c30305fe0be40328299052613ec56c8ab315ce041c5634005800a00740078005035a002c7fb80450085000e0d680030002019c18180650049) (ReplayFast.packedGroup 0 0xc0008067011a00144f8806113fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38392 : (runProg 6 (evenMask 217) (s38392,get4 s38392 0) p38392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h46 h56 h64 h72 h76 h80 h88 h98 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38392 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4172,(R Z7249 u98 98),(R u1 Z3 1)⟩,⟨Z985,(R Z5149 u103 103),Z985,Z985⟩,⟨(R u109 Z1906 109),Z5620,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2839 u103 103),(R Z6398 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z186 72),Z4343,(R Z7525 u98 98),(R u72 Z186 72)⟩,⟨(R Z1195 u88 88),Z5270,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2198,Z5741,Z2198,Z2198⟩,⟨Z3042,Z6618,Z3042,Z3042⟩⟩,⟨⟨Z455,Z4527,(R Z7749 u98 98),Z455⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5380,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2412 109),Z6014,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3353,Z6799,Z3353,Z3353⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4732,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5508,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z6180,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3765,Z7004,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4212,Z7274,(R u65 Z31 65)⟩,⟨(R u28 Z1004 28),Z5177,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1983,Z5654,Z1983,Z1983⟩,⟨(R u113 Z2933 113),Z6438,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4382,Z7544,(R u72 Z276 72)⟩,⟨(R u93 Z1281 93),Z5313,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2238,Z5782,Z2238,Z2238⟩,⟨(R u124 (R Z3102 u92 92) 124),Z6654,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4567,Z7774,(R Z507 u76 76)⟩,⟨(R u93 Z1496 93),Z5424,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),Z6050,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3463,(R (R Z6847 u64 64) u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5078,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1789,(R Z5534 u103 103),Z1789,Z1789⟩,⟨(R Z2652 u60 60),Z6220,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3855,Z7060,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4260,(R Z7353 u98 98),(R u65 Z66 65)⟩,⟨Z1042,Z5212,Z1042,Z1042⟩,⟨(R u56 Z2044 56),Z5678,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2983 124),(R Z6554 u98 98),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z314,(R Z4439 u103 103),(R Z7591 u98 98),Z314⟩,⟨(R Z1354 u92 92),Z5333,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2270,(R Z5831 u103 103),Z2270,Z2270⟩,⟨Z3211,Z6694,Z3211,Z3211⟩⟩,⟨⟨Z555,Z4616,Z7799,Z555⟩,⟨(R u93 Z1530 93),Z5449,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),Z6092,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3540,Z6869,Z3540,Z3540⟩⟩,⟨⟨Z920,Z5104,Z920,Z920⟩,⟨Z1824,Z5558,Z1824,Z1824⟩,⟨(R u56 Z2736 56),Z6266,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z4124,(R Z7128 u98 98),Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4296,Z7379,(R u65 Z116 65)⟩,⟨Z1140,Z5245,Z1140,Z1140⟩,⟨(R u46 Z2147 46),(R Z5717 u103 103),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R Z3021 u60 60),Z6586,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u72 Z383 72),Z4472,(R Z7631 u64 64),(R u72 Z383 72)⟩,⟨Z1405,Z5356,Z1405,Z1405⟩,⟨(R u109 Z2324 109),Z5974,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3302 124),Z6757,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4667,Z7824,(R u12 Z580 12)⟩,⟨(R u93 Z1580 93),Z5472,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),Z6138,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3645,Z6946,Z3645,Z3645⟩⟩,⟨⟨Z958,Z5125,Z958,Z958⟩,⟨Z1850,Z5599,Z1850,Z1850⟩,⟨Z2785,(R Z6364 u98 98),Z2785,Z2785⟩,⟨Z4146,Z7175,Z4146,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4187,(R (R Z7256 u64 64) u98 98),(R u1 Z18 1)⟩,⟨(R u24 Z990 24),Z5156,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1936,(R Z5627 u103 103),Z1936,Z1936⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6414,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4352,Z7532,(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),Z5278,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2212 u41 41) u47 47),Z5752,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨(R u124 Z3080 124),(R Z6628 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u12 Z471 12),Z4536,(R (R Z7753 u64 64) u98 98),(R u12 Z471 12)⟩,⟨(R u93 Z1484 93),Z5385,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2433 u103 103),Z6022,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3373,(R Z6808 u98 98),Z3373,Z3373⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z5060,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1723,Z5512,Z1723,Z1723⟩,⟨(R u113 Z2603 113),(R Z6196 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3794,Z7014,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4223 u103 103),(R Z7291 u64 64),(R u1 Z36 1)⟩,⟨(R u24 Z1008 24),Z5192,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z1998 u37 37) u47 47),Z5658,(R (R Z1998 u37 37) u47 47),(R (R Z1998 u37 37) u47 47)⟩,⟨Z2963,(R Z6446 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u72 Z284 72),Z4387,Z7550,(R u72 Z284 72)⟩,⟨(R u93 Z1293 93),Z5318,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2242,(R Z5794 u103 103),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6662,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z511 u76 76),Z4587,Z7778,(R Z511 u76 76)⟩,⟨Z1500,Z5431,Z1500,Z1500⟩,⟨(R u49 Z2498 49),Z6066,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3488,Z6853,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5083,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1811,Z5540,Z1811,Z1811⟩,⟨(R u124 Z2669 124),Z6228,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3866,Z7082,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,Z4270,(R (R Z7361 u64 64) u98 98),Z88⟩,⟨(R u93 Z1077 93),Z5217,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u72 Z2069 72),Z5688,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z2987 124),(R Z6562 u98 98),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z323 u8 8),Z4447,Z7599,(R Z323 u8 8)⟩,⟨Z1358,Z5339,Z1358,Z1358⟩,⟨(R u124 Z2276 124),Z5852,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3242,Z6702,Z3242,Z3242⟩⟩,⟨⟨(R Z559 u76 76),(R Z4624 u103 103),Z7803,(R Z559 u76 76)⟩,⟨(R u93 Z1534 93),(R Z5456 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),Z6102,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3589,(R Z6880 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z924,Z5108,Z924,Z924⟩,⟨Z1828,Z5566,Z1828,Z1828⟩,⟨Z2754,Z6274,Z2754,Z2754⟩,⟨Z4130,Z7137,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4318,Z7393,(R u65 Z126 65)⟩,⟨(R Z1145 u88 88),Z5249,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u46 Z2154 46),Z5723,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3025,Z6594,Z3025,Z3025⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4492,(R Z7736 u98 98),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1409 u92 92),Z5363,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u46 (R u45 Z2330 45) 46),(R Z5990 u98 98),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3317,Z6765,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4675,Z7833,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),Z5479,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),Z6148,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3680,Z6952,Z3680,Z3680⟩⟩,⟨⟨Z967,Z5129,Z967,Z967⟩,⟨Z1854,Z5603,Z1854,Z1854⟩,⟨(R u56 Z2795 56),Z6372,(R u56 Z2795 56),(R u56 Z2795 56)⟩,⟨Z4150,(R Z7187 u64 64),Z4150,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4195,(R Z7264 u64 64),(R u65 Z22 65)⟩,⟨(R u24 Z996 24),Z5163,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1953,Z5636,Z1953,Z1953⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6422,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z247,Z4370,Z7536,Z247⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5291 u103 103),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2223,(R Z5763 u103 103),Z2223,Z2223⟩,⟨(R u124 Z3086 124),Z6636,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z491,Z4551,(R (R Z7758 u64 64) u98 98),Z491⟩,⟨(R u93 Z1488 93),Z5401,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2470 80),Z6030,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3384,Z6813,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5064,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1734,Z5521,Z1734,Z1734⟩,⟨(R u113 Z2613 113),Z6204,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3826,(R Z7026 u64 64),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4235,Z7312,(R u1 Z40 1)⟩,⟨Z1025,Z5197,Z1025,Z1025⟩,⟨Z2030,Z5666,Z2030,Z2030⟩,⟨(R Z2970 u60 60),(R Z6538 u98 98),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z288 72),Z4403,Z7555,(R u72 Z288 72)⟩,⟨(R u28 Z1322 28),Z5322,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2247,Z5800,Z2247,Z2247⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6670 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4592 u103 103),Z7782,(R u12 Z519 12)⟩,⟨(R u29 Z1505 29),Z5436,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z6074,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,Z6858,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5090,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,Z5544,Z1815,Z1815⟩,⟨(R u49 Z2682 49),Z6242,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3875,Z7088,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4278,(R Z7369 u64 64),(R u1 Z92 1)⟩,⟨Z1095,(R Z5227 u103 103),Z1095,Z1095⟩,⟨(R u109 Z2110 109),Z5701,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2991,Z6570,Z2991,Z2991⟩⟩,⟨⟨(R u72 Z329 72),Z4452,Z7608,(R u72 Z329 72)⟩,⟨(R u28 Z1369 28),Z5343,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u124 Z2285 124),Z5954,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3260,(R Z6710 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R Z563 u76 76),(R Z4632 u103 103),Z7808,(R Z563 u76 76)⟩,⟨(R u29 Z1556 29),Z5462,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),Z6114,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3632,Z6901,Z3632,Z3632⟩⟩,⟨⟨Z929,Z5114,Z929,Z929⟩,⟨Z1832,Z5579,Z1832,Z1832⟩,⟨Z2777,Z6284,Z2777,Z2777⟩,⟨Z4135,Z7146,Z4135,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4331,Z7493,(R u65 Z130 65)⟩,⟨(R u24 Z1154 24),Z5258,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2178,(R Z5727 u103 103),Z2178,Z2178⟩,⟨(R u124 Z3030 124),Z6602,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4508,(R (R Z7740 u64 64) u98 98),(R (R u72 Z402 72) u88 88)⟩,⟨(R u28 Z1414 28),Z5368,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u46 (R u45 Z2334 45) 46),Z5998,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3325,Z6773,Z3325,Z3325⟩⟩,⟨⟨Z671,Z4691,(R Z7847 u64 64),Z671⟩,⟨(R u93 Z1594 93),Z5488,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2575,Z6158,Z2575,Z2575⟩,⟨Z3719,(R Z6958 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z971,Z5139,Z971,Z971⟩,⟨Z1864,(R Z5609 u103 103),Z1864,Z1864⟩,⟨Z2807,Z6380,Z2807,Z2807⟩,⟨(R Z4159 u103 103),Z7207,(R Z4159 u103 103),(R Z4159 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4204,Z7268,(R u65 Z26 65)⟩,⟨(R u28 (R u24 Z1000 24) 28),(R Z5170 u103 103),(R u28 (R u24 Z1000 24) 28),(R u28 (R u24 Z1000 24) 28)⟩,⟨(R (R Z1972 u98 98) u110 110),Z5645,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u49 Z2895 49),Z6430,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z268 u8 8),Z4378,Z7540,(R Z268 u8 8)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5298,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2233,Z5769,Z2233,Z2233⟩,⟨(R u124 Z3095 124),Z6646,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z503,(R Z4559 u103 103),Z7770,Z503⟩,⟨(R u93 Z1492 93),Z5418,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2480 80),Z6038,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3451,(R Z6841 u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5073,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1765,Z5527,Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z6212,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3848,Z7049,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4254,(R Z7322 u98 98),(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),Z5203,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2035,(R Z5672 u103 103),Z2035,Z2035⟩,⟨(R u124 Z2975 124),(R Z6546 u98 98),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z292,Z4428,(R Z7565 u64 64),Z292⟩,⟨Z1342,Z5329,Z1342,Z1342⟩,⟨(R u12 Z2255 12),Z5816,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3206,Z6680,Z3206,Z3206⟩⟩,⟨⟨Z531,Z4600,(R Z7793 u64 64),Z531⟩,⟨(R u29 Z1510 29),Z5444,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2511 113),Z6084,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3501,Z6864,Z3501,Z3501⟩⟩,⟨⟨Z905,Z5097,Z905,Z905⟩,⟨Z1820,Z5550,Z1820,Z1820⟩,⟨(R u113 Z2719 113),Z6258,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3884,Z7093,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4288,Z7375,(R u1 Z102 1)⟩,⟨Z1114,Z5237,Z1114,Z1114⟩,⟨(R u109 Z2122 109),Z5711,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3011,Z6578,Z3011,Z3011⟩⟩,⟨⟨Z343,Z4466,(R Z7617 u64 64),Z343⟩,⟨Z1380,Z5350,Z1380,Z1380⟩,⟨(R u109 Z2320 109),Z5962,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3293,Z6748,Z3293,Z3293⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4652,(R Z7816 u64 64),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1566 29),Z5466,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2528 49),(R Z6130 u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3639,Z6918,Z3639,Z3639⟩⟩,⟨⟨Z933,(R Z5119 u103 103),Z933,Z933⟩,⟨Z1836,Z5589,Z1836,Z1836⟩,⟨(R Z2781 u120 120),(R Z6292 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z4140,Z7154,Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4336,(R Z7500 u64 64),(R u72 Z173 72)⟩,⟨Z1167,Z5262,Z1167,Z1167⟩,⟨(R (R Z2187 u98 98) u110 110),Z5733,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u124 Z3034 124),Z6610,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4519,(R Z7745 u98 98),(R u65 Z440 65)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z5374 u103 103),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6006,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3333,Z6793,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z709 80),Z4704,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u80 Z1642 80),Z5497,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2579 49),(R Z6168 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3758,(R Z6995 u98 98),Z3758,Z3758⟩⟩,⟨⟨Z981,Z5143,Z981,Z981⟩,⟨(R Z1868 u98 98),Z5616,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2835 u120 120),Z6388,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z4167,Z7213,Z4167,Z4167⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4182,(R Z7250 u98 98),(R u1 Z5 1)⟩,⟨Z986,Z5151,Z986,Z986⟩,⟨(R u109 Z1917 109),Z5623,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2843 56),(R Z6400 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z191 u76 76),Z4344,(R Z7529 u98 98),(R Z191 u76 76)⟩,⟨(R Z1196 u88 88),Z5272,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2199,Z5742,Z2199,Z2199⟩,⟨Z3044,Z6620,Z3044,Z3044⟩⟩,⟨⟨Z459,Z4528,(R Z7750 u98 98),Z459⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5381,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2420 109),Z6016,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3357,Z6800,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z5057,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5509,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),Z6182,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3767,Z7009,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4215,(R Z7277 u64 64),(R u65 Z32 65)⟩,⟨Z1005,Z5181,Z1005,Z1005⟩,⟨Z1984,(R Z5655 u103 103),Z1984,Z1984⟩,⟨Z2942,Z6440,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z277 72),Z4383,(R Z7545 u64 64),(R u72 Z277 72)⟩,⟨(R u93 Z1286 93),Z5314,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2239,Z5788,Z2239,Z2239⟩,⟨(R u124 (R Z3103 u92 92) 124),Z6656,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R Z508 u76 76),Z4568,(R Z7775 u64 64),(R Z508 u76 76)⟩,⟨(R u93 Z1497 93),Z5425,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2494 49),Z6052,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3464,Z6848,Z3464,Z3464⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5079,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1791,Z5535,Z1791,Z1791⟩,⟨(R u124 Z2662 124),Z6222,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3856,Z7061,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4262,(R Z7354 u98 98),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),Z5213,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u56 Z2047 56),Z5679,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2984 124),(R Z6556 u98 98),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z320,(R Z4440 u103 103),(R (R Z7596 u64 64) u98 98),Z320⟩,⟨(R Z1355 u92 92),Z5334,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u124 Z2271 124),Z5838,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6696,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z556,Z4619,Z7800,Z556⟩,⟨(R u93 Z1531 93),Z5452,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),Z6094,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3546,Z6872,Z3546,Z3546⟩⟩,⟨⟨Z921,Z5105,Z921,Z921⟩,⟨Z1825,(R Z5559 u103 103),Z1825,Z1825⟩,⟨(R u56 Z2748 56),Z6268,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z4126,(R Z7129 u98 98),Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4306,(R Z7382 u64 64),(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),Z5246,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2150,Z5718,Z2150,Z2150⟩,⟨(R Z3022 u60 60),Z6588,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4474,(R Z7733 u98 98),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1406,Z5357,Z1406,Z1406⟩,⟨(R u109 Z2325 109),Z5976,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3303 124),Z6758,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4668,(R Z7826 u64 64),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1581 93),(R Z5473 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z6140,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3647,(R Z6949 u98 98),Z3647,Z3647⟩⟩,⟨⟨Z959,Z5126,Z959,Z959⟩,⟨Z1851,(R Z5600 u103 103),Z1851,Z1851⟩,⟨(R Z2786 u120 120),Z6366,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z4147,(R Z7178 u98 98),Z4147,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4188,Z7257,(R u65 Z19 65)⟩,⟨(R u28 Z991 28),Z5158,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1937,(R Z5630 u103 103),Z1937,Z1937⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6416,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4362,Z7533,(R u65 Z227 65)⟩,⟨Z1200,Z5279,Z1200,Z1200⟩,⟨(R (R Z2215 u41 41) u47 47),(R Z5753 u103 103),(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨(R u124 Z3081 124),Z6630,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u12 Z472 12),Z4546,(R Z7754 u98 98),(R u12 Z472 12)⟩,⟨(R u93 Z1485 93),Z5388,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,Z6024,Z2435,Z2435⟩,⟨Z3375,Z6810,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z755 80),Z5061,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1729,Z5514,Z1729,Z1729⟩,⟨(R u113 Z2604 113),Z6198,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3799,Z7016,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4227,Z7307,(R u1 Z37 1)⟩,⟨(R u28 Z1009 28),Z5193,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R (R Z1999 u37 37) u47 47),Z5661,(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨Z2965,(R Z6448 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u72 Z285 72),Z4388,(R Z7551 u64 64),(R u72 Z285 72)⟩,⟨(R u93 Z1299 93),(R Z5319 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2243,(R Z5795 u103 103),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6664,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z512,Z4588,Z7779,Z512⟩,⟨(R u29 Z1502 29),Z5432,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2502 49),Z6068,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3489,(R Z6855 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5086,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u103 103),Z5541,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u124 Z2674 124),(R Z6230 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3868,(R Z7085 u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4272,Z7362,(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z5220,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u72 Z2071 72),Z5691,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2988 124),(R Z6564 u98 98),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z324 u8 8),Z4448,(R Z7604 u64 64),(R Z324 u8 8)⟩,⟨(R Z1359 u92 92),Z5340,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2279,Z5855,Z2279,Z2279⟩,⟨Z3246,Z6704,Z3246,Z3246⟩⟩,⟨⟨(R Z560 u76 76),(R Z4627 u103 103),Z7804,(R Z560 u76 76)⟩,⟨(R u93 Z1535 93),Z5457,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2520 113),Z6104,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3591,(R Z6882 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z925,Z5109,Z925,Z925⟩,⟨Z1829,Z5570,Z1829,Z1829⟩,⟨Z2768,Z6276,Z2768,Z2768⟩,⟨Z4131,Z7138,Z4131,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4322,(R Z7394 u64 64),(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),Z5251,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,Z5724,Z2156,Z2156⟩,⟨(R u124 Z3026 124),Z6596,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u72 Z392 72),Z4495,(R Z7737 u98 98),(R u72 Z392 72)⟩,⟨(R Z1410 u92 92),Z5364,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z5992 u98 98),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3318,(R Z6769 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4676,(R Z7836 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1591 93),Z5480,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),Z6150,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3684,Z6953,Z3684,Z3684⟩⟩,⟨⟨Z968,Z5133,Z968,Z968⟩,⟨Z1861,Z5606,Z1861,Z1861⟩,⟨(R u56 Z2796 56),Z6374,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z4151,Z7202,Z4151,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4196,Z7265,(R u65 Z23 65)⟩,⟨(R u28 Z997 28),Z5164,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1960,Z5637,Z1960,Z1960⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6424,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z255,Z4372,Z7537,Z255⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5293,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2224,(R Z5766 u103 103),Z2224,Z2224⟩,⟨(R u124 Z3089 124),Z6638,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z492,Z4553,(R (R Z7762 u64 64) u98 98),Z492⟩,⟨(R u93 Z1489 93),Z5410,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2471 80),Z6032,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3385,(R Z6817 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z806 80),Z5066,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1735,Z5522,Z1735,Z1735⟩,⟨(R u113 Z2614 113),Z6206,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3830,(R Z7030 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4247,Z7313,(R u1 Z41 1)⟩,⟨Z1031,Z5198,Z1031,Z1031⟩,⟨Z2031,Z5667,Z2031,Z2031⟩,⟨Z2971,(R Z6540 u98 98),Z2971,Z2971⟩⟩,⟨⟨(R u72 Z289 72),Z4415,(R Z7556 u64 64),(R u72 Z289 72)⟩,⟨(R u28 Z1323 28),Z5325,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u12 Z2249 12),Z5801,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3195,(R Z6672 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u12 Z522 12),Z4595,Z7785,(R u12 Z522 12)⟩,⟨(R u29 Z1507 29),Z5438,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z6078,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,Z6861,Z3496,Z3496⟩⟩,⟨⟨Z883,Z5091,Z883,Z883⟩,⟨(R Z1817 u103 103),Z5545,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),Z6244,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3880,Z7089,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4279,Z7370,(R u1 Z99 1)⟩,⟨(R u24 Z1107 24),Z5233,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2115 109),Z5708,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2992,Z6572,Z2992,Z2992⟩⟩,⟨⟨(R u72 Z332 72),Z4462,Z7609,(R u72 Z332 72)⟩,⟨(R u28 Z1370 28),Z5345,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R Z2290 u76 76),Z5956,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3261,(R Z6712 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u12 Z567 12),(R Z4643 u103 103),(R Z7811 u64 64),(R u12 Z567 12)⟩,⟨(R u29 Z1557 29),Z5463,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2525 49),Z6116,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3633,Z6903,Z3633,Z3633⟩⟩,⟨⟨Z930,Z5116,Z930,Z930⟩,⟨Z1833,Z5580,Z1833,Z1833⟩,⟨Z2778,Z6286,Z2778,Z2778⟩,⟨Z4136,Z7148,Z4136,Z4136⟩⟩⟩,⟨⟨⟨Z139,Z4332,Z7494,Z139⟩,⟨(R u24 Z1155 24),Z5259,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z5730 u103 103),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u124 Z3031 124),Z6604,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z406,Z4515,(R Z7741 u98 98),Z406⟩,⟨(R u28 Z1415 28),Z5371,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u46 (R u45 Z2335 45) 46),Z6000,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3326,Z6774,Z3326,Z3326⟩⟩,⟨⟨Z688,Z4692,(R Z7850 u64 64),Z688⟩,⟨(R u93 Z1595 93),Z5489,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2576 49),Z6162,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3722,Z6963,Z3722,Z3722⟩⟩,⟨⟨Z972,(R Z5140 u103 103),Z972,Z972⟩,⟨(R Z1865 u98 98),Z5610,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2828,Z6382,Z2828,Z2828⟩,⟨(R Z4160 u103 103),Z7208,(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4207,Z7269,(R u65 Z27 65)⟩,⟨(R u24 Z1001 24),Z5172,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1974 u110 110),Z5646,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u113 Z2921 113),Z6432,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4379,Z7541,(R Z269 u8 8)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5301,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2235,Z5773,Z2235,Z2235⟩,⟨(R u124 Z3099 124),Z6648,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z504,(R Z4560 u103 103),Z7771,Z504⟩,⟨(R u93 Z1493 93),Z5419,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2481 80),Z6040,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3452,(R Z6842 u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5074,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1770,Z5531,Z1770,Z1770⟩,⟨Z2626,Z6214,Z2626,Z2626⟩,⟨Z3850,(R Z7052 u64 64),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4256,Z7324,(R u65 Z62 65)⟩,⟨(R Z1039 u92 92),Z5206,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u56 Z2036 56),Z5673,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u124 Z2976 124),(R Z6548 u98 98),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z293,Z4430,(R Z7588 u98 98),Z293⟩,⟨Z1350,Z5330,Z1350,Z1350⟩,⟨(R u12 Z2257 12),(R Z5817 u103 103),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3207 u110 110),(R Z6688 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z550,Z4603,(R Z7795 u64 64),Z550⟩,⟨(R u93 Z1527 93),Z5445,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),Z6086,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,Z6865,Z3503,Z3503⟩⟩,⟨⟨Z906,Z5101,Z906,Z906⟩,⟨Z1821,(R Z5551 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2720 113),Z6260,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3885,(R Z7094 u64 64),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4292,(R Z7376 u64 64),(R u1 Z103 1)⟩,⟨Z1127,Z5238,Z1127,Z1127⟩,⟨(R u109 Z2128 109),Z5712,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3012,Z6580,Z3012,Z3012⟩⟩,⟨⟨(R Z352 u103 103),Z4467,(R Z7622 u64 64),(R Z352 u103 103)⟩,⟨Z1400,Z5352,Z1400,Z1400⟩,⟨(R u109 Z2321 109),Z5964,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3294,(R Z6754 u98 98),Z3294,Z3294⟩⟩,⟨⟨(R u12 Z574 12),Z4654,Z7818,(R u12 Z574 12)⟩,⟨(R u29 Z1567 29),Z5467,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),(R Z6132 u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3641,Z6924,Z3641,Z3641⟩⟩,⟨⟨Z934,Z5120,Z934,Z934⟩,⟨Z1837,Z5593,Z1837,Z1837⟩,⟨(R Z2782 u120 120),Z6350,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z4142,(R Z7157 u64 64),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4338 u103 103),(R Z7522 u98 98),(R u72 Z174 72)⟩,⟨Z1174,Z5263,Z1174,Z1174⟩,⟨(R (R Z2188 u98 98) u110 110),Z5736,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u124 Z3035 124),Z6612,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4520,(R Z7746 u98 98),(R u65 Z441 65)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5375,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u46 (R u45 Z2339 45) 46),Z6008,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3335,(R Z6796 u98 98),Z3335,Z3335⟩⟩,⟨⟨Z714,Z4707,Z714,Z714⟩,⟨(R u80 Z1648 80),Z5498,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2586 49),Z6170,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3760,(R (R Z7000 u64 64) u98 98),Z3760,Z3760⟩⟩,⟨⟨Z982,Z5146,Z982,Z982⟩,⟨Z1869,(R Z5617 u103 103),Z1869,Z1869⟩,⟨(R (R Z2836 u103 103) u120 120),Z6392,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z4168,(R Z7217 u98 98),Z4168,Z4168⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4183,(R Z7251 u98 98),(R u1 Z8 1)⟩,⟨Z988,Z5152,Z988,Z988⟩,⟨(R Z1920 u103 103),Z5624,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6410 u98 98),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z194,Z4347,(R (R Z7530 u64 64) u98 98),Z194⟩,⟨(R Z1197 u88 88),Z5275,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,Z5745,Z2209,Z2209⟩,⟨Z3051,Z6622,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z460 12),Z4531,(R Z7751 u98 98),(R u12 Z460 12)⟩,⟨(R (R u28 Z1435 28) u60 60),(R Z5382 u103 103),(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u109 Z2421 109),Z6018,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3359,Z6801,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5058,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5510,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),Z6184,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3774,Z7011,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4216,(R Z7282 u64 64),(R u65 Z34 65)⟩,⟨(R u28 (R u24 Z1006 24) 28),Z5185,(R u28 (R u24 Z1006 24) 28),(R u28 (R u24 Z1006 24) 28)⟩,⟨Z1987,Z5656,Z1987,Z1987⟩,⟨Z2946,Z6442,Z2946,Z2946⟩⟩,⟨⟨Z281,Z4384,Z7546,Z281⟩,⟨(R u93 Z1287 93),Z5316,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2240,(R Z5789 u103 103),Z2240,Z2240⟩,⟨(R u124 (R Z3104 u92 92) 124),Z6658,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4583,Z7776,(R Z509 u76 76)⟩,⟨(R u93 Z1498 93),Z5426,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2496 49),(R Z6062 u98 98),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3465,Z6849,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5081,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,Z5536,Z1799,Z1799⟩,⟨(R u124 Z2663 124),Z6224,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3857,Z7064,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4265,(R Z7355 u98 98),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),Z5215,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2052 u8 8),(R Z5682 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u124 Z2985 124),(R Z6558 u98 98),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4442,Z7597,(R Z321 u8 8)⟩,⟨(R Z1356 u92 92),Z5335,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2273,Z5841,Z2273,Z2273⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6698 u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z557,Z4620,Z7801,Z557⟩,⟨(R u93 Z1532 93),Z5454,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),(R Z6098 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3547,(R Z6873 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z922,Z5106,Z922,Z922⟩,⟨Z1826,(R Z5560 u103 103),Z1826,Z1826⟩,⟨(R u56 Z2749 56),Z6270,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z4127,(R Z7130 u98 98),Z4127,Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4314,(R Z7387 u64 64),(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),Z5247,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2151,Z5719,Z2151,Z2151⟩,⟨(R Z3023 u60 60),Z6590,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 Z386 72),Z4476,(R Z7734 u98 98),(R u72 Z386 72)⟩,⟨(R Z1407 u92 92),Z5358,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2326 109),Z5978,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3309 124),Z6760,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4671,(R Z7829 u64 64),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1582 93),Z5474,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),Z6142,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3649,Z6950,Z3649,Z3649⟩⟩,⟨⟨Z960,Z5127,Z960,Z960⟩,⟨Z1852,Z5601,Z1852,Z1852⟩,⟨Z2787,Z6368,Z2787,Z2787⟩,⟨Z4148,Z7180,Z4148,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4192,Z7258,(R u65 Z20 65)⟩,⟨(R u28 (R u24 Z994 24) 28),Z5159,(R u28 (R u24 Z994 24) 28),(R u28 (R u24 Z994 24) 28)⟩,⟨Z1940,Z5632,Z1940,Z1940⟩,⟨(R u56 Z2852 56),Z6418,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4363,Z7534,(R u65 Z232 65)⟩,⟨(R u24 Z1203 24),Z5283,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2217,Z5760,Z2217,Z2217⟩,⟨(R u124 Z3083 124),Z6632,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u12 Z475 12),Z4547,(R Z7755 u98 98),(R u12 Z475 12)⟩,⟨(R u93 Z1486 93),Z5389,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6026 u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3378,Z6811,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z757 80),Z5062,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1730,Z5516,Z1730,Z1730⟩,⟨(R u113 Z2605 113),Z6200,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3800,Z7017,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4228,(R Z7310 u98 98),(R u1 Z38 1)⟩,⟨Z1018,Z5194,Z1018,Z1018⟩,⟨(R (R Z2001 u37 37) u47 47),Z5662,(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨(R Z2968 u60 60),(R Z6534 u98 98),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4390 u103 103),Z7553,(R u72 Z286 72)⟩,⟨Z1307,Z5320,Z1307,Z1307⟩,⟨Z2244,Z5796,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6666,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4590 u103 103),Z7780,(R u12 Z513 12)⟩,⟨(R u29 Z1503 29),Z5433,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2505 49),Z6070,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3491,Z6856,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5088,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1813 u103 103),Z5542,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2677 u120 120),(R Z6232 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3873,Z7086,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4276,Z7363,(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),Z5224,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u72 Z2074 72),Z5693,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2989,(R (R Z6566 u64 64) u98 98),Z2989,Z2989⟩⟩,⟨⟨(R Z325 u8 8),Z4450,Z7605,(R Z325 u8 8)⟩,⟨Z1360,Z5341,Z1360,Z1360⟩,⟨(R u124 Z2280 124),Z5862,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3258,(R Z6706 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z561 u76 76),(R Z4628 u103 103),Z7806,(R Z561 u76 76)⟩,⟨(R u93 Z1536 93),Z5458,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2521 113),Z6106,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3613,Z6887,Z3613,Z3613⟩⟩,⟨⟨Z926,Z5110,Z926,Z926⟩,⟨Z1830,Z5572,Z1830,Z1830⟩,⟨Z2769,Z6278,Z2769,Z2769⟩,⟨Z4132,(R Z7144 u64 64),Z4132,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4326,(R Z7491 u98 98),(R u65 Z128 65)⟩,⟨Z1148,Z5253,Z1148,Z1148⟩,⟨Z2166,(R Z5725 u103 103),Z2166,Z2166⟩,⟨(R u124 Z3028 124),(R Z6598 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4496,(R Z7738 u98 98),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1411 u92 92),Z5366,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u46 (R u45 Z2332 45) 46),Z5994,(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3319,Z6771,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4687,(R Z7839 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1592 93),(R Z5482 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),Z6154,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3688,Z6954,Z3688,Z3688⟩⟩,⟨⟨Z969,Z5136,Z969,Z969⟩,⟨Z1862,Z5607,Z1862,Z1862⟩,⟨(R u56 Z2797 56),Z6376,(R u56 Z2797 56),(R u56 Z2797 56)⟩,⟨Z4152,(R Z7205 u98 98),Z4152,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4202,Z7266,(R u65 Z24 65)⟩,⟨(R u28 Z998 28),(R Z5165 u103 103),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1966,Z5638,Z1966,Z1966⟩,⟨(R (R u56 Z2861 56) u64 64),Z6426,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z265,Z4374,(R Z7538 u64 64),Z265⟩,⟨(R u24 Z1212 24),Z5296,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2225,(R Z5767 u103 103),Z2225,Z2225⟩,⟨(R u124 Z3090 124),Z6640,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z495,Z4555,(R (R Z7765 u64 64) u98 98),Z495⟩,⟨(R u93 Z1490 93),Z5411,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2478,Z6034,Z2478,Z2478⟩,⟨Z3432,(R Z6839 u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u80 Z807 80),Z5068,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1736,(R Z5524 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2615 113),Z6208,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3843,Z7039,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4248,Z7314,(R u1 Z42 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5199,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2032,Z5670,Z2032,Z2032⟩,⟨(R Z2972 u60 60),(R Z6542 u98 98),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z290,Z4422,(R Z7560 u64 64),Z290⟩,⟨Z1327,Z5327,Z1327,Z1327⟩,⟨(R u12 Z2251 12),Z5805,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3199,Z6674,Z3199,Z3199⟩⟩,⟨⟨Z524,Z4596,(R Z7786 u64 64),Z524⟩,⟨(R u29 Z1508 29),Z5441,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),Z6080,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3498,(R Z6862 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z894,Z5093,Z894,Z894⟩,⟨Z1818,Z5546,Z1818,Z1818⟩,⟨(R u113 Z2713 113),(R Z6254 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3881,Z7091,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4280,Z7371,(R u1 Z100 1)⟩,⟨(R u24 Z1108 24),Z5234,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2116 109),(R Z5709 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2997,Z6574,Z2997,Z2997⟩⟩,⟨⟨(R u72 Z334 72),Z4463,Z7610,(R u72 Z334 72)⟩,⟨Z1375,Z5346,Z1375,Z1375⟩,⟨(R u109 Z2318 109),Z5958,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3263,(R Z6738 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z4644 u103 103),Z7813,(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1564 29),Z5464,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),Z6118,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3635,(R Z6907 u98 98),Z3635,Z3635⟩⟩,⟨⟨Z931,Z5117,Z931,Z931⟩,⟨Z1834,Z5587,Z1834,Z1834⟩,⟨Z2779,Z6288,Z2779,Z2779⟩,⟨Z4138,Z7149,Z4138,Z4138⟩⟩⟩,⟨⟨⟨Z141,Z4334,Z7495,Z141⟩,⟨(R u24 Z1156 24),(R Z5260 u103 103),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R (R Z2184 u98 98) u110 110),(R Z5731 u103 103),(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,⟨(R u124 Z3032 124),Z6606,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4516,(R Z7742 u98 98),(R u1 Z408 1)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5372,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6002,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3327,Z6775,Z3327,Z3327⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4702,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1604,Z5492,Z1604,Z1604⟩,⟨(R u49 Z2577 49),Z6164,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3724,(R Z6993 u98 98),Z3724,Z3724⟩⟩,⟨⟨Z979,Z5141,Z979,Z979⟩,⟨(R Z1866 u98 98),Z5612,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2831,Z6384,Z2831,Z2831⟩,⟨Z4163,Z7209,Z4163,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4208,Z7270,(R u65 Z28 65)⟩,⟨(R u24 Z1002 24),Z5173,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1975 u98 98) u110 110),Z5652,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u113 Z2927 113),Z6434,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4380,Z7542,(R Z270 u8 8)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5305,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2236,Z5777,Z2236,Z2236⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z6650 u64 64),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z505,Z4563,Z7772,Z505⟩,⟨(R u93 Z1494 93),Z5422,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u110 110),Z6046,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3460,(R Z6843 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5075,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1787,Z5532,Z1787,Z1787⟩,⟨Z2628,Z6216,Z2628,Z2628⟩,⟨Z3852,Z7054,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4257,Z7328,(R u65 Z63 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5208,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u56 Z2038 56),Z5674,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2978,(R Z6550 u98 98),Z2978,Z2978⟩⟩,⟨⟨Z298,Z4432,(R Z7589 u98 98),Z298⟩,⟨Z1352,Z5331,Z1352,Z1352⟩,⟨(R u12 Z2260 12),(R Z5827 u103 103),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3208 u110 110),Z6690,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z551,Z4604,Z7797,Z551⟩,⟨(R u93 Z1528 93),Z5447,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),Z6088,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,Z6866,Z3505,Z3505⟩⟩,⟨⟨Z907,Z5102,Z907,Z907⟩,⟨Z1822,Z5552,Z1822,Z1822⟩,⟨Z2731,Z6262,Z2731,Z2731⟩,⟨(R Z3942 u103 103),Z7099,(R Z3942 u103 103),(R Z3942 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4294,Z7377,(R u1 Z104 1)⟩,⟨Z1128,Z5240,Z1128,Z1128⟩,⟨Z2133,Z5715,Z2133,Z2133⟩,⟨Z3018,Z6582,Z3018,Z3018⟩⟩,⟨⟨(R u72 Z380 72),Z4470,(R Z7626 u64 64),(R u72 Z380 72)⟩,⟨Z1402,Z5353,Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z5966,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3296 124),Z6755,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4655,Z7819,(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1568 29),Z5468,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2530 49),Z6134,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3642,Z6925,Z3642,Z3642⟩⟩,⟨⟨Z936,Z5121,Z936,Z936⟩,⟨Z1838,Z5596,Z1838,Z1838⟩,⟨(R Z2783 u120 120),Z6352,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z4143,(R Z7162 u64 64),Z4143,Z4143⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4339 u103 103),(R Z7523 u98 98),(R u72 Z179 72)⟩,⟨Z1187,Z5266,Z1187,Z1187⟩,⟨Z2189,Z5737,Z2189,Z2189⟩,⟨Z3037,Z6614,Z3037,Z3037⟩⟩,⟨⟨(R u65 Z446 65),(R Z4523 u103 103),(R (R Z7747 u64 64) u98 98),(R u65 Z446 65)⟩,⟨(R u28 Z1424 28),Z5376,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2409 109),Z6010,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3351,Z6797,Z3351,Z3351⟩⟩,⟨⟨(R Z722 u110 110),Z4708,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5501,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2587 49),Z6172,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3762,Z7001,Z3762,Z3762⟩⟩,⟨⟨Z983,Z5147,Z983,Z983⟩,⟨(R Z1870 u98 98),Z5618,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6394,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z4170,Z7219,Z4170,Z4170⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4184,(R Z7255 u98 98),(R u1 Z11 1)⟩,⟨Z989,Z5155,Z989,Z989⟩,⟨Z1924,(R Z5625 u103 103),Z1924,Z1924⟩,⟨(R u56 Z2846 56),(R Z6412 u98 98),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4351,Z7531,(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),(R Z5277 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2211 u41 41) u47 47),Z5746,(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨(R u124 Z3079 124),(R Z6626 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z466,Z4535,(R Z7752 u98 98),Z466⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5383,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2424 109),Z6020,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3372,(R Z6805 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5059,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5511,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6194 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3793,Z7013,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z35,Z4219,(R Z7289 u64 64),Z35⟩,⟨(R u28 (R u24 Z1007 24) 28),Z5186,(R u28 (R u24 Z1007 24) 28),(R u28 (R u24 Z1007 24) 28)⟩,⟨Z1996,Z5657,Z1996,Z1996⟩,⟨Z2952,Z6444,Z2952,Z2952⟩⟩,⟨⟨Z283,Z4386,Z7547,Z283⟩,⟨(R u93 Z1292 93),Z5317,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2241,(R Z5791 u103 103),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6660,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z510,Z4584,Z7777,Z510⟩,⟨(R u93 Z1499 93),Z5429,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2497 49),(R Z6064 u98 98),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3467,Z6850,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5082,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1800,Z5537,Z1800,Z1800⟩,⟨(R u124 Z2668 124),Z6226,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3861,(R Z7067 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4266,(R Z7356 u98 98),(R Z87 u98 98)⟩,⟨(R u93 Z1076 93),Z5216,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2067,Z5687,Z2067,Z2067⟩,⟨(R u124 Z2986 124),(R Z6560 u98 98),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z322 u8 8),Z4443,Z7598,(R Z322 u8 8)⟩,⟨(R Z1357 u92 92),Z5338,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u124 Z2274 124),Z5842,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6700 u64 64),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z558,(R Z4623 u103 103),(R Z7802 u64 64),Z558⟩,⟨(R u93 Z1533 93),Z5455,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2518 113),(R Z6100 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3585,(R Z6877 u64 64),Z3585,Z3585⟩⟩,⟨⟨Z923,(R Z5107 u103 103),Z923,Z923⟩,⟨Z1827,(R Z5561 u103 103),Z1827,Z1827⟩,⟨(R u56 Z2750 56),Z6272,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z4128,(R Z7131 u98 98),Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4316,(R Z7391 u64 64),(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),Z5248,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u46 Z2153 46),Z5720,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R Z3024 u60 60),Z6592,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4479,(R Z7735 u98 98),(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1408 u92 92),Z5361,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R u109 Z2328 109) u110 110),Z5980,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R Z3314 u120 120),(R Z6763 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4672,(R Z7831 u64 64),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1583 93),Z5476,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2552 113),Z6146,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3651,Z6951,Z3651,Z3651⟩⟩,⟨⟨Z962,Z5128,Z962,Z962⟩,⟨Z1853,Z5602,Z1853,Z1853⟩,⟨(R u56 Z2789 56),Z6370,(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z4149,Z7181,Z4149,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4194,Z7259,(R u65 Z21 65)⟩,⟨(R u24 Z995 24),Z5160,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1943,Z5633,Z1943,Z1943⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6420,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z244,Z4364,Z7535,Z244⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5284,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2220,(R Z5762 u103 103),Z2220,Z2220⟩,⟨(R u124 Z3084 124),Z6634,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z478,Z4548,(R Z7757 u98 98),Z478⟩,⟨(R u93 Z1487 93),(R Z5392 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2468 80),(R Z6028 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3382,Z6812,Z3382,Z3382⟩⟩,⟨⟨Z776,Z5063,Z776,Z776⟩,⟨Z1733,Z5519,Z1733,Z1733⟩,⟨(R u113 Z2612 113),Z6202,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3823,(R Z7021 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4232,Z7311,(R u1 Z39 1)⟩,⟨Z1019,Z5196,Z1019,Z1019⟩,⟨(R Z2002 u47 47),(R Z5664 u103 103),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2969 u60 60),(R Z6536 u98 98),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4392 u103 103),Z7554,(R u72 Z287 72)⟩,⟨(R u28 Z1321 28),Z5321,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u12 Z2246 12),Z5797,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3158,Z6668,Z3158,Z3158⟩⟩,⟨⟨(R u12 Z518 12),(R Z4591 u103 103),(R Z7781 u64 64),(R u12 Z518 12)⟩,⟨(R u29 Z1504 29),Z5434,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),Z6072,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3493,Z6857,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5089,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1814 u103 103),(R Z5543 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2681,Z6238,Z2681,Z2681⟩,⟨Z3874,Z7087,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4277,Z7364,(R u1 Z91 1)⟩,⟨Z1091,Z5225,Z1091,Z1091⟩,⟨(R (R Z2077 u103 103) u120 120),Z5700,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2990,(R (R Z6568 u64 64) u98 98),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z328 72),Z4451,Z7606,(R u72 Z328 72)⟩,⟨(R u28 Z1368 28),Z5342,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u124 Z2282 124),Z5868,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3259,(R Z6708 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z562 u76 76),(R Z4631 u103 103),(R Z7807 u64 64),(R Z562 u76 76)⟩,⟨Z1553,Z5459,Z1553,Z1553⟩,⟨Z2522,Z6108,Z2522,Z2522⟩,⟨Z3620,Z6893,Z3620,Z3620⟩⟩,⟨⟨Z927,Z5113,Z927,Z927⟩,⟨Z1831,Z5576,Z1831,Z1831⟩,⟨Z2770,Z6280,Z2770,Z2770⟩,⟨Z4134,Z7145,Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4327,Z7492,(R u65 Z129 65)⟩,⟨(R u24 Z1151 24),Z5256,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2172,(R Z5726 u103 103),Z2172,Z2172⟩,⟨(R u124 Z3029 124),(R Z6600 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4507,(R Z7739 u98 98),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1412,Z5367,Z1412,Z1412⟩,⟨(R u46 (R u45 Z2333 45) 46),Z5996,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3320,Z6772,Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4688,(R Z7845 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),(R Z5483 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2574 u98 98),Z6156,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3689,Z6957,Z3689,Z3689⟩⟩,⟨⟨Z970,Z5138,Z970,Z970⟩,⟨Z1863,Z5608,Z1863,Z1863⟩,⟨Z2801,Z6378,Z2801,Z2801⟩,⟨Z4155,Z7206,Z4155,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4203,Z7267,(R u65 Z25 65)⟩,⟨Z999,(R Z5167 u103 103),Z999,Z999⟩,⟨(R (R Z1971 u98 98) u110 110),Z5641,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z2893,Z6428,Z2893,Z2893⟩⟩,⟨⟨Z267,Z4376,Z7539,Z267⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5297,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2230,Z5768,Z2230,Z2230⟩,⟨(R u124 Z3092 124),Z6644,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z502,Z4556,Z7769,Z502⟩,⟨(R u93 Z1491 93),Z5417,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2479 80),Z6036,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3434,(R Z6840 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5071,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1737,Z5526,Z1737,Z1737⟩,⟨(R u113 Z2616 113),Z6210,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3847,Z7045,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4251,(R Z7319 u64 64),(R u1 Z44 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5202,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u56 Z2033 56),Z5671,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u124 Z2973 124),(R Z6544 u98 98),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z291,Z4426,(R Z7563 u64 64),Z291⟩,⟨Z1341,Z5328,Z1341,Z1341⟩,⟨Z2253,Z5809,Z2253,Z2253⟩,⟨(R Z3205 u110 110),Z6676,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z525,Z4599,(R Z7790 u64 64),Z525⟩,⟨(R u29 Z1509 29),Z5443,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2510 113),Z6082,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,Z6863,Z3500,Z3500⟩⟩,⟨⟨Z904,Z5095,Z904,Z904⟩,⟨Z1819,Z5549,Z1819,Z1819⟩,⟨(R u113 Z2714 113),(R Z6256 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3883,Z7092,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4284 u103 103),Z7373,(R u1 Z101 1)⟩,⟨(R u24 Z1111 24),Z5236,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2121 109),Z5710,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z6576,Z2999,Z2999⟩⟩,⟨⟨Z340,Z4464,Z7612,Z340⟩,⟨Z1376,Z5347,Z1376,Z1376⟩,⟨(R u109 Z2319 109),Z5960,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3291 124),Z6741,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4651,(R Z7814 u64 64),(R u12 Z569 12)⟩,⟨(R u29 Z1565 29),(R Z5465 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2527 49),Z6120,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3637,(R Z6916 u64 64),Z3637,Z3637⟩⟩,⟨⟨Z932,Z5118,Z932,Z932⟩,⟨Z1835,Z5588,Z1835,Z1835⟩,⟨Z2780,(R Z6290 u64 64),Z2780,Z2780⟩,⟨Z4139,Z7152,Z4139,Z4139⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4335,Z7496,(R Z164 u8 8)⟩,⟨(R u24 Z1158 24),Z5261,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2185 u110 110),Z5732,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 Z3033 124),Z6608,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4518,(R Z7743 u98 98),(R u65 Z434 65)⟩,⟨(R u28 Z1418 28),Z5373,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u46 (R u45 Z2337 45) 46),Z6004,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3328,(R Z6778 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z708 80),Z4703,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1606,Z5494,Z1606,Z1606⟩,⟨(R u49 Z2578 49),(R Z6166 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3756,(R Z6994 u98 98),Z3756,Z3756⟩⟩,⟨⟨Z980,Z5142,Z980,Z980⟩,⟨(R Z1867 u98 98),Z5615,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6386,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z4164,Z7210,Z4164,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4211,(R Z7271 u64 64),(R u65 Z30 65)⟩,⟨(R u28 Z1003 28),Z5176,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R (R Z1976 u98 98) u110 110),Z5653,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u113 Z2928 113),Z6436,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4381,Z7543,(R u72 Z275 72)⟩,⟨(R u29 Z1255 29),Z5312,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2237,Z5781,Z2237,Z2237⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z6652 u64 64),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4564,Z7773,(R Z506 u76 76)⟩,⟨(R u93 Z1495 93),(R Z5423 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),Z6048,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3462,(R Z6846 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u80 Z819 80),Z5077,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1788,Z5533,Z1788,Z1788⟩,⟨(R u56 Z2647 56),Z6218,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3854,Z7055,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4258,(R Z7331 u64 64),(R u65 Z64 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5211,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u56 Z2042 56),Z5675,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2979,(R Z6552 u98 98),Z2979,Z2979⟩⟩,⟨⟨Z300,Z4435,(R Z7590 u98 98),Z300⟩,⟨Z1353,(R Z5332 u103 103),Z1353,Z1353⟩,⟨Z2269,(R Z5830 u103 103),Z2269,Z2269⟩,⟨(R Z3209 u110 110),Z6692,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z554,Z4615,Z7798,Z554⟩,⟨(R u93 Z1529 93),Z5448,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2514 113),Z6090,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,(R Z6868 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z908,Z5103,Z908,Z908⟩,⟨Z1823,Z5557,Z1823,Z1823⟩,⟨Z2734,Z6264,Z2734,Z2734⟩,⟨Z4123,(R Z7106 u64 64),Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4295,Z7378,(R u65 Z115 65)⟩,⟨Z1139,Z5242,Z1139,Z1139⟩,⟨Z2136,Z5716,Z2136,Z2136⟩,⟨(R Z3020 u60 60),Z6584,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4471,(R Z7629 u64 64),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1403,Z5354,Z1403,Z1403⟩,⟨(R u109 Z2323 109),Z5968,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3297 124),Z6756,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4656,(R Z7822 u64 64),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1569 29),Z5471,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2531 49),Z6136,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3644,(R Z6931 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z957,Z5122,Z957,Z957⟩,⟨Z1849,Z5598,Z1849,Z1849⟩,⟨(R Z2784 u120 120),(R Z6362 u98 98),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z4144,(R Z7169 u64 64),Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4340 u103 103),(R Z7524 u98 98),(R u72 Z180 72)⟩,⟨Z1193,Z5267,Z1193,Z1193⟩,⟨Z2197,Z5738,Z2197,Z2197⟩,⟨Z3038,Z6616,Z3038,Z3038⟩⟩,⟨⟨(R u65 Z447 65),Z4526,(R Z7748 u98 98),(R u65 Z447 65)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5377,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2411 109),Z6012,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3352,Z6798,Z3352,Z3352⟩⟩,⟨⟨Z724,Z4731,Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5502,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),Z6178,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3763,Z7002,Z3763,Z3763⟩⟩,⟨⟨Z984,Z5148,Z984,Z984⟩,⟨(R u109 Z1905 109),Z5619,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6396,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z4171,(R Z7248 u98 98),Z4171,Z4171⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38392 ok38392)
