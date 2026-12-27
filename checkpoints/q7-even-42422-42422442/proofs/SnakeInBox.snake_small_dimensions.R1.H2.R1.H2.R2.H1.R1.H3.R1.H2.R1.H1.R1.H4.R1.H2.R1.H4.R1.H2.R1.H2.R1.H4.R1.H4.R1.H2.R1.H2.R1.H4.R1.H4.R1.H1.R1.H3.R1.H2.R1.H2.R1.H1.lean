import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s31926 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 7231799294908138962958) (lf 57349)) (node (lf 8486322024707295297670) (lf 1144000075715018768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 138546787123240) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 738675560435449868) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9740205138888510980100) (lf 3195245) (lf 8707908119275567382548) (lf 9740205138888510980100)) (node (lf 131403519221931) (lf 1117002666804314128) (lf 131403519221931) (lf 131403519221931)) (node (lf 1826959) (lf 8264952088618760306734) (lf 1826959) (lf 1826959)) (node (lf 2007157) (lf 936838892849070116) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 819744752848519196) (lf 1071953479478394918) (lf 14161191059)) (node (lf 30239992635415) (lf 9150395794262824747036) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248285167688) (lf 9150593965840568942644) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8121147497) (lf 1130533264412213352) (lf 8121147497) (lf 8121147497))) (node (node (lf 10478020865789331144716) (lf 1135006073083625524) (lf 9003074065242245660740) (lf 10478020865789331144716)) (node (lf 9224227824150015983770) (lf 9150404802561591132190) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827459) (lf 9150539933640156676168) (lf 827459) (lf 827459)) (node (lf 8389402689) (lf 8560172030501967134728) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1335435) (lf 3408183) (lf 8781397854696597929998) (lf 1335435)) (node (lf 3154468875) (lf 136347495235600) (lf 3154468875) (lf 3154468875)) (node (lf 114912455598217) (lf 1144030862041055272) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501005) (lf 738675560569667598) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 3342711) (lf 1107982275423682582) (lf 7453250302387237781643)) (node (lf 11879694508) (lf 1135024762163740688) (lf 11879694508) (lf 11879694508)) (node (lf 123159329734856) (lf 1144009971319963694) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028069) (lf 1130531060959739942) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295408787) (lf 89620801388574) (lf 9076734924254977064998) (lf 14295408787)) (node (lf 105015642742935) (lf 1144000075715313692) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827019) (lf 7896125297933001785398) (lf 1827019) (lf 1827019)) (node (lf 136905641238713) (lf 792710509358055432) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960982613777399822) (lf 109955995164736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091053) (lf 9150503881753393463326) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 9371909871923351961676) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 792714907673067532) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 9076734911060837531662) (lf 11074084997)) (node (lf 97318390292645) (lf 1135002771930857488) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 7527082324569524437036) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 738675560972320788) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891447050372) (lf 85766403489808) (lf 8707610890496253411364) (lf 918828891447050372)) (node (lf 31339638579237) (lf 9297870667660967264284) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112149942421) (lf 9298167915131978907694) (lf 117112149942421) (lf 117112149942421)) (node (lf 69827109511223) (lf 138004279984232) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10256777044238822162438) (lf 109962102112296) (lf 1098986073030033476) (lf 10256777044238822162438)) (node (lf 35737953542185) (lf 9298122869240100470812) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369885) (lf 918844280247222336) (lf 8389369885) (lf 8389369885)) (node (lf 8389566573) (lf 8707538817509052563464) (lf 8389566573) (lf 8389566573))) (node (node (lf 1351717) (lf 1135017065582231619) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 9372080983420424912926) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 9372081014206750490710) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 1044931879969292300) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3342681) (lf 7231871355800711905300) (lf 9597689991)) (node (lf 8707655931444491223180) (lf 1008906378532012048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 7822338316140471222316) (lf 121509793800333) (lf 121509793800333)) (node (lf 909417) (lf 96767426347030) (lf 909417) (lf 909417))) (node (node (lf 11745222791) (lf 123156241842192) (lf 8781532974780047196196) (lf 11745222791)) (node (lf 103916265447589) (lf 9150359765465805717532) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577716439) (lf 7527172400960118521908) (lf 16577716439) (lf 16577716439)) (node (lf 136905775308983) (lf 1044942876092203076) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12416376969) (lf 1135001675037114412) (lf 8707746009480191049784) (lf 12416376969)) (node (lf 94905178124558540946620442) (lf 7822194193255813709854) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321431) (lf 1135023662652096576) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443547838) (lf 9002758780282980319240) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1026919682161262724) (lf 1135030262339436640) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111478853765) (lf 1116991671687872552) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 96766151057416) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 8781695091172493295628) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 286727) (lf 3375405) (lf 9002686725987477143566) (lf 286727)) (node (lf 31338833174537) (lf 954849988058529808) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 1008916274136809512) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 882790748511567884) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9740205152083120300036) (lf 3408241) (lf 7674584207470803320854) (lf 9740205152083120300036)) (node (lf 105015240155279) (lf 963882476215304208) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436448841) (lf 7527091332868290822190) (lf 5436448841) (lf 5436448841)) (node (lf 68727329300533) (lf 1062939682415673380) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7748434236364146507923) (lf 918823944650850332) (lf 7674674288259443916838) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 7527091322972686172188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761931) (lf 900819985864589366) (lf 761931) (lf 761931)) (node (lf 66528440295481) (lf 1108013062084804712) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127663780156267462668) (lf 900819991971561526) (lf 9003056057440805912656) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 954849988058808350) (lf 4362575901) (lf 4362575901)) (node (lf 843843) (lf 9150593976835685220424) (lf 843843) (lf 843843)) (node (lf 794689) (lf 8560226073697495678984) (lf 794689) (lf 794689)))) (node (node (node (lf 872488965) (lf 3277113) (lf 936845489046421518) (lf 872488965)) (node (lf 15772000427) (lf 94562295316496) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 1144031961552699432) (lf 1663051) (lf 1663051)) (node (lf 110016824868412175078228012) (lf 138000521609230) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42334217674763) (lf 3375485) (lf 9002839852772854530070) (lf 42334217674763)) (node (lf 1450158) (lf 1144037459110920208) (lf 1450158) (lf 1450158)) (node (lf 16309199059) (lf 9298059828740921819182) (lf 16309199059) (lf 16309199059)) (node (lf 136905641205941) (lf 1130534359494672422) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147925125) (lf 918821190502998046) (lf 9076861025044543668262) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 9150485866255372320796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 8265096208204882935862) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933496) (lf 8559919828922833928200) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1843359) (lf 116553870237760) (lf 1843359) (lf 1843359)) (node (lf 4362592311) (lf 8265096195010743402526) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 9298276018015710412876) (lf 7315726437) (lf 7315726437)) (node (lf 3260681) (lf 7231799293808627335180) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 8781713106670514438158) (lf 13221601413)) (node (lf 103915728511141) (lf 918833285130780688) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344237589254090412032012) (lf 8264961094718503436332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584176538450182190) (lf 828747553519894548) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1171471) (lf 94568939094032) (lf 1044931881579905060) (lf 1171471)) (node (lf 31339638464533) (lf 954848888546983964) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 7379517383576880857140) (lf 134704470204565) (lf 134704470204565)) (node (lf 113039213253971786519593046) (lf 138004682637422) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10671546503) (lf 136350381572136) (lf 1071971072335528016) (lf 10671546503)) (node (lf 11511308769138242404392) (lf 9371954881531346681884) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101304989) (lf 1117002666804314176) (lf 15101304989) (lf 15101304989)) (node (lf 139104127525053) (lf 7231862342004387381256) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 55528894341157) (lf 963882476215304259) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047702584) (lf 1008900880973791272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 9372081032898448162936) (lf 15906676901) (lf 15906676901)) (node (lf 3195157) (lf 7231952416195958210572) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 882802293920530452) (lf 11208351879)) (node (lf 1433647) (lf 109955995140112) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 9371864818334892130348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315726417) (lf 1130531059885998102) (lf 7315726417) (lf 7315726417))) (node (node (lf 44531361898509) (lf 138549404860432) (lf 8781587017975575740452) (lf 44531361898509)) (node (lf 134702859460773) (lf 783712101364776988) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510272597) (lf 9298059832039456702516) (lf 6510272597) (lf 6510272597)) (node (lf 140204310323415) (lf 1071964473856475204) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1515657) (lf 954858789453594670) (lf 8560226100085774745656) (lf 1515657)) (node (lf 1548443) (lf 7379481342685233922078) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 1135024762163740736) (lf 17114587351) (lf 17114587351)) (node (lf 8523849825) (lf 1044931879700856840) (lf 8523849825) (lf 8523849825))) (node (node (lf 30239724199943) (lf 1144052854756982908) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026937276696404100) (lf 900819985864507432) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1958119) (lf 1130511267736879112) (lf 1958119) (lf 1958119)) (node (lf 3408159) (lf 6051198666989325418510) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3506477) (lf 7231862345302922264590) (lf 1106053)) (node (lf 57728185999397) (lf 1144001175226662928) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047028745) (lf 954875276826345512) (lf 7047028745) (lf 7047028745)) (node (lf 7449976939) (lf 1062934733606715404) (lf 7449976939) (lf 7449976939))) (node (node (lf 1138699) (lf 3277173) (lf 7674593214670058078230) (lf 1138699)) (node (lf 105015105872015) (lf 1144026463994478608) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448785) (lf 9297978763947629002798) (lf 5436448785) (lf 5436448785)) (node (lf 112434676557187077582258228) (lf 138000521805862) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 29139004465157) (lf 1116978477548462108) (lf 8560172046994641551398) (lf 29139004465157)) (node (lf 135802102669491) (lf 9297978754052024352796) (lf 135802102669491) (lf 135802102669491)) (node (lf 1007699) (lf 1116992771199598646) (lf 1007699) (lf 1007699)) (node (lf 66528306077753) (lf 1099008061853302892) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914386137229) (lf 954863187500105782) (lf 9076861061328427384936) (lf 103914386137229)) (node (lf 8389107765) (lf 1134993975837982750) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 9372062992111659581512) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 8707908112678497615880) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 7231952417295469838350) (lf 1409392645)) (node (lf 1417261) (lf 1008900880973791248) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 1135043453861691432) (lf 1925323) (lf 1925323)) (node (lf 139104127590605) (lf 936833944174329870) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217805837) (lf 3506557) (lf 8707800033984021921814) (lf 42334217805837)) (node (lf 3557187603) (lf 6346391615862070296604) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 9298077843139431333934) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 101166881923128) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230220957683957892) (lf 1116982328389730334) (lf 1062950678941237304) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 7896125283639350624284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 9150548930943806783542) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 792711608869699592) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 123156241842240) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 9150548917749667250206) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 9150593983432754987092) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 7674584201973245181964) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3539285) (lf 7674521155976508391444) (lf 7231862348606289805445)) (node (lf 130304812916909) (lf 1116991671687872528) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082885) (lf 954857684640202796) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718439) (lf 1130531059751780372) (lf 17114718439) (lf 17114718439))) (node (node (lf 25839664226311) (lf 100066497314832) (lf 1107982276363206692) (lf 25839664226311)) (node (lf 64324987297813) (lf 1144000075715117084) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 900818886352961588) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113039213253971785714155574) (lf 936849887965347896) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 14429905047) (lf 819749701120606252) (lf 1071984266475061352) (lf 14429905047)) (node (lf 16711622839) (lf 819741997224230942) (lf 16711622839) (lf 16711622839)) (node (lf 16980353229) (lf 963882476215304256) (lf 16980353229) (lf 16980353229)) (node (lf 1139548160517701820) (lf 8781388844198808289288) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88255274414891845003001860) (lf 1135019264605519939) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 900815587817930792) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 698139315229851656) (lf 1892455) (lf 1892455)) (node (lf 3162391) (lf 9002839847275296391180) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3162467) (lf 1071953478270435348) (lf 1368199)) (node (lf 61026049777679) (lf 123151745286160) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712331) (lf 9150593961442522431532) (lf 1712331) (lf 1712331)) (node (lf 1990771) (lf 1107970730551590934) (lf 1990771) (lf 1990771))) (node (node (lf 1225023080250851340) (lf 734173611149213724) (lf 9076843009546522525732) (lf 1225023080250851340)) (node (lf 9002857885867424759956) (lf 9150368772665060474908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120967255) (lf 9150503893848021368884) (lf 8120967255) (lf 8120967255)) (node (lf 9372063017957968363734) (lf 1044949473161969744) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 253979) (lf 819754099167117364) (lf 9076843020541638803512) (lf 253979)) (node (lf 1564827) (lf 810734798640676894) (lf 1564827) (lf 1564827)) (node (lf 17114587295) (lf 1144037459110920256) (lf 17114587295) (lf 17114587295)) (node (lf 8523817025) (lf 1107982274484158472) (lf 8523817025) (lf 8523817025))) (node (node (lf 88859811120682653817520134) (lf 810733698323546128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646727) (lf 1116992771199516712) (lf 1646727) (lf 1646727)) (node (lf 1892519) (lf 1130531058946473992) (lf 1892519) (lf 1892519)) (node (lf 3522847) (lf 8707529813608332689422) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 7231871352502177021966) (lf 1138823)) (node (lf 1400875) (lf 4295294992) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 1144026463994478632) (lf 15638077641) (lf 15638077641)) (node (lf 16040943787) (lf 698139315632504846) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3211639) (lf 936845489583292438) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 1135023662652096528) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 963865983540789294) (lf 14027432137) (lf 14027432137)) (node (lf 136905641320661) (lf 936839992360697894) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981046450943836164) (lf 1144000075715338268) (lf 8560226090190170095654) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 963856087936139292) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 8265042165009354391606) (lf 1810635) (lf 1810635)) (node (lf 8121032761) (lf 1099009161364930670) (lf 8121032761) (lf 8121032761))) (node (node (lf 34636696838159) (lf 1135007172595253302) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 9298059819944828796958) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 9298113888429124780108) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 9003074032256896827400) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 7674728318260832927758) (lf 4630683653)) (node (lf 11068532865973856059428) (lf 95661806960656) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 42336231399437) (lf 783720897457799212) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598604) (lf 1062934733740933134) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112711552835717) (lf 3408255) (lf 6789149506826970382372) (lf 112711552835717)) (node (lf 12282388627) (lf 7526983236581629083676) (lf 12282388627) (lf 12282388627)) (node (lf 7852433429) (lf 9150548926545760272430) (lf 7852433429) (lf 7852433429)) (node (lf 9150688575524852891828) (lf 114361021456464) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 30238650327047) (lf 95668450738216) (lf 936856486444400708) (lf 30238650327047)) (node (lf 66524279136309) (lf 9371864809538799108124) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369941) (lf 9298167919530025418806) (lf 8389369941) (lf 8389369941)) (node (lf 2089211) (lf 8707529810309797806088) (lf 2089211) (lf 2089211))) (node (node (lf 1351843) (lf 138549404860480) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 9298167906335885885470) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 9372062998708729348180) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 7674593209172499939340) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3178841) (lf 7674584206371291693076) (lf 2617319431)) (node (lf 130303739076749) (lf 900819985864507408) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1135001672419377196) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 1098963531162615828) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671480971) (lf 109955995164688) (lf 8707691955289546227748) (lf 10671480971)) (node (lf 101716973740197) (lf 774704902110019612) (lf 101716973740197) (lf 101716973740197)) (node (lf 7986667543) (lf 1008905279020466228) (lf 7986667543) (lf 7986667543)) (node (lf 140204444672231) (lf 1062950677531951160) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10134659209) (lf 954857689941966892) (lf 1099008063262589036) (lf 10134659209)) (node (lf 499763) (lf 1116979577059868702) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 1144026463994478656) (lf 6510338079) (lf 6510338079)) (node (lf 115457101795695841518534718) (lf 7231871349203642138632) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125905692565637) (lf 1144030864524427348) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 918833285130780712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 747682759421771784) (lf 7986864231) (lf 7986864231)) (node (lf 3326231) (lf 9076680866765797359628) (lf 3326231) (lf 3326231)))) (node (node (node (lf 40134925950983) (lf 3211625) (lf 8560117993903508357140) (lf 40134925950983)) (node (lf 11142328850567594852366) (lf 918844280247222288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040730767) (lf 6715425586424339398702) (lf 16040730767) (lf 16040730767)) (node (lf 16443662515) (lf 96768030367780) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 774704902311346204) (lf 882802295128490022) (lf 1543675923)) (node (lf 1499191) (lf 7527082315773431414812) (lf 1499191) (lf 1499191)) (node (lf 8120868937) (lf 9150539922645040398388) (lf 8120868937) (lf 8120868937)) (node (lf 9372058511608756486326) (lf 1130534362313244752) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302683) (lf 954862087988478004) (lf 8560226106682844512324) (lf 1302683)) (node (lf 2056371) (lf 9297969747952281223198) (lf 2056371) (lf 2056371)) (node (lf 15101305041) (lf 9150503904843137646664) (lf 15101305041) (lf 15101305041)) (node (lf 1024121) (lf 8707691939896383438856) (lf 1024121) (lf 1024121))) (node (node (lf 127005875298439) (lf 963856087935844368) (lf 127005875298439) (lf 127005875298439)) (node (lf 1892487) (lf 116553870213160) (lf 1892487) (lf 1892487)) (node (lf 8121032745) (lf 1130534357481406472) (lf 8121032745) (lf 8121032745)) (node (lf 3309861) (lf 6051207674188580175886) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 7674521152677973508110) (lf 155653)) (node (lf 31338833174565) (lf 86865713807376) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 139646432968744) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 96767426265100) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 79791760605864921497911300) (lf 3260783) (lf 9076861015148939018260) (lf 79791760605864921497911300)) (node (lf 105015240155303) (lf 1135017065582231568) (lf 105015240155303) (lf 105015240155303)) (node (lf 1958031) (lf 9150395804158429397038) (lf 1958031) (lf 1958031)) (node (lf 68727329415221) (lf 1130517866685792292) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013723795) (lf 819740898585133084) (lf 1098975077242667046) (lf 12013723795)) (node (lf 34638307581975) (lf 9297969746852769595420) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549304248956272712) (lf 9298167918430513791028) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 991351) (lf 1130534363923857512) (lf 991351) (lf 991351))) (node (node (lf 10478164980977407000588) (lf 1144013272338382900) (lf 9076861041537218084932) (lf 10478164980977407000588)) (node (lf 1548349) (lf 9297978755151535980574) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 9298113886230101524552) (lf 827427) (lf 827427)) (node (lf 991329) (lf 8707745983091911983112) (lf 991329) (lf 991329)))) (node (node (node (lf 1335443) (lf 3424567) (lf 9076545759876487626766) (lf 1335443)) (node (lf 7181033515) (lf 138546786926608) (lf 7181033515) (lf 7181033515)) (node (lf 128106595131529) (lf 1008923970718318632) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389500973) (lf 747682759824424974) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 3449251) (lf 7231952421693516349462) (lf 1155085)) (node (lf 11879694508) (lf 1144031961552699408) (lf 11879694508) (lf 11879694508)) (node (lf 1728595) (lf 7822320302841473335342) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 1062940781927301158) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537312389) (lf 86865915412510) (lf 8707908129171172032550) (lf 10537312389)) (node (lf 135802505322663) (lf 7527172387765978988572) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 8265060179407863906358) (lf 2056415) (lf 2056415)) (node (lf 136905708437736) (lf 6789032397843495747592) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10671546511) (lf 112161125400640) (lf 10671546511) (lf 10671546511)) (node (lf 16980091037) (lf 9298077834343338311710) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 9150593979034708475980) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 7231790286609372577804) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 8707908115977032499214) (lf 13221568645)) (node (lf 97318390292621) (lf 819754091852234768) (lf 97318390292621) (lf 97318390292621)) (node (lf 59929625468997) (lf 7896017206044386557996) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135037413527748780) (lf 747682760227078164) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 918828892453707914) (lf 89620801110032) (lf 828759099465728036) (lf 918828892453707914)) (node (lf 31339638579221) (lf 810733698323644444) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319253) (lf 9371954891426951331886) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440148023) (lf 129754184507500) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10256777044239291965446) (lf 112161125400616) (lf 1107993272284790852) (lf 10256777044239291965446)) (node (lf 66524816023605) (lf 9371909845535072895004) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101305045) (lf 954873077803057216) (lf 15101305045) (lf 15101305045)) (node (lf 114852565098911132447113276) (lf 6125057697579801018376) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 29140078370853) (lf 1144024264971190339) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 900814488306286632) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 9298276029010826690656) (lf 15638241445) (lf 15638241445)) (node (lf 3522833) (lf 1062946278478807052) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 7674593213570546450452) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 1116992771199516688) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 7896125292435443646508) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944145) (lf 828747553654112278) (lf 7449944145) (lf 7449944145))) (node (node (lf 11745353871) (lf 123151745310736) (lf 9002893903664964468772) (lf 11745353871)) (node (lf 101716973625493) (lf 9297933718055750565916) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038103) (lf 7822320306140008218676) (lf 14967038103) (lf 14967038103)) (node (lf 140204310421719) (lf 1130531062973005892) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1220745) (lf 810743601377476654) (lf 8781532985775163473976) (lf 1220745)) (node (lf 1564861) (lf 7895981169550786134046) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 1144030862041055296) (lf 1843423) (lf 1843423)) (node (lf 1148555359906676926) (lf 828759097586679816) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8412526040113556504708) (lf 1144037461594194016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964864197) (lf 1135006070465789992) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1908967) (lf 138000521560072) (lf 1908967) (lf 1908967)) (node (lf 3490077) (lf 8781713105571002810380) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548871) (lf 3391789) (lf 9076473702282449567758) (lf 548871)) (node (lf 57728185999399) (lf 1008893184392282128) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047094345) (lf 1117002666804314152) (lf 7047094345) (lf 7047094345)) (node (lf 136355080093896) (lf 1130511268005314572) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 13490004103) (lf 3457393) (lf 8560027923010472411158) (lf 13490004103)) (node (lf 131403519221903) (lf 1008918473160097808) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388905489) (lf 7896026214343152943150) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329169461) (lf 1071946881670430756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 918820090991370268) (lf 8560118003799113007142) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 7896026204447548293148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007709) (lf 918834384642506806) (lf 1007709) (lf 1007709)) (node (lf 8121147449) (lf 1130538761970434152) (lf 8121147449) (lf 8121147449))) (node (node (lf 10537312397) (lf 900819985864613942) (lf 9076861048134287851600) (lf 10537312397)) (node (lf 8389140541) (lf 963857187447767070) (lf 8389140541) (lf 8389140541)) (node (lf 942187) (lf 9298167929425630068808) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 8707800026287440527368) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3309881) (lf 1044931880103510030) (lf 1409359877)) (node (lf 11745452171) (lf 900814488306286608) (lf 11745452171) (lf 11745452171)) (node (lf 5167996939) (lf 1117015860944044072) (lf 5167996939) (lf 5167996939)) (node (lf 139104127639757) (lf 828747553117241358) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 24740957921293) (lf 3391869) (lf 7674728322658879438870) (lf 24740957921293)) (node (lf 1450156) (lf 1135043453861691408) (lf 1450156) (lf 1450156)) (node (lf 14295916691) (lf 7896125293534955274286) (lf 14295916691) (lf 14295916691)) (node (lf 136905641074869) (lf 1098969578946330662) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295408773) (lf 954852741804097566) (lf 882806693846089784) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 9298059818845317169180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 9150539923744552026166) (lf 1728667) (lf 1728667)) (node (lf 136905708339384) (lf 8707493781512778776584) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1843357) (lf 117658683621440) (lf 1843357) (lf 1843357)) (node (lf 4362592303) (lf 9150539910550412492830) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 9372062994310682837068) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 7674521151578461880332) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 9076861011850404134926) (lf 11074183301)) (node (lf 97318390243469) (lf 954862082686615568) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 9297978762848117375020) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718443) (lf 882790749048438804) (lf 17114718443) (lf 17114718443))) (node (node (lf 17043571204107) (lf 94562496643088) (lf 1062946280089419812) (lf 17043571204107)) (node (lf 64325255864357) (lf 1008892084880736284) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364932) (lf 7822239241346715402292) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113039213253971786519593014) (lf 134152231018612) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 12282224791) (lf 138549404860456) (lf 1098992670099800144) (lf 12282224791)) (node (lf 11511308769138242388008) (lf 9298275991627431346204) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 14832804045) (lf 1135017065582231616) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054703836) (lf 7674584199774221926408) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88253503491431971867082756) (lf 1117004868713644108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 1116987273641295912) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 129752774959212) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 7674674273965792755724) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3539291) (lf 936845489449074708) (lf 1171591)) (node (lf 25841409253391) (lf 112155286831120) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132620) (lf 7896161321232462676012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893009) (lf 1062934734277804054) (lf 893009) (lf 893009))) (node (node (lf 44531361898505) (lf 138546787147792) (lf 9002947946860493013028) (lf 44531361898505)) (node (lf 134702322458773) (lf 7379481341585722294300) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167561) (lf 9371846808334429126708) (lf 5839167561) (lf 5839167561)) (node (lf 140204310323383) (lf 1130534361507938372) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 101165137297544) (lf 1008901984982138926) (lf 8707800052675719594040) (lf 101165137297544)) (node (lf 2056381) (lf 7895990176750040891422) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 1144031961552699456) (lf 14967038111) (lf 14967038111)) (node (lf 8523849793) (lf 1062946278210371592) (lf 8523849793) (lf 8523849793))) (node (node (lf 56628540203047) (lf 1144052852273938499) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276964839556) (lf 918834384642424872) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911015) (lf 936833943771676680) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 6124985643284297842702) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 7674584203072756809742) (lf 1138821)) (node (lf 57727112224777) (lf 95660598951952) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399365) (lf 1008918473160097832) (lf 14027399365) (lf 14027399365)) (node (lf 16040960235) (lf 1130533258238197772) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3309941) (lf 8560036930209727168534) (lf 1006739467)) (node (lf 131403384938639) (lf 963886874261880848) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416017) (lf 900815587818078254) (lf 5436416017) (lf 5436416017)) (node (lf 112434528969722038816768052) (lf 828753601303609382) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801187861) (lf 1134996726765027356) (lf 8707745999584586399782) (lf 46732801187861)) (node (lf 105015777091751) (lf 900805692213428252) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608356753915930) (lf 1135007169977516086) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121131065) (lf 1130537662727225452) (lf 8121131065) (lf 8121131065))) (node (node (lf 121506572181645) (lf 963870386754863158) (lf 9076870070726705397868) (lf 121506572181645)) (node (lf 4094009373) (lf 1144001175226941470) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 9372081006510169096264) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 8781695088973470040072) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 7674674275065304383502) (lf 2483134469)) (node (lf 24741897609229) (lf 1116987273641295888) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663115) (lf 1144050653250650152) (lf 1663115) (lf 1663115)) (node (lf 139104127590573) (lf 1130517865209397262) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 9002947939163911618582) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 6641539521041959993372) (lf 12282405043) (lf 12282405043)) (node (lf 5704933445) (lf 8265096203806836424750) (lf 5704933445) (lf 5704933445)) (node (lf 9298276040563618513108) (lf 138001058758712) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237015) (lf 1134996726899245086) (lf 1071957878195994680) (lf 1237015)) (node (lf 1515577) (lf 8265060165114212745244) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 9298122883533751631926) (lf 1810525) (lf 1810525)) (node (lf 1007731) (lf 8707502788712033533960) (lf 1007731) (lf 1007731))) (node (node (lf 319523) (lf 123151745310784) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 9298122870339612098590) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 9298167936022699835476) (lf 7315693637) (lf 7315693637)) (node (lf 3162383) (lf 8707601870102859120652) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3408215) (lf 8559964871516177481748) (lf 1105927)) (node (lf 130304007577741) (lf 1135006070465789968) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 963864884029161516) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452463) (lf 1062934734143586324) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25840603766799) (lf 10939269136) (lf 7231952429390097743908) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 6420241642551826022428) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 918833285130879028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204444672243) (lf 1130517868027969592) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118209782210711) (lf 94568939257900) (lf 1099005864239333480) (lf 118209782210711)) (node (lf 16711622837) (lf 86865713889310) (lf 16711622837) (lf 16711622837)) (node (lf 14832738461) (lf 1008918473160097856) (lf 14832738461) (lf 14832738461)) (node (lf 9335178535360133824700) (lf 9002749773083725561864) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414894044026257412) (lf 1144026466477916236) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 1008901980485435432) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 698140414741495816) (lf 7449944167) (lf 7449944167)) (node (lf 3211543) (lf 7674728317161321299980) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 3195235) (lf 1098975076034707476) (lf 1122313)) (node (lf 11142112669538808283150) (lf 136347495432208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1827025) (lf 9298167914032467279916) (lf 1827025) (lf 1827025)) (node (lf 7986913395) (lf 747687708499165220) (lf 7986913395) (lf 7986913395))) (node (node (lf 1225023080250851336) (lf 711654507528044572) (lf 9003074047650059616292) (lf 1225023080250851336)) (node (lf 9002839869819446395028) (lf 9297942725255005323292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120885321) (lf 9298077846437966217268) (lf 8120885321) (lf 8120885321)) (node (lf 9372063017957968232630) (lf 1130531063778312272) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 221203) (lf 98966985769012) (lf 9003074058645175894072) (lf 221203)) (node (lf 2056383) (lf 7379508364282998194206) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 1135043453861691456) (lf 1843297) (lf 1843297)) (node (lf 1040481) (lf 7231952413996934955016) (lf 1040481) (lf 1040481))) (node (node (lf 88859811120685952352403462) (lf 819740897712504848) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430052487) (lf 1144014369366392872) (lf 14430052487) (lf 14430052487)) (node (lf 1908841) (lf 1062934733338279944) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 8781316789903305113614) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 7674593210272011567118) (lf 1204359)) (node (lf 3154485291) (lf 109955994943504) (lf 3154485291) (lf 3154485291)) (node (lf 14027399305) (lf 1008922871206674472) (lf 14027399305) (lf 14027399305)) (node (lf 9224444023324234301610) (lf 1130484879860072462) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3252619) (lf 1044931880640380950) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 1144030862041055248) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206733) (lf 1008901980485582894) (lf 15101206733) (lf 15101206733)) (node (lf 136905641320629) (lf 1130517866820010022) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182981059645083369476) (lf 89620801191966) (lf 8707800042780114944038) (lf 10182981059645083369476)) (node (lf 135802102669463) (lf 1008892084880932892) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056413) (lf 9150485880549023481910) (lf 2056413) (lf 2056413)) (node (lf 136905775554793) (lf 1108016360619688046) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 52228882882575) (lf 1144014371850010678) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685058205) (lf 9371846796239801221150) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 9371900864724097204300) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 9076861008551869251592) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 8707745986390446866446) (lf 4630814725)) (node (lf 11068532857727317475340) (lf 963865983540641808) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551710733) (lf 7895990184446622285868) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598572) (lf 1130533258372415502) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112711552966797) (lf 3539327) (lf 7231871364596804927524) (lf 112711552966797)) (node (lf 16308953267) (lf 7822131141761518780444) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 9298122879135705120814) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 138002669371472) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47832447049751) (lf 98966985670696) (lf 1044942877501489220) (lf 47832447049751)) (node (lf 35737953558569) (lf 8265096193911231774748) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820701) (lf 9371954895824997842998) (lf 6241820701) (lf 6241820701)) (node (lf 2056435) (lf 792716006916276232) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 138546787147840) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 9371954882630858309662) (lf 8523341855) (lf 8523341855)) (node (lf 6778560549) (lf 9372081013107238862932) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 828759097855115276) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543626759) (lf 3211609) (lf 8560027921910960783380) (lf 1543626759)) (node (lf 130304812884109) (lf 918834384642424848) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 1144008871808335916) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976937) (lf 1107970730417373204) (lf 7449976937) (lf 7449976937))) (node (node (lf 11745222795) (lf 112161125400592) (lf 9002839860469435924516) (lf 11745222795)) (node (lf 134702591025331) (lf 7379472334386467536924) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104422856248672278) (lf 1116991671687970868) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204444672215) (lf 1130533261190987832) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12416376981) (lf 963864884028997667) (lf 1108015262517346412) (lf 12416376981)) (node (lf 499755) (lf 1134993975837786142) (lf 499755) (lf 499755)) (node (lf 8523604055) (lf 963886874261880896) (lf 8523604055) (lf 8523604055)) (node (lf 140204310388927) (lf 7674593206973476683784) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 810742502000967812) (lf 1135024764781297750) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 954862082686615592) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 1130494775062216712) (lf 7449927719) (lf 7449927719)) (node (lf 3375389) (lf 8560226075896518934540) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541129293829) (lf 3260777) (lf 7674728321559367811092) (lf 22541129293829)) (node (lf 11142328850567594819598) (lf 954873077803057168) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1958091) (lf 810743594733699118) (lf 1958091) (lf 1958091)) (node (lf 16577880275) (lf 138000521789476) (lf 16577880275) (lf 16577880275))) (node (node (lf 82814444134824463330082835) (lf 783712101566103580) (lf 936845490657034278) (lf 82814444134824463330082835)) (node (lf 31339772698647) (lf 7822230220953321111580) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120967241) (lf 9298113875234985246772) (lf 8120967241) (lf 8120967241)) (node (lf 2039929) (lf 1130537660848177232) (lf 2039929) (lf 2039929))) (node (node (lf 1269907) (lf 963869287243235380) (lf 8707800059272789360708) (lf 1269907)) (node (lf 1400987) (lf 819741997895434270) (lf 1400987) (lf 1400987)) (node (lf 123709958095056) (lf 9298077857433082495048) (lf 123709958095056) (lf 123709958095056)) (node (lf 8389599297) (lf 8781478916191355863048) (lf 8389599297) (lf 8389599297))) (node (node (lf 1035927981531652258) (lf 1008892084880637968) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 126458200129670) (lf 117653516058664) (lf 126458200129670) (lf 126458200129670)) (node (lf 7047028777) (lf 1098963530357309448) (lf 7047028777) (lf 7047028777)) (node (lf 3326245) (lf 6124994650483552600078) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 8559964868217642598414) (lf 548869)) (node (lf 22542605918217) (lf 900806791724777488) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047028805) (lf 918844280247222312) (lf 7047028805) (lf 7047028805)) (node (lf 136355080093924) (lf 96766419492876) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9740205152082650513412) (lf 3285391) (lf 792723704437309462) (lf 9740205152082650513412)) (node (lf 97318524477583) (lf 1144024264971190288) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065159822) (lf 819750793988456494) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727597867093) (lf 1044925283906158628) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161207443) (lf 89620667170844) (lf 1107982276497424422) (lf 14161207443)) (node (lf 65424633159703) (lf 819740898383806492) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248956256328) (lf 9371954894725486215220) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 8121147449) (lf 1099005862830047336) (lf 8121147449) (lf 8121147449))) (node (node (lf 10478164998020038606868) (lf 100066497396790) (lf 9003083072441500418116) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 900806791725056030) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 9298122893429356281928) (lf 876647) (lf 876647)) (node (lf 991297) (lf 9002893888271801679880) (lf 991297) (lf 991297)))) (node (node (node (lf 729663413244969092) (lf 3178809) (lf 828759097989333006) (lf 729663413244969092)) (node (lf 11745468587) (lf 139646432772112) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035209) (lf 1117010363385823272) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 1130494775464869902) (lf 7315497005) (lf 7315497005))) (node (node (lf 15944059559947) (lf 3187075) (lf 7674674279463350894614) (lf 15944059559947)) (node (lf 11879694508) (lf 1117015860944044048) (lf 11879694508) (lf 11879694508)) (node (lf 5839167571) (lf 8265042160611307880494) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028021) (lf 1130533259983028262) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147990677) (lf 900809546275553310) (lf 9076843010646034153510) (lf 12147990677)) (node (lf 135801968320663) (lf 7896107269240841109532) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 9150503894947532996662) (lf 1826971) (lf 1826971)) (node (lf 1121531563521933496) (lf 7231754255613330292744) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140077751713934) (lf 112155286855744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1135011022027194524) (lf 9371864810638310735902) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1089999768121016482) (lf 9298167931624653324364) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3211529) (lf 8707529812508821061644) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 8781695092272004923406) (lf 10000375941)) (node (lf 130304007577771) (lf 98960341893136) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 8264952087519248678956) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 96767426330644) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 86865915133968) (lf 882802294994272292) (lf 7527046286980775231620)) (node (lf 29140480991253) (lf 819740897712603164) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 9298276001523035996206) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975260727) (lf 138004548419692) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10671546515) (lf 116559171977256) (lf 1044949474571255888) (lf 10671546515)) (node (lf 66524816023593) (lf 9150593952646429409308) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305037) (lf 963880277192015936) (lf 15101305037) (lf 15101305037)) (node (lf 139104664527069) (lf 792723703497785352) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 24741763391493) (lf 954875282128011340) (lf 24741763391493) (lf 24741763391493)) (node (lf 17114325167) (lf 918828887084204072) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 9372063005305799114848) (lf 16443613413) (lf 16443613413)) (node (lf 3358995) (lf 1098975075497836556) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1122439) (lf 3391835) (lf 8560036929110215540756) (lf 1122439)) (node (lf 8707709974640019669132) (lf 1135007169977434128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 8265060173910305767468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909393) (lf 882790749182656534) (lf 909393) (lf 909393))) (node (node (lf 783713206178758790) (lf 136350381572112) (lf 8560226089090658467876) (lf 783713206178758790)) (node (lf 134702591025317) (lf 9371720694350722990108) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650839) (lf 8265042163909842763828) (lf 16577650839) (lf 16577650839)) (node (lf 140204310421687) (lf 1062957274601717828) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1515669) (lf 95668450885678) (lf 9002893914660080746552) (lf 1515669)) (node (lf 1548467) (lf 9150359766565317345310) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 1008923970718318656) (lf 17114603743) (lf 17114603743)) (node (lf 9408965512754617893054) (lf 882802293115224072) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368103) (lf 1135043456478969976) (lf 1368103) (lf 1368103)) (node (lf 954875284611965060) (lf 1144013269854748712) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638257831) (lf 828747552714588168) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 9076861010750892507148) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3440941) (lf 6125057700878335901710) (lf 155659)) (node (lf 57727112241161) (lf 1116979577059786768) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416009) (lf 1135017065582231592) (lf 5436416009) (lf 5436416009)) (node (lf 136355080077512) (lf 1130517865075179532) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 13490004101) (lf 3482023) (lf 792724803948953622) (lf 13490004101)) (node (lf 96218744414351) (lf 1117004865827602448) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223437) (lf 8264961095818015064110) (lf 6510223437) (lf 6510223437)) (node (lf 112434676557187077582389332) (lf 1107975678689460260) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 29139004465171) (lf 963856087935901724) (lf 9002839861568947552294) (lf 29139004465171)) (node (lf 93696104730988573316399126) (lf 8264961085922410414108) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778315) (lf 954863182198341686) (lf 778315) (lf 778315)) (node (lf 991349) (lf 1071986464089030764) (lf 991349) (lf 991349))) (node (node (lf 14832345229) (lf 918834390481076278) (lf 8781713156148537688168) (lf 14832345229)) (node (lf 4094074925) (lf 1008893184392560670) (lf 4094074925) (lf 4094074925)) (node (lf 942147) (lf 9371954905720602493000) (lf 942147) (lf 942147)) (node (lf 3187075) (lf 8781587002582412951560) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 1071953477867782158) (lf 2483101701)) (node (lf 15772016811) (lf 918828887084204048) (lf 15772016811) (lf 15772016811)) (node (lf 1679563) (lf 1135030259721961512) (lf 1679563) (lf 1679563)) (node (lf 139104127639725) (lf 882790748645785614) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42333143965709) (lf 3416479) (lf 8707745990788493377558) (lf 42333143965709)) (node (lf 1466419) (lf 1144050653250650128) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 8265060175009817395246) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461525) (lf 101166881374235) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295670933) (lf 963857187447529502) (lf 936849889374634040) (lf 14295670933)) (node (lf 9076626847213796245654) (lf 9371846795140289593372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 9298113876334496874550) (lf 2056395) (lf 2056395)) (node (lf 136905574121656) (lf 8781280757807751200776) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 15033680028) (lf 117653516083264) (lf 15033680028) (lf 15033680028)) (node (lf 4362592287) (lf 9298113863140357341214) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 9372081008709192351820) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 792723703766220812) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3539277) (lf 9076870019049658892302) (lf 13221666949)) (node (lf 130304007577765) (lf 963869282075574288) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 900814488306450476) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 1130517865612050452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 25839664226315) (lf 95662008287248) (lf 1071953479344177188) (lf 25839664226315)) (node (lf 64325255864341) (lf 1116978477548240924) (lf 64325255864341) (lf 64325255864341)) (node (lf 990909030104334484) (lf 8264961099116549947444) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113039213253971786519461942) (lf 135251742646390) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 14429708439) (lf 139648916504616) (lf 1107999869354557520) (lf 14429708439)) (node (lf 12416639157) (lf 9372062967922403770396) (lf 12416639157) (lf 12416639157)) (node (lf 16980353237) (lf 1144024264971190336) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703804) (lf 8560027915313891016712) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88255274414894044227608610) (lf 1117004865827602499) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 614467) (lf 1135001672419213352) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 698134917183275016) (lf 16443547813) (lf 16443547813)) (node (lf 3293461) (lf 8560117989505461846028) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 1044931880506163220) (lf 11208417415)) (node (lf 61026049810471) (lf 116553870213136) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854107422429315212) (lf 8265096202707324796972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 860241) (lf 1130533258909286422) (lf 860241) (lf 860241))) (node (node (lf 44531361882121) (lf 139648916504592) (lf 9076734923155465437220) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 7895990175650529263644) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120885333) (lf 7896125296833490157620) (lf 8120885333) (lf 8120885333)) (node (lf 140204310192311) (lf 1098986071620747332) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269787) (lf 1116988376039227438) (lf 8781587028970692018232) (lf 1269787)) (node (lf 1564851) (lf 9150368773764572102686) (lf 1564851) (lf 1564851)) (node (lf 2089183) (lf 1117015860944044096) (lf 2089183) (lf 2089183)) (node (lf 1040505) (lf 1071953477465128968) (lf 1040505) (lf 1040505))) (node (node (lf 88858040197222780681601030) (lf 711654505045000208) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1761481) (lf 954863182198259752) (lf 1761481) (lf 1761481)) (node (lf 2023655) (lf 1130517864806744072) (lf 2023655) (lf 2023655)) (node (lf 3473695) (lf 792714907807285262) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 792724803412082702) (lf 1204357)) (node (lf 57728185999369) (lf 98959536488464) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638012101) (lf 1117004865827602472) (lf 15638012101) (lf 15638012101)) (node (lf 15906726091) (lf 1098963530625744908) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885804043) (lf 3342709) (lf 828759098526203926) (lf 2885804043)) (node (lf 7010555477762724118670) (lf 1008922871206674448) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223377) (lf 918829986595995694) (lf 6510223377) (lf 6510223377)) (node (lf 112434676557187076642734132) (lf 882796796832153638) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 46732801122309) (lf 1134992876326379548) (lf 8781532975879558823974) (lf 46732801122309)) (node (lf 135802505339063) (lf 918820090991345692) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827037) (lf 1144014369366474806) (lf 1827037) (lf 1827037)) (node (lf 991337) (lf 1108015261108060268) (lf 991337) (lf 991337))) (node (node (lf 8117414155484147122316) (lf 1008906383028650038) (lf 9076897092324469669996) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 7822320294045380313118) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 8265096220299510841420) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 9076842994153359736840) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 8560117990604973473806) (lf 4630618117)) (node (lf 59926403915789) (lf 1135001672419213328) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1144052852273938472) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 1044920335231418382) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049483) (lf 3359103) (lf 9076861016248450646038) (lf 95118293049483)) (node (lf 12148170899) (lf 711654507326717980) (lf 12148170899) (lf 12148170899)) (node (lf 7852433477) (lf 9150539919346505515054) (lf 7852433477) (lf 7852433477)) (node (lf 9298276040563618513076) (lf 107763951951940) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 30238650327059) (lf 1134993975838007326) (lf 1098979475960266808) (lf 30238650327059)) (node (lf 35737953558581) (lf 9150503880653881835548) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321693) (lf 9371909859828724056118) (lf 6510321693) (lf 6510321693)) (node (lf 1007723) (lf 792714907404632072) (lf 1007723) (lf 1007723))) (node (node (lf 352291) (lf 136350381572160) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 9371909846634584522782) (lf 8523341879) (lf 8523341879)) (node (lf 7315693605) (lf 9371954912317672259668) (lf 7315693605) (lf 7315693605)) (node (lf 3211535) (lf 792724803277864972) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 792723704303091732) (lf 1006706695)) (node (lf 103915460010125) (lf 1144013269854748688) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 1008900880973955116) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 1130533258775068692) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961448974183116652550) (lf 4496818192) (lf 7674674287159932289060) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 6641602571436743295004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653250196) (lf 954862082686713908) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775538391) (lf 1044936279022436408) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7896026205551422750854) (lf 94562496806956) (lf 1108013063494090856) (lf 7896026205551422750854)) (node (lf 136351858475188) (lf 954849988058611742) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980353181) (lf 1117004865827602496) (lf 16980353181) (lf 16980353181)) (node (lf 2089087) (lf 792724803009429512) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499013) (lf 1144026463994478659) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 1135002771930857512) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986815079) (lf 738675560167014408) (lf 7986815079) (lf 7986815079)) (node (lf 3277079) (lf 8560172032700990390284) (lf 3277079) (lf 3277079)))) (node (node (node (lf 22541129293831) (lf 3309923) (lf 7231952420594004721684) (lf 22541129293831)) (node (lf 11142328850567594852390) (lf 138546787123216) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1958097) (lf 9371954890327439704108) (lf 1958097) (lf 1958097)) (node (lf 16577896691) (lf 1130494776941264932) (lf 16577896691) (lf 16577896691))) (node (node (lf 1225023080250834952) (lf 89620666974236) (lf 9076861023945032040484) (lf 1225023080250834952)) (node (lf 9002857884217955877012) (lf 810733699129049116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510256201) (lf 9371864822732938641460) (lf 6510256201) (lf 6510256201)) (node (lf 9150697582724241866934) (lf 1062963871671484496) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 221195) (lf 918833290969448500) (lf 9076861034940148318264) (lf 221195)) (node (lf 1466539) (lf 8264952079822667284510) (lf 1466539) (lf 1466539)) (node (lf 794705) (lf 1144050653250650176) (lf 794705) (lf 794705)) (node (lf 1040449) (lf 7674674271766769500168) (lf 1040449) (lf 1040449))) (node (node (lf 100617059360903) (lf 85766202163216) (lf 100617059360903) (lf 100617059360903)) (node (lf 1892567) (lf 109955995140136) (lf 1892567) (lf 1892567)) (node (lf 7047274537) (lf 1130533257969762312) (lf 7047274537) (lf 7047274537)) (node (lf 3195173) (lf 9002677718788222386190) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 8560036925811680657422) (lf 1335431)) (node (lf 3020251147) (lf 112155286634512) (lf 3020251147) (lf 3020251147)) (node (lf 15638012041) (lf 1117009263874179112) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 698140415144149006) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3277175) (lf 1062946279149895702) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 1008923970718318608) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101206729) (lf 1116988373153087534) (lf 15101206729) (lf 15101206729)) (node (lf 139104664576213) (lf 1044926383417786406) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537312403) (lf 810737553727979550) (lf 8781587019075087368230) (lf 10537312403)) (node (lf 100617327796375) (lf 1116978477548437532) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810587) (lf 9298059833138968330294) (lf 1810587) (lf 1810587)) (node (lf 136905775554745) (lf 1130538762373087342) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10551816850382935736334) (lf 109955995140131) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091061) (lf 7822338308443889827870) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 9150548943038434689100) (lf 1892515) (lf 1892515)) (node (lf 3449251) (lf 9003083039456151584776) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 8560226076996030562318) (lf 9463472261)) (node (lf 11068532865973856059404) (lf 1008901980485435408) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162629) (lf 8264925065921484406828) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 1098963530759962638) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 774704907278172292) (lf 10939293736) (lf 7674593222366639472676) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 7895918118056491204636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726246480931749908) (lf 9371909855430677545006) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298276040562678857908) (lf 127555161251944) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10256632915856606773254) (lf 100066497314856) (lf 1062957276011003972) (lf 10256632915856606773254)) (node (lf 66524816023607) (lf 9150539909450900865052) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369933) (lf 9372062982216054931510) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 7231799291609604079624) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 139648916504640) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 9298275992726942973982) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 9298167937122211463254) (lf 15906709733) (lf 15906709733)) (node (lf 3440913) (lf 882802293383659532) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617368583) (lf 3277145) (lf 8707601874500905631764) (lf 2617368583)) (node (lf 6936768500368374268044) (lf 954863182198259728) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 7527172396562072010796) (lf 130306155323533) (lf 130306155323533)) (node (lf 909421) (lf 738675561106538518) (lf 909421) (lf 909421))) (node (node (lf 96217938911367) (lf 116559171977232) (lf 7674728330355460833316) (lf 96217938911367)) (node (lf 134702322573477) (lf 7895981168451274506268) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577650899) (lf 1135006070465888308) (lf 16577650899) (lf 16577650899)) (node (lf 140204444672183) (lf 1071957876786708536) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1237129) (lf 1008900885470511148) (lf 7674728341350577111096) (lf 1237129)) (node (lf 516139) (lf 7379472335485979164702) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 1008922871206674496) (lf 6376054815) (lf 6376054815)) (node (lf 1148555360443678942) (lf 8560036922513145774088) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1026919682631049378) (lf 1135024762163740739) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115943859833552900) (lf 963869282075574312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 96766150270984) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 8707800028486463782924) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134926016521) (lf 3309929) (lf 8560226080294565445652) (lf 40134926016521)) (node (lf 97318524510375) (lf 963880277192015888) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663119) (lf 7379508373079091216430) (lf 1663119) (lf 1663119)) (node (lf 16577880243) (lf 828752501791981604) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 810737553593761820) (lf 1044931881714122790) (lf 10134659219)) (node (lf 65424767508519) (lf 7896017197248293535772) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549291054145634376) (lf 9371900851529957670964) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 8121147509) (lf 1130538760359821392) (lf 8121147509) (lf 8121147509))) (node (node (lf 1269899) (lf 1008905283517022260) (lf 9002947964452679057476) (lf 1269899)) (node (lf 2056363) (lf 7379517371482252951582) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 9371864833728054919240) (lf 843877) (lf 843877)) (node (lf 1024097) (lf 9002839845076273135624) (lf 1024097) (lf 1024097))) (node (node (lf 1035923583015338118) (lf 1116978477548142608) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 123151745286184) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 1107970729612066824) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162407) (lf 792716007318929422) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3424553) (lf 8781325797102559870990) (lf 155655)) (node (lf 57727112241189) (lf 918821190502694928) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899512329) (lf 954873077803057192) (lf 4899512329) (lf 4899512329)) (node (lf 128108541542600) (lf 828747552983023628) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9740205152083120300038) (lf 3342703) (lf 7231862349700968775702) (lf 9740205152083120300038)) (node (lf 131403519221927) (lf 954875276826345488) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 7379517380278345973806) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 1130531060825522212) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161436819) (lf 85766403784732) (lf 7231952430489609371686) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 7379517370382741323804) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778333) (lf 9372080995515052818484) (lf 778333) (lf 778333)) (node (lf 8121147497) (lf 1130537662458789992) (lf 8121147497) (lf 8121147497))) (node (node (lf 10478164998020038606860) (lf 100060054945846) (lf 8707908152260916215888) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 918821190502973470) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 9371909869724328706120) (lf 942183) (lf 942183)) (node (lf 8120967233) (lf 9076680864566774104072) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1089541) (lf 3211577) (lf 882802293517877262) (lf 1089541)) (node (lf 11611234443) (lf 810742494416699408) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249731208) (lf 1135024762163740712) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792233005) (lf 96767426281486) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957888523) (lf 3219847) (lf 8560117995003019984918) (lf 24740957888523)) (node (lf 11879694508) (lf 1135030259721961488) (lf 11879694508) (lf 11879694508)) (node (lf 14430150867) (lf 9150485876150976970798) (lf 14430150867) (lf 14430150867)) (node (lf 136905641205973) (lf 1071947981182058534) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295474325) (lf 918823944785068062) (lf 9003074048749571244070) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 8265042150715703230492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 9298077847537477845046) (lf 1728715) (lf 1728715)) (node (lf 136905708437688) (lf 7674476113383164837896) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1302685) (lf 116559171977280) (lf 1302685) (lf 1302685)) (node (lf 1564735) (lf 7896161313535881281566) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 9371954907919625748556) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 792716007184711692) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 9076842997451894620174) (lf 11074117765)) (node (lf 130303739125901) (lf 900818886352863248) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 7527091331768779194412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 96766956363796) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828892453707908) (lf 10939072528) (lf 936845490522816548) (lf 918828892453707908)) (node (lf 64324987412517) (lf 85766202261532) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 9372062977818008420398) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975031351) (lf 130853696135278) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12282159251) (lf 123156241842216) (lf 1062963873080770640) (lf 12282159251)) (node (lf 11511308765289750364200) (lf 9298167905236374257692) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16980386013) (lf 1008916274136809536) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527037) (lf 6789140484234552836104) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 29140078338053) (lf 954875276826345539) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325151) (lf 954857684640038952) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 9372081019704308629600) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 1107982274752593932) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134610055) (lf 3473755) (lf 828759098391986196) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 1144014369366392848) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 9150503889449974857772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893033) (lf 1044920335768289302) (lf 893033) (lf 893033))) (node (node (lf 9346855575561) (lf 136347495456784) (lf 8707800041680603316260) (lf 9346855575561)) (node (lf 134702591025301) (lf 6715398554930970476572) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951382) (lf 9150485879449511854132) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805995245751) (lf 1130533261996294212) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12416360585) (lf 95662008434734) (lf 9076680890955053170744) (lf 12416360585)) (node (lf 1548459) (lf 783713200876404766) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 1117010363385823296) (lf 1827031) (lf 1827031)) (node (lf 1040509) (lf 936845488643768328) (lf 1040509) (lf 1040509))) (node (node (lf 30239724216359) (lf 1144050655733727352) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026932878649892996) (lf 100059853537320) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577847527) (lf 882790748243132424) (lf 16577847527) (lf 16577847527)) (node (lf 3359007) (lf 5534689832924518449166) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 792723703900438542) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 1134993975837704208) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 1144024264971190312) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 1044920335097200652) (lf 1925227) (lf 1925227))) (node (node (lf 109960357789828) (lf 3195253) (lf 7231871356900223533078) (lf 109960357789828)) (node (lf 131403384971407) (lf 1135019264605519888) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395921) (lf 9150404811357684154414) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434676557187077582389300) (lf 96768164585510) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46731190509587) (lf 1116982328255512604) (lf 7674728331454972461094) (lf 46731190509587)) (node (lf 101717107957927) (lf 9150404801462079504412) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007711) (lf 1008906378532094006) (lf 1007711) (lf 1007711)) (node (lf 8121131113) (lf 1130534364192292972) (lf 8121131113) (lf 8121131113))) (node (node (lf 14832607389) (lf 918834384642531382) (lf 9003074085033454960744) (lf 14832607389)) (node (lf 4094074909) (lf 1116979577060065310) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 9298276015816687157320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 9002947931467330224136) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 1107982274886811662) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 963864884028997648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 1144037459110920232) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 1130511268139532302) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217707533) (lf 3473789) (lf 9076680872263355498518) (lf 42334217707533)) (node (lf 3691421747) (lf 1144052852273938448) (lf 3691421747) (lf 3691421747)) (node (lf 1089988771796639890) (lf 9150503890549486485550) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104664461493) (lf 101166882185272) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136348821) (lf 1008895937332641822) (lf 1044936280431722552) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 7822338307344378200092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 9371900852629469298742) (lf 1663131) (lf 1663131)) (node (lf 1024123) (lf 9076428662987640897544) (lf 1024123) (lf 1024123))) (node (node (lf 1335331) (lf 123151745286179) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 9371900839435329765406) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 8265105231896812109908) (lf 7047258149) (lf 7047258149)) (node (lf 3391755) (lf 7231862344203410636812) (lf 3391755) (lf 3391755)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 7231799298206673846292) (lf 13221798021)) (node (lf 103915728511117) (lf 1008905279020367888) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114897932) (lf 918828887084367916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943791) (lf 1044920335634071572) (lf 16040943791) (lf 16040943791))) (node (node (lf 17043571204103) (lf 98966985670672) (lf 1098975077108449316) (lf 17043571204103)) (node (lf 33538661720085) (lf 1134992876326158364) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269653364884) (lf 9297978767246163886132) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113038991888536552793096246) (lf 882806692436803640) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12282159239) (lf 810742501865848876) (lf 1062977067220303976) (lf 12282159239)) (node (lf 136901614297269) (lf 9372080982320913285148) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832803997) (lf 954875276826345536) (lf 14832803997) (lf 14832803997)) (node (lf 1139548161054572732) (lf 8707601867903835865096) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88255274378863047984037892) (lf 1135019267223158860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 819750793317302312) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 698136016694919176) (lf 15369543845) (lf 15369543845)) (node (lf 3326229) (lf 8707691942095406694412) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3514795) (lf 1062946279015677972) (lf 1237127)) (node (lf 61026049810447) (lf 117653516058640) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898083468) (lf 9150548925446248644652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260479568) (lf 1098963531296833558) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1224988445433233416) (lf 139646432993296) (lf 8707908128071660404772) (lf 1224988445433233416)) (node (lf 9002857885867424759972) (lf 8264925057125391384604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510272585) (lf 8265060178308352278580) (lf 6510272585) (lf 6510272585)) (node (lf 135805189939383) (lf 1107993270875504708) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 237595) (lf 1135002771931029550) (lf 9002947957855609290808) (lf 237595)) (node (lf 1564843) (lf 9297942726354516951070) (lf 1564843) (lf 1564843)) (node (lf 1826975) (lf 1135030259721961536) (lf 1826975) (lf 1826975)) (node (lf 8523817057) (lf 1098975075229401096) (lf 8523817057) (lf 8523817057))) (node (node (lf 88859811084653856798556166) (lf 85764591550480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1892553) (lf 1008906378532012072) (lf 1892553) (lf 1892553)) (node (lf 16577781927) (lf 1044920334828765192) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 7674512145478718750734) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 6789149494732342476814) (lf 1335429)) (node (lf 10920940888539839889416) (lf 100059182333968) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 13490495625) (lf 1135019264605519912) (lf 13490495625) (lf 13490495625)) (node (lf 16040943819) (lf 1107970729880502284) (lf 16040943819) (lf 16040943819))) (node (node (lf 80396297311661228071944203) (lf 3162487) (lf 882802294054748182) (lf 80396297311661228071944203)) (node (lf 8781505959783715651750) (lf 1117009263874179088) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632368042000) (lf 954858784151830574) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104933028083) (lf 1130511269750145062) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182836931262867980292) (lf 1144003926019784732) (lf 9002893904764476096550) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 954848888547180572) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 7527172402059630149686) (lf 1810643) (lf 1810643)) (node (lf 991289) (lf 1130538762238869612) (lf 991289) (lf 991289))) (node (node (lf 1302559) (lf 1116992771199623222) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 9150485867354883948574) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 9150539935839179931724) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 8781713103371979554824) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 9076626824669780443150) (lf 2483200005)) (node (lf 11068316684945203691532) (lf 1144008871808172048) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535388921925) (lf 6715398563727063498796) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127393965) (lf 1130531059349127182) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95118293049477) (lf 3383707) (lf 792724804888477732) (lf 95118293049477)) (node (lf 16308936883) (lf 7379409283991684235292) (lf 16308936883) (lf 16308936883)) (node (lf 5704818709) (lf 9298113871936450363438) (lf 5704818709) (lf 5704818709)) (node (lf 9298276040563618382004) (lf 114361021718608) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 47830836371475) (lf 94568939094056) (lf 1107986675215024184) (lf 47830836371475)) (node (lf 31339772813353) (lf 9298077833243826683932) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820749) (lf 9150593966940080570422) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 7231790284410349322248) (lf 2072827) (lf 2072827))) (node (node (lf 417827) (lf 136347495456832) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 9150593953745941037086) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 9298276022413756923988) (lf 7852564549) (lf 7852564549)) (node (lf 3260687) (lf 7231871351402665394188) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1543577607) (lf 3539287) (lf 7231862348601457147924) (lf 1543577607)) (node (lf 130304812884133) (lf 100059853537296) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301381) (lf 1116987273641459756) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718383) (lf 1071941933398343700) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938911371) (lf 109962102112272) (lf 8560118002699601379364) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 6715389547731715719196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 963869282075672628) (lf 1761367) (lf 1761367)) (node (lf 136905775538359) (lf 1130531062167699512) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237141) (lf 918828892922937388) (lf 1071986465498316908) (lf 1237141)) (node (lf 516157) (lf 1008893184392364062) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 1135019264605519936) (lf 1826911) (lf 1826911)) (node (lf 8523800687) (lf 6789149491433807593480) (lf 8523800687) (lf 8523800687))) (node (node (lf 125906229502117) (lf 963886874261880867) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 98960341893160) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 1130493675550572552) (lf 7047274535) (lf 7047274535)) (node (lf 3293463) (lf 8707745985290935238668) (lf 3293463) (lf 3293463)))) (node (node (node (lf 40133315338247) (lf 3178857) (lf 7674674278363839266836) (lf 40133315338247)) (node (lf 11142328842320922066958) (lf 139646432968720) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1712271) (lf 9372080991117006307372) (lf 1712271) (lf 1712271)) (node (lf 16443662547) (lf 96768029392923) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 774708756574732316) (lf 828759099599945766) (lf 1204243)) (node (lf 9002857885867424645268) (lf 7379508363183486566428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120967253) (lf 8265096207105371308084) (lf 8120967253) (lf 8120967253)) (node (lf 9372063017957162926262) (lf 1130533262801600592) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1286299) (lf 918833285130903604) (lf 9003083065844430651448) (lf 1286299)) (node (lf 1466523) (lf 9150395795362336374814) (lf 1466523) (lf 1466523)) (node (lf 15101321425) (lf 1144052852273938496) (lf 15101321425) (lf 15101321425)) (node (lf 8523620417) (lf 8560117987306438590472) (lf 8523620417) (lf 8523620417))) (node (node (lf 127005875364007) (lf 900805692213133328) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761415) (lf 112155286831144) (lf 1761415) (lf 1761415)) (node (lf 7047258153) (lf 1071941932593037320) (lf 7047258153) (lf 7047258153)) (node (lf 3260709) (lf 9076464695083194810382) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 8707610878401625505806) (lf 1204363)) (node (lf 7181017131) (lf 116553870016528) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035269) (lf 1135023662652096552) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478797) (lf 1130485979371716622) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476787339) (lf 3309943) (lf 1098975076168925206) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1117010363385823248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556937) (lf 1135002771931004974) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576181) (lf 1044926381270302758) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147925139) (lf 819744752982736926) (lf 9002947947960004640806) (lf 12147925139)) (node (lf 135801968418983) (lf 1134992876326354972) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827027) (lf 9371846809433940754486) (lf 1827027) (lf 1827027)) (node (lf 136905775456441) (lf 5534653800828964536328) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10551960982613777399830) (lf 109962102112320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 7896125284738862252062) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 9298122895628379537484) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 792711609138135052) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 8781587005880947834894) (lf 10000343173)) (node (lf 11068532865973856010252) (lf 1116988373152940048) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535388872717) (lf 810742495222071340) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930401964) (lf 698140415546802196) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 918820095354028164) (lf 89620666875920) (lf 8560036937906308562980) (lf 918820095354028164)) (node (lf 1482805) (lf 9150296715071022415900) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 9150593962542034059310) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 127555160989800) (lf 2023543) (lf 2023543))) (node (node (lf 10256777031044682629126) (lf 10939269160) (lf 1071964475265761348) (lf 10256777031044682629126)) (node (lf 66524279136297) (lf 9150548916650155622428) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241755165) (lf 9372080996614564446262) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 8559964864919107715080) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 139646432993344) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 9372062969021915398174) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 9372062999808240975958) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 936845488912203788) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617434119) (lf 3293529) (lf 792724803814735892) (lf 2617434119)) (node (lf 8707709976289488486564) (lf 963870381587218448) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 8265042159511796252716) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976913) (lf 747682760361295894) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671480967) (lf 117658683621392) (lf 8707745998485074772004) (lf 10671480967)) (node (lf 134702322573461) (lf 8264916049926136627228) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134423) (lf 1144013269854847028) (lf 14430134423) (lf 14430134423)) (node (lf 136905775440055) (lf 1130517868833275972) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1515671) (lf 1116987276527599660) (lf 8560172056890246201400) (lf 1515671)) (node (lf 417835) (lf 7527046288075924013086) (lf 417835) (lf 417835)) (node (lf 8523603999) (lf 1117009263874179136) (lf 8523603999) (lf 8523603999)) (node (lf 1148555360443678910) (lf 8707610875103090622472) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1026915284114751620) (lf 1144031961552699427) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 1008905279020367912) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 96767426232328) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 8707908114877520871436) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740061023700435124228) (lf 3342697) (lf 9002947938064399990804) (lf 9740061023700435124228)) (node (lf 97318524510351) (lf 1008916274136809488) (lf 97318524510351) (lf 97318524510351)) (node (lf 1958111) (lf 7896017207143898185774) (lf 1958111) (lf 1958111)) (node (lf 9224480056519836713138) (lf 882795697320525860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 810733699330375708) (lf 1062946280223637542) (lf 12013707411)) (node (lf 65424767508503) (lf 8264952078723155656732) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549304248956272724) (lf 9298122882434240004148) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 66528440393785) (lf 1062977065811017832) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1286173) (lf 1116991674574110772) (lf 8707908145663846449220) (lf 1286173)) (node (lf 2056347) (lf 7822239229252087496734) (lf 2056347) (lf 2056347)) (node (lf 942181) (lf 8265096218100487585864) (lf 942181) (lf 942181)) (node (lf 1024065) (lf 7674728314962298044424) (lf 1024065) (lf 1024065))) (node (node (lf 1035927981061849222) (lf 1134992876326060048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416069) (lf 136347495432232) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915977) (lf 698139315498287116) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211559) (lf 6789077437138304417806) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p31926 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc029800b0002055c0a38ff71fda38dc2d68e1b0baa17f47f98879096e1e4442083da9c6f09f40dd8e351c6e028490c802500a209241554e1b8bb2002c00085ad238a1fec2fe844510f21e4442083db096e12d470d8e191fd23fc47fa9219049a17243a386429fef411c81b904d243a3fda813c3ed02a2488a7f6c70b0e0e40d23b2c7390ec938a62f8805500a611dc7148e271fda484c8134fed80aa01dc03a85f100a63fb41fd815702be40b27f6c3ed02ae057c7f65121910a20a222fc0ed08be0be402b805900aa014c89090992122400c8f6512185f2015c02c8055244a3fea0c7c18f0af206b2817c1b9009e0092712c2dd05d20e02711c3eb09320fa2004c2c90011137e08d87c9104d002600480010ba61c642d7921488bf40bc17c80ed00ea01dc02c805500a6117c8f68e23221e3a6480d8e9b0346039423e848102ae057c009801f20c644240aa84d709ca137c1f691210a621c2c71283e90b9617043948c0a9c470be48f68477203211cc238841302be405c22b83fb0bda178c811870b2455117e913902f05f203b402c805500a6388c88790fb1d32406c74d81a3051209fc145911d08fa120422f8155002a040c08283810a62063c0d68543203e197488d445f80b203b402a9227205e388c80d8077221e055c831815f2212068c87d828b223a120423e8e9b1d32135c27284df07da4484298870b1c4a117c88d865b223217041f185450aa606b222fc5c708be0f8a80fc5c708be0faa712c4b1098a472c166911e9c470be402c805500a611dc80c841308e211d4239902108ae0fec2c885e3203a196c80f845909420f9c0d4801502a9115e2098e231c4a115a915c72b181548a62a58530a44f0be491251cb800e00048e547c9914e1f22449c7971125485e238847309be14c290ac5fd03a21fd443c521388260fec238847308af137c298857908ae1282907c5cf009e0f9a8f3c86d108940be8f382f901da015c02c8053205e483c8f69090a41f055c0af80ed00ee016402a805323da406c83191090346039400f815509ae13948e8870b224140be17c91e7205e015c02c805500a647b47fdc4771ff540be0ab815f205d474625b8007000248528e5c11b239614023fac8a70fe940be03a807700b2015402991ed08e211dc23a84731c4a388c7f59017204212dc817901d08324742900c4d70a01479e17c80ed00ae016402a80532402483c8018477240e3fea3fdc5d30b5a002400091e70bfa02bc43f81cf0f371e6c3fd520fa402055c0af920f242603b403a807700b2015402980070002489480d906322120a2c25b911d205e44642f183fb09ae139490b9120a44b014c903521381da01dc02c805500a6001c00083ed240e3a6480d8e9b20c6442414481a304fe120423e84b702aa040c08283810a62063c0d685730e2e141490991d8a41f483c911c15f02ae01d403b805900aa014c238847708ea11cc90390171fd638948108e23096e40bc80e91d18bc60fec26b84e509be47448115221804a487e0be80a0a41f057c0ab9201241e038c03a807700b2015402984750832481c90f520f893a028c0d6817700ea01dc02c805500a611c423b847508e60fb420c815502060414907851b031e486490fd0171fd64074810921d896e40ba90cc28304fa0e02900c0ed00ae015490080ed2432482602c8053241148660af8157243a3fb28f2d1e507b540be00580010b5a174c38c92189fdb01dc02c805500a611c423b84731c52389c80a90251fda17c425b83fb09ae139426f902f23a314c4385857923a210d4250521d82be055c03a807700aa40b6005800108ee11d420c90251fda40ac8168719096e16b42e99218a43716b490cc5fd11620f6a90bc70b242b14048e8921390b6229c05687c902314846442885c99f30b3467c520f8a620dac0ca5003a0060a14848520d8a8a10b424d8466a3fb11dc8fe520b803e0552904d0fb240f06ec42a5205837607fa901c5e503fd480684c8ffd88ee3ff28ffc7390ec547f623a829aa38b1c1c2ea91c4a3f71ce410085eb0bde1d928fcc1bb040147de0d481ab156947d6090812b004947ce23b8eb6a3e3152c26651ef8e7215b432b8762a3db06ec2f88200a3d721044538826a3d3151424f8466a3cf174c8e251e58236478e42191e1910a1f2a8efc6750d65472e8e587c8a3bb151c1ce91db8e6e1d428ecc00b000214148e683d6a3af229c42048558be207fa405c8ad10151e763ce8854a3ab211443687f8a3a7154423651d1801600041eb91cf8a02473642091cb914e216a8e4c81d11461f7a8d1c58f234620fa8e3c7390ebd471600580010b5a0f642fe88b19082229c43c460d8cee12ba305c60b0b221832445d1a111611e7e3cf888aa38706f40df8380a3831cdc1d086370ea546fe3cf87bf01e11f7641c87c1915a1f723d0c7a10f8146f641c881b915a206a8ddc0b903aa09928dcc623047946de15991b5844a0e641c051b382de15040c251b187320aa413151af855e0c2a8d6c5cb07d146ae3f98871914a1ff23c6c78d10e2163a40bc88d102d204e45b8812a35303f401251a7894e133a455c8ad1155469641b87e7916e1f9a3f7c86f0fdd22d645b88b4a347229443851a18f421f8a8cfc16f0156061c8cec0f123371f7445687baa333466463380ad1465466605580b11519465e30d837b0a61) (ReplayFast.packedGroup 6 0x19d42e585a4a487058c82c5241896e0f6a91fc0570282000c042523d808a062c81f523b860a48b291cc02d00523ec291bc87d010a48d643687aaa46717b4197c06507f50cb6196836d065d48c62df87210c1148be02d8093001d3fe60d88ff8a45b06cc912522b836608240f79227a0360212912c5d700be07c2911c6750e3a1bd290ec1b301f20bec0f8814110020bde44287d485e70bdc1b282f290ab01c442a521b824e153c26752158b1e1b2443988a7113147be1e291eea427107c904c5c10c05481e90387810eee30d2903cc2d0ed630ba35ec51b0a2a0f043b0400b8dba002a35bc1b9008e076a321c6bd0b2a1ada31fc6430b2618fa457c8af101f223440751eb843609e28ecc4c10a61472e3098658a38b19d435a51898cea172c35a5155877a0c9a8a3d14722aa451c8b451558e264622599c0af1665452641a887e839f06c40198235039d451e38c870f22dd447604c80e4a12302640605063a3860e0433e82bc8def19d435c46f38de6166c37b504da28e452432d9144a08f17bc10050418a8615141f548239146208a113c25f04ce089c05f503f813202fa81ec17d02ee02fa81bc4a90cfd1f36453888e8f2f1e5c3e65035837a089c01250338dfa37ea816c2fd03e1409e3fb8891910a2242811c2b3070140860dd85eb0b49407e0f8901b90e21e8a80cc8a70f49405e4388876a01b010c1f4500b8b4a1cec33d8530a01301341f450078bbe1812802c1b123aa074a801c3cb07b14006019803b1f453ffe28e852f08cd3ff60d881ce9ff71cec7fd4401879616b420083d8848b09141c04ffb8cee14c27fcc2c90b5e00dc0e84ff78b5a10142fe4ff5868e1ff445288249fe7089404f80e48ec71ac43a7456b829a15ac0d240c78ae20f1c3b140c38186004c0634ff1891e03c234ec7390ad21bb43b045098d5a1a742d2444f8c2638c2225c44b0a12113a7f7c7370a9a1a8c3a94feb8f3a1faa7f4c7670ef237127f3cfe71ae21d9c6b74fe78eea1dfc6e347518aa21d42719c4310e7a15b4325876306de186a718c7370e9e1d4433a85c50b49387e0dc80410b9a0b940f04e1d809a0f9270dc7a50f23003c3c8878e8ff71ce436987610a3e19fa3e6d12f0e1645523cbc7190e0e44da394c3c50ec91c062e083e28c1b170c30344dfa4221ea2262c5af039d063e0dd831703fd002e1e091c680130024076805700b20154029800b21324244801812b837617c40fe40a18f2e1f32005c00900ae016402a8ffb0016002402b805508ee11d4803400b8be206ec02981fd098a002402b805500a60a1400586fb240e01dc80287191ffe0c64380900a80ef1064305400b898a0a14004807500ee015c02a922501420c640b2835120163f9c60585d90832104c8029001096e002a050c4c5050a4894004805500ae387470f827d050617c40dd807500ee028c039805308e211cc05081a502d6063c26f8025200a013409584192002301c30384b50b7e402226fc00900aa015c1428e1d05060694051827d0142387c0dd807500ee014c0c78025009a012c26f9000831f09f414182b90202063a26fc7fb1ff11316004805700aa3ff2240c4bf098a14c223ec5730359117e0dd85e503f9115e04f828d01c909fe367857f0bf9095e2df86048017002c000921a8013095c22f80ed00ea01dc02c805502be386c22b901b22121c5c0d1815f2212055c8318e9b1d32014c394847d0906002488c85e307f610548878fe9096e42f426f81b90b860afc0f081dd002600541208249049a03940aa861b0512169415d83808013120c88e8e9b1d32014c004921d217a443c0dc804f0b9e1204072902f051209fc0818ff307011206241911d243a443c00490bd090211f400f8e310b9e013c0dc8e9b1d3209340f182bf09be12c425c901f223e18342984e31a23a196c88d472982a20fb45f4445782be095c02c805500a611dc80b84570e161c64811901d09ca38ba22bc25700aa016423b815f202e055c7f5807500ee014c22b8475204238bc80e8009243a403480c81b90826013c2e783fb1816388c0f085ed0d561ca2717c41909c7178c1fd445784ae015402c847702ae3fac03b84d709c6474480c847108ad063e298818f0701386e12b80ed00b2015480a847721f5095e91282571c3617c40dd845f01da01d403b80531fe207f402a832520820c5c819870b02ae3fbc7198e310be2014c0a883fb063a06ec1439219207e38bc20a90391fd212dc80984df0b86092415f81dc9c5f0154039903d084e38bc80985cf009e3fce12481de9fe317c40dd8053050a07f27f6c7f5104d38be0ab80091fdd095e70d85f101da0154814825722724894029815107f6120c20a8e29a29219848a242578be206ec02981fd01da015470d902903463adc75d85f10376117c03a807700e60a341488e29062e0c9418e912d229a0e041e8805302ae054483583fb096e1c2c2138fe9218e170c26f82bf03ba0e7c12b81ad228e15cc22291d889bf001c00084df068d38a670d80ed2411386e2f881bb00a607f470d8e2900aa014c912831d08ee17c40a8814b07f612742098e2f1c5a4864155839f0359386e2f881bb00a6386c0fe4fe98b76002c00084b705920f6c8f583469c6f466459a80af15c1386e2f88053204e0fec20c849908ea11c47148477244a0c74192831707a201d403b80a300aa)) (q (ReplayFast.packedGroup 6 0x346c042501f82ca02140159058944b159c298458b8bc23a0c74081bb03fa07fc952831f064a437484483cb005e015c04287a5114e2104936925107b643ac25890c70b7e19d4359839d243103f60c58045017d021e87280fd0b4e021c3af8a2521ce162c86a872121d616dc95a4a258ebe021c2d890eb0e424a4486a475f8b4e4a62364c5e50c09021e2c1857f0afa289437d902d21ce49d4876875f217a016480f90d50e4243ac2f180870b6e1eb43d590dd106a21b420a88a110060fec0f784d704d21b243aa8757239643a280fc05905fa407a3afd275218e117c141875ea4fb1dcc3645275944a1bec2d385e10e3643ac2db800121ba1eb441a8861082a4a0a937c6d30b4940b651286fb0b0615fc2be85b10b6643ac86e871b0e4243b486a80010f5a1eac41a886d1142200c20a926f217a0164816526f837617941fd84d724fa1b3a512d2751449402618f8323070128962d390e70b6643742f1926e81fb439407e8a250b7a4acc2c590d50e4243ac80490bd00b24a7c95ad0dd0bc649de20a8606910f015c94f458ba4ee43b437d85bd041242f486381bb0bca07fc0fe926705f209a414290e90c0e404c2ec8055082a437401780810f5a20d444388a10eae1b2c2c58648a4ef16f42f0871f21aa082485e81bb03fe0c9493b90890c0e210402b8415114e43743d2802f01014ace93a8a24a56320d4450529d84d20aa2122c6390c7a1d1c122527b8bc21812512d0e70bc64a7437d927b21da289485e820921aa1c8487586730e824aac86e92af882a4ab62e08606a55700bc25a92510d1a224e4498844944b289487352a9882a4a9e2e092a18bc6181a93dc5e31d061c7c86a8209217a431c0dd81ff03fa499c37086d704fa0fec300927b0b494a762f192a521ba00bc95090bd00b218142df929d21d54a862f192a0a54b178c951c41524114a860dd81fd218e0a1480980550c0a17042df90dd21d64a7e017929da4a24a6e80c8080a533178c302529789920b9c35c52958b824372949c01f01894a4610490bd144b431c933865d21d103f687280fd0b7a49d437d8a2521aa1c848759009217a016404387a50f5a229c41a884110c2493a804c5e303764022512d2750df616f400087a50f5a1eac453883510da21044308803144a42f40d98059249e43ac38d928b21d9493e2f19283082a43741e5802f249d4a0e1fd9283240128962f181bb144a07fa941c4b12505289693a92910376178c0fe83bd0ebf43b474190c724ce43a43af875714494a460dd80010f4a229c420928f8bc649dc0ff528d83660164945c5dd205949f617c81fe8113184c31e4001810e000404452758bc61b42937c4150c05494e18c81fea0130d440ff46d18b7a18121ecd2530c7103f687290e701fa42f402c83d921aa021c3d288a7111e402468d871f0e4243b487586730e821a3425884b50972437436890589a3740243d288a71082346c9378c0aa0131e9445388410df6346c804926f882a43741e5802f07b612dc4cb905921da0c14935c15b211140262f1900921da1bf491890eaa0131bec4cb920921b9265e1e589969a3701640d987a50f56229c4368841100607c42c485dd21da182c20a90dd132f00bc1ed9251096e49b487582e720b10f6602c85e3010e1e943d588a710da2104447880310561c5c1ec899705f60bf484490ed09ca49d24cbc1b303e20d1c2c385dd21da1c6c8758741059a1a3482c84b1096a4374368c4150b8240221ecc3d900b2021c3d288a710821eac43688030e2e20ac3689089132e0bf487684e524f9265e02c81b303e2265c1a38d1b0bba0afc20a90ed24da4372368c059010e1e9445388410f5621b438b87a3114a1f4441582fb068e0afc93743d980b2021c3d288a710821eac43688030e2e20ac0d985e305f21b440f88347211216242ee82bf21da49dc1ec926d24d54a2617c82fb24fa4a1e272908881fb178c0dd80fd21aa063c84481ff00ae0be418c808721da1e8c26c88a50fa2050407c928582ca416207ec0fd21cd4a0e25a84b921ba402482c52818f821fa207ec1bb01fa215293fc22d070149f62f183fb0dea105433a90dd24e643aa93dc4310c3503f60dd85e305f21c5c3689089063a0c8407e90dd082a0f6207ec02f01fa022480cd01910810f660a883fa81fb3a0c74083cb005e0f6c1ec84b7011212c422290590f563ec407e886d008a20ac012834701360afc1c09279832204c2368c2f900ae021c3d287ad0f561e8c453883510da22944208861114220ac3e88349068e0afc937927721da136428187770d9b1b442c386cca4ef178c37092758e360fec875841521ba49ce0179250a4df015c93790dd079600bc1ed83d924da12c425b844521da41647d884d9008a050407b9271831604c2937c415150149b601783db24a212c487585bf0ded49ae20a90dc8f5f17940c740978f5e025a934c1b305f6407e80f8086984b0d446125267850e117a932c04d02d5498e38a85fca4c3199c873525f82ca435292ec5d705f61c64916901724a9090e1278243070114862908464a4b7167c32c525984a6030421a846321ba00bc1ec5257802200642d490e70b5a094c86e8463018149562d485fca49b00ac92652538b3e1aca928c3cb0b6e493e25a83daa49b055c82c500d882e4032925c071082e491a924c4a709cd491e021808ea48b) (ReplayFast.packedGroup 6 0x15343a5413d80e242f40d9806b202601947a5806f2112014c008801921aa082417d90c7239604f42c2857d0b121774876871b21d605ac23081ed0ffe1ff445388a5110221043d18085005e48e492c90dd031602f487385c1082a0f9c1188741086a18a2230c06f00ca01c485e8f4b21aa0824008805300d6404c8e59089027a1774876871b02d643ac17d85db21d2161c2be86fb0bc609a423086dd07e22fa2230c0651e9600447418e810cb2164c218861307e211fc8738741255643741f383e90a96476209ec2fb041206cc93481f101ce1ff44008fb1114a22143d187d5010a000c017802b027a437482c81970b8210541f384610316225c0d651cba17a4354104908905f6472c2be85dd21da4a9486e802f010a1e943d588a710da2104401882b0e2e49b28e5c20905f606cc2f181f10ffa22943d18085005e472a8e8c0f919f312dc01c811a85030a041c0498b8972140244bc5630af5221e33a86f090bf0e7417644d58b8216fc86e888721d501d687280751e96225c0b484d48ebf0f2c42f44d582ba178c20e83fb09ae422486a808f09aa010c01f803d21ba41647d8898b23a21bec30485bf0ebd339e86e9059096e435487582f309a233e226ac2f905f613523afd05921aa43ac17987130ebd262e38b8ce6912f01d47a590e502d2178c20e83fb2406139487690d5112e1bec26b815902a2416490490bd132e17744c5885f255a4372904c1bb10a9480e44b85e3083a058c1fd90d5240642f444f899714b1480e1fd90590ace06ec42a86e109ce129c0478a7b008612dc86e4d1ba51619cc36792b11009227e370832c912f05a420e889689ab42f40dd920289a3134428b84d490bf12dc01c850110b6217c453886d1082227c1ed857f0d9d339e07c84b7028214043ec883510c1225e86a8a1b15020d145344883a23a404a3afc2cd19cd162e2df86088b0717942119208850700e425b80f907b6050441f8087914a1f4203ad0e5010e178c2c585a700ea1d7c39090eb0b6e49dc86e427da54a437203ad0090b16160c2be90d500ea3ec400480e72566404c85e82092456021413487ab10da200c44181f121120be44cb81a32416039203ad0d50ebe1bec2c58e831d02346c03a8209217a431c0dd827d08be215414192b705f243b42bf857d0266136419586cf05660ae444b88a1114a20d442c87d90a02050425880f920b201149384d1b8ebe40242f1858b0b0615f468d90bd00b202143d5886d10064a2c0f890ed132e1c6c1fd90eb082a16dc86e4d1b8ebe162c2bf857d1a3642240dd85e31d063a04863845f03fe0a0c95a51e583760c9442a4d1b8df6402402b80850f5a20d44508d1b21da0bfc26c86ce9a371e94453884103764a3a3afc75f0b15220e2c1857d108b0bec0f846498092346a2c5c58b0df6489c03d86490e4243ac38f90ed218e220c85e88450bba136418291e49107178c0dd818f24ce07fc84490e905f213642ec91e48c93489c7418e8121aa082485e90c703761794959845f03fe3ec414192b5244e43548638209217a499c874858b25663ec403d827d21da17642f281bb03fe117c14182f904d21bec844832b09b20aec8f290eb0b7e16943ab860f0d9a227444288830c91479633986cf1132225c45388a5108221648f252278b161bec8639287244e435439090eb201202143d287ad114e20d4420886123c94a1e02c8055253e42f2913d0090b1602143d5886d1006489c876928b217a4acc9438fb0a51706cc94552878b164024042922721da1eb441a88a10bc6431c7418e81037607fc22f926705f20ef48749287256f422495ac31d252b090c15552878df61364927c7570d99489e3d6883510c21e94453884120121bec38d90eb23cb493c9289294a0134ad491c499785fa0bec94390ec908b057c84447cb908212dc453885b0a09162e2c5807500f61f2c7d880e72566431c80990bd0366082486a85e3254a43748f282f9108a43b42ee82a9051643a495b8604908b082486a81b3132e21144368803055209a414581f30bb643a23e5c58b00f601d480490bd0412435486387cb244d4ade1e585bf0b7a43ac873867324a2468e30891a2a44f42f487685dd254a43741e581b323ca0be4154826903e61ffc453884107b612dc94251e587960d5415f816502be416484480f9096e47923e5c58b254a43742f19009217a431c10490d500f63a0c7408997108622143e58605055616fc87584b5256e0d5415f816502be41649139088a56f0c4418a8242a54703e40a0522781f2046a804d227218d09f62f281bb03fa09f40ff8e831d024024948c24f0555489e93390e90bca1b4432e90e68b17162c02c8055254642f22c5c58b21da4a4485e92b72472489a95bd291217a162c87692b5244f431c91385dd03664a740f75291a5663ec494892b58bc63a0c7408027005e00ac86e90590b8210541f383e908c211541fd84c114494ace07392a3a18e4a7e9449012a523021495290dd0bc61e94453884124a2095c8755289850a117a941c59d004949d62de8049082a346e23183e68b17162c85e8d1b0bc23a0c7408027005e48e486e85c1082a0fec1f384dd09c2118422a85309a37016493a8d1b21a949d602c80850f4a1eac453886d1082200c4158717251249b602c81b30bc207c41a38589057e49b48e5d2a321b940b626e85309a37))) (q (q (ReplayFast.packedGroup 6 0x200466585d30bae43a485e828704021bb48044ccb80ea20a490590dc900301d47a59089013a135c43b887d114a21b43e887fd0f56211491f8801217930960cb81ac911f43540dd90bd132e2524370893c8d9743547a580750e32027426b905911021eb441a886110fe2284281816b09ca43b42ea85fd0afe49f204ec09d02be1b2a416c07504a6118c901863c8d97422404e882d217a22647a580570d96407a43dc7dd07911b2e03a85d70f5a1eac41a886d10fe200c2fe923b0b5643b436590ea905b223c04e46cb80ea1b2c85e87ab10da200c91682f90bda488a365c5ef0632488a04ec09d02ae1b2a414c02f246e3fda365cf4b0d9642f402c80750bae4354863905900564a7491546cb9e961b2c02a901309062172365c09d1e9620b403a882921da175404e806f0be2435438c90c70f5a20d443f88a10bfa49542bf90e710ba06ec14386130402196417c87550d9521768e58074820b3fec2988105095d20a603a85f3013a01bc2f883fb084e06ec7a590d50e32431c68d8ff5050a43a480985d300aa486c416409d9e96435403a90c72112015c12190ed013a42f4422925d0ffa439c45287a3010a48e412982aa84871364612409d80ea17cc03885f107f6109c0dd8f4b2112015c86a8719218e3a0c7408ccb010a48e404e920b0ba643a4143904706460c7c12182a6813b21ec44288291e964354665908900ae021491c80271102416403a85f300e217c41fd84270e32431c7418e810316027403881bb050e11fc23d904723b2487204ec18b10ba20a403885f107f606ec904809d243b0be4191831f068e090c15f80bd003e04c204ec18b096204841ef8505004a40fc2b9809d090a15bc0d6521b8f5a20d443f920a99971eb441a887f00ea17cc03885f107f6109c0dd90d50e32431c90585d321d20a1c8238ccb243a1cb490d521d80ea1b9432590210cce171c873521ba4b61bc28ecc4c723b1332e03a8ccb2489482e03a85fd24aa16ac87390eb248a480e30991cb8cc243a2612c70905fe309413fc5d504fd45260d9827103dd439625d83db87960f6a816c1b303e121160d985d71089402632c8ccb8c264982441cccb032e034c4414ff5850e346a6c0c0e70105346e03681bb064a411a665d0c71e9601d400c925724b2498213fc87f114209fa44ac075082206ec42a831705f222548448c25906a1eb43ec923e91331c5403a4895914221fc03a82f9063243b42ea870704fd0c5e0dd8316911f01d40dd8855063243b438384d918492206015808490e7036c012482da49a0212412c5430af51f5602c87d5037642f23eac05900ae42f48448317862e21523e7c6750b964a5a3d9c5ef24a51b3630a8530848f091c1c0461fa2921eb2141c6570e5109f680c808480eb01d413e9089105a05847a5427d80ea4394141872121d61c7c876867304fa177437d805f09b20c1436788a1106a1f649519059105a059c7a5458389c240b21a4c06f09ca0fea13ed0bd00ea43942f18071037607fc1a8828280eb43942f1807507fa43542c190bd036609f403283fb09ae265c1a486fb0faa169c2e085bf0b7a437487590e7079612d436690ed0ce61ecc2ee86cf1132229c4398841111e163c1ee861f0d191ece013808e8d9b160c85e90d521ca1f542df90eb0b82437425a834900ea0ff42f1827d00ca0fec4cb86e102c61b3237fc54b099d1b3687590d520b20bcc26882cd19950d2686a87cf21d61c4c872827d06922202006c00d01a90d262e087b284fb160c85e90d500ea0ff48728f4b00b208241a4801100de422417d827d21da177426c84070dfe487486e90eb20b2170426483e884fb0d2400890e51e9601d413e840721ba17041fe83e907ce152c38d806f00d63a0c740842d0d9a11fc29884c102d51b36242851f0ac615bc90d81ac86933d2c2c190bd21aa43942f1807507fa3a0c74083fb09ae265c2b3834921d61bfc87684e509ba101c86e85c102d601341f483e7098e16221a4d0d50b0642f487285e300ea0ff41fd899709ae3d2c804827d0df6082402c85bf0e3643b4203928b21ba20143fe8835114a218445087a3104a1b3403f83490eae1ddc87484ff090612c480983e901ce01247d84881a1ca178c03a83fd0c051bfe10480590bba1bfc68d47cf80ea0ff4872858b8bc6162a2c1d0d521ca178c03a83fd037601c41fd85830df622040ff86e121da3604875867302c64164166924b20b243ac86e8585112a054441a90890f9e47426c0d0e50bc601d41fe8ce78b7e181a440cf4b105b439403a840721ba17043ea480185f248223ead0e50bc601d41fe86068b0701d41fe90e50bc6435413e85830c1216fc87587130f67058c673427da1ca01d47a5840704f918a692390dc8b1310b429845858b6e12ec34944d584120bf47fa928a88c3035418ac8a50f650a0e03a83fd0c1643920a1d21d248504f645b882d06c101d6872807500a601c4037806500d642f48448f4b202606cc09e82830df61c7c39090ed21d60c142ee84d90ce61b3c44e88a1110a20d440087a90fb207cc0a081430006034c0404283827a01ac80980651e9601bc8448071217a178c02990c7254a437423083f3062a43b418284d90c0a0f2c2d3828325090c567418e810c0a165426a86f501ce0c4418a92951f6111867418609246216f487590e70e1a1d0425a8d8f1b02) (ReplayFast.packedGroup 6 0x46e402090f50b7605a48ba82c903a21fdc8f091d1236d472e0218423011d46e603091b92322470620e808ea37346e4030841b011d11e623c91b98cda462a8dbc15d216911e623c919f8cc2464a04ed183233e412c02e85d702d245d438c809d00ea0bec84181592169467e105919782d245d2876c5d7041a07ba237c059041a2202234c4690a3211ba80bc039202d43ae14985eb23f121a6149886890831a5c2d2475f8e161d7a367c67324a21b3c420884283e3024c21f81f0a1d3203c3e250e785660bb286ec22d0b4943562938484a18f042401250bd8d561aa41f550898b3218e282cc56f0349411e20e8996a06f177c368501f896e140280bc4b707ad404e2df90098bc21c6c30250018a8a15ea7fcc42d08c93fd61e083809f63151c3a54f4b8cda000a3e5c7cb0fc53a0e2a184cc9d03150c2984ccb826e1e4204ec5ad0e3202720f8c0d503e20f5a388c5ab0e2217f2605c5b707b5265e33690c8916f136486848ad8086229e2e083e68c13178438f8608914b00e492848a3807a023a450c5e10e36221a44ec2b9021121be43790c2913710b423347ab80c621aa2c0c1b305f61eac105809d0ffe16043c84899899246b244ac06509c5223e2b881a4911b15942bd400f85ee003a442c43f2005220e2de86068c0716f4301487f8b8e0f9a43ac6f90cea1cb2437d0c910db082c85b486b850e21a62f581fc822f045c433d1e1001d21962f883fa848b17141224863880e4aaa42ec059245521561c9919e84ff175c13f44d580b21352427c1bb23f5212e39e9196907b0e548dc48358bbe181a262c1b109891d8e39b8762830b05bc0c2419d82e206720d0c17103411d0e3978742839b06c40e641d38362074a0e5c1b1039507460d881d0830f05bc0c3418982de06220c0c16f0301060e0b7818287ab0f2c1ea43d787960f5a1eec3cb07b9067e0b8819e83e706cc0f941ed836607b20f7c1b303dd1d6639887588fc710143f147f1907a1fc23f2c83d0fc91f0e41e87c28f3320d43cc47ad906a1eb23cac86d0f291f5e43687d69093223442547bf911a1efa40ec8a31039201e4518806905b22b44164793915a1e4a04bc8ad012d21164568848905f22dc41740fb916e03ea40fc8b7103d2106442889c9067226c42747b1914e1ec23c5c8a50f15163e43a858e8a2721ac289483190ce144a417c8630a2520b6432851286c320cc1b047c590620d823c9c82f06c103ee3e280fa801f1e4c007478b8f16003a3cac795001d1e663cc800e90531cec81b41cf8b6a073a402c037200115ae0bc856a8ea31cdc3a847fd84223fe20c7c06d031d18362f2860c88af01a422b410982f6042233fc73b0cfd08be0de822e8ebb1ce43ae47618e721d820fec1bb03f907ee0dd81fa832b05dc0ca41e38372078a0f0c1b903c107760dc81dc83bf06e40ef461b8e7a186a3a7c7370e9d1d3639b874c8e971cdc3a542bd837e0af20edc1b903b506960bc81a48ea71cdc3a942838ada0a0a1a4c5ed06911ebe03687ae8f1f01a4944469d87821a72063c739018d18a603891ec87e715448e0426788b60f9a0f8c315107d01d620283f28007000c0ae8074813b175c0d9809d03e10986130836704cd050e031808e80eb01d40a1800300c61e3c3fe83fd080a18a20a1c78f0285200692891cd0a091ece28983610f6621a2121c4050485050e0019089217a017c03a85d721aa1ff410583fd0286200400147fda112000c03a90d50e321ff485e81b30bae082c17d9225100a20d4430887f1fee17f486e85a7082e403425885011003135c26c923321d91ff686381bb0be2000c03281fd050e21723f1c03904851f6600f80bc8fab184c31c46498b8e19223e8c3bd236d1f3e3f183610f6721bc41947ab841621123c7c16900050c3e182830e8d97184c2d243f380723fdc4588242861f050436792b10fb109fe10587092516027680b85fc800701d47a58003042a43543ea809d00063d2c03a821521aa083485e8071000a43b438383172112136486381bb0be207f414390e910aa0be495187d9106a228492741ff84d203520a9c1bb063217bc0fd409da0b201d47a58003042a497a048c1bb03fe07f41879218800b06ec3d940039e9601d42088f4b04fe42f402c815301224164935809120b23d2c0a9827f217a226403a85d7218e20a486e80030bfa49542d385ab21ce43ac4169239010a1eac4368803247643b438e87ce8007024482c80751e96027413f90bd1132175c41490dd009a06cc26b887910ee21f445388a510da21043e887fd0f5607bc042800104d200140019239110604fa048cf4b013a09fc85e889900ea175c26b88810f5a20d4430887f1142140c2fe857f01224224272927d21d902468638f4b013a09fc85e889900ea175c41490dd11021eb441a887f0bfa169c26b925521ce20b47d881b30f5621b440181ef04d216043d188a50fa21e94453878f005603e4007813f245e02440cb901300d6039213fc153013a135c44a8f4a84870f2c2d69240840300bc0424153813a135c8638f4b00ea435438c824300a6016402b8055217a422480981bb0be2139414290ed04020be40a9827f106a1eb40008009223a3ec2121c6cb02ae435403a8719013a3d2c844824321da20041f98071217a265c60586e117d1200604e807521aa1c647a59089048643b444785ed218e)) (q (ReplayFast.packedGroup 6 0x46e60389266a33f0f043b05193820212ba872c077050e17ac03881fc854b0a141524d81805201546c040098012000280dc2e503c1405e02783e8980f003c2088f9a8237046c0e848858826099a03bc077233e4642418c5c1083e099e02482668f6f11343c7c849106118362e0921a8b1b170c201c2e303c10926165860c80ef01dc8ad40918b76400a03cc5db0052039c048407780ee092403c858d254e100a306c5b903a1100e8c58fe5001e3e6c8c184690806482a124c00f1f36092430691830b82178c217460d801e3e6c03b8fe500521e3c03c827d0b1a003c7cd80771fca00a492891950b7e4a822c6c60d21ea16341fe800f1f3601dc7f280290f1e01e407680830f4a475c3db841523051ede2dd88848c1b178c2e186070f6e163620c918a885f107c30342e1825a0bc216cc42f0c3501de0078f9b00ee009c0168c0721e901de80b878f00f2464c0078f9b00ee44a42ed82d90f4602141fe85e308ee181c82585c304e243d42c681ee85b3464c2ed90170f1e01e443881ef04e20b6203bc2e122ea405c3c78079001e3e6c2f2901b010a1ea4890841900ee482430686070df60be487a85bf068e0b2c8ca501b8bca0ff4305860d0c0e1bec87a85a70b7e48248ca82f9059607447f6cfed068d1e3e0078f9b00b20154894878f20950926144840704910b860b2908305560b8412590f50462003c7cd802b00f2406c07c8721232a16e425c82d11ffa046e8dc811aa03701dc80b458d801e3e6c0168803246a02141fe8407230601242c65017a3161ede33291928f63003c2068f9a88c3178c20a9230849317048c140b38bb60164075809184e2020c80d81ee80f3464c0078f9b1e2e3c5403c80110166464417b82491fca011c87a8205041e44a48ad91750bca4a4404842f785ee095612a918285ef17041444255801e101c7cd4249a2b602cc8c880270022003c7cd82492252081487a804f0096460c12a908285c3057c85a4255801e3e6c12a80ed01ce462c16cc477209509560078f9b00b202043d287a323ae0c5412a904b08ee462c21f901684ab003c7cd8059012609c406a4249801e3e6c3c7845f209609a402a809301ce020423087a28167009c008800f1f36084c87a804f0096011c8c190831fca16b40078f9b0812084c87a915b042a45d410691291e2e3c5416c85f12096024402a80e704920b8404081dd0f4a17348eb90e5232901e60078f9b1e2e3c5412a8fe5016601e487a82f72322083410a912922ea488c8ad42f780f243d42e1828987fa4a8203cc00f1f3601e403e83fd1fca3c5c78a8213040a083c8c8912922b645d40dd85e50f1e1ebc82590b5012601c4904809103fa138c17c836704d2135c2b380d50f6e0bdc0a084e701ee149c91040b3801e3e6c0148f171e2a0a24825805501ce02043d287a30f620c540599191041a0854109912922ea456c87a922380e217c4048824905c2076a059c00f1f36039c0498055016643d4102912900e207fc22f40b38bc6003c7cd80290b86077c11880b3086a486c8c1843f2316487620c8606a43710541f3428985b20a248c85219a4a2460a16cc06b001e3e6c106912922b60a140954289801e3e6c78b8f1522b61e3c8948205041243d48ba85c303c2077c124824105b20e0414482a884ab003c7cd8f171e2a095487a8213040a083c8c8912922b645d42f29219049e01c404852198556456a12ac00f1f36486c8ba82552252083490c521b801e3e6c10a9219a2b64644603c24b180d095678b8f1504aa456a189c3530c09095612a824b03be1adc2c8859305b2024490c801903f608bc189838084ab0b8412a520b887e3012901c039059207428fdc05f05f640b28e5c041236f17340f050d585660ef41954e1f8a2a139a603c5c303bd28962538a248f3700ec2dd88770592211c3cd81d090ef12dc1ed47cd9fda0d2a12ac25503b516362e082668b0348140fe81e10fa2077a23cc5cf03c102761b78262801f003c8ad4031884a181a007c09d22521eac8c98063001e3f9401e808f083a106c8c886632315003e04e912924120be40318163210611e482580930062160420d8865011e135c021804102a2460c87a90b5079606c402d80f9001e05022c0c09d22521eac8c984792316160420e86632321160603188650ace057486a84e6813b057404e9191236e058c84180650bc610748e583fb011e460c2b38041096e139c87a84a7180e05a41019174813b46dc23c8581040e43d40208065011e105c04e45818bae46dc23c904b00ba058c841887721ea01042c691750e3201d48c185cf03be092c7f280930062057485a80f90b01163623c904b02c6420c8db887721ea01042eb805d0366387c8ca870f097216ac03a85fd230621e42e787cd03be078412582bf1fca1a4c04980310b1a1e4407c8161216921de2eb805d006e16bc8fc84c50462498c43b887103de09a415051f98bae1fd443c9262a36f0ff48db9191080a460c0329246a36f0ff423c904b00ba06cc0b1908323f2460c03285e3011e181c020803d0b7e43d47f2919505a2024c8db886780720f2c07c886723a147e603291caa38301948e05197882e023a23cd19708f247e48c8820b22520a1415451f9883a11e4030808f008243d40b491750422080c8c8878f225146e68f087f688f301840b1908308f246448e591830072) (ReplayFast.packedGroup 6 0x11b402882351cf2012c72284cd096e479e59780ab150d014628e852f07a211b47018ec3088a10841b4837b04c601440258e4507a2147429592c680a3147429783d108da380c76184450842009c1b4837b04c6317402881651bbe39e422285b31d5e083c0e787f923ce101c8014c5d9cf200fc7228c5d059205a47574c5d86d20ddc9644adb94562b6c0568c5ca59b11dc71c52cb87fa0002964cc4102d20bb2963c4cd096e318217bc1cf05ee1fe2961c7f9246a0022217c42f009e010c6ea442f9bce010473f442186d20dec131852f02f614740be8ec31c064b1473c8235084211ac236802503763a3c2ce8597126e081c2178ebc884339e411a817b02fa4b0c22084451d6e3ad401281bb0b2e3a3c1f384211bbe081449b52c582f605f40dc8024a58705ec0be895700491d8e2a6839d0ec548ae2f8807124554b0617281dca57f02c40c352bd8b8e171426552bb8e7a185e30b8530a57308ac14d52b78d3e1abc2d252b58b36164435c52b38a6a4ac211fc07d01e908ee11f835b04754ac61c980ab030d4ab689584071ec54aae2a786a3254f0e8c3a7529f8aaa48ea94bc12505e54a561c39242a5233d3c877820d2181167e2cf86ba853b1b6c2b4876085330a741b78298a51f1b6c1414ffb9ff612ba935c6ed24d54a262b29287878a47fa942d1350afa430a93ec81304e549e62f781faa4ef1a2c16b52718a2e139a936c06923d949ae0a8832aa4d3207416a52618866487a92fc5c903bd16368ed85c50b1a18f292dc59b24b5497633d84aea4b304f44048238a4af493c13c480d871a0abc19b81c305a6203411f52558b920772929c6dd0ec1493e3f78818a49b070c11c924b86be0b52923c5cd0b921d4a921c21b04794906313853d0e8548ee1d191da901b207440652218d4a1d3a044c5c5011145560fa9154a4371e542c752198e5a47e630985c50c71473e2a383a10aca0f048ed876123fe18b487a51a985660bc28cac6a323230e848c5c5470e9d460e09684ce8d0b150c2a38d430d0a352a8bac8230fd5456e2f581faa25301a414d50f58bce38c2876c4ab021143ae10290fca1cb0494178430983ce0c2285ac06900491f1615781e70f8a205c13a50839ff61ae2825c37504bd40b625384caa03314342264ff1855e04f278bcf1708913f9608981889f3717940fd4f1790921f8278ac5c704ba08a431c487f899e132c026887e9c4b170c0ee4d81815e034c0d08ff118171efc3f64c07896e00e48e783da931701040ef4895883a225244cc24905963fb2440c03b049247549284193808a04c40bb81930a6121a603391a880ef01a4875400980120212007c00f090601da3d8c279102e1f122d5c5650ec109f6017827d24a100ae01588812032090a263c70f131511fe25d8c0a84ab004c04f8e2503c101fe0348868801f003c7cd90e5225201fc12a820508fe012c87a425580fe059412a44558bae1c647fb4255a2ea09540078f9b2096015422a9183005e131c04187a310e2439489485ab216a0bec91d81ec8b57055c03f458d8b3e1ae2263d04b001e3e6c07590ec84ab095422ac07f009a115423fc07f21ca44a40078f9b040a082410690f522ea16348c84455898e3f94825800f1f3611fc8c88831231603ac3d8845488ff131c7f2807f21ca44a40078f9b2096104423f845501d6456c8c5818b08b6030c118824b21ea00b48fc84c488ab1154910447f898e3f9403f804d0b4e16bc2d590f5232a0bac0f1824b22b511568729129001e3e6c82580550f4621c422a91910bae22648169219210645d222ac4c71fca01fc02680771e2e3c542e0841524360fa422a847f23b1226691a887d21ca44a40078f9b0bae104493144c780fe013487291292096003c7cd84c7232208342eb8c07113246542d584110e1e360430f85fc980f4394894800f1f36131c8c885d7209608341fe8d810f4621c402a902d2106301c8ba5083a1ca44a403f82fb02ae42d2603d0e52252003c7cd904b098e46442eb820d1b0248d443e921924c5131e2e0807f009a486c216807f0b82013420a83e9098e486c03b80a308ea11aa42ec02b080e21da2bec5cd03b90a262e7804f03bd01fe03f857d2106003c7cd828922ea4394894802b22b6301c94e885c83970b240e54c0780fe169c03b83fd180e20d48c8407f80fe43b68c5847500ed01fe0078f9b081a0a248ba90e52252003c7cd8209210600ac825805501d601fc3d290ed232201dc2ef91d710ee4abc8c150ed801e3e6c841802b21ca44a414491750412412c02a80eb00fe1e8c43890ed24774a748ad4289801e3e6c84182892322456c8729129082211bc82580550f4621c494e90eca433169c2d785ab21ea4654027901aa02f173c80b42f7a46a01fa144d0e52252003c7cd828921ea0814015904b00aa486417b8084a4330bdc3d291d7001e3e6c01592190b4e170491d521980ee177c80386070e42105490c9194851301dc2ef800f1f3600ac82580550b86456c14490070df61c848ca84b9248202043d287a923ae48449288505230615d4217918aa483003c7cd80e71fca48fe12582aaa47721dc8c152398096163291bc679057948be2b68760a1cb43948ad522d808a49e2915c5cf009e1602913c1fd0fa24812912c04b0b9a0bac0f0522380920f92910c00f00023e6a905c5cf009e0faa30cc619045d)))) (q (q (q (ReplayFast.packedGroup 6 0x5dc292852b02f21e948eb87f507b6400c0e884c5096214dc25982bf071a064c7088233015e10e405880a90f220ac423b8e3913da066c0ab8e6a833706640cd87b280a3484c0288ef488df00cc74492131dea11b420c8eff0426284c77283fd0056014602a92cc8067284c772846d07fa484c77a80330022009c0238041009601446f98e5308323bfc3f18bd1108e1eb423780811d46015409582851c712f4601980411be6011c70880e717a238e2019d2131dea11b401984191dfd00ce23692131dea00cc3c3c41b1be500ce5098ee50b5a17cc0dc846d07fa05ec0bb817d005e4a0c012878700a600ac72980850f4a475c1ed9273096200cc7884a13a4263bd4209846d88da284c786411b8b720b4408d4a1388da338c5f48ee524263bd450980e717863842509d2af17d23b9450992a90f0d284e95780c91d46484c77a837b06e23b645098475053d3b669098ef504e23b62957c07108d93c360358e389db311d47864be988da2fa4671c0651be52fa62368be900e23a8a5f4c46d19c62fa40378e6a99c7338c1e883690a3a14ac0b291db1ca6133425b8d430efe360a5f4c13319c607941b883771db20c9c10482fb17d1338e67184071be5338e032846c97a3484c23b8ef4944f289c0588a4888db11b477f92131dea11d43308f0c9787012422d903c89a70dec1b4817702fa02fc061804704bd11b623684d3114637ca269c46d09a63a8c5e192131dea20c4772837b06e211dc23a8e391e1a0a7c138840717a12f0e1028e89008e4b12269d2131dea11b44188ee506d214741bb852b0bca4a0c02380450c0e3a2472985bf1e220bd426982d10976338c525807d17b511b69098ef508ee38e47088bc31be6039c2f1852f06f60da428e92af0c0e11b477285c304ca05dc2038a2a978701441bd836917860994155519780ca465a941c17b02fa06ec0388024a427121c909527b850a03925e1c17b02fa2f0a931c0710011406e80d81e105c6133a91cc3fd010148762af81a08f0f3a8c1068efe8edf1dbc5388aa50ee22aa23b7c76f14ee1e1c556476f8eee1dbc539521382ee149428e81790af606b28f3c071025546668cc89fca05f05dc810c1790359407e747820d1d793ffe00e85df039d395e30985eb06e20ddc2de8455206e408436b832a98d71c7c93d4c438012380c0358e2701ce01946ef4a7982f605f40218024945729e44fb80b114552f0e0dc8041004925061bd837102fa05e40728483052d11fe77488bd1dba11fc9608f18917b3a2c76e92391cad1b2e34b867e88ab06ec0e742eb82a205aa0e7c5bd06ee14ac30990370b4a1c8438f867e835f1a5c3a740a78e42181201fc02d00523802019c2eb026100260288e03039e3af40538eaf0066377c0148215082200243d2923523ae1fd443e8719007e3ad42d6925108aa3fdc6358ecb1d1e17442e98ecd0b8a19d40dd86cb1d8d00fe0bd817d205e2f0c73c80250b5e06ec2fe85d71d1d00ce0e78ebd014e3abc38c8e0300a20dec1b488bd007e06e40dd825d1cf23a3c01985af0422175c0d789410bfa24dc43c80b123ae400c20b8eb4807f073c75e80a71d5e014445e803f02f605f4012403f8086010401f8eb51cf23914108879a917b10148f39212835f05dc0dc88f5040e39e2053ce03039e3af40288c432426057c730837b02f60da40bb817d004a06e40d781bb04ba39e47478033040e017c0b481651bbe391400488f5126e22f407c87a5014e1e42621c1cf1d7a380c292852b1ffe3a3c0028ecd062e39842738c4318bb0ff44324c4389b21c1c62e8c4302d2377a621cc4302f605f41098e79205e012c75a8e4510ba473480f4c5d98863174635521387fa10142058eb51d6e0f862e383e09fff3ffc20884051bbe479e0218eb49fff3ffc2eb8c431c06498c62ec02710f221f48eb923518ba00246ef4fff840e083473c80411bbd3b0e30991fe98d7175438385fc98bb010c01f8eb50fc63912621c5ad0b5e3ad40278e789787013c0268e790ffa39121f0c45907cd073e0bd817d039e0f8401248638e3e1812338c20901091086351874e87c3073c1f080510b7a10846ef841d0c0d108670181b91cf206ec747836906f609740bb8205126e23d405588c687c305ec0be9282839f01440e782f78bc616f490e41cf839e3ad417b8ddf002e01442de8fff0bc60f8430990370b4a18e437d86710e7e1a5c76585b710c50f8676386651d6d0bde02881cf1d6a010401f8e4506d20dec12e8e0302ee147429584b7099a0bdc75b8fff087e479c62e42f78b7a109495041cf80a2380c1bd8369009e010c12e8e791bbe073c20a85e30086377c026851d0a560bdc22c92130e0218fc35184ce85ef3adc076840d00021e9c4198eb702ee149428e85750af62c9c62f80b1092d073e292852b041e08147578e8f000a1ebc273841509c501461bd836904c610847618e0300a23ad40218ddf009e39e4013837b06e2073c20684111d6e3af423b85e323fa389c02a80e705ee08140fe8e8e839f010c6ef804d1c8a013c73c8235004e05dc292852b039e084c107820507c23af47578e8f000a1ebc2f28ecd09ce398490284d915ba31ac089834d1885073e96181ce87c3010c6ef804f1cf2013428e852b07c2133c5e18213041e081475e8eaf1d1e179491840519c063b0c210852f02ee147429583d1088a) (ReplayFast.packedGroup 6 0x90c2de80a106d2147415286130bbe40dc44181cf14261c843a786390c76126412984151135073e2ef86130b7a0da41bb81b900a2093402581dd0c76073c95b82f0854b090c04085bd1d4e301c78d82050412014412681b71dba22f401381dd1dd24b0415f84071e3211fc33986fd17d1090e297852503ff090c21c81d30bca21ac143806d1cae07ea0e9c419090902062de81d318d6020429287af0a56139c121807103fd074e04084390142090c0e98dd300da0fb40ffd2670a5e1494717848483a7020405081992412028417a8dd5026637942de80810bca18140bd836902ee0dc428e837706561c6c36e8dfb05de1d3c16581d3026201346f384b503fd074e04084390a3a14ac20a84ca833304cc0b54081814216f40cc808102d6374c6e880f91bb2017c6358dfd0bba0c1426c81410fae200c94e81f2810302840cc8dd31bb216f41bd852506e20ddc29582f5142631ac27383311bfa177418284d90102074c7ff8df70eca34d43238c8b01c20a7a040c993014216f46358dfd02fa0044013804d1bce020415286051a6240cc17391f525690666050819902b6284c17ac04b00a10a9637d87210d9e37ea0ccc0a10b7a0da429283710a3a0ddc2958dd1033206dc5098dd518d6118417a8dfb099e12e416887610e9e07fe67e876719f506de0278050833302846e885bd1bce02040cc81b71426014400890091bca37640bd837106ee05e41948dfd02aa0bf42ee84d70ebd06de2de81b58e424a620ccc0810142374425b8039079637640d985bd1bf616dc928883f108622440b68c6b1bfa177481986730b0a1a343c682d10e7e183c3d98dd482db02841b4837714260bc41268e2481030ff4054400d806602840bd817903fe00340e085c900a2093402592c10022009c02781dd057e02040b6842f1bde37446fd85ad080a21dc25b870f10864784908889123a216146e986731bfa0c6c900815482db05b40cc815f1ccd0666106815f1cbd05b60b68e4f1e0a3b842db819882db08342088e431d5605b474a4081806600342e4824d03ba0afc0ff92c100a2013c02584d1004e004402381c1014214941b8852b062e090c002886b0eca139c15281b5010238d470c8e3d1c5a10440b6c16d24e506d67338e651c7e39c418a8e6e8103020426c8f091dde396c2d6819990ba05b68f191d0810305b40bb8179010206d40db895b121a24b44ef839303321cc492c408188de396c0408e1688df0154268817908de393c72c8e4b1bfe10442ea870724e612d436783cb0126211c5d381350f3111be0408e0f1c2a382418ac4110e0e49cc3398be881030154073809310ce3b847768411098e137c04042a58a4a14ac2738027085e37446e68dd31b9e37f41e591d1096e03e4049805b09b21f1c4eb878a801b02843c3800d054a37ba121c06904850a96050807110d619846fb400d81421e1c03881ff01421e1c18b8afb054a3a1401680570a4a14ac0028f0909ce11bc00687a318ba0202006c4d900ae0c5404391e7241209a414282f917a200340a0446f83fe02843c3831715f60a940bb824317a2039c0758e0f1de211b6129845d01850a96050878703fe0a9429785250a5604cc2368011000a21ac27391e710ca0a14209848488db02849418786854b084c3c38e7f054a059472042a584261f8c25b884324220a94746807100090a9620887070a020c5c26c8e5c83ff02840ff82a508da27b2152cde508de37ba0ffc0a109660144126804b008e0044013804f10d60a940ff8df719c719846f741ff814212cc67180551b96383c77084070126039c04087a3062a07fc8f34dcb80aa104410a8e491c0e3b3c3f180e7253512ce2598def1bb2082c6f24ce39c6a08547154a13942637546ec82031bc9301e75382051d151fe600182051d311e1e3fc87871bdd2fa6449858497a338d41098e2095f7399c1098e5c8f67093431d44b389661eca509ca13041e08247394a139d26081473e49ed9daa084c73e446d842a11b23fcc7f91d3a081474247f9841a084c73947b39daa083474947879bb2081c6ea44b3842a082474e446f842208546ea446d9bde083c74244398bca220a121c17d02f249ea095c5c904b2077a050c15d02c6028420e812a8467391425b8eb483a705ec0be8993004904ae095819b80ca023a095c08d015102860b4819b008202840958ed51d0a080c74e412b825608441058e72825739f41038e92814300f40208043004e02840e98e631c92004401e800900863b3c0138243107e021c095920904660a1417c84d71c56016c95141d3802200f4004804100e60844720842f0b5a1c642028c0709ae08ca050c36906ee0bb47338e4f1daa3a1470780f905923b842dd8e4f02ee147429584cd19f212dc0508a4b15f61fe405581d2833705a40bd817d08da3b5475e819b1d0a080c21c8e9c88db05a4236846f1d1e082c757446f82f605f421c446d82d205ec0be819b08da084410384391d2511b60bd817d1cfa082c73984398376018c01242b188ba40f2119c7ab0a5e14940958865050a106c242419b808201420c9c5bd0c7902a62de92a080a3093492f4033a4263bd4236878714263b940198e89007611b41fe92131dea106477f821300a20214028846f1ca600cc74492131dea11b420c8eff0426284c77285bb007606c41e583fd1b960dfc297817b02da)) (q (ReplayFast.packedGroup 6 0x118614b829b013242d222ac39920960bba21cc541030d103e32886d90eb90dee06987db0fc21f043f388130f7e20e40ce80f10792199417d827a863710b424d846a83ff0dec18d81ff1a8e15941e283c7170a0e9c1b191db081e352a217c49101e1103e6498a6901a615ec243849b03563504589862107c10dee0ff8d470aca0f1464983c7170a29a406983a70a2e14cc2a485450a8e2c4c6a08d4b015a0e5c0c387db0fce06840ce855d0266351427386db0ef2352218dc1ff1a8e0f1464983c7170a29a406983a70c3a0c6c6a0837b0a66150c2a485471a862c4c6a580ad072e061c3ed87e50fce22cc0d087430aba1a0434586851a8a33446a4835308031b6c393437b83fe351c1bd831b1a8218741e28c93078e2e1453480d3074e0cc41f0c53f015a0f6607887b90f761f9c422901903410dee0ff8d470aca121c2bd433183562c4a18dc1ff1a8e1594189c545093615ea121c243090907fe53483c706e20d8c39c8573063615b418981ff090e123c6a0842d0aa6226c23581950b8e476409183e886370f1c23e4313878e2e141d383c5192629a4069855903421fb43df87e90f820d8c078831316264acc0568c4d1a821df46a583158c6e1d42189c56d133e1df43c18d4b1a92155491d92a70b8a1a8c34b8d4309d2351436d875d05ef17a417ac64b0b490ac60938194854b02b40c341ff970a0e9c1e28c9314d2034c6a3855903421fb43df81ff092a29a2121c06b223907fe05180f114d107b636c926e839f0f1c4474191808a0644949922c81ff03fc91b41938836228a0b6c8950ace10742e0900d115a152c253858882a7152c2168a2481673cc4815820d202902462e283d880a30b440e8403f80a237dc01f8ce280a311d401f8def0cda37aa01fc033000214bc29281ff00660bdc01f84831bee19946f5403f9bb2373c02e8001006614bc29284850c2600fc1348657039e3754054800d00660ff420a83f107da379c04880510ffd02460bd817903de07b42ee82f91bfa0554379871f1ba60bec6f2403f8066184c2f180010b7a003429283710cb200fc1fe84151bce40dc0e78dd500a21ffc0488de518d61d82048c881251637ec38d8dfc80a300ec8eb87f50122020421a8231032500060008ddf02a600cc0b683fd0486002481e80b308c60142121c08b02db066c0a9c011007a0022059c17702fa096405e40519cf23ad401d8050810300ec2dd8ffc80f316f441a4051801a00cc0bb817d017e02f421a823104b239e42dd900323aa3ff2015c41f07c100060288033000210342038eb700a63ad2000c08100d6389c028928300de39847478059036600340bc802b1886380c000802901261e941fb83f114fa281446c8cca805702041b8805125060dec0358295003a3a3c02c802b0bc600cc2de800d0a4a01e493a80851d6a1e943d191d710e249440a98ecb1d8e184c32c85a50cea1d82040c05125063a3c02c802b001a00cc0bd817702fa0024012807924ea06e475a8e790b76101c04287a523ae1fd40488ffd086a05b2028c0110012012475a8407002200240228e45008e39e40248eb500560034019805101021e6c75740518022009c015800d00660bdc7478eb700a23b1c05989411c4d01462f1801100120dec1b8805109060a52040c005010102e6292837123fd014600b85bd06d21474309865900a218e405c863a836b16ec901403f8bc6220c019402b80561044015803f00660ff432484071dc100ae75e803f036a00ac0198eb51d6e171c442402b848606d401f800d1d1e3adc02c82a5008a00ac72242a5856200ca121c1b5048611d475b424386f60dc48f9829b23cd06d601f81b5009201140068eb51c8a090c71380550055090e24186631d8d08ce33a85a4836b00fc12182a5006605dc0be80bd036a475411942a5a07a00fa121c03f00f200ca119c43508ba118c75b84011d6906d60068033046209642628e7880f305dc0be807882db08c40624079804e00bc0168eb51cf2118c12c80c480a338c429283710ec100fe03c800900e201440358011001a00cc23a8053007e3a3a029c41307c100fe763803f0012014c6218153100648d40418ebd08123ad20a9c5db03de09c471340a18826028203ccebd0cda3ada028c0091886003475e80791d6e103c02840799c0600240358e2700e23a3c029800d0066054c03c84751d8d054e1fe84091d6a028622c920e80a30fc450d400d8066003402880a1203e054c095926282a73af41098e78814302846ef40518142014409580091bbe05b4038815282db05b42de8c6a82db05b4028812b00de00220b6c5e300a204ac00480110b7a078418985bd00a204ac004801103c202846ef81b906f60dc41bb852b06561b440a9806903f60a6c30985a50d3619fa0a9ce8f04123aba095c047025501460508ddf0142014473c820f1d5e05b4040837b06e2054c894800482db179422a408186e214940408ecd0f5e39842f2837b0a3a14ac03891e725061154004829b09ce47f4024804523e608cc26c85750af6132c6d740818bca16f405340519d1e39e41028dde801b00cc050800d0b7a090c0b68a13036a178c040824302da0dc42928051054a19143b283690a3a220c3a782f508321fe217ac5250a3a121c2ba857b1fcd05b612682aa80a3090c2de80a10bc231ac3028a130e360144025816c854b) (ReplayFast.packedGroup 6 0x32fa656c39d195a1f84407878518e202ac94a861d0c4a1d446d14cad8ec632b4694833d18e217546d84d29989217546944cad87123a5441b87851d6d24b6577892d1595329662e83331d2a20ec3df88390f820e247458bd3195a30f405585d5030232cc0858ebd194a08fe249823e9d1731741998e9510721f047458e938aa215347494e8b871231741998e951072202c3e08837073a3b1c4968c49015617549218e8b1a5124b662e892d03593b1e1ce8bc90156086c2ea823d1d16306a496c81303ce057c0e780c912593a2e30e8e8a9d6f05bc63885d52562086c6d8850b1d6d21963a982f30c3a219275bceb702793af635889de9d6f0ab43424eb5878e15c4427d15b109e275a280c5011bf71e146e2450187321dfc28083331a460c546fd8e728a031404739c78516893856056919c9bf70e2462e83c910721f043c28e729a471e146e14501871231743bf8e1505520f240d68839018e15c41e387c11bf60a9469190f70f0a14047448d369d57036469a45019c2a0aa41c483f30d62140405181870a7632cc6d88d291836079c2fc90f71f3644ba280c2a90a013a9e1b782649d471ce439b8dc69d3b40843e84e99a3de371a74ac3c90c1e0e2456f4e9387122cec15285d518c93a361c482a49d171ac43a94e89985a079c6604e7f8a76061a496c27b125a191435f89d69cfb057c2b74e73968a0a946d14e7197a6034c5ab4e6f82aa05aa735d209053d399e09983269cbb39740d64e65829a15ba731ce1103593986222915c9ba3195c6e84e5f8ed6330a72ec179077e052c195885d1cb71cf411483809cb30e640eb86a905dd0c060b887e710260c0409e4c0b8abe302a72bc6dd245d08e6311821b047134c640b827a817702ec6984e5385f60f22725c16305e539161cc838105da075481a4e2783ae1aa41794e21a37e1fb2509cc3d10da2bba06fce271891036606f80d892831dec65f492d903e204c0f3833b1c4121ce3bf892d1fce286c439894118aa188c50982b30396359410d8daf0fd2205471a8b8d018e11fc0a5864503ca073c06482769c870edc0d0495b834e2e3206ec94118aa26c44ad864b01b9256e3118c9b043636bc3f48e49018e1b6c5c6895b1ac936be1ca87c1101621b411e86271636028c6a9839b024a34c24a0c7391c862e3443989411b5e1f424a0c2b3039635942ae83c11936034c1db81a10fda205c72486dd0652079413d8645238d21ce8f7894081c303844394e3f82f60ad48da49419c862e3464d80d31c7e192c4a08e449c931de46b64e458c8a326c68783b317fa0aa48ad81e721ee441413d82ff10321fbc0ce4e3f8ada1d74721856d23fe0db464d8d0f17fa0aa40f381ad02ea1de46b686d90e3607ec71f866121f9390e063864b09be25064d880dd8ef235b44a081ec81af037406b4e4183aa04a41794e3f99362ff415481e7220138f6812926d21ed38e63f4880b0f2608dc15681c105d938d606983b711b137f623f814b1bfa07f2717d2951c5b203c3f04e2b8192073a713c86d161938567138e151855389e1a2833b1a6d3886184835f04e532b657782a51959386689887412269385e28a81949c2b0cf45f74e11829615ba703c61304bd036606c8024909f346c4278dfd80d2073a6fdc077109e01b40d24d239a4632b46f98c129bef08641c049418d5225026f9c1e71bcb0cec87b4dd9a3de3f9a06bc0d70049375615b867e9ba70bbc178804b03bd1fee15b869b0ff537461e28dcf93ae0894071856f23ca0a7a6e6c4310c35372e15a8024829315c40a481a49b5f05dc0d64d358ae234d26c0c399236a470c15b85a49a6b055c0d24a1b943624b2180c27306020672698c5530329211e375884699fb01242134ce3a38643741c04c5d87563172665c069240931761d48c8c9817034c0d04c078276067259dcb3b054a36525f4ccbf01a62eda2cac5950b221bd25e8c381238608a42d24ba798260a945654afba34a0f2250dc77f143529f62b6875c94371de41a98d6c942747bc64d49ed80c647b24efc3df09a1275e2b883c70ec904be09781949327194c2d248478dca1692313c627108d256e06988d892831cb4393860103d924b64568d02921b1dec68048d98aba068245ec64d05b122b63bf8cd891471914063489b87560ea466187d11a75223e09d88818aba067a43bc12d09a121b62a092b090cf0dd41324865838208ea42ec6d70dbe1692423c0af047920fe092839b032920d62b3848484ab05f412a47f9876e3602338c0590ce11f2e20287ca80a316e402841cb878249aa0bac39b21c905ce01b81ca81f705cc07d409782ea025a3e3c21110d91ece1c986d08c6f158c31b43138ac60c4a237c39d08dd10e61cb8438881f15b4207431b8a8a0c6a0c9c06503251e8e2e692c08f37101c93945b7872a49022b7c56f0b6d03fe16f80fe8f3315549534423884622b23c6c07110c91d7e25685a48e0f492c11b46d18a7e4afa346c53f10f64afa342c39d025a1ac417846498aca467a31bc42d09361212307c3870791175629d92b0854b14fc15245b78786038c0d245858bda13741fd454b8d56133a297c5a50e760adc8da452b8342302c0794525890a14642bd4501885a15441f9863723a611ac13085cb009e388c35881e089bf15c41e38760898f145428f84b38d56460a23fc14b077e0c9a237c6a50e99))) (q (q (ReplayFast.packedGroup 6 0x75e159832680c301846fd82bf143506660f38f54829b22cc3a140dd9ede1d047b54061855202d40308069993626c41cc8bfd1c8a03741598069171a06b40698177024a05d472d82ed03ae053403681f904660caa0a6c1fd0bca394c12a8eae80d301a415981fd0bde052c19540dd99362ff40fd91ed24da17940368eaf01a641645c64061816a0aa40308d0f00cf0acc1938bfd02ba3aac73981ad029e051c0bb8de480c302d464d82a907322ff40f380dd171a06b40698125202a02ec82f814d00ce01840cc908c829b3a3c74883991fe644741c0825d025e0b746ae920b220612ec87c40dd816a2ff464d81e7055243dc19f8d6d076203740a640d981b241620a6d10509be0bfc6b8908d0d8e05346b240dd855202d474789b10732037472d8e5903da3f9a06ec0b517fa37ec3e3871b0bc2440c3a090ff0b7a181c06e8fe68f8f43dc87e87c705ba1cb2761cf311f3e03b48144eaf9e623abc8124e539bc63acc10a8ec09c8b27b403182b31ca501a60348e449d7b3cc479080e91ecd3ade35982ee9d5f08548154eab9d563aca12ac25501c93aae74882091bc5372e1cc82f305e207546e54ea381a62e32656d1e519593a7630290070bc2471a749c061011e004c0724e8b8872466c0774e898d7e1c9a17ac56d081e0bd48ff4e73856611fa72ec7411ef9394e0fe85ef02ba0caa6e6c2291b99391603690589c2f0acc36e83289bf702d46b74d3181a6302c3238d310fd9115e757902508ae0e026f2c3990702391409490349b67456c93c91c69b63018c902430da2ea0c326c0c3fd0bf90ad61e282b49a471b7426f40b7816e0972097c54f025d1a4e8138692976f3a2469c4765818e34d432280c904f11bb637687649137191c92b46bd824a0e7435e4867873a0c5205ac775016921961c48ca4909f1aac09682f28ebf17546d946858732219c176455780e605aa280c7711b8502d628080b50aae1a94342879923de31d41c3839d0d4a0d4c5a480ab0ebe34ec15982f105de39cc0e087e1101e08ec30e874c8ebf0d4c35291ef18ea2d24427883907521d7c74a484f81560e1c1ce87c110163a4c73988648d0b155c1ce85010d4a0d4c34281250d7b155494b819504b21d4a342c501016a155c8f7877f1d462d243428e9d1a751a1635283f3073a1d3c28e875f1135155e3bf8dc723de02d215ac6530c9a360205ac50106a61dfc05a82b3056a1a941ce868502ea0bc4177810b03720dec5a48cc31b6a0e2429d81850fc2203c237874f0c3a17242a88da7015a4a5472e8c7486f71b7435e874e856b371c66083c103961b741d58dbd06560ca40a581e51772034c71a87ed102e09ec322800a816b14041bd80b504831a943cc40b586f604941cd8c5d0a021dfc6e38d39198202d46398387043609040d38bb901a6143c3dc880901e219ac9214241814602bc0ca85531b4902d63bf8cc11a7204941cd8c5d06a602ec7138da5034e2ee406980b50c3a18e42cc861304821aac6d983d90146065428a91ff06da0bb41268c2d1d1207ec6f24241824a0e6c94b855704b2385a05ac77f024a0e6c05d8da51982069c5dc80d3092234e462e8353016a1aac6d98241014603c41ec87b90f7e19743f38813107609e40ce827b06b6394a120c39b032a46c428a8240816b27840ba8e4106ea0ad48d882a9185a3a2405a833b004a43dc03490248aaf34e40ba929706da09343b28c2d24f2155a120ce2713c234e41ba836f04520bb40f682410eca30b48ad85579d1237921bdcc5d0a020dec352839d0aae34ec5a48cc3109e31d4055846f0e9e18747178e92909f2d241c486a507e6369c15287c110720f243afc33b185d155e1bd839d0a021a941a9877f1d4611bc3a785150a3a15442ab875f023e04a40d683c71a6a470c06c475f85e60bc42e4836d1d8618f22abc37b0a021a941ce874f0a3a11bc3bf8ea30c6618b40d680c709be0f1c2f386d3238616921bdc5010efe371c1bd82a70efe0d4c0d68d390ae20f1c4278e891bca30b21bdc77f19822d1c1c489e11a7231742ab80a30ebe047c0948bb706f636c45dc475f86a6389c0d689e1018e137c32581ec8aaf31743bf8d3919822d1c1c489e11a46047c0948bb70fb61f9c6d88bb901a60dec2878e350342067405682191b7a155c0998da52362103c36d84e70c5e18d43af4db1878e3aaa691c77f13c20d4c71381ad018e137c0f682290c2646c25dbc10b025a061429d8db28a032edc1598501069a04941cd82ed0efe348c2aa819502564a7a5dbcbb71bf50fe61fc8024976f47bc5db4d29845a37325dbc501024a0e6c62e892d0aaa06540d380a30ec64a7c30e87851a6e32fc5db8be91b620f646d180bb18e20e1c10d8d2924850f66248853707b134a6404850f8fce034c180850f034114062808dfb035a0d34159814b08fe031c656c07f039d14062808d290efe14046568e990ec647bc69d8b4918ea36d41d4838907921f742ea49d7878a194c14b85ef13ad39ce085812d030a060429d80ab18d932b62808d29195a39ca694d1ef1a760cf46e24cad87321dfc7518501125a0c5481091ef11370e246d3889b194b21ec152492d8efe348a280c77f18ba140465683331d2a20dc6528b0d125a2d22652c50118ba1dfc65683331d2a20e43e08d230ec6329463a85d51b6932b662e8d231a5232b47394d298f0a) (ReplayFast.packedGroup 6 0x6545c6821b0762079c05180d304e6205440c87ef0f4206740d080ef027204d4286807b0c52025c08b905e81af05d405a8c9b0092315458d80ab07260e743b18d5d0baa1f8440792430c3a035c3a645b78aa21d4431580688a0302ac59942439282326a119cdc70a0235ba0cccc750ed631520bac0d900920afc05a834d02d218a464d8d6f1a1e0a845fe8233033103ce05783d881b303641cd817702ea1ce40798555253e090c1e380c72386184c034424381e603643cc929f0ec605d42ab80b5136235742b682270485155e2aa883e8487326c5c683b701a6187405183d91aa610b422e824281e702d407945538782494a079c0d9034e326c06c8b8d076e034c0248c551ade188c10d82bf024a21cc6d78d470f761fa4249819d01e604cc2ab41758aa605d405a80d90f321a943b68d6c8aa702d46b8417582ea069c06c41758092036470d88670b6e154c0ba80b5171905d60b8821b016a05d46b78d71055a1cbc1ca883d1815154e34085528b6f3154639876b18e9154e06c839b009202d40928d6f193631546b8872f072a086c1dc85b71aa6154c0d38195171a028c0b88e391815226e069889a967714f431087429137226c605483d8fde0d82358c5070e85036641e8e1b01b20e7435887630e9a1d3c30e8551167639026fbcdf71c892cee1c980ab04362cec729ce2d0479036641e80b501b107a60f581e9243539161c982ef05e207040858dcf030103660b786b1009235bc64d8c550e5e0e5443680ab04361f6c3f0880f046e07041798129023e3914177836313620362722c2ad056604f41d88d0e8d631ac441ec0b516351ac641e86b11c81096612382588d6302ac1c986b1073a02d464d8d5d0baa1f8440792430c3a18943a88d529c83012405a8c549c3702d464d40d78d62357435280d71ad91d7e436875e915f326c72f8cc0907b012405a8d6f193620f462a46278c4a3f722dbc3950b6e22bc3134dfb87620ee469d450f8fce143c6058d3a96770e4c2ea8b3a9bcb386c042483d843602ac43687e1101e20f26e7ce2d046d372e35f872a9b8b055c1764d35842243f20a6c7e5029922ce0558e8a90cf0edc1dc8bba8d9331cc0558b468d7b2d240558c748bf33d5c7a182111eb90fce0b787ce85bf14a428d84cc856f1f84407823a84ab1f84055821b101e08da123c7850eea3712113c64b1165036606c81ac83f3466c07a4067871239fa024c0b50091018603090c921d63da2030cdfb041a084c85b40498092019c03083531ada39f40d68177048e0f1416d40498552012206bc4f909da351c1f68d64809301840338c9b07320d340b28d0f0762219c6a980490c3a035c2aa81a7032a2e3405180d307b21d8c6ae40d78c5a18cc5fe8c9b06a635b42fc8d0f03ce0e640d680d70c52440c87e86fd18d6441206bc9b107e501265fe8c9b00ce0d3468781e70762059403083991aa601242488555034e06543a98b8d01460b94069825f01e2086493e87b880932ff464d834d1a1e079c0b2839900921d4c2a68d5d0c52417c25c910280932ff464d834d1a1e079c0b283990d620b946ae8261044e0124314905f096e43e2033c06100ce07e412a82df016a018439b8e3f044a26c41cc81ad0d7a390406b82b704b234d40a482f31b960934125921f0a321d4a35ec0610e6e05e435286af04b20ad46e7425985b635b212ac2a900cd03660ab80d883f30db40fc81ad07860aa20fcc3990aaa04940ca824b05d902de0a7915480cf02d44d8806700c21cdc12c8e3f044a09546b680b70d7a39040d680d7052a07e416d40b7816a0184033825904aa35b44d887371c7e08941cc86af0d9205dc2aa8125016e065423082b505b51b264d8822500c21cdc1cc81ad204246d416e825f0c5a0fce3a2806905b509564d887371c7e089435286bd1c8206b406b825505350966033806107320db41e18de480d3137c87a80c680cf1b240308399016a2ff464d806900ce343c0f390f7067e35b435283f30d7a39048818d53035a2c6c0568fb5207e41640ab82f320be096425c8fef1ab91b261b6806107321b241df8de5835a1554092819505da096494f46c986de0e640308807062a1d8c6f2836d016a2ff464d8d0f03ce391472986a51ada17e419f912f0d9243da729c399062a354c3b18d5d0f320bbc58d8259015a3f1425a8fbc9c8b4a7c23781ad1ada0f1c16dc76d1ae1091e39b83990aaa1e6494f82e705b6091c0ca4dfb9e8a081c7aa4de587d6482c024825c816f0e640ea80b685bf0e6418a873702ee15543cc929f0c5a094c12282df0329286e87b8271226527b62b691ff0ec2192c42348b38ca24ada403c3990d5e18cc3a642b780c2201c0df82b6900f0e64352846f049a0bba15bc3990d4a11bc319862d049a0bbc15b872d0b4a178439347bd83f6456c4f685e51eda44cc10a915087c312441f04217815a060a05dc3970549018603080bb078a3f9a05dc2bf1bf6286c05a806111662ff41e381ad016a01844598dfb057e21cc6a38c9b0782343c0f38233078e2e34069836d073202ec0928d5305da122c0e080f30f7a201c2fd821693af0e5c8d948b3816a35c43b38dfa8f8f12b436a869b1ba914be2b4928681770e6409280ba80c33764030425582f215bc327865502ae389c297423380fa21cc6a341f982f2089439c89d70fa2489c665806d039d)) (q (ReplayFast.packedGroup 6 0x3c23b2c4df0d7e031c322821b01560e4c0b787652562060428586b5102a208441c82790192073c099814b10da0f248d78d0e8ecb086c1e387db0fc2204c4078765046e20a416482c51d6204f2368c0490da21d7e66c87751a091b464c982c10ebe1b443ef821b01560ccc40e92b10a161ad43ec481d8fbe0ccc3e087d99072183c5fe42c185821d7e5a4877516350b0616086d199361dd466142c1815605bc153821b0fbe20742a8875f0da21f6470282c11f751b463ef821b015605bc1c685d525620604283850b0d6a22e441c86d1107e21b616482c321d208da41fc7df0c1e35c412c86470eb21a8c74447d9815605bc1c680490fc21f044078839047a08dc30e874b04b21a8c3ec882902260b243078d5c9053419c72382c08fb301143ec922c903b1f7c10d80ab02de0e340618e051f760b041528d530eea369a160c38d05811f7e1d583b91ae11d7e10d80ab071a15443a8874f0c3a08f440891a10baa1b4435182588da336d43ba8d5c8d93490c71686d08d8337ec64683b519851ad61c9816f0f82202c3c981810cf30b1411b45eb906e183a156c3c11cad040e33e810284e7086c1d582730f260794156847e851f243466c409f851e027a160c7db0fc204f4407835f058208da036c21900d909ee2e4827a8b37097c02385c303c111e634c882887e7188c23c427b8082078213bc27b06ba09da06fc1510ace492206cc99301be012406c81ad074a37447f34309822649da16ac6a70d3201ea077c81b05a9036606f838300921ef406c8d03198234e45db8d6f07620f2441b82a901dd036606f81ad07060d8c15480d882eb1a9c39640d980920c2428087bd055e0364340859b21ee079c4578c9b02ea137c62e83c90e3620e4897881b040e0b52184c7bd199a320449681e71b6643da140c38f0a76044c0c2423f9f761adc86141998766223a077c3b11d6238f4064869481bf264c06f8049061206b43de80ef168e34e46b7838907520f2441c883b0f821efc1528da5033231cc364875f0302042c4ef823f1b150666024828081df01243de81ad0612037c35a85eb028a0fcc0248199038603bc05584790e8219e22f5ce1924aa17ac45646b5809206b418482818d6a3f9c0a2c3c30502031c26f828b0cfa073c0a282bc8d6b08941e1806c8cf33f4435b90da88f302ac15b886c8613037c02481ad0f7a11e46818cc1168e34e46b782af07620e241e48837103e0c2435f84df1b8e1b043938dc288f311e4280c77f1a1d11e602481ad01be0aa406c43f3809224b2185c04f08f103663de82d303ce43dc93c81fb0bca3ad439280d885a71dfc64d41a58fbe20741694107827615741859175033d040e00a82bc81bf1a0408380df179230b41f98aca81bf041c34080df189234e41f98b0c81bf0124083857d01be1a040d687bd0206340c6398d6f055e070c1c683a9079246f416a410380921ef434085010bd6040c0778391055e06940cc45eba186070c3bf8c54834b070c0d2886c8a0301246818aff188a0fce05586230299037e083868100920fcc15087bd0b3643dc5db850101be343c3e08c5d10723a52280c04903ce3204157850087e701245ef8bc917a630b45f78acb055e086c1ca886d07621cbc1f94501872230f450981c3034b49a43ef4107809206b435a81a5009214045ef8bef17fa0cd4083450180921ef408381a59fce040e1e182810ae2031c91b810305160692083c3c3044a05e42f58eb30b8a0e0433c80ff246e041c08186bb002a006c8db850102d609740478daf207d1ad6154883e8b3749e40fd85e50b36164439586b481df03bc5a4492d9a0a1dac66c483f835a20fc496899397fa1dfc616492d80921ef47f38db309be43dc5db892d0e3644bc10682071ec6472c861483f835a0f1c7f347bd8f7a33341a08d0e8f7b0cdc19d8cd88d2b079c19b82af204a3ab487b87bd04de04f216bd1c905ad1a4635385a4829b15041cb814d087117ae131825f008e46da2bfc08f02d515be0108017017d0b6e023804505d9068e62a80ab163502d634a857f0d2101ee3268992809302d46ec804900f61e643528d6d23de0b6a024c07b035a39f402480b518aa2c6c055807b035a0f0c6ec839d0e6e05e48e182ab0346012405a807b1bb2343c1558bfd18aa2c6c05581ad07860e7439b8179238615bc6b6833f1f76030c3b685b71ae115be1e1839d0d4a17ac2b741a38566068c41f92b71bed39ce7b3866d1ed1068e15981f703ae0ca40d185e70531397e7da82fb1f4d392600c8011018139162af83bb033d390603e83ef1b19374e1dd921c925b24b4724428182f21ce414080c68adf374c17785c30e59038e2b880e30ade10b432b8283090a12641a44e3987520f226eccdd900f5386e2e185bf05e536be1ef91f0966708ac9304297837a06ec14b41f581c207d24a0c431144921ce8ba83068c77172431d48678d8e1d6241fc73d24fd186632786550b490a6e10c829a8bd70dd4036c0e30ade1404036829483eb0a6495c81f50049140614d82950bd64812121c39d244108ce4968e491add05d61218cc0822f140456f80ad18c903be3b58b1a813f027c30c40d99fd208ca04bd1c3012d035e75e8ec301ce03ac7df40978aaa4a7c0348613018d01ee0ba80d70aaa05fc024839d01b20afc05a8125034e0d3464d8c55135e26cc6878bfd0542) (q (ReplayFast.packedGroup 6 0x37f423f8293039d08660bc8739238616da091c06d0556012408b80c31f76284c1a283411a01041e38a90c8813f0ecc19b82af020d01de0d6806d009203bc1e380c709be05e41558739047e03643b2816906aa1c7c03b809f00c2048c10c423f968e03ba10cc3a520c507961d98106824700540ed4115871e14ec7f240ef809203bc6828c2f03ca2eec6b88385075a0d041e4883910761f043df8fe7047e2bbc6d38491054a2d243cc8219048e089494f862d0f3217142aa83a113c630bc0d785a50582028c0ca829b0246047407081148583390407a4219985e01246828d7106820e145dd83ad079220e43e082a5169215541d0873710761efc41b87e719860aa4069842f033a028c09981950536059410c837506de115c287423f809234141a08385079220e440d880b18ea070c1608799253e1a0430e924c83cb069c02480ef1a0a30bc6b88341070a08fc5a48fe715de369c15287c110720f243ef81e51c22330a11fc1a7009203bc6828c2f18ea070c35e8b4907e6371c6b882ab0682096416081e506a208fa160cb490d7a01246828c75071a3a5434688391b4e202c40d85510476207438340ef809203bc3af4253815a07e415241f78b7e1d32077c77501dd0456112929f0aaa0e84129819524c2048c08e83f881df04544d88bfd04b23f9c57783a10842354c6ae849103ee15543cc929f035e1a8430e862d0b4a03bc11281a7171a0eec2af82c10536028c1ec80c90caa17c414c42c1971a08944d887990d424a7c3168555035e16941d08253032a0594091811d058214ac03e8d470bfe0b0e2f6872a858326c4064926107f10a6e0ca922504b9087e1038f8881df1a046a9849117fa326c3ef81a7171a157c4108c0b01a634c41ad835f0fd214ac102820901dd07de08a8aef1aa612441d084211aba2c6c1c782a5015a044c3ed87e1116a1efc07880c903ee08940d683c30ad635947088e6b1a1e19141da855a83ef354c2488b1b015a0e3c15287e10f7e03c406487db17fa1cc464d884105521f7c3238a131a1e079c34a816503ed0876069852a83ef41c48ad905e83470ee4605418b8d02317208ac775022904d62be92550e99045612c80490ebe068c3988049135e26cc5fe82ab18aa3f9c0e1838d07461e6494f84210afa18746ae8e77034e2e341dd818b0f7a343c86182af02be0594390871d24b2421482a90c921a2087410f8135027204542fa85f70d8a486a0c5c1a7171a4a7c30e87990d2e1a841d1855518aa26c416083bd06a2430c0c580a3015e06546a9815703ed062e1dd8e77071a26c43988fad0476062c40490550fce18641618dd324b2032414d42c198aa326c10d882112b5068e12c80490ebe1d9c0368049058235bc58d87bd055631540d18d0f03860abc3608d5d0d4615343a5861d24aa20347d6810b0186118c26846c1871e044c0d285d48583398c16041f790da20a40fb832c85830964024875f0ece35bc036873105821b0458d8c551936343c0b7838f0c8e086c3e24819855e3172160cc5506a20b0240ac54f14491ec61e9915c8d6317b4805439584360e343c942c787221d0a11cc62304360e5439781710f6209e440a8819101622ac3f7823903420b1c35841af874206ba57fc33515f52b2e8e183a113c10c561d0838080db2bfc8f781ad00da0c541d08992862b2ff45e983ab159601245ef838f15fe01b43bf8c2d062a2e9c3e08b45107230f45f74b459a46052c0e780c9168932361698cc08a03140469c4c738b9218e262ec38f05ae0a02420cc9b171a354c06988409893008400e80e4908f18b4319884680d30f1c39c8179238601a48ed4b458fc21efc3c28b451b4530f619a83c8968f348c11940698c5a01a25a2c0ad085d183e1d88ff088af115c1934309871e0a048e4830886870d0c66c860f19990d0e5a2860f06852d166b683391a1d21d643a872a90cf007c00a80be908302b4420455b8ab6219a586c61d0d021d0a57fcbfd0eea30ba577c3a106291f763ee828094270efc0248b1b19b2354c1c780ad054a12443f087bf01e203240a5905893bf1b8439544218a9a108216bc11305ad24b601e80be9147164432c46b585720caa036c06d1791183e19a833d1a010d0e1a18d3683cb0ea41d78d3a80db06b45658bfd00922f7c0f283c30556228c5f783a9066a183c41c806d0d6924360f6883f8aa220fa456c8ad0eb122be3518726915b191414f48a39c22079244dc0c70516223e0a581ce903b1a0440e486d8dbe20a207dc10d01f521061528491233907960f281ac907f18c4350874a8ddb0f0437648298aa21d443a7862b0c622102410c3b711351e862f185a483cb07945e446d18d461cb2139c6a30e95079602482a70da2079457f8aef1636086c1d588210c1e09cc41b8765102603243d0482186860cd45a28d23161909ce58d83ab0436012457f838d1d5a3ac430788371072204c09e82af161a052c715827283cb01240f28bde903b18743a547d98f0a34020f2cbd30da207943b280c90fb20eac5fe47d984361ad440a87a1914609e235ac0ab0f821ad428592b08ecb057c0e741e58da20a9c4c9821b01560e4c06386450eca0eac1d889b11a1e20741528d530b6e0d940a5847f039e07940648277102a206440587a10fb120763b283ab0762343c10d80ab07261f843df880f0fb308f4335814b1c56) (ReplayFast.packedGroup 6 0xd9c1b1860108ee39ac14f86e10f19226e2a191a68d9b4af431c873d0d9921b64eb9281033d213e0a284df0c562432423c3c5238d0b6631582d8908315cc612483b871e06121a7c34f1c2d085e29f821687370e241cd41dd87420772410c3b3180d207e11688bc80a300dc02840db81b62cca327c64f1a5107c607481f088c30a5c23046cf8dfa1b3a40ec393030d206e1b1832a87370e4c1cd480d86a6213a3efc015002239ba3eccf67040a43ea3e2cf6521f2082489547bd8b960faa3b2c0d31c851d7e03783fa8e0f17c42d246eb9ac213a46b4435786ae067a372c83507f51b26109820522311b162c883fa8d830e743a946bd9a9a13d46b146b786da0d8c1774695803e005406046918aaa1d4a1cdc39718b104be1cd812e8d1b14d442a46478b9219022fccf67041243ea1f4c5c107d117de5908d59015a29da2fac3930d19171e7938f8b088a3dfa2dbc39d256e1d4a2cfc0ad1561164e1f380170b4915f615983c1064d156e02183e68aa70bcc178839903bd14ae1cc8bd08a1f39848b545019a2606646b442d38b8e0f8a160c2c105a62d6419e8b5089f70194020808e89e302bc0558ab888c70bec44c44578e720acc7fa43f38b2a477a1f0c3e107f20fcc10382130bf10fe61f08215041617e21f9cf47041a42e21f0c3e107e6080c10785f887e7442c1028f7687c3435c85f82091e990a6e14d8d6709ee356a1ecc11f025203821dcce5f1f750ed60568ad886bf32640cc8c8486ab066452b4311837206fc2d185971d6d0ade15b8d5f09ea3522169c34506762e02160cb53171e0cfc5bd42b789f613dc6a1429b89e213a46af42738a2e19fa135c28104734a040cc4077876e05c403b414b8d321a420a4c54d0ada38cc3a591db0a120d8c32891fe828b153413941358162189415b87b281e7103c2b680f30c5638ca079c829121a0d8c3b040ef8162189436440898f32022494f40e58a9a14243a740b38d0e317203bc7e7103e04f40ce826b060d01b602480ef01660f040a483c505520d8c036856d00ee0d541da80c9046638f43cc929f0b8a03940a5912f200e18142f0875c81cb0a6c5fe40d98b8a167c31c407781de02cc1e283c1081e07ec2b682a900da01dc3cc86970d42036438e87210eba192c2d281b9047e251a06cc07700da1e6435080ef0d2e4a7c20780b3078205241e282a901b2039431683110b4a0b4c81240e581de02cc1e08149078a0aa420781fb21ee01b403b929f0c3a1e6435183a706c6036409a90c301ca052c102912f1ec6107444140e596ae251c7388bc9183620a40798c1280ef03bc06c80b3078a0f0420781fb01ca264c1e282a907820514280816902be3d54846807d04721dfc5dc80771b1508e61e08501171a07fc03bc13b07da01da072c0ef01660f040a483c505520f62059c23905821ef4077873900da05dc072839f238603648f7856d055236cc8ff87610c9619441af83d906aa1c7c0b4848301650b0603680e5073e0ee211cc0e501b201b40778bfd16ae2f7c1c283ad04722fbc19a83c9106e1f9c0cc8c23053a0a6e3c28c2a84732ff439c8177073e470c3bf8c2d253e18cc4f6422f83863362072c0d9055608e4036822f0746264c3de80ef23de15b46d9876107b20d5438f823f03b6004c008804101ca02ce14d80b2847301b411783a301de15b42a98232845f0ee4077873900da05dc8e182ab01b247bc2b68db323fe1d84322864b0ca20d7c11781db04721ef41ec82c106a908e65ab8bdf179239c45e98239185908be0098015045e418a1ecc14521ed0ee6077873900da05dc8e1856d23fe1d842a9864b0ca20d7c11943b581b240945f487851d46326a1afc5551c610c4662485a484730edc11c42d3925e034c4b5429b991a034c5c6877f177107de330865d208505263de8bef17be0cd45fe41458a022edc169877f03ce2ff204bc3c702ee1ce41d1809681b3069c03640779aca1dfc6de406d835a01b40a2804900ee03bc39c817909be031c1e385e701b232b4119873f07422b2c0fb814906aa0c4411f86e51cb60a6c0ec85a482931ce41e381790e7e2b2c1d084df018e32b40a487bd21ee052c89741f79d3a40dc0fb414b840e08348618f6300820a6a0a4caef0742031c26f814b08fe073c1ba835f04be40dc0a4435f87420a6c023884704c50a6e8db81e10b921d320a4c06104ba040e01e903e81b303bc06384df0bce0f1c0bc806d028a012403b8739053a348c3de814901b21cfc1d081dd1596040c14d82c18e3e08fa14dd0f70536430a06cc0ef018e348c06c84830ec908fe0b48060820707b42c98e5b020607820a2c0ef028a08fc1544145828a06b2145c3b701a60f820a2c07701de0aa444d8144847f08fc0d642478b9a169211fc0c705161d920a2c04901b20e840a241dd8c661a843a641238386430a08bc2cb059241ca03bc1ad00da012409187bd055601dc07784df018e0f1c2f38149022e0d5487b823f048e0b0208bc06d00920a741af871f02d2018435b81dd107e045a1afd0f705360b068618e2503b60104897820d1ec505261e392051996052214dc207040a44bc44a8f628247048c0d642938afa49543a54247838631543c28c70847f1f6466c412381de048c3b280ef0433120c0634117822e3ed4790820d1f81048e07784df0dd6348c06383c100ee048c10c83650296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225436d84dd09c211c46b18e811ae111563a0865d22de11d48bb41939cba26ba0a1c19102b217042de871f032613bc0a184551636124c53a4455977201f453a414389de050c0c9819102b217042de85c30c02165c38f871b0fba121c53a82a9055601f422a8d6f0d6e1b846b484eb1ac2203466e8bb704060b2c5a346b7844a29d403e8d13066e337417986b7101a0c4c5db83d91ac2355c10183d31eb20a1c73547dd89de050c0c9819102b216f42e18a7500fa124c7c58003040619747ad91b91f1913be0c881930fba0cc222ac4f509de35846b4880d0dc2337419b8d1286630cc46ab81590b821c6c22a8b331ac1115627a83131add0cc60ac85c10b7a170c38f871b17be2ccc6178d6119ba20041e982d102c641d20a1c5bd0e3e1ec40c9819102b217042de85c30e3e1c6c198814318b2115466e83371a261b846b484eb1ac22ccc7a282cb1edd050e2e185c102b206440c9833102861f766178cdd066e344c290c6e11129050e2e085c30e363d1460d81428663083c20390c4832706442de871f066214840c987b10676312c36e877518ed1ec689887b10cba11d489941938a4206440ac85c10b7a170c38f871b08aa09843ee895b03264ab24adc5bd0a421c6c2e1871f08aa06444ad47dd92b61ec6898866b225914860c881590b8216f438f871b05561f743d8878915322c6c2498489154e14845474b1ba2ba101c7ba4a9986820cec54c8b4518161dd458d86dd0db613ac6994c0b99f6302c6964a999a06302c69c47b18fba06440ac85c10b861c7c38d87b102c6386c2688cfb0682134454c8493000645bc16890768f631c7c2de85c102b2064415587dd0f1222f42908c2f0356058c60987b119e62a3c59b8493022641da3d8c4890f61304e0c8871f12b70d0419d8ccf0eea1b7458d47dd8e3e16f40ac81910556256c60982a90322170c38f871b0eea1e2445e8c2d23de30bc68381a90fba0eb45e04c2f8b861c7c38d8e4a8fbb0e140d583c90fba2d3a616c34106762c6c36e8e4b199d304e3ba8c13184747bc1544c1398262c6e1a0833b1a0e302c69f495b8e3e170c2de81590322256c3ba82a923de36ec58d8c13955e01f45dc4b1b86822034683495b8e3617040c882a916661dd48f78dba917b01b45534893844a16f42e1819308ea22f413243318b7a170c118833118260aac0a1c1590b8216f42e186010b4e1c7c38d86fb028644c458d82031ed643fc0e2c95b1129050e0e281c30c4a08d461181430cd6452c449913898474ab41078f651ede224e1ee88930169050e611912b1f7a080c01e814321f1308e1ee8843112202d40c98fc498270aac865865d0cd6433423a8002866308c42e085c30e360cc460982ab2189304e25a8c0d219d0cc638d871f0b82304c10785c306620bcc606816318373d9425a8f6e98273024606c2310555302689a84b522552f468b784b522b90cc638d871f0b861704604819102b21dd468386db09d633fa151c7751a0d06460ac85c10b7a170c38f871b253e11bc0a281dd107e1d2c2a3819105460cc43c48bd118130d046094bd199de0f4c31282ab22790cc6198878919ed0cc61a081c321b218943c48d9485470a8c3c48c6c85470a8c3c48c6485470a8c1a0878918890a8e1e9912b09ea1dd415191ef18e906460c88c5109ea31520c8c19119aa353c58b822f838604d20c8c1910c4a08ba0c8c19107a608be27a8d528323437c27a822e82b316f42e186010e360cc40ac8d4b17ea4a7c237814503ba1d3441f8b1319a2350c6268d410226070c058862520ba06447d94159866216f4300871b02b230343a585470f1230220acc71b0e3e18042e185bd0b820cc40ac834117a21e2460d88010386308c0ee874b0a8e317a60dc71b0c0216f4198878917a21dd460d81450e96151c6bf4c238eea306e68e86dd1b252f4638d871f0c02170c2de85c1066205643c4834117a205140ee874b0a8e35fc62f8c13838620025e8cbd10eea364a5e8cd8b055e0d0435f86db1b0a07945e841598eea1e2460d86dd1826308c23781591819308e6748fb119c9056619d86db0df611bc1798d8b1b0a20346c1880102b204ec5e8c1a91731200686d84b521a50566611815917a2081401691e5221a20048834c23a14612d48544c1b9b2611bc6754c139a3a11bc66443318b86180438f871b06621dfc6688bf50d7e1df43b38d471a9a1b7436d8d091a8a0cdc15781a903ca2e12198c2f302161dfc6098d090efa1d9c6a38d4d0db6351460d8331170a0ecc09d855d10d9306e3be81a91a8d304e36e87671a99302e1598e58980f0c4c68b4b5796ae437c1078f8297d32fa4165874121bd2fbe8b28be98e8245825efd17322ca0ffc203844522de3df40c98fd097a70d8c1b283490f1a0c9a5e8cf73096a3df25e6c7dd07912f262a184ca97773dd45dccf790cba11d47bd4bb79e9e2e9e001865d08ea3d425c6c2031eb52d6608584d096af1d047c290e3041e45925a4cb4916a2080c72e4b518e823d4a5a4c741168f1e347b04b458a86132c28fc51f0af5284e50990f29667058c2684b1b841e432a565c7410cba3df47a98f9d04060a1c7b04ab9a00a0f72509d1730406449a4d9d1610406444a4d7cf4f1ef2080c7af896b8f1a256e3709208900312d440047cd8f9a0742497c6251799243681380b48a431514290857a917b) (ReplayFast.packedGroup 6 0x22c42fe418f881207646fa802f01421cf439d81b90a96083475285f12412063c12382f9063239b4789800f09b21b3a0ecc41b09f5059e39e873708ca1bfc3478ef30e0a059c769868f1de60b7c77d870f03be3b7c2d680a10e7a1ce42f487a30cb23aec12582871c1a3a6c2d8858682cf1a3c77981671d3601c432d8ef910d63aea0b3c68f1de60b7c77d870f03be3b7c0ec868f1de616b4050816710f2475c2c38e0d04963aea0b3c377041a059c6f641d986fe07643478ef30e1e16b4050837d0a5a0de429481b91c9a22948eb88790cb60ddc77c820d1d7637b4241824b00ca487c0b090c686ff1a3c77985d7036616b41e580a10e7a14b439d837f0a46146c0dc86b10806169477e8e4d0bd219cc45291a31df10b7e3478ef31dbe1cf4296873b06fe148c28d87370372173491286710d62169472685d105be3bf474d8ed304161c2403a41df9dbe1a3c77984650e6e1c1c70686471dee11143d08efb03be305c3118bc48f4708541058ebb1bda1eac74d46478e7a1cdc32347a19dbe11143a086811dbe146c39b8529099612d46cc47078d1e3bcc09586671ded1c1632d8ef883bf17340ef87a300823b4c10a8dec8c831cf439b85c9049a190237fcc731ded1ade39e873718e5161e01a858688cf173423342df85ca0b7c35d44038096100a2a5cedb042a37d2277c2092519119e39d8737244a0b7c35944658a5a146c233812b08c9135628d85290a9502861fe84d509f60282235c68f1d810566296851b036e056423544d588221a3c35b8ee30a4606e428d873d0a5a0dfc2e786b11e1619c475083fd202e483c18584d509de3c1a26ac2bf05ca1352277c2bf0a521a0437f82e309ab135476b40a18d6e37a41fe868f1be2102c6f684e10bd237e414485cf0d1e37c41be836b0142099c27782628d6f101434783fd080e13ec6f8468f8372170c29046718e7a1cec383463b8cc63b222fec70f1fed060e3f281828b6322c41bb45a98cc23b222d3c7791a95148639e873b0f4109fe023824b212100a627085cf0e7a14b41bf85230a3606e435885e900523c7432d800e805313842f480291e1e3aa42d48059082209fa014c5cf07a2196c33185211dee4a3444288031c2648d401484110ce1161e222900289ab1c1426a45219d363a5c0508ea488131cf439b840889df1cf439b865b1bea1026126863a8403102410044e18e7a1cec0dc85cf0b490f562d884b5087a0f52231c84d0fca1eca22ac6250c462a3a1bbc5d70bf90cc638d91c486071e342388a2480ef0eb41c282af079201dc41b42b58e720ad2165c5e10c0d09261ce8547244107be2169228839b16ec55c41c586ee0dc41934191927a24fc19a893a82b3092c1444143838a02d40a181590b82170c300871f0e36178437d8349112a064437086db1b6207bc1ff80030492064c0e690b305f6447a124c1590e3e16f42e08143038a18041a48191016a225437086db0bc236c40f783ff09c2137438d90a5221245bc7688ed317a219740c9874122da0c0c23d853104920b2c94f814503ba20fc5648c1117f217d45e342cb816a050c903833084932d142a38c1e83df07bc124819305f619ac8ae42498cd6443a0f7c66b2155071605a81430b8216f4300871f0bc207148b08349112a42b437086db1b6207bc0c941c582b20ffc05a81430b7a180438f85e10692225437086db1b62064c0c8916b22360bec8584191832202d415488930555064605a81430b8216f4300871f0bc2225437086db1b6206441a48193038a458485681ef85f6444a0e2c66b0cba44e423a913e832305641ff85e1016a22543708db10db618041a481430b7a170c38f871b0df6064432e87b10326071417d909f210a07363a081cc838b440423a90fa83272f9c3ba8bf28323178405a88950dc236c43008349028616f42e1871f0e361bec3d890cb22b2427487f803b08c502d60a181590b8216f42e186010b4e1c7c38d86fb0322064c0e280b507fe07bc5d381cd177507be7c7865d08ea3e720e6c03b096a0b2c4868248816b1c6c38f85a70c02170c2e08159028616f40c886fb032607147b98f491f0a0b2c7b281cd0fee448444880b509d60d2c0f787750db62f942378c3483df2f742378c26839b30340e641c5881a101c0f78455038a457432e847522c511568be865d08ea46120f7c0030cba11d487041c58df600b416581d111321fcc3fb82f910e222443478587069248240e291fb00b207bc13482a9212d0716887865d08ea44520c9c193080e458486f9181069200b4856889905f20bec904911283273de47cc8f4f1f0612d4165803b016a409c0e841918df606440c98f790ece1dfc60186dd06922f9c9048f4105f63d7a0c9c40717de437c8c0877f005a2fa43e641918c421df43bf8bf706262ff20a1c1590b8216f42e186010e3e1c6c0a1819303222d5c20389af16922d44370820301ba1d0456586291ec106460c981430b8216f42e1871f0e3617840c881c521be26cc0318521240907163a0865d21c645048c282030f56445a0c8c1430efe1d9c3be8191038a188444a86db1fce0c4c6ac41c58b7a170c38f871b08aa0714509445582861dfc3b3877d032212d42e0871b112a1b6c26e8fe71792358a0c9c1430efe1c6c38f86010b8616f42e0814302b22fbc203819307fe1df43b38455001a45cc76d916b096a)) (q (ReplayFast.packedGroup 6 0x15de2a3859d0b2e184c3034453866606ec00b81bf11a623b419a83ad0abe2344193813302ae067c01587f680f31754011801706c610840988547112e0d8c21085a3004601e4257854723b618741b883330e6e005c00e84870aee14c42148453093a1fdc3ec87e110921ff40aa857e8ffb11ac1de87fd1356234c71a89648ffb1c443d0853b0eea23b44e980ad08991f663ec87dd08d60ef4388828113b223740d189688fef1fa43e087d90fba11ac3d082810e211e863ba89d880f3151c1b191db08420ccc0dd85610af61e843ee87db0fce01e23eec7d9066a240414089908fb3241414089a680f306ec19987a1074e165c00b80790f9a0cd448289bd134e157c089819f05f60c4c24e8e2320c2268c1e9899e8f9b26143ba899a8f43054444f407986661b6c320872b093a01e22eac5470fba25e43e685610af6121c0d588fd035225cc46785d50fc21efc1898975015a1dd40788983251e1e823e6c97b035206ac3e68333123a1f643ed87e7033225c423589830776374c3fb83bd0f42233a3ecc8fd0fba25e44b985d5919e175474687d88fef15740dd81bf0332067c73389708fbb1f3419981bb002e06fc21092ab00560d8c1c183a111fa042c4a781a902ae247446785fd064e02ac4bd8971047206023e6c7cd035224723e6c1ab12e623f446783ad07121f344a78aef194a25d23ecc94f15de25d2015c547028a1a8c268872d099e00ac28f47cd835224741d685f5062625d23d8c1bb03720f8447a47ab82ee1cdc1d191c28f470b247f687fc8f43247406989628ed31ddc3b589e08e231dd448b470986c60c9a383c937015623d2382c6e90c811bfe19a88188de30e141a083c88dcb02bc0568ae488ab1154516862114691b3e0248aa48a4f0df449b40198032004405f44cd84fe483c40643df8a860f7c8f4852709991ade096889a8d570acc1a682f085b31cbc29c882c832b08b416c411d8aaa04740ca419d82660672347c5bf23bd19c637486e30b49196e2b184e708ea145c2bd46598ab21d92324c0ab1ca64aca323c6db0d2e0bdc320c5690eb918ee2a38613893a225a2fec5470ac215ec0a286a3113640b402680528ba312740ed45b1873a1d3a2d6c5650a8e1d8422791fe8b5316a43b38775180116a661a877f1805161e17f82fb2209160685082fd2119152e03688e08a5b023404580248a531d3c28a851d0ec2470c0f6425184a20aaa291c099008a21a2270c9930f121df460044d5874206bc0ee91db0c5a1692227c5e7089e476a235c6dd0c91077e30981de88cf15b4218864b0909115e37a84570de111962b486db0eb9109602183e4841b00a410682131ce9107e3958bf088130dd41b382ec816b182c2f080b50c0d08ee0e1823a88070d3486a43d58aca1d721bec86f06fa080c69a437f8fb2000a1bed0f7040e44ba1bcc1c31f5903be1c980ee834338840d043778742476a1b5c3c705390d3e3f38198843b0edc10e43258fce1d9218cc0290b010b961d1819485c7154412142e1855e0ce436181e485bf1ae43cc427f8d5621da123c3c1069d07c62a3889683b7151c44641d98ac215ea0e6c03b039906de0568f16831f00f467e41678cea346c19291ef0df10566212860a814316442cc863c8107184c451863880eb013c0149283245500a6041802900ea1a3c7794075810600a403a84e1014217a477c40a18052020c75d8029010601d40db865b1ded020e03a830b0b9e1cec39b8159244a0b9405086fb0d66059c041818e82cf01d40ac80a106160b9420f818e814301d420981d902b201d418580a10e6e1ce480b86ab02cd076603a849b0826483a0c7c7170e2a3b5a0b3cd891b221da46c7415980ea05642e784030a3614a4267804f1c45056603a8159009e173c711415980ea0c2c1b5837905c100a60148075082e13ea041c4d50c1500a6335807500521a3c23581b71e0100a6014848700ea020c0ac4029805211ac014815980ea13842f4863a805319ac03a85cf037206dc6fa8edb0d1e19c478082150051020e0ac920b00ea173c027851b0a52406a03ac0830cd601d2041c68f02ce01d4243846501421cf439d81b9031e0b7c7738f01005e10fc709804703b23c3c2f485a50b9a3c4c0f88ea50bae083402c8ec504fe092c71d81db01d6020c3d2923523ae21f445287111caa0b8c76d41f185be0764787807110d63b120ecc2df0d1e0764780418f82ce01cc3478075090e109c347816700ea121c23280a10a5a30140c786411e02083475291e70be201c443582850dc9063e347816703723b04762820d0b9219c474841678d1e01d4243846502ce063c0f886b71be907c616f81f11c2648fc76241f183b2091c16f81b90e761cf478785e90b4a173478984b500ca01d40508739006a1964762848304d221ac71d8ea500ba07c216fc075090e119435b42478e7a1cec0dc8ee71dd617240efc5e90b4907663318074831f059c03a848708ca3c043208ec082cf01d4050873d0e7606e40b3818f03b23b8c78185e90b4a173478383d5108647840ae816302d239a47288ed7059a47420ecc66900e9063e03a86691be1059e32f807582ce01d4347818f03b2197478141d988ea059a0c7c1670cce01d634780751e021024760407588ea16a42048ee71e1e174c0ec8df5005e063c77380a103be3c4c91284671caa1bec03a41dfa4a2) (ReplayFast.packedGroup 6 0x91e2bb8973067625c2091c12302c605a414a82df05ca164c12342e5837606e47d68fb504063eea16fc1b9126e250c49d80af1f5a3e841648fba852b06fc0dc885e8247091400b80230372048c2aa854d048e06b42bf8937128a0b7c1ce874902620c242ea4123848a06ec0de81b902460b9412381ad1f423eb42bf8947127e24dc4a188f5091e1a3406482df06c60e7414a893b12720b243d842df8e0e0ee2091c24505be048a1dcc947127e1ddc4a64123837605940ab8123127a24dc4a180af0771048e2cb81bb002e06e42bf837d048e049409383eb077e02bc4d189750f42048a1dfc1bb12ba254c4ac894f12a21e8427b8c090b021c6c4af42df848a06ec0df82df035a059423f42df848a06ec3d583bd077e312406b812502ca049c0ab8487065a0b7c293871b0f31149e0dd81b900c2149c4a3891b1272250c05787f685bf165c2d182de88a7286c812424583560912132cfbf0cd63f0a122c7fd120a0c9c40089b508a609141324327815602b44a98aef134509962cb87030e1a1c547e38fc520123f02122c7fd100226d422985470e6e16840de81bf03720aa449f82ab07422bbc132874f0c3a0034122876d078a26f2123c247064d1ff640087fd23de06a4400859d0b2e06ec0dc881915de0a9c302823f0f0a252240cc80110321e144b68931139621ae0698869892220b670a8e8c90331e14487423f847e0df2400c24900551ff63ba878513cd1fde32c87dd81a638823ecc39905d91e861a0819086530d4419447118f4225f231cd2710af5075e3b481d70056068c188c3530ac206fc0dc86db053a1d741b18dc50cb5091e05580ad12ad075e3bf81d700561c420ebc9db03460c440dd87d907321c1c49983ad0aba0c4c31c87db0fce06640cf89990266091c0eb4639939e14fc1c485a10b2e06f40dc8187014618e413247d9834625844ed83110ed211ac4cc8313139e1ecc3ed87e7033206a449947cd840e376a188c77f1225075e0dd81bf03720d340eb836305da04b4188470782f21c1a3d8c3ab0be91e863c089808ed31dfc388c78513c91c1e39c83c7238518f63c4806c8bab41547d0823520dd164e2aa82e48b0f02fc3b4877f13d116062c985870b0242522c3c3050b0e43da2c9d1370b0e4282293c1bb0372149a2bfc1bb03723ed479082051f590fe68679103040a3dba1efd0c31ec6081487b43099276044c47a41a38efe15fa05fc9b90ece26f2015c02b017e0ccc0d188cf11d20f7c0d5815f06a2059445f88d311a20abc18488dd07f220dc3f3819911be15be2b0856e87f30eb437888c68347068c3bf83f88adf150c25391a70e3a139a1fcc1a3017e0ccc0158981035606a41c2891312660eb42b783c8834700ac4dc80bf066625cc0d5816906a224144c282af0612269c2a181a2817f00ac05f88e90efe234a05fc023002e02fc0d581310a8606a408583f9005617542c9802b017e042c0d581a90046005c09885430efe17564dc89051242275c3f087bf0ac60c4c2bd89a3090e02b4078876701a626f48f78964817f0fe401580bf137223a40d581a90b27244c49983ad0ade0e141e48335133211ac2bfc77513d115be41c87c11d1a0c4c4e743df8352230a05fc3f900561dfc46981ab120a0f7c2d08597002e008421a8621015a02fc31c8fcf1f4a0b340a643f9805626043bf897287bf0c4c4d1402b835600aa193c8f7015e2422128c49f0af501e60a286a308b21342015c5d50b3a165c0d4802b08a601e4478892111860e3c193835102ca246c48f83a9079220e43e082811d1a24ac4938421028a0f7c12883f8864f06a403c88f11186114c01585470b4216742cb85a30626184c49389250b2602b42bf8fc907a624aa03cc547035200ac2ea85a10b3a165c00b80230b460c9c03c88bf0626184c46d859311ae15fc09888dd02260f4c83a4453802e008405e8aef0add01e62ea8547035200ac1938079075a0e14189861308a615fc6528385179a27122bfc5a10b2e10840a283a10c79114e2ce8597002e007404786070f610c9e03c83ad0a8e16742cb801700420d441898613017e181c229857f11ea0c9c15491ef0e2115fe2ce85970c0e0d440b4857f127a26244c6807d0bf602b4794457f8a8e06f40dc857f23220e8412e86810d461c7415486ff05061e822bfc5a10b2e18f415581450e960c9c34086ff1289114e45f88d111b6114c2fa91911191114e34086a30dfe23721fcc607064f06ec0dc823e80f3151c03c8169034724fc46989050b3a165c00b80210626184c05f89a3133e02b403e86070bf63ca203cc8d3120a151c2d0859d0b2e005c2d180210626184c05f89a3133e164c0568fc907a6101420389a71f9a3c8c351902d112900ae2ea802b12420d0448d402b8baa00ac2358577032100ae19980790baa151c39b8017004606e401084530056464457783a10d4602fc8ed91c302621874006893f066a1fdc0d18327015a1c42193c1bb037e26344e98327026639120d1cdff05923802015c453037606f41fc857f0abe0eec383890512a626141c780ab00561f6c3f388b51c8a374c0d182ff019222b44b24707866a1f32015c333002e1f740c0810b005515fe4de8335133515de19b834113090fe600b8453066606ec0df832702ae05740158017004202f419981bb03720aac2bb87b107f21c1c4a281131f41))) (q (q (ReplayFast.packedGroup 6 0x263c19a82af048a272414e836308421d3c0c589c6836f1dd412885b71232270c24481b711dd16de3c282510baa16dc4e08489036e23aa2dbc7850a8e16dc0db88e723de103c466831101de232a2eac3ad122a24442a3824908d623fc4818385066a23048f7840f079223ec188883911f2202c0578625248516de24388968b5b0dc41b482f48b2f0f1417a42518b2e094431d81a9126916962a3857a8b3b12440db45978efe165a0e5c2b3069a072a2cbc2510b0f06a449141b787960f34746853f036d094631d82508a971e3c22445138abe1d62128c5130efe152c29c872f02e20f3c1e6852d11aa161c4df85650b2e20bc3ed80bb134a151412845978aba0fb44d645878a721cbc0b883cf079a157c41787db01760c4c4d2454b88fe26a2289c1ab11d624544dd83890a2627ac18991ef13a225bc15287db0fce38d41f689dc8a2705c41e783cd0e62157c2a585130fca3a3418989d08a9714cc309452d8356241a1bdc39d0d4a0dea291c77b0d9d14860248a708a13012455344d5815a1f743b2445980d6138a227c779163d0fe658f876716410f662a3829f23b61d2c1b1839d0b961bdc2d5429f88b20b4a0acc225053d00c62f08031028605620e8c2d10d26074218ac5c50c2a008200bc0170629065600b81948783005c29143bf802e14b20efc01703bd0bde00b82f686fb005c3384327802e113a188c01709a90c3e00b864685eb005c2d642ef802e213a172c0170a410b5600b85b684bb005c1ec40e5802e0392079c01701e5052600b81488297005c0a54247802e1ac2113c017105107b600b861880f7005c03d41d7802e0b520dfc017044d06f600b82f48377005c19340e1802e03820dcc0171c61058600b81ec81c7005c42e40c5802e29e205fc01723e9029e00b92b68057005c8e74025802e4912011c0170a11008600b85a4803b009400bc01d037a005a00ec01701c6234a00bc707017e1c1c00b854b062200aa00bc707002e0d4c015854a802f008c00e80a7018a055401083c1077e06ec0df81b906fa1da40b085d5048e049417783990a96075c189801682c3058c01040c58e0e097405f40a78352152a010c3c1077e06ec00e80230372029c18780210b0e09740628363053a055426f82e502c21c7c03042e587820efc0dd81b906fa1c6c179824721860fe483340c584ba0efc1e080c5048e057c0ae85d4818b06fc0dc835305d90086187802b06a60c3c01583c1077e06ec0df81b906fa0bb417983630e3616ac05f401787820efc00b8021018a1d24172430f814e0f041df859d0b2e06ec0dc815f0c0a0df2053c3c1037206ec1df823f07820efc0dd81b9014e415482f820504063cd40b49066814f0efc0dc80a7210a1a4418790cf0e421c42187c0f90b3a165c386886303720efc0dd90b700be22dc86885dd0ce60c3a348c1b9077e430c3b4871705e6433c1668690814f029c3b483f983720bcc1fc82d10e1a1a46348802b12fd1da61df81bb0e221c6c1968581130a26640eb878113291c462ce85970c090fe61e083bf0376440c1019134814f0f041df859d0b2e06ec0dc81690e22029c1fc47118b3a165c16886050e220d4c0eb86908e230d4c4b946918e2225ca08dc4b9006e046a1e0c69101c6231a12ec3c104b91a46348893e8dbb4a4436e9123040a3e4236ec213040e3d7a1dcc39d0d71075e40081d6817f0ee440080be84bb1b7412e4245870a09121dcc3b90ed226c23bbc3410be91da63ba89e28eb702c471787b28e93254c48280b113450efe61183be8a97152c3be878913710efe1df80be8e0f1da44dc877913691a464a5878103ae251a31ec77d00d9075e0d581d68bdf127424241bd81c606f21dfc3bf100217ba1dfc63d0e6e40bc1df82a90786470a31ec3a1055517be07188e50f0a234a1dfc0e311c206b43d583bf055117560dd81b907bd168e2a781ac80c7456c93c875c8083018c02085cd0631046e07c811a8b431b5c15d832a8aff050c0ba457787461a422bac5bf0b7a1d2a13ec40704f9156607c82ff0281149e37080de83eb0ef40fa41678bde059a0ecc54303b111fe2a1861288a7150c81643318b7e0cc21f5c0291bad0dfe0148e86860300a473d41e9836607a214bc3b1060107d614b81f486530d444ef4069874201a2193c3c113d906562b48729032a19c218ac5690ce21d82184c2bb0cfd09760df81bb0651068e39b8314817f068c05f4245875a2bfc0cc41bd8f121e14470880111c9064619a85f4824702b43fb40e38612038c1d082450e0e06441e2854b092a06f40518789024506f607183a103220f140de81b9055209720c8c0e307421c1c12287ab0359048e4b287f71241038e0718123048a01b400b802107d602f2091c0e3002e008406080bd048a06ec0dc929f00da1174091823f238215d41bf41238f1224fa071c0e3048a18f2071c12308fe09140c884531362254c48292b30fc21efc19383b901ea038c03982a70afe24fa23fc245092a26c2229c2451362064404b83b8832309140d68593024a049c0ab816502c60e8c3d581230aa2165c2d1874f0d7201b423f81910f1226141e083b8832306ec0dc82f90b021c6c1dc8061078a1d6c0c88c4908a624e223fc24500da0fae3d582a7077f0f141dc430986120ee63c487731379048e1558122861309142a542df8ab21fe214ac38f0549) (ReplayFast.packedGroup 6 0xc9c0c88a14864f0d0419d8a42837f15541cf81bf0ca215dc36783270bb913de64e84f7192d167628b8e1e8b1f186c01045718c6a18bc01045378bfe180401044af87ea0c42226c4ad09cd100e0a88402885313d46a643158c661ae20c8c335142d002e2aa800a81ff064418980fe83930e842104191862a06448f781c901fe0c540c881ab0eea01e4248854123de151c3098b43015a3a343f087bf0d6203d214bc6250895064618a8191089a0c540c881c90322150407f8079062a32ac21481a9173e09246768b310712151c235830f1a420a9c06186ad18c6381414b442983220c542a08429089b1e146ce4429802a07263ba8da083230c5421481910eea01e418a81c90f0a2cfc65c886b1761072618a854101fe151c3c28b3f1b7e32e4077806918dd064618a877500f20c54214858f03222d0c65e886b1769064618a86170a8203fc12480790852151c235830f054e030c3568e05089a07245768c7f1876064464541c98392034c4348afd15ba0a5c585444d8b3a2af2214c1ab01fd00561d1842100290c5633c86931aa201e42a080ff0cf2163c5c5842918a602bc248824923de335c6b5848d01920c5458c813503862fea18ac5630a8e1cdc0bb879925564a7c350869701420c540f68531090a12bc24e801b07f510a61d085971ad6354424885710742165c6b585630a8e0924188842123b6335c32a8d5b0c3a14dc0d58b19015a0a5424687e101922124225844d07a610a42f78d448d2747bc2b88d6a8cf301e46a884910a8203fc2a38c990b1e2e2c0d58b190a7e03bc3028c530c3a0dda2c7c1a901fd15c63b68d66879b07740b040ff80f203fc036439590160e141d5821b0cf20e5207fc0ff08c507261c4838515f9071e0e381c90b1d03fe2a0807901fe47bc3c48b1919321e0c6b383cd18a603bc38843cd835e1a4a15ec3c7037906be1e38571079903fe3c48706801706bc1e283a302ee1cdc12087490f324a7c34b86a1014201ec671800b01fe0af434a85928e930e8c3cc883f044e1a5c3a441af83ba0c440d7874980f61b6442347078a82069c2aa807917161e0c6b3830f18a61c1c16f871181e63542383d1ef19311b4e369807a8def1e0c6b346cf8c6618b401044638f12118a349cc9916322e2c0918aef1aa117ae2bf81608a8315046b485eb23de1a4a2f5c541197601e42f58d6903522ecc06981ab168221a41898d9e8d8b0e3c0c34123891e048a2f5c5411b7a1e246b445418a8247bc3bf85ea8d63361c03e8c288bd71d9c6b5418f831e40fa2a0c77f0bd62c6464c86b100f21b142a08621092218140d48b8a8d8b0c4c6a845eb83561ac214bc21b01a60eac19a82970bd5186633986188b1f19c42c746b18c7a01e2356c6ad015e02b456e46ad98c602ac59846938eea3702060c0c11bc907a606081e88d2303043c5458f8182163a338c0c10f29191e06087908c33030490a4617875a0eac5b54605815a03c22cecb6b01de2d8a29cc5390d160b1a24fc545093e2232296d19d087112367108dd281e3034c07887b90f761f9c42290190ec9118e3b98d6a80f301e454f878514dd01e62318078879f0e8417a407994de0f3c24680790efe2a842a3830e80f328bc4fc83cf091a11ac52f8a6f075215942968a4d066a01e451d877f078a4a243268aa10ec2058441f85f5151101e653783cf091a11ac52f8335055e0e240b783a9043617d41e48a89106e20e409e87c10e5e142c140883b15422a4c085807903b514b653783cf04921dfc550448d95461dd4537446383560f3e1e78a9c888f07740dec56d03790f3e3c48a6e879b07740dec7610da606f21e5c3531c4d0c3e2078310802f15a41b1836923fe4aec00b42ef8ad2129c2a687370e96476c356836306d2005c30b91fe836f172c1f140c181820f3c29640c1818218142968773137d0306302852d01821df40db829d08ca1b6c4dd836d078a259c20780f3134a03bc4aa81dd062209ce187827305ed06de302852d0efa0bbc060817f036e06b2177c0c10a5a14d41e583cd137612342ce854d028a0bbc034861d134a25542318446891b14b424680f3134918163c4852c8bbb12b46ea45d58c2a476a059c2af067202ca2a5c6330ea50946218862d109503060db825101821e2448341019fd6136a060c77301821e244df40c18efa17542a58015079d007e2df85bd0aed00562b685550e6e05dc0798799253e103c18886970d420c541878531095e007c00a81010182164a2eac77d079e4aac2a5459d935a13a44d44127824e164a2c3c3c70ad5152e3c489ba8a5b06dc12843cf8f121e0c4db425180da238a0dbc1b7079e152c4d6825109d626821e7c1b70a5a06dc2c381b71352150c1e789bf0a9626b412889a111aa13cc4db846b111a261c24381990fd2211418989a507960f34056853f0891152e0db8313134a152c1e789bf07960f3446a852d035214fc0568923089221343e191ef12ce034c217454b836e1584243854b200226922a5c1b704a2268424588d4879f06dc18989a50e6206dc12889a10a5a06a446a89230916157c29f83cb079e0f340b780ad0a9506de0d481ab062616740db892887cb0f941f180110d8916de1f182d30b961d2a2cec1ab0b3a10d40db459d835216740d588f28b3b06a42ce88c4836f1dfc3ba8785036e274448589d5139a151c124846b12ee)) (q (ReplayFast.packedGroup 6 0xc3c62941e38f8e0dac1a981e3056e0d7c23241e386a61dcc3c486a5088e10043cc8c5b03c603bc590436b8f8e1a24232835306bf1ad4200421983ba06bc10c87890ded08662b982330f121e0c5c7812314e6315c06984950d161fdc58e80a30aad07760ee878918f507763be836b06be19541a981dd0f1208620eec6a5048614a423781dd0a2a0db431683cd02c21c942ef875c86bf0dac0d7870709ea19543c4839d0d4a1d3c2a8835318722ba464a87730f6632843ed837b08021f9c1af470786d6090432ac789193d13d63c48b6686d719543b18783196a13a427a8cb907da329a0d7c1af0f1231ec10c87070efa327c1ce842106d6325c27480fe8c7b1df464f42198ee632820d7c2190f1229143bd82190f121bb43c485730c6a18f40d78cdc8ef708643c48a4504321e240d386ed0ae630fc57a86350c9218f43128cdd01e6334a343c0ad0156310231ac78319b508663c4863504321d8c2b986870465086610c868705351dc607f84e90e131df46b042198432161a360c78316391ad635482f68d1b130c0f7468b892a1a32344c2b70aa21a2231ac7890c6a1e24345877314ee0adc3b1846f1ac618743248c5b09d21d62345c1a70d791a2612182b68c93086c324468789be0f1c1a98683837a194e354861683bf0eb40ef45e7828e1ad22eec2af03ce066409d8872847708ec71681868bab1754108820322451756877820b218109ce2ea8273101517561ff840b081a3e02285c04d07cd0e562f3802085730d9438441218572048487642f187260bc2186c13b061a06621acc70321a10d062aa81ba85ab1f0440e81810a160e520cac1950c5618c42ea837d0d3e17720cac5510d82207c16a86af0ca60652183d24f23d506ee3a791db0b8a06ea0f2c35903c9011e1d18555248e011a16bcd010ee234120efc389068104561c781150d0e0b5a094c59d03be476a08fc11f02520072166c4a70f29088e03d928683d30e5c345828111162cea086c3970e5e0abc0868683059a1a243c98307044607a23a2c2ad0465186e0af8726888f1f1c30d430f83ba0e842078447061e0db41e68e330ef61d321e6c5170c5a1b3c3a283cd0cfd07560ea801c85eb0e7417a482987560f2619d83c886830a041a0887a903302c46e787b2902b11c42c1480ba2f2101c7c44807a12e13648a1480188ee0a62302c53f0c091ff628381a08cb71b6c32d86db07a91fe63c4877d1aad16e63c48d5083a316e40e847dd94b602ac62347c58efa2c7a3e1d1ef19211ec63be8b908f571df46b4418383062142131c7c11156098a3d1c77d18b114a61cc87390d4a11bc0ee862d0a511e3e115878e8d5b1e2435647a1a3de36aa3b4c76906d608ca3cac54d257a0bba365c3f5029512b625686ca8f231dcc3c48c5a8f1f0ef4811478b93e602bc56b40a78aaa4a7c05080a68f031e243b98b9287170e2c1c48ac08e231e2431a44398e222c820c4c18907a22d62178c7b30162394a131c39710da10e408580a305e22c34131459f815e167a3bdc69700411b963728a01016228da18ac4a706291d4e0bb881488531c643a94233885208ca3b4c2b71fcd1d6609180fe8d1f1c6c3474077866a01da08ec3a302391d4e10887a28a4b158c2924649872619223a4c3ab075a2db2053c39d014e1d3a388c7b318b51c1e3c18c9c8e0b02c451446ed8ee6337a371c7731a291af63b98b208d631dcc6b146ad8f0635520f1c7731ab1012e3108c76808f078c02580470b251a9e2b3865121050e6e1cd81868d2b1cf44a046558f0619520e6c445039908a61148e068d2702b47e94671a0563da40738fc08197033c06586708cf30fb430546558efa3312269c0011886187426946518e6e153451246418ace11d4376459b8b36098a319c7c5096a12dc319922518123dbc10491028c673cd4833820920bd17e62fc912c8c5f000c3178f75040a4422317c20f1719168e2d184b5096e058c83f45a3a2fa058c25c907a8ae3181c2df87268ad315c4317447b8b224222139c411080a3dfa091c12304e611e63c4878314e509ce09181530f121dcc53b829d06da119436d827282a71e243be8a748247048c577815308531e2434942b78f1219520a9c12315de1e2432a8739053a0dc40a984288247048c3c482b70c6a06fc34942b78f12048c2538573039219542b4836b251e1b6c14e846506da0d8c1b783710bd211e415b80210b464aea15bc6a70e4616f42e182a904bd06fe1d0854d05de1d3c31680230373194438241238f1206e415b86350d2647bc4038633037e048a15bc1b90f121f1c15b861b0ca90ade0dc87c7053a11941b682f706a639620dcc789056e19e431a91ef0d2606e4091c7831aaa327458e8123171d06e618a87390ace05dc1cf85550f3214c495a81b908f61902349c7830efa35ca33cc7890cf210a636d829d08ca0db41398429053919e61f687730d7919563b9877d1aed10a621483ed03fd10a63be84f51ac10ade3c4842907da0ada214c7890ee60dac6b183ed085118d63b987831ae906fe0df8799253e1c1431680a68c370fd430d427383ba09cc1874633818e137c37182f68c5f0e648dd461b8d9e11ba30bc1430e590b562a882d48bab01ec0ca41b98baa06e218ac3a10a2e12b43a7831523b517be6aa80ad163915de1c5838913fd152e1d086a10a950c9e07e816a8323) (q (ReplayFast.packedGroup 6 0x31c0a9c1530a46011c2904153808e0a3a08fc0c7024e047c0238049025f1e14552411f808e340c1d1811e824f011c538804919b104960638125008e01242768aa4824b011c2768d008247011c0368a4e823f0d043a240c7834e031a068c6230c423182042c3fd0109031e063877f01a104763ba8aa8821b0eac57d8e3481a303440d58047117903460d580c70eea011c06380d100da282a068c04701c603441228a6081a30344071c04700d9034602383a30aaa06ec55440c7835602de023806d14e1029e3a980fe81470d54501409787320d34223811f0566439c05b81d480f7294c6798e8d160501a61d8810c808f1e240348047056e1bb43b186b101461e040d784e9038d01a63c480a3008e01a403d811d012e09045b8407b814615cc1198097043101a68f78069014e011c0d7812680d301a405380a3008e131c3d886a702f206bc26f80c700f60ad41a9861680d3028c023806901c62ad2034c11d014e048c237861d01a2011c32480688247028c02380e316e10476051804701c61ec2068c0a3008e038c50140a78146011c071821881471e2402380a30dda15cc12c82b704823092051c0a3092a0342051c789023a029c0cb85730a52034408e80a71082028c94782230ee1028e02381dd03a213a4384812f01461fda08ec047098e029c0cb812681a3029c023815323de1e2408e81dc814f11e424a878901a215cc119804703861d8c42080a706be048c14d40a78ae608cc02381c30f321a7c94f81770d5a0e7423c823105be029c04480a103ba08b42978457108d03463c485730466011c0e1839d0ea21874577876308f20d7c0f580d1024a164c05187f7032a07720f5c64909ee06560ca829a83871e2431a41a587da1502071c0c70cae06ba034d1ef03b9011e03482b70f12011c3c8812308c615cc12c81c90d69011e3b9878900d2300c03480470f02069c0e180690f121dcc53b8495008e1e041c6857304b20adc35e85350156215411d81a501921874650814507861ad42b580fe808f0afc1188069056e2104023929f0f321e243b98a77092a15cc12c82ab1806070c00180e306a2180c390845d1c9208fc050920481c701a43c4877314ee125415f8231056e21040238c030386000c155857304b20e8c21086b10f321a0494283370dc6038c25083ed09d2118a071d29f0f3217141d1862b044e117407185930e56055c0ebc5e50659073e1da8c4e838f399407f41c1866a13520d2c53504aa4ac20a3c26d061903361a880e30e5501a60668069024e0f1c0de86a109be0f1c0de8143018e120c0e7815f0e59049e2b980150359047600a80f3061e27d453580ef145103368f780cd023a137c1e380691a46069c3528535018e048c2b98eb50f121df468982af0dd61b6432581bd0296050c2bf833309c20aa40d2823e823b47bc1b580cd0246054c3c484950efa18f43fb80a308fa0e7c375854f056103360348127019a069c3be81530f1215cc3b480c70d4e1a9434580c9023a1baa066c78900d2049c691877d1a26054c35380c70c8a033208ec1cf02be0472066c63d019a069c35241278d4e0e3403485cb0d120abc8f7836b0d120ecc0a986a7092a1e240b882a70c7a15b432c82df0436049c3f787f906c219143308eb90eba3afc24c81430595049e32c80d3076e0c1a08ec64d03ae17ac39340fb82e2167a034c573046611e407d809701a214d403480ff0eb2161c0648789092a1e0c42a8c5680d347bc26b84790ae608cc07d809701a2031c32287890f06327414d854d00d2315c34580cd0192223c68840fba3de15cc119847d0f324a7c2e2855502ee086423c82bf01f603fc3ac87830f12327462b82df028e1ab207dc47d043211e42b9823309ae03ec57786ad091e1e0c3c48c9d0fee028c093829a81f7135c2b9823308fa1e642aa8177043211e439c87830f12125464e8c570fee0b7c05186ad023a164c2b6842d06f61a347fd40d18f121b02066c3b1055e0e3c0b792b30156086c3ed87e10c1e204c40785110e661cd48f58275046e032406680d1036607ac0e781c7026603ea0d2c38f057e07041858b5903490c3615783b30619100620086548c631b6c39545cb8ae61d1226ac3851c7111961c780b10c4a08ea0f7c6310c560df2094c29d06da07bc1b186db08ca04a42ce86a10e9d131e3c485ca84ff1ddc0e1835d09a906960d2883a84470f1413f880d0ff6131c2e782228d6b13a4358436586ca206a34dc69b0e4d177619b85dc8d371a6c17b46a78f121e8a344c7890d111a963c487c48bbb0edc2ee46898efa344a2e5c77d19b9047e1a6811e89ab0e4c40c44ad8922135212cc71104b107be36a84ac83c7077464041d1857e078a062c043082e46b425f8065018a172c0f783e6806f00dc0e846558f162c22301c1650b25177e04484648b73188c6d64147885a1a9a090c1470241167e157883d0331053e1a8814f02d5162671b91988aaf313c3108c5886731b94548411581620abc19c81148aa302843014529848206b227acd690276344a025c04b18d113c62cf84f116bd047e15980b7023e111e0be878e80f71a6c03d443988723562200c0ad0fb90f3623a829880f71aa403d80c686f71ce42b6858886d71e243d8435f8f06315a10cc7890f062e3a04cc0990039078e0ee82190f12078c23187ab04820b8c58c85b901de) (ReplayFast.packedGroup 6 0xb540f2824501a604a407f41e5972a46545ae419d8446079459581eb1652092457b8219156e2c4c4fb83ad045a2cb423581ad23de0cd426a824515d620dc59280d30fce04a60ce8128845b1dd458942198352088a0f5c785162507963bf8b12835b342412081e516fa06b460341e5835209020eac6a11f6106b612081ab086a1dd468f8a59076a034c8f78c86823b19b4335914e81af030c06b40f381c60752063c277018e03cc13b811d03c905de1a982ca823b0c3c0bb40f3835a03cc69183a281e70a6c158822d043209dc08e83a90efe07ac1d185f501e609d214dc219045a0e8c13b877f03d60b8c13a80ef23de0a6a23ec281111614e216ac16f070a02ac16a4479a0da19a4837446fa29e197c8a84339867224bc60b43398c4618845e242cd84620b3419c445b8462116c51580ab16450d8639b8360888f176c8a443c9888e1dfc3ba8aae878f0f1c1e48a72839f02bc0e780ab1629118e229804d1135117633386611f2d116e0578a2a888f29d43b38a76885b150c51243c98eea2ab21e3c7850eda29da1e1ca811af22ca44348d48815f02b40578076856b12dc15a43b59a2e2c1c4348a58864f24b419343ab808649921d1c1e504ed0e7e3b68b92871b1dfc560437d8eea30ca1bdc77517810dae3bf8da8809301245ff877f1861087e00186c9043e3d6a1b0c739016d0d7e3ba8b4c86ab1dd45a7434386c63a9a1a0cf591f02081c7a44333a2c245ac21f8fce86231c9c05a872c861b1e143bf8bbc86131de46aa43078ef22e3a175c34d05d5075e1d483c8819b0d44188854b0b321b7c0eb80cc85df06e436742ed8a8e16c216fc7850eea3642113c7750f0a331a03bc077156206a4113407795b201dc3c28ae080ef0b7c5718ad9044e092456a877515ca11ac56b8335048a2b74947812915a60a9c099815f1d6201da16fc77f15b1060607a919b0301094e248825285af0edc06983071c690b3637280ab1671012e02586250b7100a601482ec83cb038c3ba81e485971aa430b8726857b11ec44142b788e214c211ac719008d073611a81cc856b10143f191cd04d9005e25385470e6e15842d682ef059a14c430a801706fa03942f483d4808f011c3e542b1808e298214dc04714790a3e0238cc084ff011c24b4277808e29c213ac047151509b602384fc84c7011c27f4259808e140a12ac0470a0909060238d18847f011c5d4423b808e357211bc047196508ce0238d46845b011c5184227808e2b7a111c047164d086602389fa83f7011c61541eb808e2a9a0f3c047197d07960238aa883c7011c6c641dd808e36220eac04714fd074658f80ad1aad071e3ba8d42823f1dfc3c28b4a816f047c3bc80b6835f16f43ea41538ece2e42010c73b0e7a0082044c601093e11ac0978089093a184c0de81db0a2e14cc2a4836d06c60dbc1d383c707da06bc0a981c703a229d45018541055227d45358a57014617742ae80ef02761fa45228263145107460e381530c02184c28b81af093a076c044846b0bfe04bc0fd82a91be61dfc53241c7893a076c04481c394461dfc50c41538c0212740ed8089025e054a0d7c1bd06da31ac39083d50cfe0bda0a9ca410efe28e2044c63b0c020af40448601025e054c5b38153035e0224300812f093e184c2a483ed15d2326464a8c9f037708e405d4153835e054c044846b0bfe180409781fb093e12741548b53170e079c24890fa82a7054c0d7808908d617fc300812f03f6127c069849d07da0aa42a0855d10421fb440b81bb03ce2fdc2568ac6837743ec3328276835f054c3008089025e11ac642808908d6127c30082bd07da2dec5828d0b0a821574256408988d6127c300877f011206bc0dd8d2702a62c4443480d3057a2e0a0ddc153035e02243bf849f0c0206ec5678c1710d2034c15e8b5a837706bc0448601025e0aa423585ff03f6127c0f38df318d60f542d5836306de06ec3ea83530b3506ee31f90ff0cd6127487d41af8832076a044c77f0c0204bc235849f0bfe06bc5e78c91191209240d3808918f230dc13f8ae6835f054c0d740898aca069c3cc80890e361d720d7c601025e1dfc24f863b07522f545798cb1067621920a9c5490c2504be0978152834f151c1884153878a16aa097c6d3251104760238a7114c20cd4527409d86c60272086c6a310fe0512036c047035601b408e800b01fe04341d183f5044d049e34a86ca80db01b4093411d808e04740d5812e823b011c0d5810d02a601b453880470356002c08e80fe80db011c0d5806c823b177c08e4197878a195c07092b8832b116c9114177808e04ba0a9c0470356002c07f810d02a63f9c2aa84ae82a7011c08681ab002a04be0368047024f29c43bf8aa6821b06ac08641258e1e1c4c89741238dae0c22005c1ab0015047e08f877f0ece35d208fcdc90eea35ca024c779009102de3b687851aed01263c28c00801702dc3bf800b0eea02da005c047021a012474c80470092002c0368aa8821b011c036804714e2031e023812e809306ac02380c702460124063810d0246047c023877f14e1047e12080470a11043602380c7021a078c0248a3c821b069c063810d024e047c0bc876e823f011c16b410d818e049408f804702a6011c093810d02ee05e6023804882ef2a9c3b18a94821b011c6808a4f199a2dd41a186c303ca043208fc047023e))))) (q (q (q (ReplayFast.packedGroup 6 0x7c42e9839482f3007c7a282df08263d2a0b6c4b707a9034612a91cd0745007e0688003208e007a068c41b003f0c0473c816d0006038c24d8179218a0d7486485e30c0e05b400184711cf2038c180849b02f243141ae90c9112a10b42de85bf2196433c25a819b007a3eb4130844501a22a1c6cc801f048505e602183e7084a16440bc416d860239e414d8219218a05b4864427d820e038c17684d707fe107420c8f4504fa05948618713219e22840ed868f025a0cc21ffd0d1116e1c2c1ff908484fb09f420a90c50bc601cc82a816b096e101c867879b108648443868254880f1c7c12b427d86921054862815f04fa01648f290b684fb479486190b7041209f4202d013219d0ffe0af90c287fb19d438d825904aa135c25888a103b61aca1edc49d01c50f560ab9054877312d43cd91cd04a90ade23982b6872b11d486642738eda1e146ac423f9aaa09246694129825206ac11f4129971204a45b08abb071228241398253173a2bbc1ca427396aa2e243ba8baf141201f41dc85d1047d04a65048b55171208fc0d58abb0eea2ebc13983d500fa127c5ce862502510f565c48387141208fc0d58abb04a60c4c5ce439587722e22139c23f06760d145bf846b1755025e1de809683df19d41ca4115822a13b407f4115818204540d589f4822b030418980c114d604541ea847503b50456060869d14ae07bc2a384b10df619d41ed827323b61abc1d08a45022a28a21edc6750dd203043a386cf0b2e28a40778a3883df03042a385650e96033c3cc874f148a27d41b183a10ec228a427680ff0d3a07bc52b811514d50f5e8f78af087a7151c05b43c38712094a1dcc77f17590ed655a80ad170d05ee0be817b077d09fe1fe827e84db0ff4136425987fa09621d4c3fd07b50e8e1fe83d684ab0ff412a4015880e00521afc5fb00290d76202801480fb01f400a432589160052190c4f900290bd6249801485e3103400a42ed89e60052171c4eb00290b7e20880148433102c00a40fb876603ea0e8c6e50431065e0e88a748027004c0cb405d80ba111a067c2ed019d0b5e17a80ce8493092406742cd804214aa158c5c10a150a46071865b081e0a441f6815f19ce18c214eca450efe294a14dc3ff00290a46071865b0db6186a139d1db07721d2a135c0e31f6216a2120c6d5089907de120826b0cba07dc7c880e71fbd09ae7c9904501ce3f82120c45d0cc2199c82480e71fc508b6826822d08dd08ce14883210c5108b682686630cd2455a111d02b1ed203ac8a2418d831a030a10cc2cd18d107fe14d82b082272fe4563811317ad07c61398427002907ae5c78775177d0796244801483c71e141af41c78eea36e20ddc4410a1d06b62a380ce833b11d47cb417980ca11c421683fa81c7038c060413586663f2421e8fca819f05e406040c787a60052060c06d018d005600a81e51a9603046a680cf1a8a07fc14e81c6819f00540608d4d046604d423580cf03ca169a09ac1ad03c610d409a819d002a07946a58219037629a20f1c01503c6350204bce3f012d079609a819d002a08cc0608d4d03d61d8c668838f03c6350453481a9002e0a945c28d450fb615743f3876503c907ae00a8d43002a08cc0608d4d026a07ac06781f119a207fc17a41f1802a03046a68135033a02cc27681ad0d3a35120f1c015062608ca060c0150ece352c0f18015046607c42fe83130181086600a81a9046507c60f180150432351409a819d1a8614ec11987671a9609240f88cd109360fd46a081a7189a11945fa421989ae1db4067801504660c4c06087671a95078e3b680ce83bb0e4c05592b12486141c1928808838f1de40674135802a06ac11940f3894e1b3200ac0150eea078a00ac0f30f0a033c00a8135043203ca00ac01503d504d609a80f303561dfc3c28ca903d6033a09ad1ef026a1dd40e3822d1509071e079849b0eea03cc3bf81f11b2504d63ba91ef01e606a45cd41298bea0d74178402391360fd401140cf825204d45cb80cf1a9104d618981dc825306a40ee40cf84462a02060c1ab0eea06a45c2819d0a8e09245348cd11a82351414a853f01821f6c13587e7035a39140998bf5019a119462640c1833a0e3c094816f0a8e15740f18731038e05148ca810d0c3a128c16a8241090e1dd44ce8d41189a29a429f87b708ca1ecc42a825308561f6c0678135005a1f9c06081371c89078e0f181a91a9a078c5cd8a85062608b61168d7c837735040dd8b8485ab145c28f42cb8ac218e2158c9f1015e2be214dc687144d07561f182d303a909de2a38fb123b61a5c1b3858e84eb3cbc26c8f1e848702bc59780ab18c1090622d8ada845b0eb43bf806d033a3a3443487c101a608b43ba883901c609042a38243025233ac3788c0e848332a48f78d92845b1e14111c241044608b40ce4241848247bc6c842418eaa0b7a116c1ab03b9088e0bf8785194e034c1e14219835206ac189819d0efe2a0c5cc886b1af507ae094819c83cb47bc6494129849211ac0d681a9025247bc63e8b6919260704122883901fe1f0400b8281194504a60d48565025207fc5c28a6923fe0f3c14e8645189a0b5c07f4129835209240ed8129148e2dcc069886909363382094c1a908d606b419a84d510721f041408129140a29ec12285fd01fd04a623581ad066a135441c87c1050220dc3f383b10352) (ReplayFast.packedGroup 6 0x9b62a280e284b30b7c1ae8f64848711d440041538376054a11dc2f503ca030211bc61301c5083e1f587cd1be1074690680e2835700bc1ef8203041e3d520a8c4e30022229a066c3ed03a1015e29f87c1108a015a062c0c5047606ac094823b14da0e842a38b17019a358c57785971a9e476c64b84910c3a1812066c129047629b40d58b170abe2bbc6a784ad192e03343ed829502a23352066c23b0742165c6b187e70476391409985470eda357c0d380cd07ea343409d8d5a82a309243b68d5e824308ec0d58b170eda1d9c6af8d61049233541898d4f045e2fe2062c1a9047500963b38d6080130544071802507ea031432081d10c1608dc05b83610af2126c03685670b6e095c06182a7048605a41fb847508e211dc00483c70b0619c416f812084af0e848c591db0d9e19d4226424386c2030c15383f708e200242c187970b123f041ae8fbc846f090c15580c500da038c24d8243018615e40128237077a07441b083f708e247f4004858306ce100c2c6918a848708dc07180c503a20d842bc815107ea159c04b83a1062a476c27386e70d9d08de06281d10c8202da0e8c3f506a21b842b88328827f355c3ba8dac82433dc47b68f210eae074206fc2df04323d9a00fc01f22a641cc2149134818b038c2b3813f0af5009607181d901be1bbc07184a707ee149c2a181210ace11d423883610b0603140be801d017e118c741802523122f0c12882ab0011079e0f382f105363e1207bc0f71de20b7c6f540f785e208646f7403b8e2e00ea062c0f70ac204b425384cf05d6031474140c194d608dc0608a490492095a060c0c10f0a29aa060ca6b151a090c50380c104b22a44235829114b6096e122807884b31dd453542578efe2a3a121c1a9018108de3c28a8c846728740638a1e845728a43c28a32842b396416642098efe34fa100c4c3232500167aa802f00c2080c0028f62809b114402691d907d107ee90b875e83cf079c8be41eb9abe1dfc6db41e7802a3e3a0e5caab0f0a29d20ddc77f06f5054e0a98b92835b07ac3c2839e831300441fd4179a1163cfc102909282db05b47c1835d1f2105b600a82df22fd056e3c2836a826b0ccc0dd813480ef0e241c38076827f1a7409f83d301c504fe37081510b3904660638dba820f426c10c909881ef06b40a885170a2a139c37081cb016d021630f808481bb3dc4075914c817b1cb48d382b108a502a679382df1fb5026600a82df1fa9025623b92090799002e00580fe80e308ac11280bc80af06242254055832e1d9c2fb40058bc602a402b80050ebe015479d80ff09b202d47b84055802a11d404a801509c600442f1875f0e3e038c23a84770c6e183440380fe800b015c23b80a900aa00bc1fb847108ea001400a807101321c8407184530c6e118c453409988ea005404a407188ea11dc0388095a54a44fc32e913c80e3135c0d8871f0e42038c31b8701227e44f48a191410c221d5c2da8098800b159c00280711eca20c438080878636038a002cf6d1e62378c6ef85670ca210b400282991eaa09c414781e70e420372002c7af000a4922038cf6b1eda18442da84d70362021c79a815b012a3dbc25a8071000a3dc43ab80998bb21862038cf6d00e23cc204ac5bf0e420b9c30486b90cee139a043cf6d1e623dac6ee8de1096e00ec79d87af00e30a647aa8271196a08dc3908fb101ba32da01dc4b7007616d40d8805b01f2098c42d885923ae1f24323808707ba474408c8093012a4a8c09f8443058a0b3c36283b30f9d015e02b85c100e2138c00883e700ff0c4c071407180ae038c0ec856120021c0202bc05705e20a6c7b240579ece005489c40558df6178c952923102d2015400a870d228101563868f6e805f007c7a280070df600bc16f801521924a94862402f800e0d6401790c9000e09f400f8f45082a431402a90cf0f3612d4421921104d901560179013219100be00385f3020d001e00f8f45000e432416f83db00aa001e03f90c3003e3d14003908500ae05e486888b705fe05b412c84150832216443090c5000621c404387ad005e13bc2ac8141247242dc82a80f701da03ac0388fad201e011404c416d803e05b47a2417980fe430c00f8f4502f2082485b81fb002a43144b592a483f7007c7a28415218a0ee42024179800e42140bc801f1e8a015c20a8419218a00bc1dc8085219e1ea42df871b24220ff40fd4179803e02d203fc01f1e8a01fc16f90c902db005495490c480ff007c7a2807f0bc6105486283b9219e1c8412b407f82ca41548648047218a104c02ac9970005001e00f8f450402431400a817921921064001802f000e3eb421f80ed00aa085491c4055803e3d1402a900f02f2432402c90b700de117c8f290d100fe433410090c5002a106400180071f5a03b421f80c10ac61ca490687571521001e00f8f450402431400a817921921064001802f048605b412a885b23ae1f243cd83a90746433c2d990cb0922178c037801f1e8a00bc00a83011cf248e4003805500b2403c85b82330782332c22f905502a20c741468cf900f20e0415f800b0e8e096c1d24243803e3d1410090c5002a1ea4908816d04a908563d3883304fd08060bc92a9219105e600f85f302f243140f88243042a3fdc43e9235003e3d14100805508ee403a10ac01f1e8a17cc0308215062e430a121c5f3003e)) (q (ReplayFast.packedGroup 6 0x1bf43918a9680a300cc049920f08ee11d43c683e502a21b74052805080ef017423b847508e20b3c0088037006645fc81d85e30c1601dc055807d01ce3f5c146806d018614c400c81a70b0a29f42d440aba15a00dc8bf85e30c1602ac03c84d9016a003a055c291051a0f24047c57504ed01de019807680bb004402e82f122f5017600880370066023c05583cd0e020172055c15100bb0bc48c34051a1de410c8c69123231e420402e91ab00a1023e28c803a802300dc0198f831f2237d42e0807f07c60f9c162801109c60b9c0478a24806f00cc16f8f831bea08647c580371f320a64049c1b7059e11c4240403784323e2c6fa85f3006600dc007847306923d0414c920f1e9e11c4006878d07ca1b748ec811b1e7100de10c8f8b0ce60a6438782191f1637d42f98033241e3d3c04984b1058a0c0c36e80371e720296167847123b1024e9078f4f0e1e387479c84b906be00da047c471051d01de14681fa80cb18846ac405f84fa476a01dc2cf051d00c612c913b002a3da2001c003004f010c8cb400d851a2052001c15d02d2058c0d484d700ca0fb400484fb011e4824013803d000600347e490752146434c88380f90362017c01d830522ce074403b90310126191c3da87ff0062458c23a8091026a065c8ae403181260174138820701aa457c074803122b901de03283ed011e00f4001800d02d2074423b823b22b900ee02f84fb21a606c407c8065011e00f47e4802725461f4c3eb86471006024c8188e93090609a403b9162801b000c03283ed011e00f40138009241213ec0b1815d00da06a426b800d007642ec8438faf0366017c07c82fb02821f4c3eb86471006024c8088e93090609a487080778bb607ca01dc1a900da058c0ae82cb07da002427d920900ca023c01e8003001a009c0b484d7059200ec1608077064212e40898acd17c228845f8810f05e6102405282fb05fa3ea485780ab015a17b433a8bcb0ad23052052c1b1211e3edc09c80a501561a443f981728227084410191110b16445a01dc2cb09f64824032808f007a0034148803b0422080c1b5911080770b2401d8bdb049216a201dc065011e009c37d82c9036201cc01d8a1902262d4c563834b0492043c413882b18021fd406588b302e500ee2d482490eea2f92006d04f20ae41847d1820305f62b1450b80ad03a22faa001c06507da023c01e8009241213ec0ae816902c601b41ae81f907ba000c1468471001a393c728905320ca416c2c1820305f61c5c20f400d87da01b40b1815d09f600249048065011e00f40fc83dd000611c4146835d059605a426b84b700ee1cac01d81d1001900ee1bf8e850b05003626b84b7001201dc37d826310b61fd40b4872d0e5611c4146815d02c601b40d4803b0c3a0fd42e280210b0600340da4077867e01dc1a2833b1a5501de5f6833d183900ee25b812902e20b2425b835d00ca023c01e920909f611dc03b82030baa424c74f803b203901de039823318222f6c5fc8ac90d0a01dc129400386ba0a6c00482cb012211a400181cd20f90f761f6816906d5073614d84b705920f747dc81cd22350f76101823318222fb456480ad05f63eaa0fcc3ed02d207e41b5c5e3068f182c17ac3d90c0d07e61f6835d053600249048163059605740b4916922163b5476b9079214e0a3423884b70b061cac8b88703060a34aa0cbc0e9018104fe0cb813e81030d1c41387f5010205cc83441e58eea36aa0cbc77f0ece35620c1c53b030612f208cc2e705960c5c0ab812d06624922079c16303e1024617380f703ca0464079809107da065c169860b047607c48a385a31abd079608c80f30122065c0fc80c107da0b4c0f2860b228e07c42d18a9683f30b9c1d28091032e0464079806d0cf20fb416982f5228e0dac0f88073228e0f7474680ad03f10f763bf8b4a860f1dfc0e541af860e2e420cbc2c5094e0fb443f409182320b9c03f81d9074a024208cc1a905ce0e94148815300da0a4417383a507be065c5a78d7707ba187408c807f1b5904667468491015a1f8442481d907da0464225419787be0f7417383a501e601b4147851904da1dd46ab8197092212340648835035e48621efc7670efe0b9c1d2828f04da14640ec83dd052218740368b211ac617dc6ac847d0922337c296817701921f5441a43dd85220b9c1d283c887a72f8c5f2876b17ad0b2e25383d281e70b9c07980f784da0a3a079c15f02ca05a4079833305961c7c0f883ed05a503ce17383a502d20b9c1f6860b01ee07c416982c501e50f662df81430e4d0cfe6af8bf91ab60cfc0048d0c84af2fe41718bfa81c7095c07143d5a3ba038a05ec0bd01c50f4e74180e2879f18ec07140238046038a16ac2d501c50f3621680e285970b2c071427784ee038a0eac1d501c50f0641280e2877317f40714017802e038a044c08901c50e962d280e2825f04bc07141a7834e038a1d1c3cf01c50e7e24f80e2872b16b407143878b2e038a1c0c3d901c50dee44680e286cf3ec407141d983b2038a1acc47f01c50cce2b780e2863b1adc071431b8a4a038a18bc45301c5076e0ed80e2862b226c0714313a322038a015c02b01c50c0682080e285d747dc07142e78ac2038a167c56301c50b162a180e2857f159407141a98352038a14cc49b01c50a3e2bd80e2851b15e4071427f8a92038a13ec54701c5) (ReplayFast.packedGroup 6 0x4824001829105ce01741d28043043e16a2006c07f06a6001419480a50162483c00681b70992057c199400d8652482400182910e4616a43c3804f001902c6194807f014a11c49048003052200d42d480270792013c03e83cd051a160c39180d90d76003c2e680b1018e0d02052c3f50006069c1dc82ab03aa025401b400580fe1c840288367004e05a4007823b059e0d44036871f0bc64aa430385c301ae138c22c8019000a1d843ae8283068611d40528454800b48241e485a900fa00142e382ab055211d41a182251cd5035e954807f0e4201441b3802702d2003c1488317079216a403e80b1018e3e1425c81651e6d02c606586210eea358204dc77f06a901d603a80e6811717941a3408580fe0542040c27d007501ee08f8b1c80df1bec03740758f0a1db46014071861a06ba037c7790395016e154800680b30aa41e28032809f083c106837f040a3a82026c04d021e13641ae82df1f0d012616783c08083010466e404799ba0ab4151404196f201b41518291055a0dec67f8ccf04da0664940807a805b3c541304027805a04fc00e82bf05220f0407f802705c6030404491ef00730aa408980070026120c111402d80da007409f802d0efe00e401ec1a9170d00e61ed80c100da007409f802d0efe0a4407f855d090e47bc64a821d00fa2fda016c29101fe0ab46ab8b371a4e0e240d48ba303321f9c41b81d7182d009e6a7877f1b3100760ad83091aad004e37d85f3000e01fc00f8013004e01b40f8803d008600bc03085af005a010400e80388083030496589ef0f4a48d43fa887d0081010e185804f0512173c9058353217a0e64180812d063a12cc25591a900de05aa020c5af005a360426285d7046202c40618fb4807b001c2f9802703e2004c90482cf00ea0ab41d2802f042616a201cd0fb01d603b480a818f1f69004e00f80070be6004c2f984131ce5009e1ed801f800e037c23a82df0cc23db200ec5d700b202146c0401387b607c2003c043004e001c046803d03a208ea003c043090e00e40cd800702d200e40b180470072010c24383ef011605ec001816902c601fc009801d09a2007c90480d70e5a1bcc0ed811a803f007402184870072007c8f383190b9208b432b826a803f05740b4816305721aac13d874d0e5a012200ec00302ba05a48db85cd05ba0ba4020898b01ae19d4166836f08ae092400e857d0b5100760018043090e00e437c82f70225004e03f80390086121c1f78003003a004c00f86750df2076c08991f90239007e017806d02d2058c03982f3022e016c5eb8bd907862b0a009c01300fe007401782cf02ba010c243806d02d200e40b182f9057201c44968103018610cc04d8485046208a412f80db022e007c092808081b717140f7407182d2058c0ae80130572439c17c807f003a00bc01c8043090e0fbc1678003100a01c400f80db055a0e942d440db8086121c44381db06b2190a009c07f003a010c243817b02ba058c90491e706460c7c00980db077e0b54084407182d200e40928898802700bc021806d02d200e40b1892d10ce030c038846100261f640d183d30592045c8fc8478803b00bc01c83ef01160574036816902c61e5c06b920923ce0be41b283bd0656179c1ba82bb003a07d406d80c30462097c367808123f2045a06bc15d00da05a403980d70b022f9c50b8ac507862faa021c1690072058c074813507b6010a074c4170087010c14c800301fe00e4919815d229a1364083404382d200e40b1800301a204d402183e70b220cba068c2cf000600e423a92330f1a05740b480d70b021e5c395875d01d100e60018894800f07c40b4817b011602340b181350072419c836871904160844003905f0be20c642e48478807307c40b481630072011e8978715008d00e60f881690116058c09a808d02f604dc89d8039096e1c5c0688255087a10fc42d914f1f82475c09583a90b7600ba09bc2350416084487c90c50be20c642e48669227904d689c9145225a08d48354047a25644bc023906682371bd41f985950cfa154c0f041139c521994336915080df01bc0d481548037161400d925c821f05e426c8f95224a081487840f994ae04ec50140e99a7a1dd468840e786fa2ffa06bc169065903563108b4a819736ec3bf8d62816b0b3c29840ab8e0a27d2052c2a101ad023e1cb816f0a7a1f0445582d9030e10ec3a1404d809a0b7c0bc4077864a031c349405d800607c202dc19114ae286419b8a4480a316f415e860706260282026cf3d06ba3cfa01bc2a7006100d601a82df002a3b8201acdef06ba379a019c2ab02b20aa2008c04d0561003e00883d102da178c019805d08e211d43058077014a023c1e4805d0bc611c423a860b00ee023c2f1805d0c1601dc0d4806d00a200cc2388475014a11dc7998df503f63d0402d819d00220f4401b815301a6003c3c684e301fe3d7c00c8137027606cc2ed8f2b03e600d40658802801f0144019805d08e211d42f1860b00ee02946fa81fb1e820b3c298819d00220fdc25385830012003c3ab86070b7e48147cc8f5f096a0c1469740a5859e29f47198143048d01de146805d8022014414d8f8a80a30054008403784da0a647fc401180fe00dc0088f011dce17041724011802200dc019805d08e211dc03b809300a20f340ca8e1d0e0200347ef90812086463c00780e70972))) (q (q (ReplayFast.packedGroup 6 0x100400540ed89e2002a075c5ef001503a6269800a81cf068400540df843a002a06dc2cf04a10366296800a81af12b400540d39d1a002a067c2cf048d032e217800a81830b3c0e940bb8176002a059c217001502c671a800a815b0a9400540a381a6002a050c0ad001501e6248800a80df0b3c242406981ea002a032c6250aad01860328d7680a3002c64e805101a60edc3fe4051801603c464e40178516002e036806100161d541e383c90492291403f80c113ea005c03c805100d228a41178a1880d301840058755078e0f240e482e314d901460058755079e0f2200bc06113ea002c3aa83c707920924522827d077229b414087e1109208dc167806100161d541e383c9077229b41d2848700fe030406383f5034e28a402e82968017002c0308a7700c229cc03f80c100a204548f78a6d14721d8c522806d0352005c4fa8a0300f203bc1708a290056295a028c06100de29ca005c06114ee0a44034800b00a101a618780a080a301844fa807f018229d4310806914da014423e8a4480a301844fa8a75072e02840d48a0306a6028c1b68e5900a21a6c53e405186a60284051836d1cb20a4403c8061055a295c03f80c102c238cc1a788a916761a04396808900a1028e341922e80d301848f78a3914ea27d41488079055a01a4522807f06b21332034c06114ae0ec41cb872f00fe03040d48a0301f2028c2ae80fb10da1fa43f582211156208c0348b3a8143018451480a113ea018403f80c101de47bc51c40a18522002a030c0b30162092403081a9014204a4525877515360ab4148825b14b9028605880b3028a01fc0e480a1077210841b186a306b20004031802f115e12a41ec80bd837a2f4c37c40b3878e01b43c281a9141a02c40308a970ec6294403f80c113fa05248f7861d147e1d6c11581bf005601e41228a6280c302c413e82370f0a01840588775155a076c01b80b280c302c413e823700c202ce171807880c30b3c058806d035209f411b8249074a1dd403f80c1006e03340308a551402299c37f83350d0217d41898a36816306a403680b101661dfc50740b380fe030429f85770efe0f2418382ad0522299403c81990fd21f9c3e08837030a1ecc0858a35048a0a741e5812f144620a452040b18efe27fa04ec2a9013901a60b7806881570b1405e40538712014a052c2c5024d006e26e801a813f0eec289409b882a054204bc27d06ed025633b820081270b142654069822201a2042c6330355018e13e810c80c301841dd83ad14ed018650183af142101760e780ab0181016617582ad160a1cfc148854100b22bd41c884910c4214f4397819901f61fa43f688ab0f3e0b1c29c8681162e47bc1ac8ae9005e00042f987270cde1afc0a3405980b20bac02e8ae909221cfc1a98291055a15042ae821d059e01cc56382a900c601f41ed85f880bb01641a982830ca604ba014c55f0eaa007c3f287f1015a0a9410b853f1d1a12b414a839b0706042c2808c9f19ba0acc04b834d0051016639f877900f5014e1c2838b04922aca027c0130e5500f63ba87850f4100160138081009e342c01e80ff03522e1c2ae80c117ee121c1ed807d043a001464a404f809e356401e80ff03522e1c5fb80270d8e027c139823e809f00f407f81a9170e15745fb84870182013c1e28c9507b601f410e404f804e03045fb827d00da0e8c16b8c4f0186073c155829306f2334a01ec06d004e2c540278d59002e0a4434e8d4f1aaa342c0598cd3073a033c1ea869f070e0bbc01e404f87b62fdc0368027162a0024685804f04920ee40008cd30006353c18882af066e062a01bc2cf04fa1cdc1ca8017052247bc0dc860b00060e0401b921701c5013e3b68d54807b187458a8c95189e030410d81cf072608f440891a103ba00f2026c0ef23de325a019c7c31a7d004616783db046e0e940c6863f1fb9001e8f782a700da030c0038f211c060afc39c83db00660b7c7de8fc10022024c38083150109010e2438b0f191e2e043028a628067030c153800700630054790402f80021cb2016c0010e0206dc3964013802605a4000802d079e0f2403f8491004d00b61a8920906a607c41858001043e0f3c2d4401382d2000415f83c103e20e7c90581db004e0ab4904802d1846004c8a2402d892247bc0e182a900c100365b7877f16cd001623b878d077a11d401982428003003407f816906a2002c021878d000a0a6423a80010186219c00c83fb0b2217b41338a7d00620aa4127846d049639f40aa804d00be16a2000c04308ea0a6400680ff02d20d4c1a8800b08ee1e34002800100620aac02c802d005e0b8c012402f801a010c23b84750f1a00141a8816906a60004018803306e6002c07f8299055601640168363006a11c4167827d034e0c4c8ed85ed0d020414126804d04ae064c3ba8be518421bfc568402d839205a42d48027079201f40b2815f09a21c7413a80ad003f026c1fc400188ea11c414c82cf08ee1e3418583e5003e00bc1b883690f0e00cc210802d06720002017c2c50a62043439c804f0b51007e14c83e5061611d423b878d097e130400f8095055600cc189834300a611ec0c4401f855200bc00f8670805f0aa4030802f003e285483682d122a5010e16780f7000a05a40f8800d00920f92012c0cb0eea0092006c2e7000a01fc021800d02be0902021c23b0652) (ReplayFast.packedGroup 6 0x46005807f047601b400880af003200b406180130036002c155401b81a200c47de401980fe01b40618015a3de001c1538fbe802301fc0368011004e06a412480810eea005414882ad000e03fc07780ed048a07fa00ac06d174a366c67a8b3903be3062008c07f003608dc13f805d07b60204013863f0a66006407f81a9004a007c0a9839b0fb61f9c45a80b1002a193c0088e451ba604cc01080c906a20ef418d85a10c8a14dc6e5809e802301fc11b827f00ba0f6c040804b00f2004200ac0151941009601c801b803203fc03f806d000a0b8c6288b17009a009200cc29107da009403f802d00da0064061805d04fa1cdc04080030035009662881211ac5006e23880cd00fe00140368001018e38247e492170b0602d40b58fa90e4e3f64251810b05fe1a040c18b04803301b402e80c3000a18fc01280c700ca3f5a009c0811fa6031c012400d800201fc05280aa801706a4019807f00160f6c11b8359010209fc28c851b0a3a14cc013801307e2006404485ff02a6007c02a80250b52006c1f680ff0052021420e800c805302040b2815f06a21c8401080792156414425d90b2804303fc09d84f50ece3452006c4a50aba05c4040807f0e4e1a040068731004204cc0b5810b244a02cc0c187db0fce20bc6e984370c5e136403780dc804312942ae80811c8a1fa43f587c1011e1e74140804109b61f443638d1280370f6c04083590112009411b827f003e17fc1f8807f004e1afc38f8085083a006c1f6813301fe157425284db10a6215c3e087f106ae02b200dc71f07b608dc28c82d507da03fc0b5810b003608e4059401b821602cc3ed88b50fce1c6c35f860101120f6c040801b0182032412e8dd31aee07a466f401b8c8a07b404f81231a290066009807f07b60204013823704fe0b541ac83ed03e203cc02780ff02d202340ae83ef00361afc3968153003e015401288750d02016c2ae800d094a2274070831b0c8a027c45c88bb011e00a2009c3db01020d6403f920b082a013c009815f02ba0164396816700360f842d4400b8066002a00ac767193d00366bb80610299002e00580010e560f64950400b8016000c919400b800201fc005802d0afe142c1a4816a801701b403f85ed034e009c005801f00aa003426e801500320b14012828d00ed006603f8027007611c404e8025018e382470580b4802b003426e800b0bda069c1a4806d000201fc4338015007611c404e816b064e01140be8131016a05dc010401580fe0d2407c84dd02a6009c11d80010a32146c1628053004a0f6438d80c702d60a3491e883503ce024481c81ed001e028c3a08c9e801b01b42f681a70016007c03f8055004e0d2400080ff07f600640b5810b01661f843df884900fe17b40d38027047600041718025058a01242bf847508e2003400a8068801b382422580cf0c3a3732005c07f0bda069c013834900da1afc11d80010e720a4415691ef003603fc16280490afe11d42388161037a13340b580b9016a38cc1d3810b0946025430e802f0be600342ae800b0202067a006c00d156a2e445bd810316e205bc059872f072e0abc02b80d90fb604f4444826f0cdd002e14880ff055a13d409d800b002e3212019c1a900da011c207803300d6000417a872a80d70f6c044804e8067011c18780330037103c148873900fe006c01c8001005a0fec919806b00a60f640de816106e2119c218828d0169014e0f88035051a0ada01cc3db011247bc01c401b8a2e08dc00d403385221ce403f82c506b20124000808300661cac017923308e20d240b58035021100ce03f835901061334000829101fe0ab43aa83d901161c9c0498161094638cc30e84d102160d6400087270d7e01fc11d80270066014c1c680a101a603c43f08849002a112a019c55d00661fa43f587c10f3a034c26d813b0efe2c42019c0b103321dfc019408b8d320cc417b8a7c81070004156829101060ac421187df114d020e00082ad05221cac017857f0992156c3ef83e6808f01fc02381c906b206ec013801f000208ec1d6853f0142034c3ed87e10fce212404183d1089214340cf813307560f9c453817481070eb41ac80010392020c04e80ff0332041c086810f02c6022c26888a10659043e1ac8001039202740868311000222843c6832c821b0d640008049058a1cac01786df0afe11c43c683fb246600840e2814f0213025405a409d86b2000403f80030156046401a80a4810704cc0ab8881059603fa023c0470106069c2f180010585020e023807f004e007c01280d307121f0441c82e301fe033408381d70b51011e03f83db010206ec013801f004a034c3ed87e7008e043408483db010205dc1a98399075a08dc28e807f11b20664064810706360acc1f883ef24b6020c10a809d05b60c04042c5a9055207f402d8084821b08dc28e851b07b602043e883ed020e066407f404780fe0f6c040802701a61f6c3f381bb004a0fb407f8199020e16a40ef877f008d04261f680fe820f1dd4104403784fa076c11b803680df0a14143806e802700ec136804900260eac3de872c80b31394395400b80b2002a014c029001500e601c800a820b0f0c0054103876a002a03bc0770015038e16780e281f720b400540dd81ba002a07cc2cf048103de0fb800a80fb01f400540af815e002a07ac253001503c60c0800a81df)) (q (ReplayFast.packedGroup 5 0x6e3bc8002803300048f780b680270f3c005800d8006025c31683a105da0c8407f80c507ea0392005c7850007000c07f800d07b6000400c807d17fe004c006800b07b606a417181288027003414c800b07b6000400982e31b2d004e00d800d07b6034c3ed87e701620b8c0058001002647bc65a401b801a01b400583db00020b8c59e401980da00040d4801b00322afc2ae801c8037002c00683db0002006a00cc00d03520f6c00f855d003247bc1718012803f003414c8001020a2e8200ec00d00da121c0008b1d03c6037c1eb401b85c6357a00cc00d0532121c00080df193a0414657400d81020032009c00b0002071a006c00300021504036807b016e01fc8f78027035201c400987db0fce02c400640138142002c00081eb00ce02ec6b9400387da0004305800300da004c146807f002611d423b8019006a006c061801d00020d84238858314fa02da00ec3f50039006e009847508ee006401a83f500fe08ec26b80010036009c59a827d0e6e485c071858918ce007c1c9809901e20ad4794401b802611d423b8019006a006c04c8f290cc23cb200fc0991e49006e1fa807f00021624050801b003b09f439b921701c5006e000807a8033002c0ca829f01ed004e03f823b0016000401d827d04fe009c00181f105a6488c00780a901420352005c00b03b211d41ac800b03b20004253860b00fe0d8400984d7058a11c41fb83cd014e05f41b480b9017e000c05b802300be036c30e8589007e0b7c707401388e20f340be8bc301fa0b2a005c07f001500461c980f48017000400591ef016e1d8c1ac8013002201b40f140118002002c1ac91ef016e1d8c009803d0476004405080d3233601a2009ccdb1aaa01b458e838f01ea004603e8074801703fc1ac823b000201b40d48011003a01ec03880a1001635cc3108050801703ec051800a802300041ac823b0352004403682c500761d8c0a4861d002600645b68ba116ee2afc3ad80d316ca1f0401588390382010a00cc00100261d24008806d0aba00646578cf1014609140738d250056162200cc0010026004403680190b1202840158b01048a2c3a00cc55d0002004c3a4801100da001c073802b0146010c1228c82802701b45c7800501d60142008c06d035a15740088b1d193a035c002401183c6089c05180fb03c9003664e800b8efe3312000c00b0022004c1ac800100fe00341dc80ab07ea03a431f814b0c9e0a9a009c07f06b2000400980270da21084457806307b217841b1867b0179004e03f806d01860d6402480af0556006c0688f2105be026c7e04011801601fc036801107b6020401382ab015e020431f80c304c9) (q (ReplayFast.packedGroup 3 0x40c002827d03b608dc0068006800b000c00081ac8007000c0368005001209f411b87850eda2c8401b82ed01fd00260018001023e113a002c005001201fc007800b047605fc061805d0029003e00580030eda00040bf805d0476030c6ac8c5b0872189400887e100e62124007844b0aa20f4404c4009800a0f3c0bf800900fe030a004c3db0026021c01380030142006c004878518b1004e03f863e801301e43134005800a01fc009800b0012009c00d8c9f01ae15740d2400980260062002c00300fe004c00582ed0a82002400c8005014214fc00d8d13193e0ecc051801701961ee43dd865d10261f0413c835b030d) (ReplayFast.packedGroup 0 0x6a4000800300e2000c005806d00fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31926 : (runProg 6 (evenMask 217) (s31926,get4 s31926 0) p31926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h44 h56 h64 h72 h76 h80 h84 h96 h99 h103 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s31926 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,Z7058,(R u1 Z3 1)⟩,⟨Z988,(R Z4767 u72 72),Z988,Z988⟩,⟨Z1830,(R (R Z5371 u84 84) u96 96),Z1830,Z1830⟩,⟨Z2668,Z6046,Z2668,Z2668⟩⟩,⟨⟨(R Z163 u12 12),Z3811,Z7278,(R Z163 u12 12)⟩,⟨Z1178,(R Z4865 u72 72),Z1178,Z1178⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5516,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2946,Z6370,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z441 65),Z4142,(R Z7574 u24 24),(R u65 Z441 65)⟩,⟨Z1374,Z5124,Z1374,Z1374⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5644,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u64 Z3057 64),Z6656,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4462,Z7760,(R Z692 u16 16)⟩,⟨(R u93 Z1499 93),Z5255,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2493 49),Z5771,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 Z3280 64),Z6842,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,Z7103,(R u65 Z29 65)⟩,⟨(R u29 Z1056 29),(R (R Z4796 u72 72) u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1857,(R Z5402 u84 84),Z1857,Z1857⟩,⟨(R u56 Z2748 56),Z6114,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z244,Z3857,(R Z7341 u24 24),Z244⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z4892 u72 72),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5541 u96 96),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2983,Z6428,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z489 76),(R Z4210 u96 96),Z7610,(R u76 Z489 76)⟩,⟨Z1403,(R Z5147 u96 96),Z1403,Z1403⟩,⟨(R u109 Z2319 109),Z5674,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3093,(R Z6719 u24 24),Z3093,Z3093⟩⟩,⟨⟨(R Z748 u16 16),(R Z4515 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1535 93),Z5282,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),Z5806,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,(R Z6905 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,Z7150,(R u65 Z64 65)⟩,⟨Z1122,(R Z4824 u72 72),Z1122,Z1122⟩,⟨Z1940,Z5434,Z1940,Z1940⟩,⟨Z2785,Z6178,Z2785,Z2785⟩⟩,⟨⟨(R Z296 u72 72),(R Z3979 u72 72),Z7496,(R Z296 u72 72)⟩,⟨Z1309,Z5071,Z1309,Z1309⟩,⟨Z2171,Z5579,Z2171,Z2171⟩,⟨Z3006,(R Z6472 u24 24),Z3006,Z3006⟩⟩,⟨⟨(R Z536 u12 12),(R Z4274 u84 84),(R Z7649 u24 24),(R Z536 u12 12)⟩,⟨Z1424,Z5181,Z1424,Z1424⟩,⟨(R u45 Z2339 45),(R Z5708 u96 96),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3169 64),Z6774,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z883,Z4583,Z883,Z883⟩,⟨(R u93 Z1592 93),Z5312,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2551 113),Z5862,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3397,(R Z6976 u24 24),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3732,Z7217,(R u65 Z115 65)⟩,⟨Z1144,(R Z4844 u72 72),Z1144,Z1144⟩,⟨Z1968,Z5474,Z1968,Z1968⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6246 u24 24),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4030 u72 72),Z7527,(R u103 Z345 103)⟩,⟨Z1344,Z5099,Z1344,Z1344⟩,⟨(R u99 Z2232 99),Z5608,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3035,Z6546,Z3035,Z3035⟩⟩,⟨⟨(R u76 Z599 76),Z4362,Z7692,(R u76 Z599 76)⟩,⟨(R u29 Z1483 29),Z5215,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2409 109),(R Z5736 u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3260 u128 128),Z6815,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z933 u84 84),Z4702,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1753,(R Z5349 u84 84),Z1753,Z1753⟩,⟨(R u113 Z2603 113),(R Z5983 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3455,Z7023,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3527,Z7065,(R u1 Z10 1)⟩,⟨Z997,(R Z4777 u72 72),Z997,Z997⟩,⟨Z1834,(R Z5377 u84 84),Z1834,Z1834⟩,⟨(R Z2678 u84 84),Z6062,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z167 u12 12),Z3827,Z7312,(R Z167 u12 12)⟩,⟨Z1182,(R Z4870 u72 72),Z1182,Z1182⟩,⟨(R u56 Z2042 56),Z5523,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2964,Z6382,Z2964,Z2964⟩⟩,⟨⟨Z455,Z4154,Z7580,Z455⟩,⟨Z1382,Z5129,Z1382,Z1382⟩,⟨(R u45 Z2299 45),(R Z5653 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3061,Z6666,Z3061,Z3061⟩⟩,⟨⟨Z696,Z4474,Z7805,Z696⟩,⟨(R u29 Z1503 29),(R Z5261 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2497 49),Z5780,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z6857,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,(R Z7110 u24 24),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),(R (R Z4802 u72 72) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R Z5407 u84 84),Z1871,Z1871⟩,⟨Z2759,(R Z6124 u24 24),Z2759,Z2759⟩⟩,⟨⟨Z257,Z3873,Z7350,Z257⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R Z4897 u72 72),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u109 Z2115 109),Z5549,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2987,Z6436,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z499 76),Z4219,Z7625,(R u76 Z499 76)⟩,⟨Z1408,Z5154,Z1408,Z1408⟩,⟨(R u109 Z2323 109),Z5688,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3102 u108 108),Z6725,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4527 u96 96),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1554 29),Z5293,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),Z5814,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3355,Z6922,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,Z7163,(R u65 Z68 65)⟩,⟨Z1132,(R Z4829 u72 72),Z1132,Z1132⟩,⟨Z1946,Z5449,Z1946,Z1946⟩,⟨(R Z2813 u39 39),Z6190,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z300,(R Z3990 u72 72),(R Z7506 u24 24),Z300⟩,⟨Z1321,(R Z5081 u84 84),Z1321,Z1321⟩,⟨Z2182,Z5588,Z2182,Z2182⟩,⟨Z3020,(R Z6480 u24 24),Z3020,Z3020⟩⟩,⟨⟨(R u76 Z543 76),(R Z4302 u84 84),(R Z7663 u24 24),(R u76 Z543 76)⟩,⟨(R Z1438 u12 12),Z5186,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2359 109),(R Z5714 u96 96),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3204,Z6796,Z3204,Z3204⟩⟩,⟨⟨Z901,Z4599,Z901,Z901⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5322 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2555 113),Z5872,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3413,Z6982,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R Z7228 u24 24),(R u65 Z126 65)⟩,⟨Z1148,(R (R Z4849 u72 72) u96 96),Z1148,Z1148⟩,⟨Z1973,Z5480,Z1973,Z1973⟩,⟨(R u56 Z2852 56),Z6272,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z357,(R Z4042 u72 72),Z7542,Z357⟩,⟨Z1351,(R Z5104 u96 96),Z1351,Z1351⟩,⟨(R u44 Z2243 44),Z5615,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3042,Z6554,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4394,Z7706,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1487 93),Z5225,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),(R Z5741 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3267 64),(R Z6823 u24 24),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z953,Z4730,Z953,Z953⟩,⟨(R Z1762 u97 97),(R Z5353 u84 84),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z5992,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3462,Z7039,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3533,Z7085,(R u65 Z19 65)⟩,⟨Z1004,(R Z4783 u72 72),Z1004,Z1004⟩,⟨(R u44 Z1838 44),(R Z5383 u84 84),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2682 49),Z6082,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z194,Z3847,Z7324,Z194⟩,⟨Z1191,(R Z4875 u72 72),Z1191,Z1191⟩,⟨(R u56 Z2046 56),Z5530,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2969,(R Z6404 u24 24),Z2969,Z2969⟩⟩,⟨⟨Z476,Z4179,Z7591,Z476⟩,⟨Z1390,Z5136,Z1390,Z1390⟩,⟨(R u45 Z2307 45),(R Z5660 u96 96),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3067,Z6678,Z3067,Z3067⟩⟩,⟨⟨Z714,Z4486,Z7835,Z714⟩,⟨(R u29 Z1507 29),(R Z5266 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z5787,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,Z6869,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,Z7118,(R u1 Z40 1)⟩,⟨Z1095,(R Z4808 u72 72),Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5415 u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2777,Z6138,Z2777,Z2777⟩⟩,⟨⟨Z267,Z3878,Z7372,Z267⟩,⟨(R u29 Z1260 29),Z5058,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2136,Z5557,Z2136,Z2136⟩,⟨Z2991,(R Z6451 u24 24),Z2991,Z2991⟩⟩,⟨⟨Z510,Z4242,(R Z7638 u24 24),Z510⟩,⟨Z1412,Z5159,Z1412,Z1412⟩,⟨(R u109 Z2328 109),Z5695,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6736 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4534 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),Z5300,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),Z5844,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3373,Z6951,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3715,Z7180,Z87⟩,⟨Z1136,(R Z4835 u72 72),Z1136,Z1136⟩,⟨Z1951,(R Z5457 u96 96),Z1951,Z1951⟩,⟨(R u103 Z2830 103),Z6212,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z306,(R Z4002 u72 72),(R Z7510 u24 24),Z306⟩,⟨Z1327,(R Z5087 u84 84),Z1327,Z1327⟩,⟨(R Z2186 u108 108),(R Z5598 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3024,Z6502,Z3024,Z3024⟩⟩,⟨⟨(R u76 Z548 76),Z4322,(R Z7674 u24 24),(R u76 Z548 76)⟩,⟨(R u76 Z1449 76),(R Z5196 u84 84),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2363 109),(R Z5719 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3208 u128 128),Z6802,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z907,Z4615,Z907,Z907⟩,⟨Z1712,(R Z5330 u84 84),Z1712,Z1712⟩,⟨Z2575,Z5962,Z2575,Z2575⟩,⟨Z3422,Z6989,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3765,(R Z7234 u24 24),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1167,(R (R Z4854 u72 72) u96 96),Z1167,Z1167⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5500,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2893,Z6286,Z2893,Z2893⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4122,Z7555,(R (R Z377 u16 16) u24 24)⟩,⟨Z1356,Z5112,Z1356,Z1356⟩,⟨(R u44 Z2248 44),Z5622,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3046,Z6606,Z3046,Z3046⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4422,Z7721,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5236 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2424 109),(R Z5746 u96 96),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3271 64),(R Z6827 u24 24),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z960,(R Z4755 u72 72),Z960,Z960⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5360 u84 84),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6008,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3467,Z7048,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,Z7097,(R u65 Z24 65)⟩,⟨Z1042,(R (R (R Z4788 u72 72) u84 84) u96 96),Z1042,Z1042⟩,⟨(R u99 Z1850 99),(R Z5389 u84 84),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2720 113),Z6102,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3852,(R Z7335 u24 24),(R u65 Z221 65)⟩,⟨Z1197,(R Z4887 u72 72),Z1197,Z1197⟩,⟨(R u103 Z2057 103),(R Z5536 u96 96),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2975,Z6418,Z2975,Z2975⟩⟩,⟨⟨(R Z481 u12 12),Z4187,Z7606,(R Z481 u12 12)⟩,⟨Z1395,(R Z5142 u96 96),Z1395,Z1395⟩,⟨(R u109 Z2315 109),Z5667,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3072 44),Z6690,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z741,Z4506,Z741,Z741⟩,⟨(R u93 Z1531 93),Z5275,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z5800,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3327,Z6875,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,Z7129,(R u1 Z44 1)⟩,⟨(R Z1117 u24 24),(R (R Z4815 u72 72) u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1931,(R Z5420 u96 96),Z1931,Z1931⟩,⟨(R Z2781 u120 120),Z6150,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z292,Z3882,Z7490,Z292⟩,⟨(R u93 Z1292 93),Z5064,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2152 44),Z5574,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2996,(R Z6463 u24 24),Z2996,Z2996⟩⟩,⟨⟨Z529,(R Z4258 u84 84),(R Z7644 u24 24),Z529⟩,⟨Z1417,Z5164,Z1417,Z1417⟩,⟨(R u45 Z2335 45),Z5700,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6759,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4546 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),Z5305,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),Z5851,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3392,Z6963,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3725,Z7207,(R u1 Z91 1)⟩,⟨Z1140,(R Z4839 u72 72),Z1140,Z1140⟩,⟨Z1962,(R Z5462 u96 96),Z1962,Z1962⟩,⟨(R Z2835 u120 120),Z6222,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4011 u72 72),Z7517,(R u103 Z341 103)⟩,⟨Z1335,(R Z5091 u96 96),Z1335,Z1335⟩,⟨(R u44 Z2199 44),(R Z5603 u96 96),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3030,Z6514,Z3030,Z3030⟩⟩,⟨⟨(R u76 Z593 76),Z4342,(R Z7679 u24 24),(R u76 Z593 76)⟩,⟨(R u29 Z1469 29),(R Z5205 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),(R Z5724 u96 96),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3237,Z6808,Z3237,Z3237⟩⟩,⟨⟨Z928,Z4670,Z928,Z928⟩,⟨Z1735,(R Z5343 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2586 49),Z5978,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3430,Z6999,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z151,Z3794,Z7242,Z151⟩,⟨(R Z1172 u24 24),(R Z4859 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2013 103),Z5509,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2928 113),(R Z6354 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4131,(R Z7568 u24 24),(R u1 Z408 1)⟩,⟨Z1360,Z5118,Z1360,Z1360⟩,⟨(R u44 Z2256 44),Z5635,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3051,Z6616,Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4442,Z7742,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z5245,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2476 80),Z5758,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 (R u56 Z3275 56) 64),Z6834,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩,⟨⟨Z982,(R Z4762 u72 72),Z982,Z982⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5366 u84 84) u96 96),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u56 Z2646 56),Z6016,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3495,Z7054,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z7060,(R u1 Z5 1)⟩,⟨Z991,(R (R Z4773 u72 72) u96 96),Z991,Z991⟩,⟨Z1831,(R (R Z5372 u84 84) u96 96),Z1831,Z1831⟩,⟨(R Z2675 u120 120),(R Z6054 u24 24),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z164,Z3822,Z7285,Z164⟩,⟨Z1179,(R Z4866 u72 72),Z1179,Z1179⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5518,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2953,Z6372,Z2953,Z2953⟩⟩,⟨⟨(R u65 Z446 65),Z4143,(R Z7575 u24 24),(R u65 Z446 65)⟩,⟨Z1377,Z5125,Z1377,Z1377⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5645,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6660,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4466,Z7761,(R Z693 u16 16)⟩,⟨Z1500,Z5256,Z1500,Z1500⟩,⟨(R u49 Z2494 49),Z5772,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z6843,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,Z7105,(R u65 Z31 65)⟩,⟨(R u29 Z1057 29),(R (R Z4797 u72 72) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1860,(R Z5403 u84 84),Z1860,Z1860⟩,⟨(R u56 Z2749 56),Z6118,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z247,Z3861,Z7343,Z247⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R Z4893 u72 72),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨Z2083,Z5544,Z2083,Z2083⟩,⟨Z2984,Z6430,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z496 76),(R Z4211 u96 96),Z7618,(R u76 Z496 76)⟩,⟨Z1404,Z5148,Z1404,Z1404⟩,⟨(R u109 Z2320 109),Z5675,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6720,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4518 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1536 93),Z5283,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2519 113),Z5808,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3351,Z6907,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7158,(R u65 Z65 65)⟩,⟨Z1124,(R Z4826 u72 72),Z1124,Z1124⟩,⟨Z1941,Z5437,Z1941,Z1941⟩,⟨(R Z2786 u120 120),Z6182,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z297 u72 72),(R Z3982 u72 72),(R Z7501 u24 24),(R Z297 u72 72)⟩,⟨Z1310,(R Z5075 u84 84),Z1310,Z1310⟩,⟨Z2172,Z5580,Z2172,Z2172⟩,⟨Z3009,(R Z6474 u24 24),Z3009,Z3009⟩⟩,⟨⟨(R Z537 u12 12),(R Z4278 u84 84),(R Z7650 u24 24),(R Z537 u12 12)⟩,⟨Z1426,Z5182,Z1426,Z1426⟩,⟨(R u109 Z2356 109),(R Z5710 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3183,Z6793,Z3183,Z3183⟩⟩,⟨⟨Z894,Z4587,Z894,Z894⟩,⟨(R u93 Z1593 93),(R Z5317 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),Z5866,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3399,(R Z6977 u24 24),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7219,(R u65 Z117 65)⟩,⟨Z1145,(R Z4846 u72 72),Z1145,Z1145⟩,⟨Z1969,Z5475,Z1969,Z1969⟩,⟨(R u56 Z2846 56),Z6250,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4031 u72 72),Z7528,(R u103 Z346 103)⟩,⟨Z1347,Z5100,Z1347,Z1347⟩,⟨(R u99 Z2233 99),Z5610,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3037,Z6548,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4370,Z7693,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1484 93),Z5216,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5737 u96 96),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3261 u128 128),(R Z6818 u24 24),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z934,Z4706,Z934,Z934⟩,⟨(R Z1759 u97 97),(R Z5350 u84 84),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z5984 u24 24),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3456,Z7027,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3528,Z7066,(R u1 Z11 1)⟩,⟨Z998,(R Z4779 u72 72),Z998,Z998⟩,⟨(R u44 Z1835 44),(R Z5379 u84 84),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2679 u84 84) u120 120),Z6064,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u76 Z176 76),Z3829,Z7314,(R u76 Z176 76)⟩,⟨Z1184,(R Z4871 u72 72),Z1184,Z1184⟩,⟨Z2043,Z5526,Z2043,Z2043⟩,⟨Z2965,Z6386,Z2965,Z2965⟩⟩,⟨⟨Z459,Z4155,Z7582,Z459⟩,⟨Z1383,Z5132,Z1383,Z1383⟩,⟨(R u45 Z2300 45),(R Z5654 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u44 Z3062 44),Z6668,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 Z708 80),Z4475,Z7810,(R u80 Z708 80)⟩,⟨(R u29 Z1504 29),(R Z5262 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2499 49),Z5781,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3317,Z6858,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3586,(R Z7112 u24 24),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R Z4803 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1880 45),(R Z5409 u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2768,Z6126,Z2768,Z2768⟩⟩,⟨⟨Z261,Z3874,Z7354,Z261⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R Z4901 u72 72),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u109 Z2116 109),Z5553,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2988,Z6438,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z500 76),Z4226,(R Z7633 u24 24),(R u76 Z500 76)⟩,⟨Z1409,Z5155,Z1409,Z1409⟩,⟨(R u109 Z2324 109),Z5690,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6726,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4530 u96 96),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1555 29),Z5295,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),Z5815,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,Z6924,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,Z7165,(R u65 Z69 65)⟩,⟨Z1133,(R Z4831 u72 72),Z1133,Z1133⟩,⟨Z1947,Z5452,Z1947,Z1947⟩,⟨(R u103 Z2827 103),Z6194,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z302,(R Z3991 u72 72),(R Z7507 u24 24),Z302⟩,⟨Z1322,(R Z5083 u84 84),Z1322,Z1322⟩,⟨(R Z2183 u108 108),Z5591,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3021,(R Z6482 u24 24),Z3021,Z3021⟩⟩,⟨⟨(R u76 Z544 76),(R Z4306 u84 84),(R Z7664 u24 24),(R u76 Z544 76)⟩,⟨(R Z1439 u12 12),Z5190,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2360 109),(R Z5715 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3205 u128 128),Z6798,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z904,Z4610,Z904,Z904⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5324 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),Z5935,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3417,Z6984,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3741,(R Z7230 u24 24),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1160,(R (R Z4850 u72 72) u96 96),Z1160,Z1160⟩,⟨Z1974,Z5488,Z1974,Z1974⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6274,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z360,(R Z4043 u72 72),Z7543,Z360⟩,⟨Z1353,Z5105,Z1353,Z1353⟩,⟨(R u44 Z2244 44),Z5616,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3043,Z6556,Z3043,Z3043⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4402,Z7707,(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1488 93),Z5229,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),(R Z5742 u96 96),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3268 64),(R Z6824 u24 24),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z954,Z4731,Z954,Z954⟩,⟨(R Z1763 u97 97),(R Z5354 u84 84),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2614 113),Z5998,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3463,Z7040,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,Z7087,(R u65 Z20 65)⟩,⟨Z1005,(R (R Z4785 u72 72) u84 84),Z1005,Z1005⟩,⟨(R u99 Z1845 99),(R Z5385 u84 84),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2708 113),Z6084,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3848,Z7326,(R u1 Z195 1)⟩,⟨Z1193,(R Z4883 u72 72),Z1193,Z1193⟩,⟨(R u56 Z2049 56),(R Z5532 u96 96),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2970,Z6406,Z2970,Z2970⟩⟩,⟨⟨Z478,Z4182,Z7592,Z478⟩,⟨Z1391,(R Z5138 u96 96),Z1391,Z1391⟩,⟨(R u45 Z2312 45),(R Z5661 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u44 Z3068 44),Z6680,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z715,Z4490,Z7844,Z715⟩,⟨(R u29 Z1508 29),(R Z5267 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z5788,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3323,Z6870,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,Z7120,(R u1 Z41 1)⟩,⟨Z1101,(R Z4810 u72 72),Z1101,Z1101⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5416 u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2778,Z6140,Z2778,Z2778⟩⟩,⟨⟨Z270,Z3879,Z7374,Z270⟩,⟨(R u93 Z1281 93),Z5060,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2138 44),Z5567,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2993,(R Z6452 u24 24),Z2993,Z2993⟩⟩,⟨⟨Z512,Z4246,(R Z7639 u24 24),Z512⟩,⟨Z1413,Z5160,Z1413,Z1413⟩,⟨Z2329,Z5696,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6743,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4535 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),Z5301,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z5845,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3382,Z6954,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z7182,Z88⟩,⟨Z1137,(R Z4836 u72 72),Z1137,Z1137⟩,⟨Z1953,(R Z5458 u96 96),Z1953,Z1953⟩,⟨Z2831,Z6214,Z2831,Z2831⟩⟩,⟨⟨Z308,(R (R Z4006 u72 72) u96 96),Z7512,Z308⟩,⟨Z1328,Z5088,Z1328,Z1328⟩,⟨Z2187,(R Z5599 u96 96),Z2187,Z2187⟩,⟨Z3026,Z6504,Z3026,Z3026⟩⟩,⟨⟨Z557,(R Z4326 u96 96),(R Z7675 u24 24),Z557⟩,⟨(R u76 Z1455 76),(R (R Z5197 u84 84) u96 96),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2364 109),(R Z5720 u96 96),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3209,Z6803,Z3209,Z3209⟩⟩,⟨⟨Z908,Z4618,Z908,Z908⟩,⟨Z1723,(R Z5335 u84 84),Z1723,Z1723⟩,⟨(R u49 Z2576 49),Z5966,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3424,Z6993,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z3767,(R Z7235 u24 24),Z141⟩,⟨(R Z1169 u24 24),(R (R Z4856 u72 72) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5501,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u49 Z2895 49),Z6350,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4123,Z7558,(R (R Z378 u16 16) u24 24)⟩,⟨Z1357,Z5113,Z1357,Z1357⟩,⟨(R u44 Z2250 44),Z5623,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3048,Z6608,Z3048,Z3048⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4426 u96 96),Z7724,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1492 93),Z5237,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,(R Z5750 u96 96),Z2435,Z2435⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6829,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z962,(R Z4756 u72 72),Z962,Z962⟩,⟨(R u99 Z1800 99),(R Z5362 u84 84),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2628,Z6010,Z2628,Z2628⟩,⟨Z3488,Z7049,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,Z7099,(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),(R (R Z4789 u72 72) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z1851 99),(R Z5398 u84 84),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2731,Z6104,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R Z7337 u24 24),(R u65 Z226 65)⟩,⟨Z1198,(R Z4888 u72 72),Z1198,Z1198⟩,⟨(R u103 Z2058 103),(R Z5537 u96 96),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2976,Z6420,Z2976,Z2976⟩⟩,⟨⟨(R Z483 u12 12),(R Z4190 u84 84),Z7607,(R Z483 u12 12)⟩,⟨Z1396,(R Z5143 u96 96),Z1396,Z1396⟩,⟨(R u109 Z2316 109),Z5669,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3080,Z6694,Z3080,Z3080⟩⟩,⟨⟨Z742,Z4510,Z742,Z742⟩,⟨(R u93 Z1532 93),Z5276,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),Z5801,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,Z6876,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,Z7132,(R u1 Z45 1)⟩,⟨(R Z1118 u24 24),(R Z4820 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1934,Z5425,Z1934,Z1934⟩,⟨(R Z2782 u120 120),Z6152,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z293,Z3886,Z7491,Z293⟩,⟨(R u93 Z1293 93),Z5066,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z5575,Z2156,Z2156⟩,⟨Z2997,(R Z6464 u24 24),Z2997,Z2997⟩⟩,⟨⟨Z531,(R Z4262 u84 84),(R Z7646 u24 24),Z531⟩,⟨Z1418,Z5173,Z1418,Z1418⟩,⟨(R u45 Z2336 45),Z5701,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6767 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4547 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),Z5306,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2532 49),Z5852,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3393,(R Z6971 u24 24),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3726,Z7209,(R u1 Z99 1)⟩,⟨Z1141,(R Z4840 u72 72),Z1141,Z1141⟩,⟨Z1963,(R Z5463 u96 96),Z1963,Z1963⟩,⟨(R u56 Z2841 56),Z6226,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4014 u72 72),Z7519,(R u103 Z342 103)⟩,⟨Z1337,Z5092,Z1337,Z1337⟩,⟨(R Z2215 u35 35),(R Z5605 u96 96),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3031,Z6516,Z3031,Z3031⟩⟩,⟨⟨(R u76 Z594 76),Z4345,(R Z7680 u24 24),(R u76 Z594 76)⟩,⟨(R u29 Z1470 29),(R Z5206 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2394 45),(R Z5732 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3255,Z6810,Z3255,Z3255⟩⟩,⟨⟨(R Z930 u84 84),Z4686,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1736,(R Z5345 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2588 49),Z5980,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3451,Z7010,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z153,Z3797,Z7249,Z153⟩,⟨(R Z1173 u24 24),(R Z4861 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z5510 u96 96),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u113 Z2933 113),(R Z6356 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z429,Z4135,(R Z7570 u24 24),Z429⟩,⟨Z1368,Z5120,Z1368,Z1368⟩,⟨(R u44 Z2259 44),Z5636,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3052,Z6620,Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4446,Z7743,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5247 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5759,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 Z3277 64),Z6835,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4763 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z5367 u84 84) u96 96),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u56 Z2647 56),Z6018,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3496,Z7055,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,Z7062,(R u1 Z7 1)⟩,⟨Z992,(R Z4774 u72 72),Z992,Z992⟩,⟨(R u44 Z1832 44),(R Z5373 u84 84),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z6055 u24 24),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R Z165 u12 12),Z3823,(R Z7308 u24 24),(R Z165 u12 12)⟩,⟨Z1180,(R Z4867 u72 72),Z1180,Z1180⟩,⟨(R u103 Z2027 103),(R Z5521 u96 96),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2958,Z6378,Z2958,Z2958⟩⟩,⟨⟨(R u65 Z447 65),(R Z4146 u96 96),(R Z7576 u24 24),(R u65 Z447 65)⟩,⟨Z1380,(R Z5127 u96 96),Z1380,Z1380⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5646,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u64 Z3059 64),Z6662,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4470 u96 96),Z7763,(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5258 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2495 49),Z5777,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z6845,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3581,(R Z7107 u24 24),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1070 93),(R (R Z4798 u72 72) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1863,(R Z5405 u84 84),Z1863,Z1863⟩,⟨(R u56 Z2750 56),Z6120,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z249,Z3866,Z7345,Z249⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4895 u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u45 Z2084 45),Z5546,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2985,Z6432,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z497 76),Z4214,Z7621,(R u76 Z497 76)⟩,⟨Z1406,Z5151,Z1406,Z1406⟩,⟨(R u109 Z2321 109),Z5677,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3100 u128 128),Z6721,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z776,(R Z4519 u96 96),Z776,Z776⟩,⟨(R Z1552 u96 96),Z5284,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5809,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3352,Z6912,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z7159,(R u65 Z66 65)⟩,⟨Z1125,(R (R Z4827 u72 72) u96 96),Z1125,Z1125⟩,⟨Z1943,Z5438,Z1943,Z1943⟩,⟨Z2787,(R Z6186 u24 24),Z2787,Z2787⟩⟩,⟨⟨Z298,(R Z3983 u72 72),(R Z7502 u24 24),Z298⟩,⟨Z1315,(R Z5076 u84 84),Z1315,Z1315⟩,⟨Z2179,Z5584,Z2179,Z2179⟩,⟨Z3012,(R Z6476 u24 24),Z3012,Z3012⟩⟩,⟨⟨(R u76 Z539 76),(R Z4286 u84 84),(R Z7661 u24 24),(R u76 Z539 76)⟩,⟨Z1431,Z5184,Z1431,Z1431⟩,⟨(R u109 Z2357 109),(R Z5711 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3201,(R Z6794 u24 24),Z3201,Z3201⟩⟩,⟨⟨Z895,Z4594,Z895,Z895⟩,⟨(R u93 Z1594 93),(R Z5318 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),Z5867,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3401,(R Z6979 u24 24),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3735,Z7221,(R u99 (R u65 Z118 65) 99)⟩,⟨Z1146,(R Z4847 u72 72),Z1146,Z1146⟩,⟨Z1971,Z5476,Z1971,Z1971⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6254,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4038 u72 72),Z7540,(R Z347 u72 72)⟩,⟨Z1348,Z5101,Z1348,Z1348⟩,⟨(R u99 Z2235 99),Z5612,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3038,Z6550,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4378 u96 96),Z7694,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1485 93),Z5219,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),(R Z5738 u96 96),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3263,(R Z6819 u24 24),Z3263,Z3263⟩⟩,⟨⟨Z936,Z4722,Z936,Z936⟩,⟨(R Z1760 u97 97),(R Z5351 u84 84),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2605 113),Z5986,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3458,Z7029,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3530,Z7082,(R u1 Z12 1)⟩,⟨Z999,(R Z4781 u72 72),Z999,Z999⟩,⟨(R u44 Z1836 44),(R Z5380 u84 84),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2680 u84 84) u120 120),Z6072,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u76 Z182 76),Z3830,(R Z7320 u24 24),(R u76 Z182 76)⟩,⟨Z1186,(R Z4873 u72 72),Z1186,Z1186⟩,⟨(R u56 Z2044 56),Z5527,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2967,Z6394,Z2967,Z2967⟩⟩,⟨⟨Z465,Z4165,Z7585,Z465⟩,⟨Z1386,Z5133,Z1386,Z1386⟩,⟨(R u45 Z2303 45),(R Z5656 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6674,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R u80 Z712 80),Z4478,Z7833,(R u80 Z712 80)⟩,⟨(R u29 Z1505 29),(R Z5263 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2502 49),Z5782,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3318,Z6859,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R Z7114 u24 24),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),(R Z4804 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5410 u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2769,Z6130,Z2769,Z2769⟩⟩,⟨⟨Z262,Z3875,Z7357,Z262⟩,⟨Z1254,(R Z4902 u72 72),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z5554,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2989,(R Z6449 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z501 76),Z4229,(R Z7635 u24 24),(R u76 Z501 76)⟩,⟨Z1410,Z5156,Z1410,Z1410⟩,⟨(R u109 Z2325 109),Z5691,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6727,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z4531 u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u29 Z1556 29),Z5296,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),Z5816,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3359,(R Z6947 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,Z7168,(R u65 Z70 65)⟩,⟨Z1134,(R Z4832 u72 72),Z1134,Z1134⟩,⟨Z1948,(R Z5454 u96 96),Z1948,Z1948⟩,⟨Z2828,Z6204,Z2828,Z2828⟩⟩,⟨⟨Z303,(R Z3995 u72 72),(R Z7508 u24 24),Z303⟩,⟨Z1323,(R Z5085 u84 84),Z1323,Z1323⟩,⟨(R Z2184 u108 108),Z5593,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3022,(R Z6486 u24 24),Z3022,Z3022⟩⟩,⟨⟨(R u76 Z545 76),(R Z4310 u84 84),(R Z7665 u24 24),(R u76 Z545 76)⟩,⟨(R u76 Z1442 76),Z5191,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2361 109),(R Z5716 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3206 u128 128),Z6800,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z905,Z4611,Z905,Z905⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5325 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z5954,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3418,Z6986,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R Z7232 u24 24),(R u65 Z128 65)⟩,⟨Z1161,(R (R Z4852 u72 72) u96 96),Z1161,Z1161⟩,⟨Z1975,Z5489,Z1975,Z1975⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6276,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z366,(R Z4046 u72 72),Z7544,Z366⟩,⟨Z1354,Z5109,Z1354,Z1354⟩,⟨(R u44 Z2245 44),Z5619,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3044,Z6558,Z3044,Z3044⟩⟩,⟨⟨Z618,Z4410,Z7708,Z618⟩,⟨(R u93 Z1489 93),Z5232,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5744 u96 96),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z6825 u24 24),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨Z957,(R Z4751 u72 72),Z957,Z957⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5356 u84 84),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6000,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3464,(R Z7041 u24 24),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,(R Z7095 u24 24),(R u65 Z21 65)⟩,⟨Z1009,(R (R Z4786 u72 72) u84 84),Z1009,Z1009⟩,⟨(R u99 Z1847 99),(R Z5387 u84 84),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2713 113),Z6090,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3849,(R Z7332 u24 24),(R u1 Z206 1)⟩,⟨Z1195,(R Z4884 u72 72),Z1195,Z1195⟩,⟨(R u56 Z2050 56),(R Z5533 u96 96),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2972,Z6410,Z2972,Z2972⟩⟩,⟨⟨Z479,Z4183,Z7593,Z479⟩,⟨Z1393,(R Z5139 u96 96),Z1393,Z1393⟩,⟨(R u109 Z2313 109),(R Z5662 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6682,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨Z722,Z4494,Z7846,Z722⟩,⟨(R u29 Z1509 29),Z5270,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z5797,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,Z6872,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,Z7122,(R u1 Z42 1)⟩,⟨Z1114,(R Z4811 u72 72),Z1114,Z1114⟩,⟨Z1924,(R Z5417 u84 84),Z1924,Z1924⟩,⟨Z2779,Z6146,Z2779,Z2779⟩⟩,⟨⟨Z281,Z3880,Z7390,Z281⟩,⟨(R u93 Z1286 93),(R Z5062 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2150 44),Z5569,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2994,(R Z6454 u24 24),Z2994,Z2994⟩⟩,⟨⟨Z524,Z4247,(R Z7640 u24 24),Z524⟩,⟨Z1414,Z5162,Z1414,Z1414⟩,⟨(R u45 Z2333 45),Z5697,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6752 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4542 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),Z5302,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2529 49),Z5846,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3384,(R Z6959 u24 24),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R Z7203 u24 24),(R u1 Z89 1)⟩,⟨Z1138,(R Z4837 u72 72),Z1138,Z1138⟩,⟨Z1957,(R Z5459 u96 96),Z1957,Z1957⟩,⟨(R u103 Z2832 103),Z6216,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4007 u72 72) u96 96),Z7514,(R Z323 u39 39)⟩,⟨Z1329,Z5089,Z1329,Z1329⟩,⟨(R Z2188 u108 108),(R Z5601 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3028,Z6510,Z3028,Z3028⟩⟩,⟨⟨Z564,(R Z4327 u96 96),(R Z7676 u24 24),Z564⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z5201 u84 84),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u109 Z2365 109),(R Z5722 u96 96),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3211,(R Z6806 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z926,Z4619,Z926,Z926⟩,⟨Z1733,(R Z5338 u84 84),Z1733,Z1733⟩,⟨(R u49 Z2577 49),Z5974,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3427,Z6995,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z147,Z3773,Z7238,Z147⟩,⟨(R Z1170 u24 24),(R (R Z4857 u72 72) u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5502,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u113 Z2921 113),Z6352,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4126 u84 84),Z7559,(R (R Z379 u16 16) u24 24)⟩,⟨Z1358,(R Z5116 u96 96),Z1358,Z1358⟩,⟨(R u44 Z2253 44),Z5624,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3049,Z6610,Z3049,Z3049⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4434,Z7725,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1493 93),Z5242,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z5751 u96 96),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6831,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨Z979,(R (R Z4757 u72 72) u96 96),Z979,Z979⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z5363 u84 84) u96 96),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u56 Z2635 56),Z6012,(R u56 Z2635 56),(R u56 Z2635 56)⟩,⟨Z3489,Z7050,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,Z7101,(R u65 Z26 65)⟩,⟨(R u29 Z1050 29),(R (R Z4790 u72 72) u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u99 Z1854 99),(R Z5400 u84 84),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2734,Z6106,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z3855,(R Z7338 u24 24),(R u65 Z227 65)⟩,⟨Z1199,(R Z4889 u72 72),Z1199,Z1199⟩,⟨(R u103 Z2061 103),(R Z5539 u96 96),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2978,Z6426,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z486 76),Z4202,Z7608,(R u76 Z486 76)⟩,⟨Z1400,(R Z5145 u96 96),Z1400,Z1400⟩,⟨(R u109 Z2317 109),Z5670,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3082,Z6696,Z3082,Z3082⟩⟩,⟨⟨(R Z745 u16 16),(R Z4513 u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1533 93),Z5278,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),Z5804,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3333,Z6878,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7146,(R u65 Z62 65)⟩,⟨(R Z1119 u24 24),(R Z4821 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1936,Z5426,Z1936,Z1936⟩,⟨(R Z2783 u120 120),Z6158,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z294 u72 72),(R Z3911 u84 84),Z7493,(R Z294 u72 72)⟩,⟨Z1304,Z5067,Z1304,Z1304⟩,⟨Z2161,Z5576,Z2161,Z2161⟩,⟨Z2998,(R Z6470 u24 24),Z2998,Z2998⟩⟩,⟨⟨(R Z533 u12 12),(R Z4266 u84 84),(R Z7647 u24 24),(R Z533 u12 12)⟩,⟨Z1420,Z5175,Z1420,Z1420⟩,⟨(R u45 Z2337 45),Z5706,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6769,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4550 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5310,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),Z5855,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3394,(R Z6972 u24 24),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3729,Z7210,(R u1 Z100 1)⟩,⟨Z1142,(R Z4842 u72 72),Z1142,Z1142⟩,⟨Z1966,Z5464,Z1966,Z1966⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6238,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z343,(R Z4022 u72 72),Z7523,Z343⟩,⟨Z1342,Z5096,Z1342,Z1342⟩,⟨(R u99 Z2229 99),(R Z5606 u96 96),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3032,Z6518,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4350,Z7689,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1474 29),Z5212,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),(R Z5733 u96 96),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3258 u128 128),Z6812,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4687,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1737,(R Z5346 u84 84),Z1737,Z1737⟩,⟨(R u49 Z2590 49),(R Z5981 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3452,Z7011,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z160,Z3799,Z7266,Z160⟩,⟨Z1175,(R Z4862 u72 72),Z1175,Z1175⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5511,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u113 Z2934 113),Z6358,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4138,(R Z7572 u24 24),(R u65 Z434 65)⟩,⟨Z1369,Z5121,Z1369,Z1369⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5637,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u44 Z3055 44),Z6624,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4450,Z7745,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5248,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),Z5760,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6836,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4765 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1818,(R (R Z5368 u84 84) u96 96),Z1818,Z1818⟩,⟨Z2652,Z6022,Z2652,Z2652⟩,⟨Z3498,(R Z7056 u24 24),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3510,Z7064,(R u1 Z9 1)⟩,⟨Z993,(R Z4775 u72 72),Z993,Z993⟩,⟨(R u44 Z1833 44),(R Z5375 u84 84),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6058,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z166 u12 12),Z3825,Z7310,(R Z166 u12 12)⟩,⟨Z1181,(R Z4869 u72 72),Z1181,Z1181⟩,⟨Z2030,Z5522,Z2030,Z2030⟩,⟨Z2962,Z6380,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z452 65),(R Z4147 u96 96),Z7578,(R u65 Z452 65)⟩,⟨Z1381,Z5128,Z1381,Z1381⟩,⟨(R u45 Z2297 45),Z5652,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u44 Z3060 44),Z6664,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4471 u96 96),Z7803,(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5259 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2496 49),Z5778,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3283 64),Z6846,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z35,Z3582,(R Z7108 u24 24),Z35⟩,⟨(R u93 Z1076 93),(R Z4800 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),(R Z5406 u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2754,(R Z6122 u24 24),Z2754,Z2754⟩⟩,⟨⟨Z255,Z3868,Z7347,Z255⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R Z4896 u72 72),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2110 109),Z5548,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2986,Z6434,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z498 76),Z4218,Z7624,(R u76 Z498 76)⟩,⟨Z1407,Z5152,Z1407,Z1407⟩,⟨(R u109 Z2322 109),Z5678,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6723,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4526 u96 96),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1553,Z5292,Z1553,Z1553⟩,⟨Z2522,Z5810,Z2522,Z2522⟩,⟨Z3353,(R Z6920 u24 24),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,Z7161,(R u65 Z67 65)⟩,⟨Z1131,(R Z4828 u72 72),Z1131,Z1131⟩,⟨Z1945,Z5445,Z1945,Z1945⟩,⟨(R u56 Z2796 56),(R Z6187 u24 24),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z3986 u72 72) u84 84),(R Z7504 u24 24),(R Z299 u72 72)⟩,⟨Z1316,(R (R Z5077 u84 84) u96 96),Z1316,Z1316⟩,⟨Z2180,Z5585,Z2180,Z2180⟩,⟨Z3018,(R Z6478 u24 24),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z541 76),(R Z4294 u84 84),(R Z7662 u24 24),(R u76 Z541 76)⟩,⟨(R Z1437 u12 12),Z5185,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2358 109),(R Z5712 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3202,Z6795,Z3202,Z3202⟩⟩,⟨⟨Z900,Z4595,Z900,Z900⟩,⟨(R u93 Z1595 93),(R Z5320 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2554 113),Z5868,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3412,(R Z6980 u24 24),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3738,(R Z7227 u24 24),(R u65 Z125 65)⟩,⟨Z1147,(R Z4848 u72 72),Z1147,Z1147⟩,⟨Z1972,Z5478,Z1972,Z1972⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6270,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z354,(R Z4039 u72 72),Z7541,Z354⟩,⟨Z1349,Z5103,Z1349,Z1349⟩,⟨(R Z2238 u108 108),Z5614,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3041,Z6552,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z605 76),(R Z4379 u96 96),Z7695,(R u76 Z605 76)⟩,⟨(R u93 Z1486 93),(R Z5224 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5740 u96 96),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u64 (R u56 Z3266 56) 64),(R Z6821 u24 24),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨Z941,Z4726,Z941,Z941⟩,⟨(R Z1761 u97 97),(R (R Z5352 u84 84) u96 96),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2612 113),Z5990,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3460,Z7037,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R Z7083 u24 24),(R u1 Z18 1)⟩,⟨Z1003,(R Z4782 u72 72),Z1003,Z1003⟩,⟨Z1837,(R Z5381 u84 84),Z1837,Z1837⟩,⟨Z2681,Z6078,Z2681,Z2681⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3843,Z7322,(R (R Z190 u72 72) u84 84)⟩,⟨Z1190,(R Z4874 u72 72),Z1190,Z1190⟩,⟨Z2045,Z5529,Z2045,Z2045⟩,⟨Z2968,(R Z6402 u24 24),Z2968,Z2968⟩⟩,⟨⟨Z466,Z4178,Z7589,Z466⟩,⟨Z1388,Z5135,Z1388,Z1388⟩,⟨(R u45 Z2304 45),(R Z5658 u96 96),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u44 Z3066 44),Z6676,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z713 80),Z4479,Z7834,(R u80 Z713 80)⟩,⟨(R u29 Z1506 29),(R Z5265 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),Z5786,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,Z6860,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R Z7116 u24 24),(R u1 Z39 1)⟩,⟨Z1091,(R Z4807 u72 72),Z1091,Z1091⟩,⟨(R u109 Z1905 109),(R Z5411 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z6132,Z2770,Z2770⟩⟩,⟨⟨Z263,Z3877,Z7360,Z263⟩,⟨(R u29 Z1255 29),(R Z4903 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2133 u97 97),Z5556,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2990,(R Z6450 u24 24),Z2990,Z2990⟩⟩,⟨⟨Z504,Z4234,(R Z7637 u24 24),Z504⟩,⟨Z1411,Z5158,Z1411,Z1411⟩,⟨(R u109 Z2326 109),Z5692,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6729,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z830,(R Z4533 u96 96),Z830,Z830⟩,⟨(R u29 Z1557 29),Z5297,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2526 49),Z5838,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3363,Z6949,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,Z7178,(R u65 Z71 65)⟩,⟨Z1135,(R Z4833 u72 72),Z1135,Z1135⟩,⟨Z1950,(R Z5455 u96 96),Z1950,Z1950⟩,⟨(R u103 Z2829 103),Z6210,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z305,(R Z3998 u72 72),(R Z7509 u24 24),Z305⟩,⟨Z1324,(R Z5086 u84 84),Z1324,Z1324⟩,⟨(R Z2185 u108 108),Z5596,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3023,Z6494,Z3023,Z3023⟩⟩,⟨⟨(R u76 Z546 76),Z4318,(R Z7673 u24 24),(R u76 Z546 76)⟩,⟨Z1443,Z5192,Z1443,Z1443⟩,⟨(R u109 Z2362 109),(R Z5718 u96 96),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3207 u128 128),Z6801,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z906,Z4614,Z906,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5328 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z5958,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3420,Z6987,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3763,(R Z7233 u24 24),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1164,(R (R Z4853 u72 72) u96 96),Z1164,Z1164⟩,⟨Z1976,Z5496,Z1976,Z1976⟩,⟨(R u56 (R Z2863 u24 24) 56),Z6282,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4047 u72 72),Z7552,(R (R Z374 u16 16) u24 24)⟩,⟨Z1355,Z5110,Z1355,Z1355⟩,⟨(R u44 Z2247 44),Z5620,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3045,Z6562,Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4415,Z7709,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z5233,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5745 u96 96),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u64 Z3270 64),(R Z6826 u24 24),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z959,(R (R Z4752 u72 72) u84 84),Z959,Z959⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z5358 u84 84),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2616 113),Z6006,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3465,Z7045,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,Z7096,(R u65 Z22 65)⟩,⟨(R Z1012 u24 24),(R (R Z4787 u72 72) u84 84),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u99 Z1848 99),(R Z5388 u84 84),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2719 113),Z6094,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z218,Z3850,(R Z7333 u24 24),Z218⟩,⟨Z1196,(R Z4886 u72 72),Z1196,Z1196⟩,⟨(R Z2052 u39 39),(R Z5535 u96 96),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2973,Z6412,Z2973,Z2973⟩⟩,⟨⟨(R Z480 u12 12),Z4186,Z7594,(R Z480 u12 12)⟩,⟨Z1394,(R Z5141 u96 96),Z1394,Z1394⟩,⟨(R u109 Z2314 109),Z5663,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6684,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨Z724,Z4503,Z724,Z724⟩,⟨(R u29 Z1510 29),Z5274,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2510 113),Z5799,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3326,Z6874,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,Z7126,(R u1 Z43 1)⟩,⟨(R Z1116 u24 24),(R Z4812 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1925,Z5419,Z1925,Z1925⟩,⟨Z2780,Z6148,Z2780,Z2780⟩⟩,⟨⟨Z290,Z3881,(R Z7489 u24 24),Z290⟩,⟨(R u93 Z1287 93),Z5063,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2151 44),Z5570,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2995,(R Z6462 u24 24),Z2995,Z2995⟩⟩,⟨⟨Z525,(R Z4254 u84 84),(R Z7641 u24 24),Z525⟩,⟨Z1415,Z5163,Z1415,Z1415⟩,⟨(R u45 Z2334 45),Z5699,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6754,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4543 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),Z5304,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),Z5850,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3386,Z6961,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,Z7205,(R u1 Z90 1)⟩,⟨Z1139,(R (R Z4838 u72 72) u96 96),Z1139,Z1139⟩,⟨Z1961,(R Z5461 u96 96),Z1961,Z1961⟩,⟨(R u103 Z2833 103),Z6218,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z340,(R Z4010 u72 72),Z7516,Z340⟩,⟨Z1330,Z5090,Z1330,Z1330⟩,⟨Z2189,(R Z5602 u96 96),Z2189,Z2189⟩,⟨Z3029,Z6512,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4334,(R Z7678 u24 24),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1468 29),(R Z5203 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,(R Z5723 u96 96),Z2382,Z2382⟩,⟨(R u64 Z3216 64),Z6807,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z927,Z4649,Z927,Z927⟩,⟨Z1734,(R (R Z5341 u84 84) u96 96),Z1734,Z1734⟩,⟨(R u49 Z2579 49),Z5976,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3428,Z6996,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z148,Z3793,Z7240,Z148⟩,⟨(R Z1171 u24 24),(R (R Z4858 u72 72) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5508,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u113 Z2927 113),(R Z6353 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z406,Z4130,(R Z7567 u24 24),Z406⟩,⟨Z1359,Z5117,Z1359,Z1359⟩,⟨(R u44 Z2254 44),Z5633,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3050,Z6612,Z3050,Z3050⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4435,Z7727,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z5244,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2470 80),(R Z5752 u96 96),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3274 64),Z6833,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z980,(R Z4758 u72 72),Z980,Z980⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5364 u84 84) u96 96),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u56 Z2641 56),Z6014,(R u56 Z2641 56),(R u56 Z2641 56)⟩,⟨Z3493,Z7051,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,Z7102,(R u65 Z28 65)⟩,⟨(R u29 Z1051 29),(R (R Z4792 u72 72) u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1856,(R Z5401 u84 84),Z1856,Z1856⟩,⟨Z2742,Z6108,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z232 65),Z3856,(R Z7340 u24 24),(R u65 Z232 65)⟩,⟨Z1200,(R Z4891 u72 72),Z1200,Z1200⟩,⟨Z2067,(R Z5540 u96 96),Z2067,Z2067⟩,⟨Z2979,Z6427,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z488 76),Z4206,Z7609,(R u76 Z488 76)⟩,⟨Z1401,(R Z5146 u96 96),Z1401,Z1401⟩,⟨(R u109 Z2318 109),Z5671,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3087,Z6715,Z3087,Z3087⟩⟩,⟨⟨(R Z747 u16 16),(R Z4514 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),Z5279,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),Z5805,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3335,(R Z6889 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,Z7148,(R u65 Z63 65)⟩,⟨(R Z1121 u24 24),(R Z4823 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1937,(R Z5432 u96 96),Z1937,Z1937⟩,⟨(R Z2784 u120 120),Z6170,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z295 u72 72),(R Z3978 u72 72),Z7495,(R Z295 u72 72)⟩,⟨Z1307,Z5070,Z1307,Z1307⟩,⟨Z2170,Z5578,Z2170,Z2170⟩,⟨Z2999,(R Z6471 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4270 u84 84) u96 96),(R Z7648 u24 24),(R Z534 u12 12)⟩,⟨Z1422,Z5180,Z1422,Z1422⟩,⟨(R u45 Z2338 45),Z5707,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,Z6773,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4551 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5311,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),Z5861,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3395,(R Z6974 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3730,(R Z7215 u24 24),(R u1 Z102 1)⟩,⟨Z1143,(R Z4843 u72 72),Z1143,Z1143⟩,⟨Z1967,Z5468,Z1967,Z1967⟩,⟨(R u56 Z2843 56),Z6242,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4026 u72 72),Z7526,(R u103 Z344 103)⟩,⟨Z1343,Z5097,Z1343,Z1343⟩,⟨(R u99 Z2230 99),(R Z5607 u96 96),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3034,Z6540,Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4358,Z7691,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1477 29),Z5213,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2398 45),(R Z5735 u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3259 u128 128),Z6813,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z932 u84 84),Z4689,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1749,(R Z5347 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2602 113),(R Z5982 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3454,Z7022,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3800,Z7269,(R Z162 u12 12)⟩,⟨Z1177,(R Z4863 u72 72),Z1177,Z1177⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5515,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2942,Z6362,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),Z4139,(R Z7573 u24 24),(R u65 Z440 65)⟩,⟨Z1370,Z5122,Z1370,Z1370⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5641,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3056,Z6654,Z3056,Z3056⟩⟩,⟨⟨Z671,Z4458,Z7754,Z671⟩,⟨(R u93 Z1498 93),Z5251,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2492 49),Z5769,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z6840,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4766 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u44 Z1829 44),(R (R Z5370 u84 84) u96 96),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2662,Z6034,Z2662,Z2662⟩,⟨Z3500,Z7057,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31926 ok31926)
