import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s28552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 9002839860469435924516) (lf 57349)) (node (lf 15906218149) (lf 1008900880973791260) (lf 15906218149) (lf 15906218149)) (node (lf 114912724082885) (lf 8855337974269622157364) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 1130538762238869612) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 109960357789828) (lf 138546787147804) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424767508519) (lf 1080987063388209180) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319253) (lf 1135012667535769664) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641320661) (lf 7674737322161552801800) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 98966046916740) (lf 954862087988478004) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362575917) (lf 9150539910550412492830) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 8855446078252865290324) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 8560226075896518934540) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 1117004865827602499) (lf 319523) (lf 319523)) (node (lf 47834058006599) (lf 9150593961442522431532) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 1130485979774369812) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 7305739396888977145876) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3277175) (lf 8707908129171172032550) (lf 1597587)) (node (lf 8781505959233624260750) (lf 963869282075574300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 8855446060660679245876) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 7305550239107557474312) (lf 7584210991) (lf 7584210991))) (node (node (lf 112711552835723) (lf 954852741804097566) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076626847213796245654) (lf 7084333437505344225310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 9298077857433082495048) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298262528114529304756) (lf 9076861008551869251592) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100615985488007) (lf 963870381587324982) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592311) (lf 7379508371979579588652) (lf 4362592311) (lf 4362592311)) (node (lf 778319) (lf 698134917183275016) (lf 778319) (lf 778319)) (node (lf 1024113) (lf 7231799294908138962958) (lf 1024113) (lf 1024113))) (node (node (lf 10847144912193109418018) (lf 1080980469741125716) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5436416071) (lf 7896071250339426730030) (lf 5436416071) (lf 5436416071)) (node (lf 16577847527) (lf 1130531059885998102) (lf 16577847527) (lf 16577847527)) (node (lf 3375413) (lf 9076734914359372414996) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 86865915133980) (lf 9076861034940148318264) (lf 10000375941)) (node (lf 12282405043) (lf 1080969471201902620) (lf 12282405043) (lf 12282405043)) (node (lf 7583965263) (lf 9298059833138968330294) (lf 7583965263) (lf 7583965263)) (node (lf 62129856913489) (lf 6789077433839769534472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81605370723245044522893318) (lf 900827139401121836) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 136902151184567) (lf 7896026205547059920926) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510256201) (lf 9298276015816687157320) (lf 6510256201) (lf 6510256201)) (node (lf 1117028513516142774) (lf 7305577262904345001996) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 172041) (lf 1008911876090257472) (lf 172041) (lf 172041)) (node (lf 1581121) (lf 8855301941074556616748) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1130512367248523272) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 7674674275065304383502) (lf 3293443) (lf 3293443))) (node (node (lf 1368201) (lf 1135030259721961539) (lf 1368201) (lf 1368201)) (node (lf 110514274869385) (lf 1080959575597367342) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 1130504672680280102) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178821) (lf 7305739397988488773654) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 112155286855708) (lf 9076861042636729712710) (lf 4765048839)) (node (lf 134702322573461) (lf 1117004865827602460) (lf 134702322573461) (lf 134702322573461)) (node (lf 7718232147) (lf 7822320312737077985344) (lf 7718232147) (lf 7718232147)) (node (lf 1085498367919587536) (lf 9076545756577952743432) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 149538950201352) (lf 107214061289518) (lf 149538950201352) (lf 149538950201352)) (node (lf 1548459) (lf 9150485867354883948574) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 9298239989218691383372) (lf 1810635) (lf 1810635)) (node (lf 8121131113) (lf 6789140486433576091660) (lf 8121131113) (lf 8121131113))) (node (node (lf 1302559) (lf 963880277192015939) (lf 1302559) (lf 1302559)) (node (lf 97926681115943860034904130) (lf 9298077842039919706156) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 738675560435449868) (lf 7852597349) (lf 7852597349)) (node (lf 3408153) (lf 8781713106670514438158) (lf 3408153) (lf 3408153))) (node (node (lf 11745468587) (lf 86866653331484) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 7379517383576880857140) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 891820488761327684) (lf 15906726059) (lf 15906726059)) (node (lf 3490127) (lf 8707908120375079010326) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 8560172045895129923620) (lf 1138821)) (node (lf 8707709974640019669132) (lf 819750793317302300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 7896125296833490157620) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 6789032397843495747592) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476770955) (lf 810737553727979550) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855654) (lf 1135039055815114780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364932) (lf 9298113881832055013440) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028069) (lf 9002902895471056437256) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 954862087049461892) (lf 1008905283517022260) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074909) (lf 9298122870339612098590) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 9298239993616737894484) (lf 8389369885) (lf 8389369885)) (node (lf 8389566573) (lf 8781695091172493295628) (lf 8389566573) (lf 8389566573))) (node (node (lf 1400995) (lf 1135019269370642508) (lf 1400995) (lf 1400995)) (node (lf 127008023060679) (lf 9298276000423524368428) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 828743699054944276) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 7305793440084505690132) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 8560172056890246201400) (lf 1409359877)) (node (lf 1581231) (lf 864791188308672540) (lf 1581231) (lf 1581231)) (node (lf 100949364644900102929465414) (lf 7379562420672666271798) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927759) (lf 9076437670186895654920) (lf 7449927759) (lf 7449927759))) (node (node (lf 112161729912970) (lf 1080950779504255006) (lf 112161729912970) (lf 112161729912970)) (node (lf 35737953558581) (lf 7895990176750040891422) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 1080973869248528456) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 6789041407241773760524) (lf 8121147447) (lf 8121147447))) (node (node (lf 963857191810515078) (lf 900825483422752832) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309039) (lf 8855247897879028072492) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 698139315229851656) (lf 15101321375) (lf 15101321375)) (node (lf 991329) (lf 8781325797102559870990) (lf 991329) (lf 991329))) (node (node (lf 12282355879) (lf 1117009268907638868) (lf 12282355879) (lf 12282355879)) (node (lf 4899528713) (lf 7896107279136445759534) (lf 4899528713) (lf 4899528713)) (node (lf 16577781927) (lf 1130537656955863062) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 9076861015148939018260) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 95668450738204) (lf 8707755023276515573828) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 109956397858844) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583965257) (lf 963870381587415094) (lf 7583965257) (lf 7583965257)) (node (lf 7584194641) (lf 8559964864919107715080) (lf 7584194641) (lf 7584194641))) (node (node (lf 86871016292486) (lf 954857684640227372) (lf 86871016292486) (lf 86871016292486)) (node (lf 16711622837) (lf 7379562407478526738462) (lf 16711622837) (lf 16711622837)) (node (lf 794697) (lf 1117004865827618892) (lf 794697) (lf 794697)) (node (lf 1112522164304265398) (lf 8781316788803793485836) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269787) (lf 1116998271643877440) (lf 1269787) (lf 1269787)) (node (lf 1581241) (lf 900814488709169196) (lf 1581241) (lf 1581241)) (node (lf 1925351) (lf 1062934733338279944) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 9076626824669780443150) (lf 3482023) (lf 3482023))) (node (node (lf 1908901) (lf 1117024662070427760) (lf 1908901) (lf 1908901)) (node (lf 128107132035269) (lf 8855392014166615818286) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145189) (lf 1130534359494672422) (lf 16175145189) (lf 16175145189)) (node (lf 3342661) (lf 7305793441184017317910) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 116553870237724) (lf 9076870055333542608976) (lf 13355786375)) (node (lf 103915996881045) (lf 123151745400860) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 9150485886046581620800) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 8560117987306438590472) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 1008901980485607470) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 7896125284738862252062) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 1117009263874179150) (lf 1827019) (lf 1827019)) (node (lf 8121032761) (lf 8560027917512914272268) (lf 8121032761) (lf 8121032761))) (node (node (lf 10671546511) (lf 1117002666804314179) (lf 10671546511) (lf 10671546511)) (node (lf 117111747322053) (lf 1080958476085739564) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 1130531059214909452) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 7231799298206673846292) (lf 3440925) (lf 3440925))) (node (node (lf 15771984011) (lf 1080950779503951900) (lf 15771984011) (lf 15771984011)) (node (lf 59928551710789) (lf 7379562419573154644020) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478797) (lf 1062957274601717828) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424599) (lf 6789149506826970382372) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 8560226089090658467876) (lf 1138823)) (node (lf 61027123585063) (lf 95662746484764) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306960629957) (lf 963869282075787316) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 8559919828922833928200) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7453250302387237781643) (lf 864780749256523806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968418983) (lf 7379472335485979164702) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653250196) (lf 9298122889031309770816) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641074869) (lf 8781587002582412951560) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3691241495) (lf 1135006073083625524) (lf 3691241495) (lf 3691241495)) (node (lf 8389107741) (lf 7379481350381815316524) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 9150666042126304673878) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054703804) (lf 5534689832924518449166) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10773348927598900822020) (lf 131948912164931) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035937878814244998) (lf 7084369475098456277038) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 1130537656821645332) (lf 7449927751) (lf 7449927751)) (node (lf 3326251) (lf 7674737328758622568468) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 8560181064089500958776) (lf 4630618117)) (node (lf 1974445) (lf 1008906378532012060) (lf 1974445) (lf 1974445)) (node (lf 100949364644900102929432590) (lf 9150449851752004452406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080995317913796782) (lf 7231790284410349322248) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3154239499) (lf 1134996726899245086) (lf 3154239499) (lf 3154239499)) (node (lf 8120639543) (lf 7379508364282998194206) (lf 8120639543) (lf 8120639543)) (node (lf 1108003719927611542) (lf 9298113886230101524552) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775538391) (lf 8559928838321111941132) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7896026205551422750854) (lf 105564055650368) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516143) (lf 7896026213243641315372) (lf 516143) (lf 516143)) (node (lf 15101321425) (lf 738675560167014408) (lf 15101321425) (lf 15101321425)) (node (lf 794689) (lf 7305649321597894688782) (lf 794689) (lf 794689))) (node (node (lf 15503646887) (lf 1117010363385823299) (lf 15503646887) (lf 15503646887)) (node (lf 7047028805) (lf 9298059828740921819182) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487820872) (lf 828752501791981604) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506491) (lf 7231862349700968775702) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543577607) (lf 100060054863900) (lf 8707908145663846449220) (lf 1543577607)) (node (lf 31339638464533) (lf 1080973869248479260) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 8855401025763917086774) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107217) (lf 7674584199774221926408) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 783713206178758790) (lf 1080958479508570156) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 499763) (lf 8855301933377975222302) (lf 499763) (lf 499763)) (node (lf 778333) (lf 8855392030659290234956) (lf 778333) (lf 778333)) (node (lf 8121147509) (lf 6789077436038792790028) (lf 8121147509) (lf 8121147509))) (node (node (lf 1302683) (lf 1135012667535679552) (lf 1302683) (lf 1302683)) (node (lf 680003) (lf 9150485875051465343020) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1098963530357309448) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 7674737325460087685134) (lf 3375377) (lf 3375377))) (node (node (lf 1515657) (lf 1135043456478969976) (lf 1515657) (lf 1515657)) (node (lf 1044949476249747652) (lf 9150548926545760272430) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16712081641) (lf 1044936279022436408) (lf 16712081641) (lf 16712081641)) (node (lf 3342663) (lf 8781532967083465801750) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 123151745310748) (lf 9076870070726705397868) (lf 11208417415)) (node (lf 9002857885867424759972) (lf 963886874261880860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933445) (lf 7896125303430559924288) (lf 5704933445) (lf 5704933445)) (node (lf 16577880243) (lf 9076626821371245559816) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 1135002771931029550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466523) (lf 954849988058923038) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 1135024762163740750) (lf 2056403) (lf 2056403)) (node (lf 136905775554745) (lf 8560117989505461846028) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14966579343) (lf 112155421147203) (lf 14966579343) (lf 14966579343)) (node (lf 125908377247941) (lf 8265096202707324796972) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1130534357749841932) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 6789140490831622602772) (lf 3359007) (lf 3359007))) (node (node (lf 59926403915789) (lf 810742494416699420) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 7896071253637961613364) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429645) (lf 1130533262130511942) (lf 68726792429645) (lf 68726792429645)) (node (lf 3440987) (lf 8560036937906308562980) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204363) (lf 3195253) (lf 9076734923155465437220) (lf 1204363)) (node (lf 11142328850567594852366) (lf 1135002771930857500) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8117504253868195217548) (lf 7896161325630509187124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 5534662808028219293704) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3020136461) (lf 918823944785068062) (lf 3020136461) (lf 3020136461)) (node (lf 135801968320663) (lf 8855211861385427648542) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667543) (lf 7822338331533634011208) (lf 7986667543) (lf 7986667543)) (node (lf 9298276040563618513108) (lf 8781695088973470040072) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 47832446984211) (lf 918834384642531382) (lf 47832446984211) (lf 47832446984211)) (node (lf 16980091061) (lf 8855220876281263800364) (lf 16980091061) (lf 16980091061)) (node (lf 794719) (lf 9298240000213807661152) (lf 794719) (lf 794719)) (node (lf 974959) (lf 8781316789903305113614) (lf 974959) (lf 974959))) (node (node (lf 12148056197) (lf 138551552344142) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453701) (lf 8855256906177794457646) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 1130504671606538262) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 8560226080294565445652) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9076734934150581715000) (lf 9463472261)) (node (lf 1466419) (lf 918839882200645660) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 7896107283534492270646) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 8707529810309797806088) (lf 1974385) (lf 1974385))) (node (node (lf 3154370575) (lf 864785697394393132) (lf 3154370575) (lf 3154370575)) (node (lf 8120705081) (lf 9150395795362336374814) (lf 8120705081) (lf 8120705081)) (node (lf 712789) (lf 8855446071655795523656) (lf 712789) (lf 712789)) (node (lf 136905775308983) (lf 6051198665889813790732) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3825393673) (lf 954868679756505152) (lf 3825393673) (lf 3825393673)) (node (lf 12953575583) (lf 7527136367765052981292) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 1130504670667014152) (lf 942181) (lf 942181)) (node (lf 14167657960940944228416) (lf 8781388847497343172622) (lf 14167657960940944228416) (lf 14167657960940944228416))) (node (node (lf 8486322024707295297670) (lf 1080987063388209219) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416009) (lf 8265060175009817395246) (lf 5436416009) (lf 5436416009)) (node (lf 13282196226605860044872) (lf 936838892849070116) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3440961) (lf 9076536757075279380502) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617368583) (lf 109962102112284) (lf 8707800060372300988486) (lf 2617368583)) (node (lf 93089501971846011145191444) (lf 954875276826345500) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1080987069898653896) (lf 9150666024534118629430) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856721) (lf 6789149491433807593480) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435924489) (lf 1135001672419401772) (lf 5435924489) (lf 5435924489)) (node (lf 417835) (lf 900806792127774750) (lf 417835) (lf 417835)) (node (lf 680011) (lf 9150548943038434689100) (lf 680011) (lf 680011)) (node (lf 66528440295481) (lf 8707538819708075819020) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10478164980977407000588) (lf 109956397858883) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1728707) (lf 7896125292435443646508) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 698136016963354636) (lf 1990819) (lf 1990819)) (node (lf 3358995) (lf 9076734911060837531662) (lf 3358995) (lf 3358995))) (node (node (lf 1044936279761125512) (lf 783713199668314140) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1044949476249731208) (lf 9298167915131978907694) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1925227) (lf 1071957873766367259) (lf 1925227) (lf 1925227)) (node (lf 3539277) (lf 8560226081394077073430) (lf 3539277) (lf 3539277)))) (node (node (node (lf 73733) (lf 131954482479132) (lf 73733) (lf 73733)) (node (lf 9002857885867424645268) (lf 1135023662652096540) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 954868679756595264) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 8707745983091911983112) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5704687637) (lf 900818892459933748) (lf 5704687637) (lf 5704687637)) (node (lf 2056347) (lf 1134993975838097438) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 1117024657037197390) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933496) (lf 7674728317161321299980) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1573022) (lf 1008918473160097859) (lf 1573022) (lf 1573022)) (node (lf 8412634141899923931268) (lf 8855401020266358947884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1130533258372415502) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 8560027921910960783380) (lf 3490079) (lf 3490079))) (node (node (lf 11068532865973856010252) (lf 918828887084204060) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827885064449117683724) (lf 7527172400960118521908) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824881924623630630988) (lf 1071986464089030764) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3318163) (lf 7674674287159932289060) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548871) (lf 3178857) (lf 9076626836764408348708) (lf 548871)) (node (lf 12684992653) (lf 1080958476085461020) (lf 12684992653) (lf 12684992653)) (node (lf 130306155323595) (lf 9150485879449511854132) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091621) (lf 1130538762775740532) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1138699) (lf 774708756708950046) (lf 1138699) (lf 1138699)) (node (lf 30239992635415) (lf 1117015860944044060) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 8265096213702441074752) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 8560181037701221892104) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116558232961156) (lf 954862082686738484) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362575901) (lf 9298113863140357341214) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 9150593983432754987092) (lf 6241820701) (lf 6241820701)) (node (lf 2056435) (lf 8707800028486463782924) (lf 2056435) (lf 2056435))) (node (node (lf 352291) (lf 1117004870861127756) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 9298167914032467279916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 1130493676355878932) (lf 15369543845) (lf 15369543845)) (node (lf 3309861) (lf 7674674278363839266836) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3342711) (lf 9076861025044543668262) (lf 7158066364012550996100)) (node (lf 1433773) (lf 1008905279020367900) (lf 1433773) (lf 1433773)) (node (lf 61028331806735) (lf 9298167918430513791028) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856700463) (lf 8559928836122088685576) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 94567463469188) (lf 954849988058832926) (lf 94567463469188) (lf 94567463469188)) (node (lf 9076653869361651826838) (lf 7379481342685233922078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 954873077803106376) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040562678857908) (lf 5460875833932270125068) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 118208171532423) (lf 1116992774085738550) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592303) (lf 7822230229749414133804) (lf 4362592303) (lf 4362592303)) (node (lf 6375989279) (lf 1130480481410842632) (lf 6375989279) (lf 6375989279)) (node (lf 1024097) (lf 7305586271203111387150) (lf 1024097) (lf 1024097))) (node (node (lf 10847144907794593103878) (lf 1080980466318344259) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 8855301942174068244526) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 1062934734277804054) (lf 16040911047) (lf 16040911047)) (node (lf 3391797) (lf 8707908119275567382548) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221601413) (lf 107212987154460) (lf 9076897063737167347768) (lf 13221601413)) (node (lf 12148170899) (lf 1116998268757737500) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 7896125297933001785398) (lf 5436448841) (lf 5436448841)) (node (lf 7584211025) (lf 7231799291609604079624) (lf 7584211025) (lf 7584211025))) (node (node (lf 96217938911371) (lf 918828892922937388) (lf 96217938911371) (lf 96217938911371)) (node (lf 16711622839) (lf 8855256897381701435422) (lf 16711622839) (lf 16711622839)) (node (lf 794709) (lf 954875276826361932) (lf 794709) (lf 794709)) (node (lf 1117028513516011702) (lf 7674512144379207122956) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 466965) (lf 1080969471201902627) (lf 466965) (lf 466965)) (node (lf 1441187619047702584) (lf 9150449846254446313516) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 936833943771676680) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 8560117990604973473806) (lf 3326211) (lf 3326211))) (node (node (lf 1908903) (lf 1135030264486920288) (lf 1908903) (lf 1908903)) (node (lf 128107132035271) (lf 1116988373153202222) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016103) (lf 1130512369261789222) (lf 16712016103) (lf 16712016103)) (node (lf 3195205) (lf 7674674279463350894614) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597689991) (lf 5235040284) (lf 8707908152260916215888) (lf 9597689991)) (node (lf 103916265447573) (lf 1135019264605519900) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 7896107289032050409536) (lf 14430150867) (lf 14430150867)) (node (lf 1990771) (lf 7231952413996934955016) (lf 1990771) (lf 1990771))) (node (node (lf 149538950184968) (lf 963865983540813870) (lf 149538950184968) (lf 149538950184968)) (node (lf 1548443) (lf 9298059819944828796958) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 9298276018015710412876) (lf 2056413) (lf 2056413)) (node (lf 66528306077753) (lf 7231862344203410636812) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960965571011592206) (lf 963880284506996808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681079912863791333380) (lf 954857684640317484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 828747552983023628) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 9076861011850404134926) (lf 3424537) (lf 3424537))) (node (node (lf 11611234443) (lf 954849988058529820) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 7822239241346715402292) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 1130512371275055172) (lf 16040943819) (lf 16040943819)) (node (lf 3539279) (lf 9076843001849941131286) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 7674737337554715590692) (lf 1204357)) (node (lf 1433647) (lf 864786790262095900) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 8265060178308352278580) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 7231754255613330292744) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 810734798842003486) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 1135043453861691420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 8265105220901695832128) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028053) (lf 9076689871766028861448) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 116560313360516) (lf 1008905279020490804) (lf 116560313360516) (lf 116560313360516)) (node (lf 8389107765) (lf 9150666011339979096094) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 9298276022413756923988) (lf 15101305045) (lf 15101305045)) (node (lf 14020088509751603462204) (lf 9076842996352382992396) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1466531) (lf 116553870327875) (lf 1466531) (lf 1466531)) (node (lf 127008023044231) (lf 7379508373079091216430) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 828747553519894548) (lf 7986815079) (lf 7986815079)) (node (lf 3260711) (lf 8560172037099036901396) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 8707746009480191049784) (lf 2483101701)) (node (lf 1974447) (lf 900819985864507420) (lf 1974447) (lf 1974447)) (node (lf 100948774286038799349235726) (lf 7527136373262611120182) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449731119) (lf 5534689829625983565832) (lf 7449731119) (lf 7449731119))) (node (node (lf 918828891447050372) (lf 1080971123556745246) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3825655861) (lf 8855220868584682405918) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951430) (lf 1117002666804363336) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440148023) (lf 7231763265011608305676) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419851410) (lf 900827140743299136) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309023) (lf 9297969755648862617644) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 1130484879457419272) (lf 14967038111) (lf 14967038111)) (node (lf 991297) (lf 6125057700878335901710) (lf 991297) (lf 991297))) (node (node (lf 11745419399) (lf 1135023665269669972) (lf 11745419399) (lf 11745419399)) (node (lf 57729259986953) (lf 8265042160611307880494) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1130538756467507222) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 9076897043945958047764) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7231862348606289805445) (lf 98966985670684) (lf 9076689904751377694788) (lf 7231862348606289805445)) (node (lf 1482805) (lf 954873077803057180) (lf 1482805) (lf 1482805)) (node (lf 7584096337) (lf 1080963973643878454) (lf 7584096337) (lf 7584096337)) (node (lf 7584161873) (lf 8707538817509052563464) (lf 7584161873) (lf 7584161873))) (node (node (lf 95667109314694) (lf 963864884029186092) (lf 95667109314694) (lf 95667109314694)) (node (lf 16711688377) (lf 7527136360068471586846) (lf 16711688377) (lf 16711688377)) (node (lf 991329) (lf 1135019264605536332) (lf 991329) (lf 991329)) (node (lf 2039929) (lf 9076464693983683182604) (lf 2039929) (lf 2039929))) (node (node (lf 237595) (lf 1116998268757762112) (lf 237595) (lf 237595)) (node (lf 565315) (lf 7822320301741961707564) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1130533257969762312) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 7305793436785970806798) (lf 3514795) (lf 3514795))) (node (node (lf 12416491657) (lf 1135039058432458864) (lf 12416491657) (lf 12416491657)) (node (lf 114912455598217) (lf 9150539919346505515054) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016101) (lf 1130511270958104632) (lf 16712016101) (lf 16712016101)) (node (lf 3162439) (lf 7674728322658879438870) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 117653516083228) (lf 9003074085033454960744) (lf 10134610055)) (node (lf 134702859460757) (lf 131948912164892) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 9298059838636526469184) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 8707691939896383438856) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 1008913530592428078) (lf 14161191059) (lf 14161191059)) (node (lf 1564827) (lf 8855355976573503766558) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 1135023662652096590) (lf 2056415) (lf 2056415)) (node (lf 991289) (lf 6789149493632830849036) (lf 991289) (lf 991289))) (node (node (lf 12819095703) (lf 1117002671837872200) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 1116987273641574444) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 1062934733606715404) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 7674521155976508391444) (lf 3473693) (lf 3473693))) (node (node (lf 1417261) (lf 1116979577059786780) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 7527136372163099492404) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 1130533261996294212) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277145) (lf 7231871364596804927524) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 8707800041680603316260) (lf 1204359)) (node (lf 61026049777679) (lf 963865983540641820) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 1080962874132250676) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 8707493781512778776584) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155085) (lf 864777994370547742) (lf 1155085) (lf 1155085)) (node (lf 135801968418967) (lf 7527046288075924013086) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 9150666030031676768320) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 9002947931467330224136) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838725143) (lf 1135006070465912884) (lf 5838725143) (lf 5838725143)) (node (lf 12953559221) (lf 7527055302971760164908) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 9298239994716249522262) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054572732) (lf 6051198666989325418510) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88255274414894044026257412) (lf 131954482479182) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 7379517380278345973806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 738675561106538518) (lf 7449927719) (lf 7449927719)) (node (lf 3375405) (lf 8560181044298291658772) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 9076689898154307928120) (lf 2483200005)) (node (lf 16174817453) (lf 1080963973643681820) (lf 16174817453) (lf 16174817453)) (node (lf 100949364644899552838074382) (lf 9298023804341949300790) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131957436268718) (lf 7305577260705321746440) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5301723147) (lf 1134993975838007326) (lf 5301723147) (lf 5301723147)) (node (lf 4362543157) (lf 7822230222052832739358) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553853078) (lf 8855401035659521736776) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775538359) (lf 8781289767206029213708) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1543675913) (lf 105558351306816) (lf 1543675913) (lf 1543675913)) (node (lf 516127) (lf 8264961094718503436332) (lf 516127) (lf 516127)) (node (lf 15101305041) (lf 747682759421771784) (lf 15101305041) (lf 15101305041)) (node (lf 8389599345) (lf 7674584203072756809742) (lf 8389599345) (lf 8389599345))) (node (node (lf 15503515783) (lf 1135024764781297750) (lf 15503515783) (lf 15503515783)) (node (lf 4899512329) (lf 918829986730311726) (lf 4899512329) (lf 4899512329)) (node (lf 13282196226605860044900) (lf 1130504672546062372) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 7305649325995941199894) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 105564055535644) (lf 9076843027138708570180) (lf 2617319431)) (node (lf 64325255864357) (lf 1117002666804314140) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353737) (lf 9150548930943806783542) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194349) (lf 8560027915313891016712) (lf 16175194349) (lf 16175194349))) (node (node (lf 1006739465) (lf 1080971124496269356) (lf 1006739465) (lf 1006739465)) (node (lf 499755) (lf 9150449838557864919070) (lf 499755) (lf 499755)) (node (lf 761939) (lf 9150539935839179931724) (lf 761939) (lf 761939)) (node (lf 8121147497) (lf 7231799293808627335180) (lf 8121147497) (lf 8121147497))) (node (node (lf 1269907) (lf 918844280247222339) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 9298059827641410191404) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1130537656016338952) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 8560181040999756775438) (lf 3408145) (lf 3408145))) (node (node (lf 1908921) (lf 1135043453861691459) (lf 1908921) (lf 1908921)) (node (lf 936859236700815496) (lf 9298122879135705120814) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175145161) (lf 1130531062167699512) (lf 16175145161) (lf 16175145161)) (node (lf 3375437) (lf 9076680872263355498518) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355901063) (lf 123158389325852) (lf 9076897092324469669996) (lf 13355901063)) (node (lf 9002857885867424759956) (lf 1008922871206674460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852433477) (lf 8855355995265201438784) (lf 7852433477) (lf 7852433477)) (node (lf 16309182643) (lf 7305793433487435923464) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 819754099167117364) (lf 1220629) (lf 1220629)) (node (lf 2056371) (lf 963857187447881758) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 1080987063388209230) (lf 1728667) (lf 1728667)) (node (lf 136905775456441) (lf 8707691942095406694412) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14966841503) (lf 954875282128011340) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 8855392013067104190508) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 828747553117241358) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 7231862348601457147924) (lf 3408159) (lf 3408159))) (node (node (lf 11068316684945203691532) (lf 819749693805658140) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551661581) (lf 8855301945472603127860) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429613) (lf 1062963871671484496) (lf 68726792429613) (lf 68726792429613)) (node (lf 3473755) (lf 9002758795676143108132) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335435) (lf 3277173) (lf 8781695104366632828964) (lf 1335435)) (node (lf 11142328850567594819598) (lf 864790088797028380) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854109071898132620) (lf 8855392017465150701620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007367613317292) (lf 6051171642093026263048) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5167620109) (lf 918821190502998046) (lf 5167620109) (lf 5167620109)) (node (lf 7010591510958326464662) (lf 9150359766565317345310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 7896125307828606435400) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618513076) (lf 9076842994153359736840) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 47832447049751) (lf 100060793167926) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 9150368781461153497132) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 9298276029010826690656) (lf 6376054863) (lf 6376054863)) (node (lf 974911) (lf 6051207674188580175886) (lf 974911) (lf 974911))) (node (node (lf 15369412773) (lf 963886874261880899) (lf 15369412773) (lf 15369412773)) (node (lf 4899528773) (lf 9297978763947629002798) (lf 4899528773) (lf 4899528773)) (node (lf 16040927463) (lf 1130511268676403222) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 8707800032884510294036) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 8707908139066776682552) (lf 10000343173)) (node (lf 3691421747) (lf 105558351282204) (lf 3691421747) (lf 3691421747)) (node (lf 5436465229) (lf 8265042165009354391606) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946281) (lf 8781316786604770230280) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301854223) (lf 864785690951942188) (lf 5301854223) (lf 5301854223)) (node (lf 106115288719541) (lf 7379517371482252951582) (lf 106115288719541) (lf 106115288719541)) (node (lf 794711) (lf 9150593976835685220424) (lf 794711) (lf 794711)) (node (lf 135805995245751) (lf 6124985642184786214924) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 188425) (lf 963875884313002048) (lf 188425) (lf 188425)) (node (lf 12819292335) (lf 864785691690139692) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 882790748243132424) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 9076536752677232869390) (lf 3162371) (lf 3162371))) (node (node (lf 1368229) (lf 1117015860944044099) (lf 1368229) (lf 1368229)) (node (lf 57729796874249) (lf 9298077843139431333934) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196226605860028488) (lf 1130517866685792292) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3473729) (lf 7305658333195195957270) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764852231) (lf 109955995164700) (lf 9076734941847163109446) (lf 4764852231)) (node (lf 93091568025198314593337364) (lf 963882476215304220) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 9298239977124063477814) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 7305658325498614562824) (lf 16175177961) (lf 16175177961))) (node (node (lf 149534520999944) (lf 810743601377476654) (lf 149534520999944) (lf 149534520999944)) (node (lf 11584834534455200006170) (lf 7822320294045380313118) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12765570287955020955674) (lf 9298122895628379537484) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 8121147449) (lf 8781325796003048243212) (lf 8121147449) (lf 8121147449))) (node (node (lf 10478164998020038606868) (lf 109964249645128) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1613893) (lf 8265060173910305767468) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 666609712476880908) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424531) (lf 8707908115977032499214) (lf 3424531) (lf 3424531))) (node (node (lf 1400875) (lf 864777994168942620) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9150666020136072118318) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 1130534360702631992) (lf 7449976939) (lf 7449976939)) (node (lf 3359055) (lf 8707800033984021921814) (lf 3359055) (lf 3359055)))) (node (node (node (lf 598025) (lf 136350381572124) (lf 598025) (lf 598025)) (node (lf 1499191) (lf 1080981565829988380) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 963875879145553984) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 112434528969722038816768052) (lf 8781532959386884407304) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801187861) (lf 900827139937992756) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150015983770) (lf 7896161313535881281566) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 1135039055815114830) (lf 1810525) (lf 1810525)) (node (lf 136905708437688) (lf 8560172032700990390284) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1835166) (lf 1080976071694614604) (lf 1835166) (lf 1835166)) (node (lf 8412670170696942895236) (lf 9150548925446248644652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1071941932995690510) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 9076536755975767752724) (lf 3522847) (lf 3522847))) (node (node (lf 11611234445) (lf 94563234840604) (lf 11611234445) (lf 11611234445)) (node (lf 100344827939109294114947084) (lf 900818886755680308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 1130534364192292972) (lf 139104396091627) (lf 139104396091627)) (node (lf 3514795) (lf 8560118002699601379364) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 7305793448880598712356) (lf 77978150488493595035746308)) (node (lf 15906218125) (lf 1116987273641295900) (lf 15906218125) (lf 15906218125)) (node (lf 114912724082829) (lf 9298059832039456702516) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091597) (lf 5460866824533992112136) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5033287691) (lf 774706001822973982) (lf 5033287691) (lf 5033287691)) (node (lf 65424633258023) (lf 1135030259721961500) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 8855392024062220468288) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576181) (lf 8707754990291166740488) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 116560313360530) (lf 963869287243235380) (lf 116560313360530) (lf 116560313360530)) (node (lf 8389140541) (lf 8855401012569777553438) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 9298167936022699835476) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 9076734909961325903884) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 1135019267223158860) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 9150666019036560490540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 747682760227078164) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326245) (lf 8560117993903508357140) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3449251) (lf 7305793459875714990136) (lf 1089541)) (node (lf 12953444525) (lf 1080962874132037660) (lf 12953444525) (lf 12953444525)) (node (lf 61028197556295) (lf 9150666023434607001652) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960527) (lf 8781289765007005958152) (lf 7449960527) (lf 7449960527))) (node (node (lf 112159649513604) (lf 963857187447791646) (lf 112159649513604) (lf 112159649513604)) (node (lf 9076653868811560468630) (lf 783713201815928862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 963880277192065096) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 5534662810227242549260) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 1135007172595253302) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592287) (lf 7896017206044386557996) (lf 4362592287) (lf 4362592287)) (node (lf 778271) (lf 698136016694919176) (lf 778271) (lf 778271)) (node (lf 1024065) (lf 7674521152677973508110) (lf 1024065) (lf 1024065))) (node (node (lf 10847144912192639614982) (lf 1080980471888609364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453641) (lf 9298023799943902789678) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 1130533258909286422) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 9003056024455457079316) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 94568939094044) (lf 7674737355146901635140) (lf 11074183301)) (node (lf 12282388627) (lf 1135012667535654940) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 8855355989767643299894) (lf 6510223437) (lf 6510223437)) (node (lf 7584194665) (lf 7305586267904576503816) (lf 7584194665) (lf 7584194665))) (node (node (lf 96217938911367) (lf 918841537910636588) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953526453) (lf 9150404802561591132190) (lf 12953526453) (lf 12953526453)) (node (lf 696393) (lf 963882476215320652) (lf 696393) (lf 696393)) (node (lf 9150697582724241866934) (lf 8559955859918876213260) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 466953) (lf 1080969474624847936) (lf 466953) (lf 466953)) (node (lf 1581247) (lf 9298023798844391161900) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 1044920334828765192) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 8781478919489890746382) (lf 3350935) (lf 3350935))) (node (node (lf 1515685) (lf 1117024659922944112) (lf 1515685) (lf 1515685)) (node (lf 114912455614601) (lf 1135002771931119662) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 1062940781927301158) (lf 15638257865) (lf 15638257865)) (node (lf 3260741) (lf 8560117995003019984918) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134560903) (lf 13086867484) (lf 9076843033735778336848) (lf 10134560903)) (node (lf 101716973625493) (lf 116553870327836) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 8265042170506912530496) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 7305739390291907379208) (lf 7986913395) (lf 7986913395))) (node (node (lf 82814444134824463330082835) (lf 1008901980485435427) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2056381) (lf 918821190637289502) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 1008922871206674510) (lf 1810587) (lf 1810587)) (node (lf 8121131065) (lf 7305649320498383061004) (lf 8121131065) (lf 8121131065))) (node (node (lf 10551960982613777399830) (lf 1080973869248479299) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 963864884029276204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1130504670935449612) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 9003083042754686468110) (lf 3375389) (lf 3375389))) (node (node (lf 15772000427) (lf 963857187447488540) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 8264961099116549947444) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 1044942876092203076) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375445) (lf 9076861016248450646038) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 8560181053094384680996) (lf 1335429)) (node (lf 25841409253391) (lf 900815587817930780) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 8855355988668131672116) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 7305541231908302716936) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624270987) (lf 819744752982736926) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 6420241643651337650206) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 8855401031261475225664) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028021) (lf 8560226073697495678984) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1237015) (lf 1080962877555081268) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 9298239963929923944478) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 8855446079352376918102) (lf 15101305037) (lf 15101305037)) (node (lf 139104664527037) (lf 8781713105571002810380) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1351717) (lf 117653516173379) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 810743595673223214) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 1130504671472320532) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 8781532965983954173972) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 9076680890955053170744) (lf 4630585349)) (node (lf 16174817455) (lf 918834384642424860) (lf 16174817455) (lf 16174817455)) (node (lf 100949364581849158054887438) (lf 864791189248278582) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 131957436268774) (lf 6124985639985762959368) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 112161729912964) (lf 1116982328389730334) (lf 112161729912964) (lf 112161729912964)) (node (lf 4362543159) (lf 9150368773764572102686) (lf 4362543159) (lf 4362543159)) (node (lf 999917328870719638) (lf 1135017065582280776) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986667575) (lf 7305550241306580729868) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 918839888039215168) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516151) (lf 7379517379178834346028) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 698140414741495816) (lf 1843297) (lf 1843297)) (node (lf 925793) (lf 6789140487533087719438) (lf 925793) (lf 925793))) (node (node (lf 15503581351) (lf 1135023662652096579) (lf 15503581351) (lf 15503581351)) (node (lf 5436416069) (lf 8855337970971087274030) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266164902) (lf 747687708499165220) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 6125057705276382412822) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 98960543219740) (lf 8560226106682844512324) (lf 1105927)) (node (lf 31339638579237) (lf 963880277192015900) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556937) (lf 1135007169977630774) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 8781325793804024987656) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95668115988618) (lf 1008900880973979692) (lf 95668115988618) (lf 95668115988618)) (node (lf 1116998273120780468) (lf 864777995108745246) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 991305) (lf 7896161338824648720460) (lf 991305) (lf 991305)) (node (lf 8121147509) (lf 6051207673089068548108) (lf 8121147509) (lf 8121147509))) (node (node (lf 253979) (lf 1116999922857476160) (lf 253979) (lf 253979)) (node (lf 581699) (lf 8265042159511796252716) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1071941932593037320) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 8560172033800502018062) (lf 3547567) (lf 3547567))) (node (node (lf 15637880997) (lf 1135039055815114819) (lf 15637880997) (lf 15637880997)) (node (lf 128106595131529) (lf 8265105211006091182126) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 1130512370469748792) (lf 15638241481) (lf 15638241481)) (node (lf 3211591) (lf 8560172038198548529174) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 123151745048604) (lf 9076861061328427384936) (lf 11208351879)) (node (lf 134702322458773) (lf 136347495546908) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 918839882334961728) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 8781478916191355863048) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 1116988376039227438) (lf 12013723795) (lf 12013723795)) (node (lf 2056383) (lf 9150503881753393463326) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 1080981565829988430) (lf 1826971) (lf 1826971)) (node (lf 8121032761) (lf 7231952416195958210572) (lf 8121032761) (lf 8121032761))) (node (node (lf 14966579351) (lf 1135017065582231619) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 1135001672419491884) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 1130533258238197772) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 8559964871516177481748) (lf 3490077) (lf 3490077))) (node (node (lf 24741897609229) (lf 1134993975837704220) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 864790089736650804) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 1044943975603830854) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359067) (lf 7305658340891777351716) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 8781587017975575740452) (lf 1335431)) (node (lf 11142112669538808283150) (lf 1008901980485435420) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886822541) (lf 1116991671688085556) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 9076428662987640897544) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3020005387) (lf 900806791725080606) (lf 3020005387) (lf 3020005387)) (node (lf 135802505322663) (lf 7822194193255813709854) (lf 135802505322663) (lf 135802505322663)) (node (lf 7986667591) (lf 9298239982621621616704) (lf 7986667591) (lf 7986667591)) (node (lf 139104664330421) (lf 9076734907762302648328) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5838921751) (lf 864791194952532022) (lf 5838921751) (lf 5838921751)) (node (lf 16980123837) (lf 783720898397323308) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 9298276023513268551766) (lf 16980353229) (lf 16980353229)) (node (lf 1139548160517701820) (lf 6789068429939049660430) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12148121765) (lf 136347495546947) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575395639430) (lf 819750794927980590) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 1130494776001740822) (lf 7986798663) (lf 7986798663)) (node (lf 3457325) (lf 8707754996888236507156) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 8560226100085774745656) (lf 4630683653)) (node (lf 1974465) (lf 1116992771199516700) (lf 1974465) (lf 1974465)) (node (lf 1712209) (lf 7527172402059630149686) (lf 1712209) (lf 1712209)) (node (lf 131957436235950) (lf 7674512142180183867400) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3154239495) (lf 1135014319085289502) (lf 3154239495) (lf 3154239495)) (node (lf 66524816023605) (lf 7896017198347805163550) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798001593970114710) (lf 9150548940839411433544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775440087) (lf 9002650696090946486284) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3825393685) (lf 107215269249088) (lf 3825393685) (lf 3825393685)) (node (lf 12953575607) (lf 8855256905078282829868) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 1130494775062216712) (lf 123709958095056) (lf 123709958095056)) (node (lf 8389533793) (lf 8560027918612425900046) (lf 8389533793) (lf 8389533793))) (node (node (lf 100617059360903) (lf 1135024762163740739) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 7822338317239982850094) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 882795697320525860) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375425) (lf 7674584207470803320854) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 105557613084700) (lf 9076861041537218084932) (lf 4764803079)) (node (lf 64325255864341) (lf 1135017065582231580) (lf 64325255864341) (lf 64325255864341)) (node (lf 131955422757064) (lf 8855446061760190873654) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192074449) (lf 8707601867903835865096) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435940877) (lf 1116987276527599660) (lf 5435940877) (lf 5435940877)) (node (lf 516147) (lf 9298023791147809767454) (lf 516147) (lf 516147)) (node (lf 761931) (lf 9298113888429124780108) (lf 761931) (lf 761931)) (node (lf 991351) (lf 7674521151578461880332) (lf 991351) (lf 991351))) (node (node (lf 1269899) (lf 918844288233209928) (lf 1269899) (lf 1269899)) (node (lf 1630403) (lf 918828887218683948) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1107970729612066824) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 8781587005880947834894) (lf 3457297) (lf 3457297))) (node (node (lf 1908873) (lf 1135043458626453624) (lf 1908873) (lf 1908873)) (node (lf 1044945627757707400) (lf 8855446057362144362542) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712016073) (lf 1062950677531951160) (lf 16712016073) (lf 16712016073)) (node (lf 3391821) (lf 7674737329858134196246) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 131952334995484) (lf 13356032135) (lf 13356032135)) (node (lf 9002839869819446395028) (lf 1080980466318344220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704818709) (lf 9150503900445091135552) (lf 5704818709) (lf 5704818709)) (node (lf 9224480056519836713138) (lf 7674728314962298044424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3557007381) (lf 864790095440904244) (lf 3557007381) (lf 3557007381)) (node (lf 1400987) (lf 1080950779504345118) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1117015860944044110) (lf 2056395) (lf 2056395)) (node (lf 136905641238713) (lf 8781478918390379118604) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8191210140077751713934) (lf 954875276826345539) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172896167502018) (lf 9150539918246993887276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 1130504671069667342) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 7305649324896429572116) (lf 3440927) (lf 3440927))) (node (node (lf 11068532857727317475340) (lf 864785690750451740) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947140) (lf 9150449850652492824628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 59930162339885) (lf 1062977065811017832) (lf 59930162339885) (lf 59930162339885)) (node (lf 3490139) (lf 7231952429390097743908) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597579) (lf 3162487) (lf 9076843009546522525732) (lf 1597579)) (node (lf 11745419407) (lf 900818886352863260) (lf 11745419407) (lf 11745419407)) (node (lf 8707854107422429315212) (lf 9298113875234985246772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 6789041405042750504968) (lf 1957999) (lf 1957999))) (node (node (lf 5167751181) (lf 89620801503262) (lf 5167751181) (lf 5167751181)) (node (lf 9076653869361651925158) (lf 9297933719155262193694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038389123694614) (lf 8855355999663247949896) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298276040563618382004) (lf 8781713103371979554824) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 118208171532435) (lf 954863182198366262) (lf 118208171532435) (lf 118208171532435)) (node (lf 1135012671898681516) (lf 9297942734051098345516) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 778327) (lf 9298276037806919712880) (lf 778327) (lf 778327)) (node (lf 1720439936224313406) (lf 6124994650483552600078) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 8412526040113556504708) (lf 1008922871206674499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 7379562416274619760686) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1130512368188047382) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 8781587009179482718228) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074084997) (lf 3211649) (lf 9003056044246666379320) (lf 11074084997)) (node (lf 7717953587) (lf 954868679756480540) (lf 7717953587) (lf 7717953587)) (node (lf 5436465225) (lf 8855337975369133785142) (lf 5436465225) (lf 5436465225)) (node (lf 7584211053) (lf 9076464691784659927048) (lf 7584211053) (lf 7584211053))) (node (node (lf 5301985295) (lf 900814494413422636) (lf 5301985295) (lf 5301985295)) (node (lf 136901614297269) (lf 819741998834958366) (lf 136901614297269) (lf 136901614297269)) (node (lf 712777) (lf 9150666034429723279432) (lf 712777) (lf 712777)) (node (lf 135805189939383) (lf 6789068428839538032652) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 466967) (lf 963875879145463872) (lf 466967) (lf 466967)) (node (lf 12819292319) (lf 7822284272944942678060) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 1130511267736879112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 7305658328797149446158) (lf 3195139) (lf 3195139))) (node (node (lf 11208532105) (lf 1117015865977405536) (lf 11208532105) (lf 11208532105)) (node (lf 7047028745) (lf 954858784151945262) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803303) (lf 1062939682415673380) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522881) (lf 7674593214670058078230) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617434119) (lf 109964249595932) (lf 8707908146763358076998) (lf 2617434119)) (node (lf 101716973740181) (lf 1008918473160097820) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 7527172407557188288576) (lf 5839167571) (lf 5839167571)) (node (lf 16175177937) (lf 8560036922513145774088) (lf 16175177937) (lf 16175177937))) (node (node (lf 1225023080049508360) (lf 864786796906020910) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1564861) (lf 7896107270340352737310) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 8855446073854818779212) (lf 1827037) (lf 1827037)) (node (lf 8121131113) (lf 9076473701182937939980) (lf 8121131113) (lf 8121131113))) (node (node (lf 10478164998020038606860) (lf 954873077803057219) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 55531042086981) (lf 8855355984270085161004) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 698139315498287116) (lf 1876069) (lf 1876069)) (node (lf 3522835) (lf 8781695092272004923406) (lf 3522835) (lf 3522835))) (node (node (lf 3154485291) (lf 900806791724777500) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 9298239972726016966702) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 1130537659237564472) (lf 16040960235) (lf 16040960235)) (node (lf 3408207) (lf 8781587010278994346006) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13490004103) (lf 136347495456796) (lf 13490004103) (lf 13490004103)) (node (lf 31339772796967) (lf 1117010363385823260) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319301) (lf 1080969471202017344) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434676557187076642734132) (lf 9002893888271801679880) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 117110136283283) (lf 918833290969448500) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548349) (lf 8265096195010743402526) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 1135043453861691470) (lf 6510321693) (lf 6510321693)) (node (lf 136905708339384) (lf 8560181039900245147660) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1835200) (lf 1080976068271767619) (lf 1835200) (lf 1835200)) (node (lf 8412670172895966150788) (lf 9298122878036193493036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 1130534357884059662) (lf 15906676901) (lf 15906676901)) (node (lf 3178789) (lf 6789149498030877360148) (lf 3178789) (lf 3178789))) (node (node (lf 15906218155) (lf 954857684640038940) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939107644646129676) (lf 7822320306140008218676) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639757) (lf 1099008061853302892) (lf 139104127639757) (lf 139104127639757)) (node (lf 3195235) (lf 8707691955289546227748) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 1106053) (lf 3260777) (lf 7674728330355460833316) (lf 1106053)) (node (lf 130303739076749) (lf 1135001672419213340) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 7822338320538517733428) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091565) (lf 5534653800828964536328) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722763) (lf 783715955963707422) (lf 9597722763) (lf 9597722763)) (node (lf 65424633159703) (lf 1117024657037197340) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 9150539929242110165056) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706483601589) (lf 8781541966586139164680) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 954862087049461892) (lf 963869282075697204) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074925) (lf 9150548917749667250206) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 9150666041026793046100) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 8707908114877520871436) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 1135019264605519939) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 9298239971626505338924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1130494775867523092) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 8781478922788425629716) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3187075) (lf 7674728341350577111096) (lf 872488965)) (node (lf 16174669997) (lf 1135006070465789980) (lf 16174669997) (lf 16174669997)) (node (lf 61028197523471) (lf 9298239976024551850036) (lf 61028197523471) (lf 61028197523471)) (node (lf 61030076637231) (lf 9002650693891923230728) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 918828891447050372) (lf 1008895937332641822) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515577) (lf 7822203200455068467230) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 1008916274136858696) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 6051171644292049518604) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 900825489529700416) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532543) (lf 8264952087519248678956) (lf 532543) (lf 532543)) (node (lf 15101321431) (lf 1130481580922486792) (lf 15101321431) (lf 15101321431)) (node (lf 991345) (lf 8559964868217642598414) (lf 991345) (lf 991345))) (node (node (lf 88859811120685952352403462) (lf 1117009263874179139) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028807) (lf 900815588220796974) (lf 7047028807) (lf 7047028807)) (node (lf 16577781959) (lf 1130534358420930582) (lf 16577781959) (lf 16577781959)) (node (lf 3506485) (lf 9076843000750429503508) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 94562496643100) (lf 8560181070686570725444) (lf 13221666949)) (node (lf 16308953267) (lf 918844280247222300) (lf 16308953267) (lf 16308953267)) (node (lf 7583965261) (lf 9150503894947532996662) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695761) (lf 7674521149379438624776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 783713206178758790) (lf 954857689941966892) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 136902151184565) (lf 9297978755151535980574) (lf 136902151184565) (lf 136902151184565)) (node (lf 991317) (lf 1080976068271784012) (lf 991317) (lf 991317)) (node (lf 1117028512710705334) (lf 8707529812508821061644) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1261038683465875464) (lf 1080969471201927232) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1581245) (lf 7527172396562072010796) (lf 1581245) (lf 1581245)) (node (lf 1876131) (lf 1130531058946473992) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 9002839848374808018958) (lf 3449251) (lf 3449251))) (node (node (lf 1351817) (lf 1117024657037197379) (lf 1351817) (lf 1351817)) (node (lf 128106595147913) (lf 8265096203806836424750) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 1130533259983028262) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293509) (lf 9076626829067826954262) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 116559171977244) (lf 9076861048134287851600) (lf 11208302727)) (node (lf 134702591025301) (lf 117653516173340) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916691) (lf 8855337980866691924032) (lf 14295916691) (lf 14295916691)) (node (lf 13651122103080490516530) (lf 7674674271766769500168) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 10134659219) (lf 1008901984982138926) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 7822338308443889827870) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 1080980466318344270) (lf 1827027) (lf 1827027)) (node (lf 991337) (lf 7674584201973245181964) (lf 991337) (lf 991337))) (node (node (lf 10551960982613777399822) (lf 1080973874818842696) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943859833552900) (lf 1008900880974069804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 1044920335097200652) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 6789077440436839301140) (lf 3391773) (lf 3391773))) (node (node (lf 11745452171) (lf 1008893184392282140) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 9150404814656219037748) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1130531062973005892) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 9076870023447705403414) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 8707755005684329529380) (lf 1597573)) (node (lf 61026049810471) (lf 918829986595848220) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 954862082686828596) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 7674476113383164837896) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624500363) (lf 819741998096760862) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669463) (lf 7084324430306089467934) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098995421161226388) (lf 9150548936441364922432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641205973) (lf 8707800026287440527368) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5838659603) (lf 1116991674574110772) (lf 5838659603) (lf 5838659603)) (node (lf 8389107757) (lf 9298275992726942973982) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 9298167937122211463254) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 9076861010750892507148) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10773348923200854310916) (lf 123151745400899) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 963880284776317062) (lf 8264952088618760306734) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 1062934734143586324) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 9076680871163843870740) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 7674737348549831868472) (lf 2483134469)) (node (lf 1581229) (lf 963870381587218460) (lf 1581229) (lf 1581229)) (node (lf 100949364644900102929465358) (lf 8855301946572114755638) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796782) (lf 6789068426640514777096) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1171471) (lf 1116979577060089886) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 9297942726354516951070) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951382) (lf 8855392028460266979400) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113038991888536552793096246) (lf 7674485122781442850828) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 963870386419851398) (lf 918839882200670272) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228243487) (lf 7527091331768779194412) (lf 4228243487) (lf 4228243487)) (node (lf 794705) (lf 1130485978969063432) (lf 794705) (lf 794705)) (node (lf 925761) (lf 7231862345302922264590) (lf 925761) (lf 925761))) (node (node (lf 12282290311) (lf 1080981565829988419) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 9150485876150976970798) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1130494776941264932) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 6789140491931134230550) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1006706695) (lf 100066497314844) (lf 8707800059272789360708) (lf 1006706695)) (node (lf 29140480991253) (lf 1008916274136809500) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178579145) (lf 8855392018564662329398) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 9076473698983914684424) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95668115988614) (lf 1008913530458210348) (lf 95668115988614) (lf 95668115988614)) (node (lf 516157) (lf 7822284265248361283614) (lf 516157) (lf 516157)) (node (lf 12691900407449786155080) (lf 8265096220299510841420) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 66528440393833) (lf 6124994649384040972300) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 221203) (lf 1135012670153392192) (lf 221203) (lf 221203)) (node (lf 614467) (lf 8855337969871575646252) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1130534357481406472) (lf 1892515) (lf 1892515)) (node (lf 3162383) (lf 8781532962685419290638) (lf 3162383) (lf 3162383))) (node (node (lf 15637717129) (lf 1135039060579942512) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035209) (lf 8855401021365870575662) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803273) (lf 1130517868027969592) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293511) (lf 8707745990788493377558) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 123156241842204) (lf 9076897090125446414440) (lf 13355835527)) (node (lf 6936804533563976614036) (lf 138546787237916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 7822338327135587500096) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 9002839845076273135624) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 1135002774548742190) (lf 14161207443) (lf 14161207443)) (node (lf 1466539) (lf 9298077834343338311710) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 1117010363385823310) (lf 1728715) (lf 1728715)) (node (lf 136905775554793) (lf 7674674273965792755724) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12819095695) (lf 1135017070347386952) (lf 12819095695) (lf 12819095695)) (node (lf 117111478853765) (lf 7896161321232462676012) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 1071941932861472780) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 6125057704176870785044) (lf 3522845) (lf 3522845))) (node (node (lf 59926403964965) (lf 783720896249823260) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 7822284277342989189172) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 1062958374113345606) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391835) (lf 7674593222366639472676) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3424627) (lf 9002947946860493013028) (lf 1597575)) (node (lf 11142328850567594852390) (lf 1080959575597105180) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898132676) (lf 1135006070466002996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368015970476) (lf 5460875831733246869512) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5167489029) (lf 900827138461597726) (lf 5167489029) (lf 5167489029)) (node (lf 135802505322647) (lf 7895981169550786134046) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839052823) (lf 9298276011418640646208) (lf 5839052823) (lf 5839052823)) (node (lf 134705544077493) (lf 8707908112678497615880) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 30238650327059) (lf 900819991971561526) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685058221) (lf 8264925065921484406828) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 9150666047623862812768) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 7674512145478718750734) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15369347237) (lf 138546787237955) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 8264961095818015064110) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 828747553654112278) (lf 7986798631) (lf 7986798631)) (node (lf 3506477) (lf 9076689878363098628116) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 8707800052675719594040) (lf 4630814725)) (node (lf 131954281660588) (lf 900825483422728220) (lf 131954281660588) (lf 131954281660588)) (node (lf 44535523156041) (lf 900819986267308086) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407344877742) (lf 8559955857719852957704) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5301723143) (lf 810742501865848876) (lf 5301723143) (lf 5301723143)) (node (lf 8120639541) (lf 8855247890182446678046) (lf 8120639541) (lf 8120639541)) (node (lf 6510272597) (lf 9298122893429356281928) (lf 6510272597) (lf 6510272597)) (node (lf 136905775440055) (lf 5534689831825006821388) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 188437) (lf 954868685058244672) (lf 188437) (lf 188437)) (node (lf 12953575599) (lf 7379562415175108132908) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 828747552714588168) (lf 843877) (lf 843877)) (node (lf 8389533761) (lf 8707601871202370748430) (lf 8389533761) (lf 8389533761))) (node (node (lf 127005875364007) (lf 1080987063388209187) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094345) (lf 7896125293534955274286) (lf 7047094345) (lf 7047094345)) (node (lf 13282196222757368004680) (lf 1130512369127571492) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408193) (lf 8560027923010472411158) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543626759) (lf 107215269134364) (lf 8560226107782356140102) (lf 1543626759)) (node (lf 64324987297813) (lf 112155421147164) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430984) (lf 9298167919530025418806) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194321) (lf 9076536749378697986056) (lf 16175194321) (lf 16175194321))) (node (node (lf 5435940873) (lf 1135001675037114412) (lf 5435940873) (lf 5435940873)) (node (lf 516139) (lf 7527172388865490616350) (lf 516139) (lf 516139)) (node (lf 778315) (lf 8855401037858544992332) (lf 778315) (lf 778315)) (node (lf 8121147497) (lf 8559964867118130970636) (lf 8121147497) (lf 8121147497))) (node (node (lf 10478020865789331144716) (lf 109962102161480) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663171) (lf 7822338316140471222316) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1130538755527983112) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 9002947934765865107470) (lf 3490065) (lf 3490065))) (node (node (lf 15637880969) (lf 774706000279355420) (lf 15637880969) (lf 15637880969)) (node (lf 1044949476249747592) (lf 9150593962542034059310) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9150666052579048063176) (lf 1130533261190987832) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457357) (lf 9076689879462610255894) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 131948912074780) (lf 1122313) (lf 1122313)) (node (lf 9002857884217955877012) (lf 1117009263874179100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433429) (lf 9298077853035035983936) (lf 7852433429) (lf 7852433429)) (node (lf 2007157) (lf 8560172030501967134728) (lf 2007157) (lf 2007157))) (node (node (lf 5704491029) (lf 864790088998453300) (lf 5704491029) (lf 5704491029)) (node (lf 2056363) (lf 1116979577060179998) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 1135030259721961550) (lf 1663131) (lf 1663131)) (node (lf 136905708437736) (lf 7305793435686459179020) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 15101075615) (lf 963882476215304259) (lf 15101075615) (lf 15101075615)) (node (lf 7822338331541218279556) (lf 8265105209906579554348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 1062934733740933134) (lf 15638241445) (lf 15638241445)) (node (lf 3473695) (lf 7674584206371291693076) (lf 3473695) (lf 3473695))) (node (node (lf 11068532865973856059404) (lf 900814488306286620) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344237589254090412032012) (lf 9298023803242437673012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 1130533264412213352) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539291) (lf 7305739405685070168100) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335443) (lf 3211639) (lf 9076861023945032040484) (lf 1335443)) (node (lf 16040452239) (lf 918833285130780700) (lf 16040452239) (lf 16040452239)) (node (lf 61028331806791) (lf 8855401024664405458996) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584211023) (lf 7231763262812585050120) (lf 7584211023) (lf 7584211023))) (node (node (lf 42334217805837) (lf 86866653634590) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925142) (lf 6715398556030482104350) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 9150503904843137646664) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150688575524852891828) (lf 9003074032256896827400) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 118209782145171) (lf 963870386754863158) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 7084360466799689891884) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 137997836312584) (lf 6376054815) (lf 6376054815)) (node (lf 1024121) (lf 6789077437138304417806) (lf 1024121) (lf 1024121))) (node (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 864786791201767470) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1130517865746268182) (lf 15638257863) (lf 15638257863)) (node (lf 3522863) (lf 9002947938064399990804) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221568645) (lf 89620801110044) (lf 9076843020541638803512) (lf 13221568645)) (node (lf 3691405331) (lf 963875879145439260) (lf 3691405331) (lf 3691405331)) (node (lf 6510223439) (lf 9150485880549023481910) (lf 6510223439) (lf 6510223439)) (node (lf 7584211049) (lf 6124994647185017716744) (lf 7584211049) (lf 7584211049))) (node (node (lf 43433863667727) (lf 900814488306475052) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953526455) (lf 7822239229252087496734) (lf 12953526455) (lf 12953526455)) (node (lf 991319) (lf 9298239987019668127816) (lf 991319) (lf 991319)) (node (lf 1117028513516142806) (lf 7231790286609372577804) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 3825377289) (lf 1008911880586788928) (lf 3825377289) (lf 3825377289)) (node (lf 12819226783) (lf 7896071249239915102252) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 891797947497889800) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 7305739393590442262542) (lf 3219847) (lf 3219847))) (node (node (lf 1515687) (lf 1135030262339436640) (lf 1515687) (lf 1515687)) (node (lf 114912455614661) (lf 963865983540903982) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 1130537657895387172) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 7231952421693516349462) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 112161125400604) (lf 9076843028238220197958) (lf 4764917767)) (node (lf 99517816152213) (lf 1080976068271767580) (lf 99517816152213) (lf 99517816152213)) (node (lf 7718215763) (lf 900825483825446976) (lf 7718215763) (lf 7718215763)) (node (lf 16175145169) (lf 8707610875103090622472) (lf 16175145169) (lf 16175145169))) (node (node (lf 149538950201356) (lf 900827139535339566) (lf 149538950201356) (lf 149538950201356)) (node (lf 1548467) (lf 8855337962174994251806) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 9150666036628746534988) (lf 1810643) (lf 1810643)) (node (lf 991349) (lf 6125057699778824273932) (lf 991349) (lf 991349))) (node (node (lf 85837127663780156267462668) (lf 954873085252239432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 46734412128261) (lf 9150503889449974857772) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 698140415009931276) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 9076842997451894620174) (lf 3375385) (lf 3375385))) (node (node (lf 90068884478223274941366282) (lf 918821190502694940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772262603) (lf 7084369478396991160372) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 1130538758749208632) (lf 15906726091) (lf 15906726091)) (node (lf 3457359) (lf 9076734915458884042774) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13490004101) (lf 138549404860444) (lf 13490004101) (lf 13490004101)) (node (lf 31339772698647) (lf 1135024762163740700) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 1116998268757852224) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028083) (lf 9076680864566774104072) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117110136283269) (lf 98961281540148) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575925) (lf 8855392005370522796062) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 8855401042256591503444) (lf 6241820749) (lf 6241820749)) (node (lf 136905574121656) (lf 8781541968785162420236) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 303139) (lf 1080976073842098252) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 698140415546802196) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 7231952420594004721684) (lf 3195173) (lf 3195173))) (node (node (lf 11611185293) (lf 963864884028997660) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939109294114897932) (lf 7896107282434980642868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 1108015261108060268) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309923) (lf 8781478931584518651940) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p28552 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39428e4c6690d7d471e7fc81451ca146262c88427070540468c48e5103aa40428e2c49707090f1e1aa859f078e0e42248c6b90541123e24784df0921470e0a18f77238300ec04051b580c246d28dfc6b9096146f61a9837aa37713bc27484aaa37300e40405189a3124042098c131018d46de13f81a488270d4c0218412a36b16548bc9137830244da8d9c26305f546c62a6854f004546be1a6828722c2463c8bcd1790f9d46b60b4913a882710541bc44098826102427c51ab893e13e28c4c1d3231146a610580caa34f0104052417182e2032214ac40709f10a46148829505f51ff641487fd0a79446630886150e1a446240ec8271039469624382670d3d07ee04380ca8113010404481fb0145468e0c08053226f165c89b51a18bba18528cfc64f0b3618c28cec493233709ec09651998c9e434a8cbc6690d8146563ab8772a32700b425951918302165c14381a4a31f06042cc81a4a31b1f3c8bc81a2a31704ec7da5189828a3fe28c3c041015916561a68595092a0e128c2c7cf0ff2202437385b0a2cb45943c7518382823dda8c0c181017a068a101c20303f60bea8bfc115070945f63ef87cca2f7099c08351798ff21e328bbc4e9082d029e1028415014d45d62af85b6a2e7168436491718aa218da8b7c5b7070645b6891880289670d2c2b5847306c912c625884e70965434603a90d0a2d7118c25751698cd215fc2ad516788ea0d923dec3530f79455e1439156a2cb1ecc40585b2a2c70d240bc51618b2a126c1c2515f80820064044825d05f50a8e2d3806907250a8615082e705451b1e01c86c6a22b05fc88a51578302455a8aec1810502069489585b8a2b7002c0038126a2b3001c09451578b1e01740d24b2b8cd21bc4362438d86aa0e3213cc06f072109d613c82df04e91a8e1e485750bad04be0978bf7061e2c7a097c30505fe0c04595412b825e004c095469d81ce040230dc6a30a861a7230bc61b0a82185a3cac8150f2945562c685b6a2a7077410c51518b06067223fc47f09f1453e04380a2a29b0cec14d514b81ce04a28a3c441228d45263ea882d0fb9451e05e86231ea9451604e8a5c84c30984080418f82fe00bc0f8818ea287021c06346c7810e029a361c6c30a961b1a8a0c187037316a40dc513f86a6142c286837c8f5720943d5513d82aa0292232c4650ce920664148818a277021c064425d84ba040289cc18903c6008a89bc281034944d600a855aa26716641c1c34d0705410e37086ed208544c61a6806107091e063c0881b901e206a897c047020544b617184f8a25718cc40150e1802643826c8cddd04a236423f3c8250fcd44a62ad87030cde13e2893c0050efa209c39d436386960d8a892c02f006e3afa891c8270f9544860bf818ea23f0194040511d8b36175a88bc703222d446e1a58563075e0d8a88cc1fd05f5445e33584f8a22b09442b280330321444e2b183b10b6d444634a8712815b039c08140a981520024056510f8a220da420c510d829a0cac088816487ff053419780bf02cd0fe61fc84d507fd442e390871f1a2d1c5628a871482171c0438987150cd215e42ad4105820a002c085473f808e0dda39ec0050e7e1cf21cac07307291d8e4128762872b0d5425485a7072944262ba8374a20f15940c744838cae033a23ec47d090613e2882c5890c7e16e2881c6af0a7216da880c1690252438600c80c88007000c00090e0a1ff0d541e1859f072543f6120829ca1f7011c08350f9808e121c08350f7a1ee40d436b9038a1ef1bb436d9064a1eb209c4015077a0ee298404e8a04a1e7039c09650f186a606140248022a1df118c27c44118af610441be4d7d8816197422a4d7b9afa35ec27c50ed877e4372875c58300920de23e3c7f90f8d43a60b481270032031a3bfc8290efd439e0b480cca1cb19a436250e3878643562cf90dc8f0b05a486a47458e8a1e12048c155012143862b185b7215a0d9286fc09b013a280a1c7c355071d43761aa8390a1a30d5486850db8e5a1c8c5c34131803204c286cc42b21af1d243bb50d58192006409350d38bba18b2868c5ab0721433e0738126a19b144424550cb8b4e43261aa8394a18f0d542d58394a18b061c2d581b8a187143422684188fb720d43ed50c182ee2baa85fc6690d3142f685e8d190c122e0a85ec6050c1e2dfa85dc50d083142e628790b786321fa638087148fbf20a43e147498e921f7a3a3c7470fd142d63e387f90f0542ce3d288250ed142c616585d50df942be2db90ad8f8620a440250ab82a2055406450a9880613e2853c59d0bad429629f86c0a147131c65750a18a961544316509f8a7e1504316509da0fe20ba84dc5a10d8142661998aba90271d244095097854a42561778220a12706240c582faa1231e1c41387c0a11f1c0418d860f0e2d420e1909082a11b1d243aa80de8ecf1edc3abc82d0ecd1d2e3a587568f4720b43d1508b86ae0d6427c50898bda07da843c24103c20c5c17d5085829614240ad508384760a2a3dec57f06f518d63be8633904e1e1a067c6330a9218d2066c0cd0022033a3a6c74d0f791e7e3a6879e9073086441c879b902a1e6a3ccc8350f314206231848c905720b44154771906a1dc23bcc7fb0ef120ce41a8832a0ff1d2c3b6507d829602640ae907b81be41e63b3882d0ea541de04c809b16bd41d62f282f509f1) (q (ReplayFast.packedGroup 6 0x972130c0e904c11fd60bf91068fe71c04888415b8296056a0b3c14d02cd064e0bf8192832305fc0c8415d829605720afc14b02bd055e0a5815682b3052c0ac436186960d821b3c34b06cd1f86154908282cb05340b24163829a058a0d3c181034d0e161a68384834706040d141a1830206821c3c34d070d1efe1d891c68eb71efc3ad477b8f7e1dea3b7c7bf0edd1e463fd87908f671fec3f041df8f66077a3a1c7b30e851d063fc87408f9f1fe43e747d7902a1f5a3aac8150ea9199e41286668e77209439d47a5904a1e923aec82d0eb91f5641687d48f5f20d43d740e5906a03923d4c8350f511fc64078820800b209c0024667902e199a29ec8010a791fbe3ff853c89b71fdc26d47ed8fe2136a3d8c7f309b51ebe3f684da8f231fd426d475d8fde136a16dc7b105b51d663d782da83bf1e440ef40e58eb203923adc75d01c91cee3ad80e4800b1cec00247418e8200123a1c74300093ed62cc806108420e0a7bbc05b23113cce030918e85470d54151427986aa09e2773c18522a111963818464831f15a40c74db980c244ca414c03322491c56380871487ff148c1ff473f86a61cfa208c3530821202e1a9910881e3054c07846758e0619d21f2c35707c906760c2819c86ef0d4c1bb437d86a60df22f2c7050bc91c4e38087128e231c04388470f8e021c3a1c9c355072509260c5824888db0d64236417582a205d238bc7010e2d0de61a9837886eb0d4c1ba47eb8b4e475a3e5c07521891f0e1a990ea8f1f1454847437b80b601847954365881a0de2174c2ef05d20a7214ac36520161f2c0308fef00b63ccc14a8ee700ca0dec3c28125035203321bdc29506ca402c3e5805b1e660dec77344cf88c612aa1b2c4cf052a07041b2478784d61a721c8c24b0d390d96808829506ca0f048038fef0b1e444c40188270f0e36e480882950782401c2b183970b1e0604773839520320a042ca81a100b2082c8738f3286cb3fbc1aa82951dce01941c8854f0b4640544058ff92022163c1aa82951dce01943c78f3322ce401c1d891130fd620147bb88290076039c3e183650045202e14a8ee700ca470a3c7c2951dce40442c7818100ca016410981a30f1e1ecc405911323992cae1d887ea899f3b9c80886ed0dae1b847fc9019202e12a42d3828f165506962c78181099e0692773c29503a23ed21b2c295007640442b1834b0032021c773803106ca12cc237917b202d478626d82db23c21fd265ac3b1196947be2d390dca3c701a40404fb59f6a04f47fc51df80d243728e3c0351969462e0808019014545fe03491698b46437287cc58b099e455a3e5d1df0f9536ee2ee86108f970a543e58f77028636e60e88ff88f970a543e58fb500ca404480583a7238e16346dd8db90076039c87c85610ac6405c803848706a6041c133826b1ff246d48c59019104e200c14b909322d10a5e14b816b024d43e63e58fb501ce0a54032901120160e9c8e390f58b1a462c87a91548f97404480583a7238e04dc09e87cb235e3ddc7fc85610ac6406480b90f9200d104e2bd84128f9706042c6834d22aa200c41387870f9645fc0d250878676421a3b6c76d05b647863fd87b0a38f3fbc0e08294a34b092c083519d8f661e3a8b4d011074e16348b485a123dd462e0c0834d0f0e1f2c0d2919d0709460e01d911ea2cf0a54881c03f2203018c04050138012032a728d12b0b69201e33486c88fd700d488990ad1969165636c9137099f44ac2db437b80ca440214ace5120220ef472890131fde014c80890131fde163c1bd8355238e16542498e5123be47cc7bb91f11f6a128425484a700e64064881827b219e459c8038295100e203c3f5834902d23ccc8f0918708de05f429684cea2cf40441a58563005a444c40288290f8605a41b28f3308de478a87cc6f12349404e0df91c6996b0d2c2b1916686f7471c2ca84931ca240442d7900b07ae0d342c68055070a1f343e788290ff21f0c40491db0282405c7bb8cb522aa444c2ae900706a6011c1bd4cb582823ddc80886cb0dae40648d290070ac600b42638364852b011c8088dbb1b7216dc8ba855d0ac2404c80b848706fa104414a45959ca240448e391df231647dc80c858b2306039c2ca8073037e43cc7f7827b0302014c0d2878f0f66202c87c4595a30640448fb90190b16462c8ef91c71ca216bc80583d700aa165424a87cf12c632d43fc82c3101243cc88985b723b6001c803855d06f6405a8c1d1831ca147de8c591c71ca236ec6dc828f23e63ddc07390f302560044003806b02d63ccc8f0825d23eb080c05151f3828239423b3c767068547c609d8e50a38b0d348e24485a22e13e4077846c88ff121423f5169a02216dc8ba85612026405c8b485dd23df441480a51ed8302084c0d151eb86960d928f4c63f0b69479e0c081a4a36f06042c791b6a3cb0c6417d518d83024624109918ca3c7461c8f0c0d31dcd06e60388187053206e2881c58f030206943c787b31016208c88151df8dce40428eec041020143e688985b7200e158480b826721f1476e2b086dd22a94696334857f2349431e03a90c6a3b30b140be51ab894a46aa8ebc35500e612a41c951d58a2212321bdc48706f5474e1a08178901b20a4406474f904e1d3a8e8c3970101473e0b48128a39b401c01f80808f5b20d43d682daa3970f9c052518ba316) (ReplayFast.packedGroup 6 0x4662cc806103020d3431991231e263ccc1c2808302320012789c59900c218cc8d481a29dd340142b54ee588de092c0824ee380be471276fc67f0ab536de120826e9b63126435740038382000a6d7c48706f9329e2c6856322dd30e62a486108b631efc85685b097f7168480a48358d22122240dc3ed22351f162948534834f04440d347878a5a05ea323caf3022231222ddd0a10d9116e6287870e8a7701948a5437b8b4643221b0c05d236d0a8e3d787648407158c87c400383aa000a02bc50b0915000e001805703a204f47fd405780060744151839700ae3cac796805d0b1e46dc13f878d0f9e30e41cb85631e5e0f048e28f3080af000c151829500ae074409e8fe880af07441cb858f06f6015c7fa82030a763fdc1b08fb48a7701f48659018840707447fa85630b1e01f41cb85b721f2200c80191231f6a432c7fb405780ae0e5c101437b80ae07441cb83c106f63fdc21087f71f6a1644844900322463ffc13d85a110061fe480086690d8a1b2c8af437b80ae080e8db8633100614ea001c1d105460a541018f1b1e563cd479680031e620dec0e88f2d00063cc403e83970dda46d479d85b9025a039c0a18f128b7309ec84481a5200e157c2d08f3704d71774329862c8007163c03e839707823cbc3768b2b22263c4c40280e70fbe04b42b5827b1d4e3294001846f230d080e0e882a3072e0a541018fb71f5a3ebc1358fb31f6a448c40183970a771bb48af426b83a201f41cb83c1219616ea101c2a3040609ac1e84361a246200c32590c484d7080c2dc81d105460e5c14a826b201a3fc47fd842100b646d47da8591106a422480e87d1203609ec8ce81a3041645ca135c1d100fa01fc1cb829504d63fdc7f484210b1a3ed4844912304f6200c0968019014e0d847fe426b872e0a541358fed0842016c2c683830dda14ea135c83504d50d862af86470b6909ae03e8397052a1bb41b0827b04d604b21b0c059194d09ae376807f072e0a5400c815301da029c135827b02560d847da853ba2462fea1b0cdb702d647d2135c059034a479c2af878d201e1f3c7da42038b720744151807d00fe0e5c1e082031fd23fec6d88db31fea01642b1826b01ce452c096827b067a069480c86e1052640043c3808905f509ae7fd858f1fea3dc488387bf1656169c3e086cb0dc218cc80091e70cd209ec3624203852a080c0a18f7901ce452c080812d02d609041ca829c84073b7c6d68daf1fd61bb40a185631ede039c8a5918702020224096816b08de092c12082fb040609ac0548ff307ce0d843e287df1036201433d853b22253b7e02c86ed02863b7c2b18ee319493b7e76f8f7304f643ca771c59504f604b407383951ef53b7e2c78ca7a3ce18cc5fdc80322bd16e60e882a3052a16e45fd839700fa050c06a8ee51dbe3ae421080e7233642225fdc0d51dc116e60e882a300fa0e5c14a83c117f616e4073812d04f6329c7f48ffb1dc201642c7856b2122479a653c0d5194e44622dcc5b902863dbc75c8f790b1e15ac2b186ed215d329e02c8ee9194b158c61cc6ed03492fee06a8ee28b733fa47fd858f072a441a151c1c1054515ae0189082882715ac8f542a383aa0a8a1ccc39915ba044461c4399822a044c55d42a388263cd41cc85b9052a3c6c79582a31e62163c02e81d11e5a46dc3c687cf23890a8e02e80690546423c79d8f390c8244740e88f2c882744942dc8399052a07448b0805717f610848068fed1fee163c8db86331006035422084131dc92fee0e885b907320a548b38039010200446528115186e45e419e829b02ea09042948bfb194e112c65482350462317c40782b31eea42247f44f759fee04d47ba517982f208bc051516781aa446477291511dc145860e882951f663edc7d68faf08423ed4844912310060ac48afc64b0a6d444601f91098aea0de241ac58f0b3240322dcc2950b7244940eb88348b730a541cc85b9221204f488845b98b72457601f91e2a2a309fc84451079fea3dc47fd90191655402623a91069fdf2efc08d8b949f73139c29a4fb18b3a1bbc8e44827a2fa0e122ddcfb71f5e3ec47dc8fad0ac601642ca45b99fde01a441390088a6f16ec29b85b8a267121c3de512580d20e3a80cd01920061b5c7fd511d8db2205a888c3a11fed44261d08fb2a12f0f84048433b8676425a1ccc1d5223e00e401f80250016019414a812d04f644241cc8f351e623a9c79790830f8218cc79981c11e550e66884829500ca447c01f8039001604b413d839922221084844911981aa070476f511181aa3b92884c065071d401685690c487330e3c1cc900d075e4012804c3b7075a4022883d0c50ac600d440287df23d5104e2da90c50abe4014209900ea1d716341c150e98b1e068a862c5630b69423e2d18392a11336e48bc8f32a1070fbc88d507d8dfe19a437e439987460e648044ff99ff236e283ac57b06f1406636d86ed2039405e2c68b2aa02b428435f5011a13e4472805c59b21a5401e210841f1e713fe63e8919d03453fbe1d683a1200920d61db83a1201920b62d58392904f167c1c948258af24462242d08b090920860aa915e902f163c8ae4815861a41f2407c041231516562c785948b2316448c6480180d643a23c2c06b0f091ffe38290748ff70c3c844436586a60d923fcc3a723b51fde03091ae84bb0d348b040e981d2))) (q (q (ReplayFast.packedGroup 6 0x13fc04f8feb81f6057a3cfc79f0fc53fa63eb876a9fcb169c8ef4fbb87ca13e27d7c48d09123eb602390749f5313348514f7b9532027c4f44f6380e60e3a72dc7550eed01460288e5b00c2017c71f4e5b80a2396c02e8e4480a3014402980551f753cd601b8ff5216a12ca084c04102113a862cc81a282631a7c34c824123c904663d787e508f50226105827b0926021e0b4806b026100a6014808902323a8410f80cd02d2021a23cc06f22d1104e23c84129e1f1d243d84ee58f5a1e8412d4e018b1e1bb488940e9a3d63b940c8408982323a8404483491f5902267b181191d42034c7878faf011201047008dff02f23fec82080e920121a740b591b29b731eb43c981f69043195c318473da2fa36e2087c583021d19b63368248894f010c1bb43658dce14da146c4a72191098e2c1804906f9097e2a885410d3d00a679a8fe502323a84014804d00a6013c8118f6302d204647508141028a3ea4820828d219d00a612f81191d4200a47878fed20da41c40698f6304c6200c134c6e72209098e79a8fe520e23fb483685890c661e14873827b043a479c811410f809246f204ac34d02fe0144013880510061dfc89187f5070a043c04a873c84bf3fb48368119077a3a82014cfed20da046475083bd00520464750804d00a2013c7f291ad1ec5021e09d8fe480533fb4836825f203e15947f5802920c241c42c481191d42098c833864101ae16d47b18805100601bc3bf86330fea06440f5824b101e3ea409f82692082450c0df808684c73fb4836825f203e15947f5802920c204647508f351fca098c1b29055201a01048c3869d08de092c79591ea84c7151c1aa81191d4238040398141028a3ea4820804101ce0d24080802302f2098c0b5882084bf0464750825f1f5204fc0e2904084d3046475081331fd1097e7008dff03fe0224407826904be3dec17d8fe5068a05ac0bc500f842643a27f5c02920c204647508025005600b480f90550b060d9483381191d42035c7f58f62a0133f9479ac11902763a821b2c3bf06c900a68388fed20da16240148043008241547d490091fda3cd48364087841643a4811402982323a8402a90711fda41b42c480871ec616447bb90230f9a1f3c3bf8809005206ec80f8565032216dc15b81bf208100a67b181191d4200a406b906680533fb483681191d4200ac0168029203e41547d48583081a0df424387f920e5021e08c8ea1010e00ac80f8feb83fe453a043c087201e41547f59067081a02927f5c1191d4201548388fed20da3dbc2b2901f038a3fac8204f6f8b12190420f8f6ea01f41c47f6906d0b12158c80790158fbe404e40291e8a01f021c7f6906d0ac6472c1b1500d82823ea2803c57507920d92802c04722650d960218364a0070fec800c7d70f613ffe02080a29feb094c7fa4ffd80e643527fdc119028a3a827fbc56f06c53ece2cf8fb29feb15b40c84ff387be17927f8c241053d3fb608c8ea103a63eb27f5c08702323a8409c813f1fca3ea40b4804122f13fa60b48fe49f6f082c7fc4faf9f5e3ea27d9c3c304f13ebe08c81411d413eb60a290409ef704647508139026641041328fa89ef314b40be4f75a02602027b7d18507053cee1b190ad0b693ce601a825103213cde02e827f23cd1f1e3e388049e6313742574f2f8a7e4372796c77f100a16d2795c7c90e8a0642652c47523d51e0e40191231e36124c1c246c7872e15bc89090b523d5046608c8f38878f01a41e3411983a2410408c86c71f5207540e3906d203e163c88a85651e6104661cb81191ec601643638fa903aa41b41d3858f20c201a40e881c72082407c88a877d0c66068c109916920e11b1e01d81191ec61b1c7f2806501ce1e0c830805b01020e5c0ea81c103a2071c83690232082407c376856521e91f1e3bf81908f07019408c81c10102408c0ea83970782329483646c783a204f4820411983aa41b4797905507623cec7979055038e407c0ea906d0d8e3c3c01785651e6e074482081c102323cac796803b20ce18e47d491150f061f1c1b183e708a93cee7979055072e01fc08c4f2f838e407c0ea906d0aca3cdc0e890410382408c0319103072e0f0483086ed1e5e01840d2880304fe3c4c7f2801921e93cde2c78f388233018c04081d5038241b481186c70232163c78780191e5e201440187df1e2615ac83083c520cd04663638f0f0382408c2c7811920ce15ac3ef88051e5d04663638f0f038207440e3901f005e1594811858f2082018c04083c520c2018479b81190dda43d47f24f318efe201437485b69e5b00bc2b290230b1e410477490c520ce201440187df0efe47ac88a819108de3ea4125803b1e5a00640834f2d8076018c7899061078a0202363c039010e3cc48338f2d0382071c811901f0b1e3cec82a83af0d8d3cee03191d10aca163c03185b510063c4c83083c101013cc603180391e620202363c0370aca16d440287df0efe0d8c89083e703d61b1a798c08700c63cc48388589072e0f148308f371e263ce60e090229e6f200c7974f358c7e41c2798c21f01953cbe0e881c72082407c37685650b6d3cb6031864120e2087c0fd4f2b80723c3c3258ee8994b01fc82a8f6300b2158c2c781d120821bb46528b2b0b6e09fc7d488051fca1f7c3bf80e7038e407c01b91eb032211bc8d24f1b8c663c4c79980192335) (ReplayFast.packedGroup 6 0x3a201ec095007a47346a4409580ce22746f980951bea0f3c6a481cd0e79025601384e509e6069c24491f1113a37cc03380951a92069c6fe86e1004e37a41e28def0b1a2cac6c741a7812a35240e58dd5034e050c6c741a782a609b40804095830a054c0aa80951bde0d5401180732439025603380770b5e009c024c37f07a9009e44e8df308ea22746f98067079635248e380271b7a012444e8df300ce0f2c6a48153028a04041328dd4804f069c6c78047113a37cc03383cb1a92009c0d38d8f079237d42b283bf1bde16341cb81ff1bfa1fe440280950efe368c1c8819083ff069c6c78153090e040a0d3c89d1be6019c1e581411a91019e03381ff0e8a368c0328073034d1d1603381ff244201a46f783a7027a37d40eb8dd488eb255c6b541a79bde0ea46a4406780ce35240ff81a71aee01ac90e41a780ce35240d38de9113a37cc4ab87c880cf05440ff804d09da13cc03341a782a211d40ff804d09da13cc31a8d4900cf018c033806900ca35dc6e28def1b4612b42cc84971dc62b743e880b9233a069a31ac6350e7b05146ea463582a2458a23ac1ff08ea35241da839f1bea37bc0398da303a6484223ac1ff00d20e6c6f741ff8e7a37d431a8de9076207fc6b590ab1aee11d40698d4888eb1d1431a8de909ca13dc0ff841d1ad60bd417184f3007600f42458d8f041211d45258c99013e2d2a3a2d0ab1aee07fc6b580d30102352231ac6351a921d1404047c981a635aa3a2c03f1a9218d679c81ff8e7a37d444e8df312ae37a40ff8def22d237e431a8025007201046a48d8f076a32d42c4889d1be6255c6f48563202918d639e8df5113a37cc0ff8def22d237e42c4835512ae37a42b1815302aa46c40519227004609e40f58dc5030a35dc6de8059042600dc31a41ff8e7a37d444e8df312ae37a42b181551f6e42d41f38fff014607ac0ff8dbd006e3fdc3e48745224142d60aa80a51fff00e402091ca92af010c4ab4fb7913a37cc1d5839d1a9237a401c8957881a44f239ec89d1be61cf487181d51bde35247db90071bd20e7c01690ab1aee109c6fc865508aa0f9c44e8df3200e37a40e481d31b7a37547fb90b512ad3ede0ea8d491e7335ac85580d31aed255e2b7815522423ce40f58fff1b1d1cf644e8df305ea0b8c8718def03aa35240e181c91b8a36f439e8d6b04120ea4524809916911cf6015889d1be6197c80384551bd20f9c1cf873d1fed22760a98155242a35ac7db8d7724460d4c0219217245237bc210889d2416008c4ab81d5243d482e90b920b03aa37d2905d21700ca368c0338dc51f6e35dc9148def08420e8c8a881d11ba9227690b9223113a01f4905489d872e3edc6bb92291bde108402d921724460f346fa858d07061f448ce8151030e22746e280b9034548a691192151ad6010c90b83c100d246c486e52179f6e485a913c15302aa061c03a8022a44b00e40525223886a139427b84171f6e35dc90a8d6b227a00e406b8d489f6f488c7db46358c6a44827dbd0ab00da37140a88fb7043e03327dbcdef0b32018485580631a920e940a88df9083e3edc0665223a42a35ac21a922302aa05440378223018d488e27b84e502aa02a40518043082d488609d8d48a42f352406b8d76a42b485406c8d48843b087490b521581aa48546bb521f874637d290ec13b1b45486e2928166a433157c2da521782aa054403680d0a42b018c855521382a205e2908c1391ba9483e55480bd15e5478e2bd803f0796478a906c09b12fd3cb62b28f2ca33f17748cf520b82a605541a9803f0045482633f8674a40f19fc3895205858a041231ac635034545f6022917ca4070ecc1d48de0a4030edc6a151ff8da635528fec3a71a7d47ee1d88d3aa3f3168c31651f78aa218628fac0470d3947ce02a8384a3e3054c0228102a3d315ec8f151e58b161b5c2db51e388160de28edc68b0e2546c60a981552361475e60380f514b147464fb809b168d473602291c6a39735248e3c1411b1d36d66da8049007e34c26dacd3b007a36d28e2c09b1185470e0898162850b07740fb8db90f2620cc3cc871d050a085a3f9c51306321fca8dbc09f02b946ce29586b9024a12ba8d7c7ab0f7146b638285e309f146a627e901c824704740918022a2fb09b48be51a186a60d5c20b519b8c0617ec2ad518f8a9614fc34f518d89fa462a2dfc5bf07120f420fcc4ef09d212ba0fac1f905a607d28c5c30d013205728c4c6512341461e2ef83e4a30b0c0487a517d8b0206728bdc5d10df945e62f387e8a2df11743d751678c5608628b0c1bf0441457e28787e8907318ac41c871ca26719e412d511b862a1fa288cc4df095d441e0ee85ef013e07da881c7eb105a0a7287cc33505f51e7e10c879f085d43ce1868fed0cf21dbc41890f2a13b08643bc879c82bf43cc84e815ea1eb07740fb50f38bee141438550e98e9a1f6216ac2d504b5439e1ee83faa15f1a3438941b5836a4532838c31b20e142b61bf84aaa1230d6c244508f8d16422220dc4e9083506be0d7829aa1130c6c841c50f0e2541ce1ee83f4a0e3143c82a506d8afe0de2833c463095941861ee842ea0ab181c3f45041a1ae10ba2ddc5a10b75408e2d3838ca03f1aa43568d10a03b03d40ad501ba32a056a80cc4d707f53ea67d48cbd098a341a806c5f71511402611d87ac9ff73fa41fb4fed860e)) (q (ReplayFast.packedGroup 6 0x8040e28615037634dc2058d331a8608f42d0864b102e3552036c0671a8a01b42b28d31038a1ba469b406d80de019c6a280d123fa34fc04a854d00da00bc6a182071a9a16848ff406d809a161c3c487cd100a0e0c1c285b50292353421386231a4a068c0368d3281a301bc69f80671a8a0e9c0338d45012a46c410e80d100de34fc0da8587005e1e243e6880507060e142db8149215635342138d24843b158c2b28db4829316942d08d331aaa1aac799402f812a152429f80671a8a009c3ef877f070e00bc30a40d19a8601bc69f80671a8a0e8c0da8095236203440a441b580c2016c10e8d3281a305540a8841f084235340688d24829300940378d3f012a152429f858700ce351401383830f9a1f7c3bf802f0c2a0f9c31a8d3b1b6a011c1b583730aca06446948a4901f6328a068c21f01a101be04a81b50b46353417585a71aaa16ac69982f505e201bc0398d25044234b41528213050e05220dac0950b4635342d38d550b5634cc2a4853f0b0e019c6a2802723621b5c8558d25042601640d187890c661dfc401802f2226185469d8db5081615946a186410b6505265cc861f172902560338d45012a05248fd417f800e43720a4c09500ce35149008095072e009c205857b06f2001c0338d45074e437469f4109838a09ca04ac0671a8a06d46a68589004e054c0aa81091a861904134823d1aa215842da88050efe025469d83530af6052469882070cfa008c01e887511a205fc30a42078c8216242da88030c66001c0268f6f1a7e489c0378d3323da34920a4c0671a8a19042c485b5100618cc0a9815521e207140dd804d1a6e34cc7b78f371a7e01cc696409580ce351432085890ac216d440287df004e02547748d311a420524103426980ce35140138201005e3cb4698423d804e15e46a680671a8a350c32084ed09ca14d4373852f04d232e468b8a81100a0f643bf802f16fe05fc30b8cdd0d16027c1be80431a4105fe20a80991a4104260338d45036a35342c48027021208040178d310efe15948094149804a011424d4109804e06d46a684b500ce35142c887df070e18542ec86170e0e20643bf858902a605240a885931006448c259863f0dce19441a58563165634a48be8d3102fe00dc44e87fd0c6a47ac0c88307047a13fc23784710496042469081ed1ef60fac292833323c119460338d45004e06d46a685910fbe0e1c30b877f103212d430a87070b26200c89184b30dce18fc2c48d3b0cb6001c6da80471a52445469b86511a7e0efc1ba868b1979194689181551eee34940df8f131a6512ce0338d451aa21b840338d451aa2158401383870b1212cc69d86510cb619f601280470322095c694465b807a11d469f8ee31eee34b40358d24896735442b0815309ca13cc1ad8473165612cc244867d1a5200948d246519a7634c46da8ee704c6092c237867c870f102c1c3459380ce09a46a2459180ce35144028268896b019c6a28589004e15742bd857d0af234ec6988d51012a201431f90c4812b00dc4ab80951a51126e2098d28872339440d143879a760f9c207863500623482017c0671a8a009c0f5820504023484698802f0fe9099644b80bb12b506d6869802681d309fc0d2406780ce166c3a240679a9a070c03380270cb60e1c1c881b50de603a469b8d331a7e13b417582f109e634b414d84ad04fe125c1328c50836b16740338d3f038634cc03080270cb615c40aa81510bae0e5c0e98d37036a350c20f865122a2082c696806b01a106d601385710cb616740e98d37039234c42eb839700ce13b417884f302aa054435180c9019a34ec0358f35036a12b48728d5087230e1c6a681c31a66019c69f80270cb613b417582f109e605540a88d55072203240358d2d054a12d4143849b0c3e31421c8c1c300ce03a46aa8d331a7e13b417582f109e634b415284b5050e126c62443879a9a019c69f81c31a66166403080270cb615c417a82eb1a4a08841098591084e3a841cb81c903a61e343e783870722164c2eb8bc30b3a1a9c6aa45938dde12546aa43919a6e34c417182f11aa209c41298b8c80cf070c013865b05ea0bac3fc8fb300ce32d41104067804e1fe41e183911a9a019c3f587191aa9019e69987f91f66349401383911a9a084c02c859303461e243bf83c303a634dc2cf81c91a6215c432d85d709da0bac17884f31a5a0a6c13f8a0900ce001c01290ff1fea354437784ae80cf009c3e080671a76348404c889c996b167c86947f98b3e009c32d8d43196a1fe4692842321a6353265ac7f91a8634cc013865b05ea0bac6928cb51a9a08841098643178132d62cf8744994b01842c849578826095c795489d806e15bc89047f980de42aa103c155040d1f4630780a28f93005c89a47c1879247a23a2d199004d1cf6327900a8ca316647fc4207840e028a31ac56306c518c629f918888eb0efc8f443918bba168c3288630851f102c3e142658c3e312210ec21d1a4907fe102840f0151072e63e872b19f1019e207913c807b054c0aa85530aaa008a013c067113a37cc31a8d49078a37bc1e78df50b1a009c6f4803d1b7a15bc1cb815302a2072c3e087df2246201477191e522aa368c6ff86ed00ca375414781268397019c31a8d49004e37a401e8dbd0ade00dc1cb815323d632942378d8f034f00ec08140e980d642aa04ac7df0efe) (ReplayFast.packedGroup 6 0x63413a827101e609045cb81910efa1d3c00280c1022e039240cc30d0132077440c8d0d996a07da2f9c17d0be6085611a82149a0b04947db4d01997229a267ac2ad068517ce2f9817c98ab346c3938d188be731542f94b6780d6049a2f9cd0d0626052c012904319ea2e0c846830d03ba341411c8b670be62e0c0ee8d0096cf0c343b2879302ae2d9c0f94d05861a09c4139818d01e6345a67acd0d0626052c012831119ea02640ee875b0eca1dac3ca81f3031a09c411c83310f5933d68218cf498ab34341898025208608d462a824104e209cc0c680f31a0a2e0c846830d1a61341618890850ed61e54869809903ba07ca62acd0d046a0c4c0128d4d03ba315462b832901320c340a58d0501e6055c3b2876b0f5a1e5411c8dbd03e531560ee8099061a052c3ad87650ed61e540f987fb031a315413883291a593536821823521c92d3603b807b03b217545a64d3183ba345e85a815696cf03cc6a6421b86521e6410d8b669a1b08d47b74d038a5605d2680c3290f5933de2e786fe99eb1c7c5c04025804a05f2672d143000e453a65cc331017a459a012c0250d1a32e454182350e4e2a0265cc0250d2a1a348218cb919ca43fc11a8d0303ba1d943cc8cf7098e33d46804cf79a2e33d619886210431339605e8cf5098e339265cc0250d1a2f5c11a900a882f144420b49b78892038a2f9c24118ad009611a8025042b43c454240259a6208d489a81dd0132009468c83310c42085410c87991bdd08560128cf71a6100960bd83391a6208d489a8099061a07740a5831304961d6c88587650ed61a443cc87950ff607dc0f989b9136e34042f9818d066212e43d68d0d047209bc01282151eee067c03b807b03b2175465c40258a5602bc05a80b102ea04940568f39004a08fc893d127032144d682190e4a25b14ac0928174a243169c3605115817a2d9a698c677208608d469851118c46255a6dac43b1029340e24d8db50e4e340a40cc30d0936206287fcb81046a1c9c5bf4def8ea237bc06f50f18e422a02872cb8321a71c845bf50b5996a07ca698cbd9142a2c5c5ea8d310a120c442f68fb38ede3eca7b7cf6f17b1427604c8f76a13315e42b98660a11b2e0c04c8a84a11710ec05e80dea08708bc0be501da0f2038a809c503202540562818303202703dc0ad4bcd978e12e45e6500f801e00840814f2b8d1a09a42f3864d07f616bc26b8f2b0df1402e3938bd49fff2a043108a149ff3026c0ac4ff78622058a7fac31121093ede120829a9f6720c43854f7b80ca049a7bbc23d20f2036a7b7c72117a93ce63908c549e6f11240704f3580ca04b2796c29d1e571a9438e4ee9807609d20d7c1b10539048609081ae843718ac10d4cf7817a33da773c6b9024a0a7a771c11105153a86292910c9beb10f4070421b817a086a3c0c0f31be919ee3c0867a9ca3090c1384dff8c4242726fec3191b4537e630382689beb024c0ab4df38ece055a682c099029637cc0f9818d04de09d411c86910f5a34143b2849a9be7052c3c987970f5a41fc11c849b04e61a446824def888233da6f4c4410fea02ec6994207888e13fc1034dd5a32a058a6e2d08b021536f60c682709b6b2dfc24d8d009b5f110406f4da38c0a1c526c7c30302c535de19287f49ad7175437f4d518eaa1eec1a14d4d831a09d26a4c3f3204d350e26e841a904f14944134d33a11a1dda3a5c74b0f2d34c658b875b142934b611c87ac85130b6410782889a430cbc0b34a098b5e1932062c0c51411333e8c28cb58f2a1daa468c8d10ee5329e3cc87648f9f14142fb87ce972b09cc13891f105f528260618022835703140d5822092af0ffc197909c91a31d5c3ad489d8ff2001c01f90c907ad079e0f38220905b010c1ec48278172059a40cca7302c6333a0f2c2fb212607942ad481780860df23fcc3d907a201a486447f58176148c0b347cf813a1f3621d90e68d5717dc355478d83ca3fca3c4c11b0a3e05923adc50923151d161b4848e8e771acc35b855a8d5702740fb45a581e608e413943a38a2a16920a4c39d029101361d1804c8d47163c90c4561873a329a036c56100d919f628f91c28cb70c2480e465180d6473a320c053201d029e02180a68b27053c3ad41df829e1cea072c14f01c9060e0c181de88270c342c94269863209a211ec31104790a361d99192806b00d4209425d8b460a3202fc05f04b9183e36b9042812b15fc04a45d9862a457a2d5c3cd222101d603a882c8b4b1c042058401225a1fa22c9c507236d16462838767236d139628080f70622056a25ac50d08a214d2259c3010685126e281918a82c7141c0b144218d2212321f5c1671cb603821c3c51f022605921c1c32d21310dae1ee84ff09b509a63468710847b14240ae421f946e026c62e421d888e037a103c0df0ea21d4c3b887d52032059a0dac60f0e29058e04d815c8293163401685630292455426384bf104e47aa0a4c02d100a200c3ef912323d612e48f940d18a4643640b14095808e36ba037c113022a2b12036c58b0d9e16da017c02f02a2019e11a8178809b01847b7402f80ce351404a85870a9a01bc69f80d1009a47f4036814922aa2014401802f0c66448c6a18383040e10846a68d250b4a16840358d331aaa455c696414980da01bc0338d45004e03448fe804d012a152429f85630aca158469d8d311aa2)))) (q (q (q (ReplayFast.packedGroup 6 0x10a210ac51504290216042817c8437141c3e640858452021210cd0b302ad085e18a8712842b182c344870e840f145438a87130bfa182c76f4085810a05ea0f9c59f0ab5076e345870e833f001c0654085810a05f20b6c33d2259045e05e8db4810b045c042823506922c5c5bf8a01000a2c9c184831501ea05b4599823b0556067c41c85150e2619dc12d87a720fe1c9c13b868b1701067e0028b27055608ec07a8b7f06620c240a581570eca1dac3b4821b0e4e1eb43aa87a5033e08345c0825901b606345a6416d800a2c9c5008339062a2dfc3108309029605443808707040e20e428a87150e2608540b681db05f6091c0f988e8842b20e40028b2714020c2438387650b8a09da103c005164e280419c80f516fe1884184814b02ae1d940b6820702a21c0419c831503b60bec1238005164e280407a830902ae1dac3aa8b7f03e62d6c223911501bd07ce19c8315119e054438090930a2a1c5438985fd0c161a2c2ad873b16e206c425c8a83054105b63cc883306621eb410c8217047202bc0cf912d053a08545bb4085846a0d240f98a1503ba00145118307022e0214518823b055605b411f8a15062a001428a8a23146208ec19887070e2a1c4c33b82850b8b1a2c4744285944629cc08280f91b123b92127c7a50eb105b67ff8a1506622a0418a824f03ba36e40678dd8810b07cc0028117010a08fc28a81510e020c5419c90930e0e1c5438988e90bfa15e428a8fff1502288c43981510e0219fc345873b0ab629cc08281b101f20a840b68125090a100c53480cf08823e72042c1f3150228540028117062a093c0ee8a23060e02140fb424f8bce17bc38a8a5c83e7045c0f9824f06620cb45cb424f850a0d241274285862a00146108b8f17ca18842e281dd01320c340a581f7050a1e5c268907f2315093e04c830d000a093c5cb823b062a0aac07a81570ed21e9412d86770e2614545c141f3822e026400281f310320cc45c7481985ae0c3418a833117aa03d40ab876b0f2a07dc2f385ef0e2a2ee20f9c2bf01320c340a58315067200140f98c21171e18840ee85c503ee36e43c98797047220cc3cc907f042e462c0cf84d11e5917162f385ef0e2a302a0f9c339057e0c5404c830d029605443809093000a093c5ea80f502ae1dac3b481f30eaa1e543d281db05b20bec12385c5015e44b447586771032096c15b8bd691d71c4c2898bcc90331a2c5e645c591d6037c06d8819089201dc5dc8bab0e2a179c2fe860b03ea156c0c685c503620762127c099061a052c00281dd21ca07ce18a87650ed61eb43ca824d03ee07cc2f3824f0e2a446c5c1c0a90a26041475e4a85817619f208bc17b02fa045c11a8c55150a423468c8c57170608a45ec4b83800a0ca45c181dd184608ec184814b01ea1db40ab4d19950a42341658b8304522f647b782351a313dbe0ee800518460c240a583390c423dbc3b290e49edf0cc441987990f5a085c11c819f1022444414e42158d4a442a08bc229022e0852042c0850f251fee14e819f042d045e11a8116849b0b6412681f2822f434c3ad876b0f2a1d943cc80991ede07743fd8116a1a708d4869512787023832888c6a51a1e442e28e871ca1cb03d40ab47e1a1ca1f8287fc0fb226543c62b986a0a1df142432d50e5a35e0d0a347c68f0dfd42f6184850301f6056a85ac03b02011e261958788a10b14fc34d50438ed21e9412c500ba166096a417c82f20fe196a7dbc68f0ab53ece28483111f6608f27bbc3c509593ce629281649e57006c00680a484ef28048098b708213042413b4ee78aca0642002c00502f9396e3738ef09a9b001c08149e7803a003c05148e991d2353439389e69bff149419981649bdf0c6434a85130e2d36f6199921a9a9b081c85e40ff86e603fc8664d31a2b60202696d15b223d346e1908342800b08a40024d1786d24332362c5a90d8924fe392893e9a0315f43094cf38d5a1c725e3c51106d212225cac5490c252a0e0928b7693cf026454048e99702026454148e5863242ba436c51121dd20e611f8a0101362d6a11fc0992289053e0a7823f0f5900168ec8004906f11ac27c4819813a0872408c33d1dcd1e7e2118ea88e9f09bc2c082728df30cf414e46318ba21be22f9c331017a18ac290843b07ba1e7a090c33d024113660ee9110840f1c9c5c041df866202e46ff8826822f32e467940e5900a16ca060c5d10dfd02d6290883881631dd43b1814680f320ec38e404f8ee200ae19987f4804b396c06d400582fa00142f9802506321c4c28a8a5d046a2a0422390431402027405484fb0e22179c3f98a73142a1c0419886210056279c19c804f047201e477a8eef0bba18c43174079a086280404e872715061fcc53983310c42111c438886d049603043a887930fa6204406f80e303ea0fec1fc8f2b016a02c403c8139027e13641ae883703be449a060d04314020774042c7991a01013e1388b950336178430a400582fa410c11a80050be60c6401287f30e221c4c2f384fb0a2a20645bf8b5b0136111c82187f316e20cc43108727170203dc7fc87650ed620cc3eb88131e5500ae05c8206800b410c58b823517aa026418688e911ca17cc18c802504961fcc3888713178e179c27d851509362ee43b2876b088e1d543ca87d7102a0fec07183f903ee07d43e684d9010a013c015835d05b2) (ReplayFast.packedGroup 6 0x200c10587df224618d4875843b0906373a074c63901d219146eb405f8e0a1c0c0c2835500be374c2bb81f280bf37040c28051038e34e4029806d1bbe165c17982ed053a0d541da805f0b46376c0cd8211a18a069631c863b01d2375a0cdc053016b200c31981a30c82082c8d7405f8ac6165c0e38d39005a0d2c02981810e0a1c0c0c2855b0afa16040cd8dd71bba017c332880510061ff43ef86330bb6206c0d18ddb1b9e082c410406d86aa1c1427a870305f213ac27187eb0952169c5c083970d921afc2ae85cb04f61b2c0d28dd280a3071c02891b680bf1c0c3808563076a16dc03686cb0d363772028c1c900a202d42c680510e32014405a8211051a017c029911d077604e46d386571b3d0a3602f80e9051a157c09c8da4851b1b642c585b3100618cc14691a30c263722146c21100a6165202fc6d90b1618e407485391b8e36546e4855f0c2616dc401912300be0a32309c3ab051b0a346e145398c7203a436c858b00a644dc31988030272369c6d2917507560a346ce40e98e0a1c04074428d8e0a47e205ac1c9038e351c69a8d2f0db202d4146820f1a9e168c6a083a70fed0a368ab863310061e2c3f882810db2163c2d985391b61083e38287010c7218ec6a580e98402340205ad1570c66200c2c781c70e0a1c0c0c291a91a7a158c8aa85b31a8218e41aa855b0afa352c31d862d1a9d01460e482f305da0a6c0e3870300a202d46a38d351a5e355c2c783610b4e18cc8d486c1100634f43659112816b084405a85a7041d02d602983550e0a1c0c0c291a90ab615742c080b50b1a03a414686c881d336ac70186e301d10a362c780530e0613ac27884af0d821b2c07485b71b3636a414688048b1b04e46d0428d8fbe0a3205ac3bd0766379a028c1c905e60bb414d81c7016a46a46f180510e0616343098d471a6a355c69e827f0d82158c36581a48c2704e42c6c7031b4236ac6ce8d9b0b1a1b2436084930d960e148b69154816b071c05a8d35042304e46ca40b5838e02d42d08d57041f04e46d540b5838e01440e482f305da0a6c2d680b504fe051469740b589d613c4256858723ce18cc401853f0392071c38287010d861b2c108820f016a088c11586130272351c6a78d4b1733157c31d85b28423071c6ce81391a8102d636186cb0b0e479c31988030392071c10780b50c72084409c83a71a8d08460e385371735083e3658d2f1b42369c1d59104816b2e6405a81391a9d02d6109820f042202d25cdc1391a8d02d631080b518952e663808b990e422e6a8dbcd39027636626f1d1b71a7a0ea46f151b787360ecc6a051b18b4e12a436451af900235d28d4c7050e0606141a985830ab516362c6858f1b851ba63749154a34b01841c851998afe450a8aac563073a45528c9c58f0b6d0e462c78390a30b149419883ff0c561de403c44d9817e1362857c3190a1e42ba252c4a5204545f635c8126a2631664898517784ae3e0a0c9c0370325459e16e82df0fd601d414d515f8a4e419a8a8c50b1f721222288c5110911453e0098d4ca0371424188901aa29714348bb8534a28b0c5438851438a16420289acff5232a0592899c65b232a0e1a896c60503b544a618a8da2a22b167c1c65111817e41027fcc30902b506ae2838ff882930cfc0d5405580aa0522859c3032165302e18d8c0aa2170c248d4425d80e6097278dc06b1e3516461868590a20701cc8814b91865a2e4287fc30d02b942ce18690b2a1cb15fc1be407180e2452a690c0b91a41205e00880070145105620a8816a1a707a42f240eb81d6040a859c3111689423627e8814a08715f430c50098aea46f27ffc6a9145d3fae7078e8f07e639d27dbc54323ed3dbe301860506f93d6e0c2818703b13d1e04d89d69e87002400380c683cb0c5c0f24d499a9240da796c57b06e9205e2bd8816860b0c0c1808305140d277e04e809913bd1a662bf86989dcb026c4fa4ee38a9614fc34c46818d023eda0edc51303b536e60a88db902e93b7e07d904321791a6e2c0869a9bb31bac36f8f469bab1bac3738f428f9328543e4855a9b7303b417d4b6798462d9a6dacf5d0c8a3d8268cc63f0c7a3d6a679c8eb17c903b614980ec98af383c0a08ec28fc30c843f0419f8012067a62ac009000e0322611c0190026031a3e4c7c9003a031a605c60d0d121c42076c0ed17cb19c41244b4d8a4202f45a64bd98612140c7f54bd78a2612225eac09b203a058a3fdc32d0ff52f3605c83ea904f0cc44134bb9a1ae10ba5d5c52b22d502c60588164972f1ae40944b8f847612025c1c3150eb103c623580f105e613e25c0c5a722512dde35b86fc96e3110c07145c58e3a1a942e24b5b84760aac7714b4d8c5610ba599c30b0e152c9e2a591708e971d2c0fb4b178556096a541c5c30df92a0688b86a094e737543fa4a698636481a52ec31b05f51f8615487e0946308343d64a238a3610ba240c309090242f250ac01b002a031a475c0190026032a145c2ab05150ca6194900891d342cc32d48cf861242f485990fe8ce719cc235824890e7091c14e48078dfa201c37f48398032002c05248198032029212cc2ab04b11fee28e8cf285130a2438e41b5863606d2042c08502f91e5e35c86fc8eb3144c8ed45c585b208e43fd4085845e0212217c3dd087610ba240c0fb20150a16240810484ef1814387423f8882)) (q (ReplayFast.packedGroup 6 0xd640d241f3818e05c4226897f132600d43808017001e007406488ab017607cc89e8d59013621e2017c035018e05c4226850f0aa615342a2801706ae0d643168201041213b417190ab0fd2179c30a802f041e35ec0698d6e841f187c31088e1044a083a104c70103e50806380800f227a07ca0b8c0c7006a066c4b38455036a23044ad872f125608a446f817709b2225a063c0350a1e003c1ab8353003a031c10087d10831031e2a9854d006a18b4287819b0a6a14a40b8820912ce256c4aa88970c3e10e4063420986aa0d4c1e981d500b500d60cd8209006a082402d87210e4e17544ea42098336016c4b389cf0e3e17544e440c781763d5202dc35306aa031c1ea846104ca074402d817710ae1cbc43c405b818e11842a9854506a60d541e8844d07aa099417c81f30e0218442a6862d00020bdc17282f3002e155c00e80c900b60d941dd8209234e0a0413786a10dfe1c7c21243658aa61514308854d0c5a109a17cc43500ee0544421886505eb148c05d833307d509961a98355018e0f442998461089a154c2a282650e0207cc0a882e30fd21854117817884cb0d4c1aa80c707a211341ea801d244a11842a9854d0a8a184413282f503e60b9417b80010c5a08241dd8df71bf635b431f920c85eb0d4c1aa80c707a2113423083d5003a489413285530a8a184417182f5004e0eec0e3820884cb154c2a28611139e262404d826503e6009c3228d6684cb35b43228d68818f031c132853503362174007801701020d541a9801d0a1614344af900f12aa029407b809b1d823afc76280551c090996132819b05f224ac0bb8897001e005c040835500420d4c293817112c604a40898e191e4e3c8c02a8f20818f09940cd82f9125621740bb8897018e07cc380896f1b7a0c4428487730eae0d92063c26503360be449581770336217400b801d045208bc06388c113ce02646ac426583360be4495817704c90be60cd82f909060d04909448383e61c04392896e86cb066c0ad901301e60d9217cc19b05f2256a23cc52709550be60cd83270e4a1cac4b7896b0a1e42bc17c853511f6257c294889710ba42f43b287710fe906960a881a488c30d541a9845307a1109e45a89cf1332187c05d8db4884b27242f5898287770eec4bf85f711a50eee2f585ed1189016e1aa83531af237c46f58df71bf6375c02d84270dda15821d5c52709590d964af828186a60d6402b427d8a1e08462938534834b14a427c4171802e00740b8419b83360e5c0d2419b872e09f4108835306aa09ec32f819a84f70ea41de83b3208d0846140819b04220d941d5827b0cb213344de84c11352144c88d873112990eae14085d104f70d541a9827b070b0e6c1d38e7685f31a2c17c4365842213241b289bd13860d4c140819b070a0e6c1d38e770cb2195473c8e7b0e121c6473e86ef1cfd0e161aa83531ce60ec474186590caa3a1474387090e323a243778e8a86cb0844264871f13850d8e3968723139d0be61a9835917ad0a364d2872d133d0a061cb827d8336115c108c35306aa378c0cd821107360ea469d81f284f739cc10bc3b11d0508460cd835306aa378c1088d3f03e508460cd835306aa378c90181f2841f264c397893483e70d5c1ac81f2840314348d041f38a6614c427c419b83360d541a981f31ce60e8473a41f3875a0e6c740419b8766066a0d2c017001e02020d1c35506a6114c2e983d08343026c7fd419b86aa0d4c1dc83a9208900e601c882c8303162c1d885630dae16c2074c53f0a92185205ac03f0f7902262878216810f34243928c8481071ad4255400183760002035c70300c316a435f4001838a000202fc7191a9d014e381912080a34384328400180a6000201ac72112dd000600081c70392351a016c7050e060d540f94001805a01440e382ed05e6017c0298d351a7a163c2b180351a82018400080591a4e0e5414e8d570db20a0403591930b660e5c10784791a9d01ae0e38d570ac6163c3818701100a200c3ef8633103a0684105808709261abc33283b11656354c8f58d2b0b020222030c1c7006a35042c787031c02200c319913723ce355c13d91b0806b071c3748563073a01842ca8d570696163c0c08d1f021a201440188090fbe18cc89181a323ce0e14875820b04f609f4249851b22e6353c65284250c4e349c3fe806b03f63c4c2308d23010600c43a091eb06c613fc1b587ed0b2600d4333408988de09b4350406d86aa2e0202fc02d028a017c0e3802d00a234d403081c72352161c1d386ed236a355c2d08d4f041e329429b8d27100618cc8918f33034602241c2405f838e014c6a091a90b46353c2758583030a0d4c271870509ea0be45c087191aad014e0a2802d80a2071c17682f3030a34e46e08053005a372c8d4805f1b9a01b42cf85a3053a374c6ed81a52352168c6ed859f1ba6161c02980b52352167c6e983bd06c9017e02f81c91ba5017e0168dcb2352161c0e38d391b82014c02883ab01d2017c6e78365100618cc89181a31f6a082c6ba806b03f603646b2405f87561c14380805f0d46375c100865d1a01017e1d58053100618cc89181a3070a082c24984831bb6329478d8d74805b37040e38d3900a2017c6e68599073e07246e9802d1bb632946ba821100d60e7c2cc80530f0500b62b181c71a720e7c2cc802d00a603a42da8391100a) (ReplayFast.packedGroup 6 0x106e006801b014606d479543378aaa151c3ac81db06361852141c50f096a1144302841a84ff04346ff420d9aba09446b0419383260834153818703160a0c35c829d102209fc4444283854e23cc02d83150c4d09fe0c9820d054e0b7418f827f0eca1dc431d81870922043479c420d920a083419b427f90960a0c4808193054e1c040c4818b0c6a0bec13f88f5066a18ee02d88f28c6b064c15382ea84ff126c6c7827e8507064c153800d003e040405541938506064c4828337866e1a2c25c890083270a0c006801f066e064c34581068327143c14489010506212c07b916303250cde04481788507143c006801f041a0404141890105131a2c840428382ee23d442590150eae1edc19384b30e5e22dc838890c841b2414287852902ee23d429a820d097a23e2106c453041909fe45b81b511f90836397890c8327061c7be81851ee2362c287820d0fd2003405589010e0215542a3801b0972131448288f90a4e14d4229844d06fa18541f28f7f03d613e42b781930efa448c8988f81093e0f0c37e420d801a007c17e8315109623d408080ab120240543ab87b7064e0d0a055c50f03b61a2c24786ff091a1f047dc405b85d6184c02d80ab11ea08348498701049d0836106805b0c2602ac47a884b04fe007c0068101067e236c19083030296061c0b5816f0512240407b90151efa3d9c78a8765050628c2144c759049f1c94488420d82f202ae309805b04fe0bac0c4818b01560d1417d40ab81561c0431a40ab802a007c09388890222366202dc27f05d6016c0558853068a424c380887f0e461c84437887502ee08b450a883f109202e46ba40ab80b609fc00f800d0c26040419082ff047600340c2801b0e5e1c94398887510fe21bc6d190710eb2143c055884510ce1c4c07c86771b123dc475e825b03da093a0b9c72510fd016e07a801f001a184c080827f03120bac0c58d8d05f60c7c0c28f710612052c11d854f0ab205cc144805b119e3fd439187650ed21dc43d687a51d42096c33b820d1142229c8a186c90df508360c3820d1ef90a2613f801f001a184c08080f5030a3dc40c38f7d03120bac0c58d8d05f605cc18f8309029608ec3ac863b0cee1c4c27d850f0cb61d943b888330f521eb47508289041b0ce419f816f11ba083478a4289863e061c7be8015003e049c44888a71ece0cdc28c82870512221a31dc30901ea08ec12d84810f4224dc3b883391d42228202dc015003e253c19c812700b622c20b9c31f06121cc439781730f6a0d0a0b9c725063e0c240a5823b0ee21eb47508767061203d432d90bd02ae13ec28381ed02e61d643f48973118e18244d04173916226fc4c289cb02e612d213fc01f0c260bac00a827f024e189c19c90930e02189c1558635922205dc39189088c4f0aac15688f484ff007c006861302020bac0c381890316050c13f82fb05560ab41a288f484ff361c13f8d8085d7003400a801f02a2184c08082eb024e189c31a88890222365c0a18d7e8c6b007c00a815105d6049c31a8d97026e362a31ac187030a18d41288d9304fe36b231acd8504fe35fa313c01f002a05441758127001a184c080884f11e603d4303cd8b027a35fa175c2eb02a2061c00a801f0316181a309c00d003e062c0c2827104de1a44081460785362e5c14e45b792220acc4a745b585ba0a6a2d8c87b01322352145c23b051510e621c9060827304e47238fc3027e3daa09cc5b11c6a04e47c145b1826a04cc73345a3870a39ca2cdc4610a8a166c1e845998022001c05245958a160da486184ef0915164e280875c8703146c21e8381086101261ee843b0eaa1f5c3a480dd07ee10ac03b835b009116362b990be8b0711ac08e84ae8afb3cd4005911e8ac30264686918c8ab712348fa848888eb143c293853503b61a2c8a1835720ce011c23a455786321c4a2a9d11107fd153618d8a6918161fa42ff84608a8b17742d184608a73445c23e86a081b7036c83c815c899f173c37b41e58a4e133a007c00f03c913d60078680840f003c10340c5801e031226cc00f0e75048e00781228983003c8cd4483801e44e2085c00f02151186007855a8047003c0114427a1ba15241f24425857a43f220cc03f06ed0eee023900884ab00041dd8db31b7e09546c143bb9b22094c12b8d8c8723084c02c839086cb2c5405d8a8c86c70d8c315861f179d0d8e5df862119d90d6629f86be86af118c244435581ee05620afc311013e057a1a9c2ef05c209ba197c00b22b109ce3348872801f003c139817c85c70cd4171428d857643f2139c235001e0214139800f010a0cbc5c184c305190cbe0078085046a0d8a17cc72301090b8e15d8ff085030ccc1c342738e521cb44e44265846a1852107c0f70355082618d87e8840302f421741f3865e2f320d2c7711a41068e18d86070e21066e18d905482e3077405f8956819310e487340c78c0e446a02dc1111ecd00be189802e806b144c245402f84820aec139402184820aec00ec3350535003e00781a3005d005e3b7836a801f00bc02d865f0336003c1aa8021002e007429a85170a4e14a44b180c9112e256c05d83331b7a1de441d812902263c94791841f092a1c72007c19b12b6066c299850d12aa21742858017001e00740528081201e026c21d8c56805f031c01a81a500b605c41e7802f03e50696287870106ae))) (q (q (ReplayFast.packedGroup 6 0x151c2aa800d0036028c2a7855902a21f24157801d803a0be22d8c235003d007600f8349068e05dc00e871f11aa16c4468887a8c2723bc391871f11ce007447642af91de235c43f88b1013202e46ac401f802a0abc4a7863b003d0abe11b80150c7624fc309872511720774429875b0ed618043ca82af1259184e39288dc863f142c18f401d8c260072333c33f031518ee398863a8cab0c54103464189d2139c88787811a2d1196289868b03b6180c2fd87130dee0b7c2de846508c1189e2e5868e8c0312d42c4c52902f1105e23191b2825b113420b400b8016001c096417b887e05ea1aac50306a9057e283815e870b0ea41c245838b122e62108c50b04210a262898288883714ac2c1428d866a0a321abc50b06ad0c5e300878c861f0f148bf42eb8e023712168c2ff0fc10936168824c855f0c3c355425586562d6a0c9c2470ce9062e3808a5c830b09540c24015802a062a0bdc0bd2119005600a82eb02f5062e00a817c831308d40be41878612058a00ac1870c8200544a481930c4d00560c98349031219042a78547001a0054333844d0bae02047ad418983121c0418a818b068a0bec27682838a1e14d20c9c235030e214c20d8283125a41c445c84130ed61d540c98931211608ac46e41938caa064a0c3c3410c821a8c18c8317054e0abc0c38178855f0abc49182a9121d16c6476882711590c5e351831905fa0c5c8388641064e0d0c3db87570e5621ec48780f50b61061e16e86410a9e061c2ac818b053a0a6c09286be8d47143c18b87e90cba1f148e9469b88da3eea340c0f51d790c5e32083168ccf15542a385d9045e1852320d0af00390bae0a8870105d50c5e395872f1389007e00f89be82e70cf4682401f8c82199c00f852702e6007430982dd062e1c9419388d70e5e272c25a89850d02249415685908d03061c0c586b90539199e32082c900390ad688c8534855f0ad415788f28cab02648e2401f801a0054320801d003e0a9c39289b30e5e272c2e88f5b010235ac34884b91355099631b8660803f190400e854f030e15640c582650d4a1b2415e861305ba0a6c00f80150252007430983170e4a26cc28e88d702e6007439283270c260c5c16e8187001a062400d809901463bac25981690f6a3aa4419871d0c3a084c11088ee84cb190400e82c9003e0054320801d04ca04b432a8725136507b60a587b50f6e1eb43ab81ed21fd195639289250d5a04547e34265830e0af413282a08c831cac39289d084ef145413b463b8e46253a31ac09902ad16c62d8815710f5189e3938944875f0f2c2474339875e3cea175c339062a424a152c2cb1ad509960c38015003e062c09486f902590956392863a849f21fc3908874830b18d44a7405b817636ba02ac16102f1007602a8547001a062400f85590316093c0bb810100b61a841a48347068a0bac17d8255120224444258889066614940c29135021a044400e88f280b7007c006824f0202007c00a817704ca04a41528349068e007402d891f097a245a152c01f002a05dc1328129054900760c3818b00390cde7b381411c810a962a781870ab2062c16590b1068a0a6c36442658a16149c23186550a6a189c245424f849e0cdc02a82650566149c392864110fd099619b8527054a01544a789370a1614d413286550c6a153c00a845321b919562938015003e419c8be81e48c4f153c00a90ec84cb0cdc152893708c6142c02a894f0616003400f82650202214c48a848d01ea189c11d867720163fd22dbc6ad05150cde02a81790a520cdc2db887f129e1906181832706861edc3ab8d8f130a12d431dc72f13950cde19b872510a50cde1528725126e142c0bc85290a6a0cdc31ac72112890cde49d854f001a005400d84b508a6029449689312192249c040809b00f6449a152c05502f20a9419b82650e4a12e44d9433780aa05e4152872500aa05e415289110b6e21fc4928309202a0c843b342a591ea214c4a784b91276099448a86270476233a132c18703160cf409286b90549093e02a824f11e908362858534830b03dc07c884a80ab01540b0870102f20c540bc9163068a0bac84940ab970605e202ac01f001a04042878055107e14a429a80ab030a219a0c9c845013a217a0c2c50f0a5205dc4298535098a2164229872f10e902ae31a833680ab007c0068101032601540c280ab02f208bc10640ab8326007c0068101054e02ac0bb8627054e062c1598915126e204425c893a841b15542a3817904ca17620c2c055030a106c0da863b041a143c3808189031619040bc82ab062a43e44464641801a005429481770a6a113404082b301ea249c03d8e048c770264159888302ee22e202ac41b0a1e003402a80ab01ea3af404c809b0c8206d4441863b0a52194622685348c832264461817720e224b4397897a80ab190402a83378a1e151c006868b091a0cdc24784e706f20c7e229853480ab190418487010312062c02a809901362264461897302a20c6c85e82fb0eae05dc18f87b7068624b202ac547001a19041be855500360f940e8841b00aa0b2c0bc405581ea381409d8eb71aba143c380801f0ab214a427c846d09420152320c41b0a1e153c2a3800d002a06d48b185290a6a113404090dd0c6a46f431d805581ea38147608ebf03a60154762463b813222f426288c68c6b076c345840b091d) (ReplayFast.packedGroup 6 0xc9c1a5816710fa211c42681db056602742f384b321d20fe20a6c327029a1bb43d8c71110c51e8639289cc8db3149436c414d912a256419380bb087605323c6c8b30e22265a3c1c3250e211e0625e84cd136109e62d382788df3046439786f912c91df608c872512da1bb4440477b86ee0dd40038f2e8e770d0408c873b098a216c0b384350b12143c392896c8e7704644ae86ed10d11c4605d814c8df321dc376c44302cd1ba61ba8f2d0afe1c3a36bc16123a51a3e213800906f109fe18182b30ece196a08cc11908a61a3c13f8435089a25f40b3887685a30454168468f8e5e09fa08cc1190dd2210436b86e90d1e2202374c6d704fe0d0408c86e91166143c2c446e98a520a0c29486d70a6a143428589870e2226b2371c1d303a20f622c4c5890a690b5616a83428daf1c9413f4613848220421fac7571fed09fe1fa81190c261b5c13f8177116509fe13f817702321b8c451850b0a6a0c44284814b06a20d3c28b87af0eca19047fb889a8dc70464284814b06a20d3c27287650f5e1b66290889e8daf184c4a8893310aa14841a58351069e052c28487af0fa61b64497843b0dad1b662848351069e052c3d7876507ce0c44284823d02b6024c07980f70db108fe290834d069e187c11f46d781360fda309c3f50c260464449868f8a520a0a309c119069617640bb85e7113e184c8389129110a226c04e843b07f21f643b784131081184e0bb8119113e22a42208177023222a4287834d069e148430f84290fba1d5c39388af11ca2e0c44588a3217a21021fac119086a113422983f50c2617642f381771136227c290827f0b27052c2c94613869a0d3c4978933128e148430f84290fba184c28388548c27184c0a5885487eb0d2c1a6834f0d1e2544497893307ea251a347c351069a0d3c34786d7130e25f4290861f10c210a40a585091e1d1b5e0bb834b069a0d3c45988a907eb14142f5861f0a420fd48a484288d1f265c390899084ff04640d0c1771081059e1a5834f1b1e141c0d0414d869a0d3c29190d902cd046608c8525069a0d3c0a68435089a1bb44b8414d84fe143c08c85350a4e053434784b912ed1a3e0a6827f0a1e14d4293816109722634371852506660d341a780bb0fea1ddc3a4842b088212e44d7414d84fe143c29a852709d2139c08c8525066605841a6834f0dae02ec3fa87770eea1d243a3842b08821a3c4bb8975029a2e0c25f89808d1f1a3c4d186e3a25205e236bc97113161a3e0da87f31a2e203c887414d8a4a0d441a68977125e25d408984bf0e5e12744c0897d0d4a119208cc27f0a1e046422985350a4e053405d898d0a4a0ccc08986f90a0e218a0a6c525029a36f43b987770c261d242838863069a0d3c21d842a82330f9c292834d069e1b5c34786e902311a3e05d81198232264233dd00107ed0466292827f0a1e05341a58351069e1cbc3938933132a02244728b830cee23fc4c580f909fe04622c9c351069e141c04d900284ff1b8c13f8435089a1494347427f84fe1b8c0a68351069e149439d81130cf6266c2c987731b7a02ec4c6467b84fe1cec088811312421494371814d0a1614d44c6867b11c621ac27684eb06a20d3c28483110f5e1d9432d8641120e25dc843841311951cee292833304fe1b8c1a8834d1bfe1be43ba85090a0a1d1c39d886b0e3e1274352872110c221f443b83690b9e113c0e886fc8e771b8c29283330df2140428488688e270ccc29286f884ff149c29a84fb09be0844371827f0a4a0534389871f134d1c4e1a8834f0f5e1d9427284c710f909fe29386e3029a0d441a785250f5e136c3b2877b221a1c4c35c827f095d1c4e42884e512391be60a68351069e136c3bd81648dc71b8c4da85270df214d4108850d135a261c440871181ee13ec1a5834f013606ac3b587d707ee10ec4cb46f9869a0d3c21a89970a461bb605d86e988561f8c3bd8dbc81a302ec06846e38226147c1a8834d069e0ccc1c387770eea1d243a3849d0e32265c05d84328db324e42ca892e8daf1b5c21d844112f91b5e4b884471321194628686508d5705341a8834f09b61dec3b7816701aa0572347c68f0d47142428288608d1f05341a8834f09b61ec43b787490d1e25c47fb88628d1f0d341a780bb085519ee1a78523017e0d341ff87770e9218ac21946758a56419a32ac655017a02e457a4655978202ec555463b82da1afa062c0c502e918be04d8d21017234ca309c34f06a21d722f9c5fd0145113e2e7844f07b116c615582ad17e9166e28787168ab329043908a448083010440c81028aab1964853454f88163cb22a6c1dd0be5151e24c84951f811516173909489eb3f0424a8fc684af095c07a80f91495095e50e80f717f9064612b819089b319943688db0832319ec0c844c18af2177c051400d801a1952232c00d08c91186006854485f300342cd42eb801a1532016c00d00590abe00684f480db00340364207801a081a062c00d0189093e00682ea830b003426c4123801a048a0b8c00d0981042e006810a814700342304023801a008a02ec05d2321007e3158170803b0c6434f401b813e333c20940158a4e12d2006c00d045600540c28229001b0034117801b002a061200dc231001b005400f8349068e184c1a285550a9e003400d80a30b62093c31782af2126007446b89cb013218846b842af802a)) (q (ReplayFast.packedGroup 6 0x52c1a8834f0a321c8c11f87af12a21d94144830f070e144c896819b125e104c45d4289870e034427e834f06a2052c3d78765069a0e1c06884fd0fe60a2447b80f31ff10d361a680d08697091c90441a38e6203420b3c6b50d62028a0a6c0f3051103460a680d1086626ec0b38941070e052c1a58351069e1c9439789c1137212dc4bc85070f5e1d943e987e50346242c1348df90bce233404f83fc83470e1c28380d10cf623340cd81a30a2619dc21b899c8cf70e1c28380d106960d3c04f8fed07fa267428ac5e703b512de068816712821cbc4dc87251382053421989bb070e052c1a8834f225a1454302899d11ca1c3c281890b0cee1ebc33d443381a210cc0b3c0d10d4626741c384b70a12141c4e0816712f112de1a78351070e052c0a687af0eca0e1c0688005096d0536068814c8d4703441c3814b06a20d3c2818005121642f43b2814d0f5d19ee3f284368b27093c27c852b8bbe1fa2265c60d0e2d12de32d890a886f0e1c1a5835101f611ea219c72b12810e1e1c380d110e1103e295812302e90e1e265887d098621a4398872310aa2e0c440423f8e6208fa1a6c4c312710c3e49e84b712710ba6394872d138d08fe396894682cf2e0c89489bb0e4e26e20a6c521131d04c639189ac82331ca44a540d1826211bc068811902ce10da098c13101a204643be4131829a04c4068811905d208fc0b3895c85d3034408c878112d108fe5c1811902ee08fc284896d11660ccc219423f8296034408c823f114a12f444a423f81a20d441a785250eba1dcc19987f5070e26320a6c0d1029a24f408c84bd125104c625f80d102322584365878081a3053408c80d1125204c4497844301a20534098892f10aa053411f8521126508fe2838266826305340688527026212d44a3413181a20534499823f0fba1c84393875712a2252c0da88bb10aa1f2424d893881a303442938119026210d429a84fb0a1e05dc1748443112a25b4292833306221aaa174c44310b504c606881770261099e1a58351069e06860a5809b0cf504c60d083e70d460d2c1a8834f0262052c04d83f70fa61f643d7876f0a4a08f445941a18bb2179c36c85930263068419987b081a3046406889530262118c2628974826303440bb889b0262044448c810d0a4e12bc25685a70d721aec4c087270e3e25f44c381710bb104c60688177113604644a984c5099a25d44c08b830d461c4a068c1770a4e143425a8535086a1e340988267095a0434068850d06960d3438085d90746100c6f084f884cf04640bb84350f1a0d2c1a6846308d6099c06881b50bb2103c2a78ef71f92128c82582e9098a216c04c88be85d3262c451871b0e21099e1a5834d027604dc09e826705d240949028f8885d3102c01f912f237a3e542ba86451f25099e1a5834d1c6644bc7394131823205dc29384b50a1a14d421a878d06961fb4098846308d612841748267027604dc1878e311a9a45a2133c17702320d2c72180d10fa205140448f691f7e099c142430f86961f8418790e3000e040c09d81371c611f861a5863f027639ea187c34b10110ba61a5830f00d2470487182e90fc204dc7c547e18c7e04dc7c642e99fa218fc7e641318fda046486881770a4e12d42868535086a1e343fb87e100d23f948e090dd0102438c25790cd0a9614fc8ad810d066a0afc068829d05d21bf4380808905e204c23fbc11902ee149c25a850d0a6a10d43c68153002643742d384af021a034438090a90bb11f863f681770a4e12d42868535086a1e343f084030bb21fda404c13b1ced1fde1a580d1027604f41a48e628fc3046486881770a4e12d42868535086a1e343f0810d00e61fac093833501a21c0427c82f106920a723f0c11921a205dc29384b50a1a14d421a878d095e169c86e80070fee1f8418a85fd02151fde00381770f1a143429385d90fc31f8406847ed823243440bb8527096a143429a84350f1a1004205915d0fda127c1ca85a721ba004c00385d9086a05dc06885d9086a05dc29387e1827604dc3fb810100421f84088872111651fde6958d2909f11fb6293850d0a6a102c2ec8435096a05dc3c680d1021a04ec09b813d0f0612bc235912f069238ba068c721069a0d3c4cb80d111651e36454878d13211f8e1a481d881cb191407247e192361e3444747d180f6216c07b895c8f1b0ccc38846a38d4622042838986829b1cac0a647838a4e45aa3bec86b097a216a219c78d087a265a0a6c77d029a10cc2948783096a26023c1c529029a046425a89530f0625dc262872512ea261c3e4c50b08c642bc3d0c4750d16156a3c1c14d0a5212d408c84bd12a510ce3be814d02320d441a6834f0f06254c44a8959096a0c9429287f50176149c3bb877512c21d243a3811308661c6424e4783829a1e8421e8783113612d429384bd11491e860a68971096a149c25e898c8efb1cbc4e3811912ca1df421e89908efb0c9c0a6897d0a1a04644b289910e2222a40a885290a6a1df408c89650f4212f44d747a1829a25f428684630f421c0485481da871b0e341c7853f000e0de23bec4c513451cee1bc83568ddb01cc86e4437897225820b3c4c5097a266a0a6c1670dda1df439d83e702321cac37c8969115e265421b814c8df3142c29a84e70d16076c8a88fad09191bb639d850b0f89059e3be873b086a1be483887f30e56) (ReplayFast.packedGroup 6 0x20860b386fc903b445c878467389e219cc17d481b817a02e457b480986160c2452247fd847603d458b47f7877a0ec473a4249823a09223f7c46310691f163f787c515991fbe05d80bd15411fb61e8803f07ad1f962d3859d07ad1f8607e8d168a231a5c28847d188c612ac039916a8a57167c258424f8a56093a3e2c0b9173d1b6635a86d88ccf318451b90bd17d107860f086668f631a8437b479198ea026c521478d82a620da265c31b0d12132a3c0c3d707a615d41be4613817202ec5de44459e0a3a540698f5885730ae422286131861098e0ec826307a90ae622282b88ebb2f1405d8aae85730ae41598be68c270adc5ef45b1857a184a225c4df1e61111615885b0809b1594026443f889610fc2228cc68907120c0c54731864e0cc45c840c5867e0312389c469095d0c5e8d683168db3118c15781670a230dc428841b3871606cc2d646bf803211ac7dd46ab861229ca354c5510a921afa083c013000e041a21cc72d19fd0c8e394872d1a21045e0bc823f02fa143c355811708a21f1208bc17902fa14a411f86ab20e2045c11f850f0a6a08fc838850f086a114c21c86a906461b62354c23f063219743f44439a0e2114c21a90af0e260c8e19184391b1e141c3b5875501c60c9c03d827f17fd10e63548a21149a0acc1938d510871045e11581168db31cac66c411798e22cfc51f8ba118f6141c08b46ab8e621b64355817d047e0c9c0da8b79060229ec04c875d215e307c3bec2b301ea37ca3a8c0991bd11cc639786d9991a1b6464686ab147e08fc0be81b5167e02648578bf1060e143c07a81570ed61d541ff8c63089a1622355c6ab0ea21cc43aec72b1a211d46355823f02fa42bc3988cd7183e29ec3a1c5070e830c9c13f47318e5e1aaa38dc31b0eb11c4e19390af1812296c181827f01ea0acc2818343199a1edc345875721120c8c0ab47118176148c015861f17711aae6468c7102fa08fc51f8c7b0d561b663938c8e8d8b116c80146ab8a0e026c28790af17e2061c3b587d70f9a179c2f787e906362cfa354c30305fe2882337c09d0bde07da236c66f01de11b2306c60d0bfe028a351c7310e5a323233dc5a90d9119c680f8c5085230a4433886c48b4b0c240ae43f58b3244ea144c28907e914f65bd86a91661113e7ff8a7c870f0e1c907435199b21aa462143238646027404d89fe86472d6404c8a5a84cf03d41848634847f0c8c0bc823f04ce113c689853d06a1113e11f83230e5e3242191c229047e2f4c22783230cf62c2405c85a5104e1cac3bb87711a2a1d543cd87b519e2461465c84fd0d4a0b4c65b83430b9e0a9c37e45a5847e1694227467b847e113c1a882670a5212d42d2c72f1a25113e11f8bd31922113c58485a519e2007c1198b7c8b4b08fc648844f16122f4c41387770eaa02e41a882671a2633c406680cf09fa451c2268cb686a308fc1a88c910b4a1cbc1158d128b4b08fc1a88c9119b62f4c53f8d8f01361dac3aa85a48c4745243e64351847e336c2278b0914fe026c678843b01760d422d2d08b19e114f629484b489fb01ec6fa40d181a21d0a1fac0d10fdd0d3e06887fc861f034429e428981a21d0211fc725061e0d3c116823f04ce0d3c27e828908a205dc1888233096a0fd41c38dbd0ee61d5c3ad84e50c822dba1facaa915e62a5c0ee875b194e32e2144c26709fa08fc1a781770b4a08cc1fa86230eb61d943b888270511188e38f8b7a8b4b05dc28482330b4a0e1c6de87730eae196c3ad84e51fea2c945b780f30d2212d427391d48b4b2aa45798add152e02f403d909c869f099c11f84fd0a1a0c440bb85a5089a14d41a7872119da00ac3b9875709ca190467f45a582ee0d3c3908ced19660ccc29280bb00f610f41f5452f80f63cda1fac71f160d0a2638f8bd0847f0fd413384fd045a08fc5db817715d202e46de87730eae08cc144423f9fee1d943b88177047e3fdc3b287db15522d3457943f5845213f4227834f0e422f3c41387210ee60fd466b451981ea03dc60c44fd84ce13f411685188a03140433c8b328a33299c0bb89e5142608cc00f89fe89fb1c8453d444f82ee099a187c267061e113c3008c70896f0cfc0ba444f947e3fdc3b587d7089e2e841138b3f0f9e31ea227cff70eca1f6c5a68c7a887301ec5b8443786560444219c0f722690ffe03d89b687fb41ec11e4387817202ec5df43519a6636f21a7c72116090d361e885a70ff10c3e3908c8c85d302e406f87510ea61dc43ea90191a410b6e1b4844e84cf0b6c68782670e4a322a16dc72304ce1cc4648426784ce0212144c75b1fee2d62133c723046a1cb4689423f904e00ac5df41a38222314a0cdcb070d522b02038c2e300e20a3205fc523017d04c62fb801a817f188c05f83ff21ae10e208cc57f06e903461c380d109fa04c411f85190232066c0d19129130214bc133423f8e5203420d1c13105d203420cdc13101a2066c39489d283371c8c068411981a21cc4098811901a100be348802e826308fc06881a30262066c391872d139a0a243b7838702960d3c1a880d109fa14643c8910b12260c4c1638691045a23c4198823311b20c340ee815b0b4a0b6a11fc23f0ede0a261c380d109fa052c1a8834f0a32136a11fc19b17060e1c06881a30e5a268c8948975082623246fc81871205068e26180d08337068c1c380d109fa))))) (q (q (q (ReplayFast.packedGroup 6 0x18c438f85608e2b291438f8a428e071cac3928a8a8dcb12b48f784ae80f31de4292807881b7141c04d80da8db715c46dd46d195aa1c84568468d8e061c14051468186061d9c80a42eb8a1e0baa311c62316990e4e03483928c1f1a04307903d0db641ba340c6770da2183c372903e894f103425346318c621c943908c928c6334743978c968ac31c9c3958c94800b04e40024085827202122a2c6210c5633ea264c871099114b6543861f14d913265d1861f173d130e5298b8314a905ee3ae80bd01722be2035c06b0a8904e6296817d099205ec5c1822f0272130c45d413982f60c5409c87150bce13245c1822909861cb42b088b882f7221c0bd82290ed905ee443868d045e436c0bd8630899308a4443868102720c5426487290f0d1cb6443872d14e922ee443872d16e522e6443872d17911ca64438715036a179c2b0872890eb3b9459c482d855221d2227c82d089d205e40b91b8916f33cc6dc483f907e2a9a458c1dd054922ae7ac84951ea121e60328128908b02ec05c8bc286870d0c42245f98bf2201243ac2ff1a3520861558b8e8ffb168c59e41b1853e0a8416f81b1040d1be643a86bf81ea03e451e451391621ff4555448d8a26123438b84888aa70c2476f42918a46154a127c4e9049d01ae03582908c5f111c31741e3a25a1be20f0c15103c1028605081e285df148443c424f89c2093a148c2ef052106460a986be806700cc0c847fd91621ff22e0c315001a085438a85fd0b822082422c84514591fee7f68cb50ff50d761ae8c6c91073f7c24b905a905b1ab445547e19106277c54947cf8f9e317a25dc82d19090d0e04d8342870b0c3468690fe84f7119c3f040c98bd6032210bc4bb04f60e1410b48b58e6a1bda416c61f18f106660cc8ee8901b100c38a45f9901a17e207fc46301fd1cd62a1853f0d911a3641687350d1922ce7f980a2916318ac3108af490af1f2c42b42bd857a1e5a457c54b210921c63158870915b0e5437e48ab8d4e28d20f1c1e3212d15860ee85608c4b149419986cd0e390d3e3128629069d1fde2f38d428adb22ac3fb856c91570eb41db83b91ced22a674683a71d01229e0238378914b227487248a380e604a2450c8a10286051471d48a19f0e0504736489f81ce44ba44dc00b0d39225e0038100912b11cc24045b585be16d221fc30d087d005e28d80168ff70c3488344ab88c6156a22ec3dd08b91186258844b08c21fa222ec51b22dd005e0a58fed08ba005a214c32d0a4210a43fd871d06fe045c35284aa90a3142c2464789912a1e222c4c4530b111c8e62a91008d4705c43f445a38a0e17bc04f84131fd203222b6d04d07663a3225dc27b0b4506462b68190867300dc19c44398872287c07c8a58887303d407b8c0686870264597432385660bfc1a141398272221c44b84bb09861a8c1918b8308711a363918a888c631cb4428435d86ba28ea134c68d04d20af430185fb030a18c244cc4b9190d225e09c84bb047d22563bc883b0ff5224e34886fe91230aec6db488f859e058a28cc519144203e4538488d98362e0c612446583b6119430185fb030904e67bc82290271222e25486f691131a94858486588b61eba394c7290e5a2e12430ca990bee2c32425c1a903b1211604e89f2905b1cb454447878e521cb454346818e521c8c3968d1c82731a0409c8f790f0e221c5c1872d09862f223c3c139110e1db6391872d17b91a0609c888709931ca443244598bde403221fc413013e343209cc72d027220b44438b5d14be05ec66342a582961db48c541399ef2221c41682a5062a1e1c2648f7917060b2c21f882d01521cb42968139108a35ac346810508b229d45128a3314060aac07c809d1d79116686f84c3189e306c155868082730b2c35c85b1024a42c4082849108b2070409c44c98e521cb45c28a8710c2077428991790ac10a9641683310e521cb43918d1d170e07742648cbf21620a9435c8a8918b6052c209830d09861d943d6884b04761a446134887846a3de2442cccb1706330a441c09d1e8d0c2e188830a910317ac2f78a9c908b1324422485790ae12aa43fc09b013a27ba43eca6b0c56285a3fec61f15491c5e023871681e3054c078455586121ff21b4c5710aa904b61b4812c8b6f0cb42db480985fe20221a5c6b3069521ee1e0915c8b1b1bbc2c641ed861a07b229cc57f0a710ce62b1833885f3177417c45b7822a16da2b0c30d0ac10d7e07a913486bb104c59d428986be0d741444879866218ac38e842910ef1a94856487581ee2fba438c62118f90c161f190d2825f0c14404812e90df167c255486b807e0df2433c3890b82219a434c6bb10e5219e35a85ac90cb1cb45ed486399f218ac5ed481b90362f0c05d8aac8b43426c2d0917090c3130c683425384a645da42ec1b710b900d62318034811b02348c3485f8a86429242ec6bd05412166231885b10b2020238bd075200a1c5a42dc03f0076122a42cc06500d2419a0c9c4690325215e0dc84ac83271aec0c94819a2b6166440c4855909212ba429c84f0dfd19ce17d867317ca12ba40cc819024d21463918cfa909f0f4442683d6855f059c15786fa909b00fc872484b8e463422424cffd09550c2e1858a24908f14fc61c4845898632ba421c5992371018e0318f7490830b2c541483f817a2bc241bcf4102863c5a416c22f1ef1) (q (ReplayFast.packedGroup 6 0x2bac0898cd70a4e044462287070e3e337c16086b90dfa1e0c22584af03f21bec2b984f31501183639c855718e61db40bb8aeb14be0ccc2928dff01ea0c241af877319c21d5c3d1850f0112446c80981570cee334404c855517061a0c5ae8c4519be183426684bf193a335c1c486bd03c9155e52f827f8eda155c3928ce10e56337c8578739064e1f24668850304fd155e19385570e56337c66b876d215e1ce433c8b5d0e8b02642fe46798e3612e466845fd86061df22abc72519c1154e39c80f914e90aa6164889283db0aa411d85530a0607b44164491892214060e186fc88f70844044868308c6149c287911b0e0213e420184c10d7a07941c48454853f0afc14f43e98a1e155a168c69122850a2e16486fc81572de40558a9905160b445a08725170e0fa434582c31ad611ea1f4c4b916e50b460bb8886851711d444380ab15320a2c0bb8b4085172de416887650f522cd43568321110e045414583e90e710b4659a888716f214045c390af0e721ab416845019fea140407a87388a033fd40798b791fee2d7407b8b730d221d1423dc4bd169d02ae4438501168202ac23d87388a030ccc44380ab0e7242bc5c382c716f2044c23a851f02c244d421980f316e600bc348812b04ea1bfc0e7833688f7221c1f4d0af0e4a2e1a055c47501562dcc85e87650ee20fa41408b7887d342f43b788310ed21f9c3b2850301ea052c29388c1021a044459a86b9095e112c292845b0f5e17f45c386790a0211ec1f484c516ba14d42268b4e8bfb149c1998283098a2d3c2268b690d562d72055c47501ea092c28580ab16f2118c19985250bfa44d43d08b868bfb043408887830d722cd2055c1130a3e058423a80f5066644d40558b8688eb21c42fe89d70a521d2c285853508ea27fc4688453097a27da3a5c5fd13ae21c40bb89f50a521c943a58a0688eb2324503847510e217f44eb817713ea14a43a5c283119621c44fe8453098a27da23ac8c9140e17f44eb887102ee27d4231847510e2143c2fe89d702ee27d43a5824b0ab61a2c469447590e211d4469c72b1409232643885fd13ae05dc39289f48e971d2c4fa872b10e228143a589f513e242bc46448d18e96232c4fa474b8bfa275c0bb88708bfb17f4502874b0e4e280a2fec8d113ea1d2c50185250bfa234c4fb807b089207cc11489ee91a721c42938721140e0a0c22689fb0e2227e22fec9ff11a227d43a58a030bfa1c8450345fd970617f2468c72f0e96280a465c72f140523263928a068e97058403345fd897227f212cc259170e1c7c5c242598e421c9c5c4421981ea086412c45c181c641e40ab43b5888e2f521b2c08503ff08d411488cb06ca0ed42e0808902ee07fc4ec80990692033c2898ef50e4e050c5568ec9215e1a2c08241ff84520ed42e081770a1e0224465822f046a07fc29a8527019e33945528513155211047aa87270972206c3458aa683ff17040ff85d88b830ed4469822902ee2aba1dac8d3119608bc11483b5066623246f48bc4876b08a44658365076a17041b282291766027446584471422104c3b2876b0ee21d546ff813b01c51706199871111a237a2297c5d90bfa02242bc8315040e059c42043b5845205840668235019e0d9446583b51422110430f80bb00563d543bb844d0eaa14bc50643ff85ae1d2a1dac099066637a41da872717850ed61998de90bb217f40448579059642bc3458b8d177a42f43b2876b0ee21d546ff83ff174e17047f7818521610d9646988cb045e08d41148b1d062a176458a80cf0882187c2908177151a0d9406683330e223d545898727089a35f458d8b111e9e081c2e18f5d076a0faa46acec702863bca469c7211195234604c8a0e919f14fc5ca48cb845208d41178b191782232c5ee8177142e2aac186809900561dcc3ab849b02ae2f2407a88cd8fe61ce2465cb1902ee2f04555802b0ee61d5c3ad8a169193286404c8b1c826b3f6481a81351f310cde19b8145028638aa463c9f90bda298a440c881152617b4577486190c22baa22cca0308b2297a461c113022a2b0a179c2f3000209ba460c7711bfd2236119817c84b308ec07a82588e73223439c8ab711860536512814b029a303404d8d8f0a0e1dac3b787d71182306c60988c58a420dae21d83dd06d611c41fb48c1944a05346068d8f0ed61f5c283809b118a230461381db0bce1f34609414d829a307c39c8ab7111a230461385290506113425e8c00829b1ce455b888d1182309c0da8b29144a026446283030a520a0c21a844d180201ec07187530eae40540ab814d183523163958c24918705dc5f948c18e722adc44681770e4a2fca219c51f022610ca39cc4fd00a904e609c8738917f04e461d48bd82722bf245dc139190522e609c8c64911b04e4610488782722dfa438c13914011e1e09c8a4e8edb04e466e4595827232ea27ecc13027230843c38333144a02ec3fa87730eee1d5c3aa876d01e603dc60d888d184e3fdc11e8c0d0126165427e8c008f0f0ccc5128c130fea1dcc3ab87d50eda03cc07b8c1b0f0e21c438f8c2690e304e42318c210a4e17642f38211006a10d41ad83a3181a141c8394787897e307a3b6cff50356309c60681b5165218d618686348ecf1cbc519475d948a026c63b47158e5e3182381c7030e291cb6395872519811ca638f8c688c6332fc3928c668ac3) (ReplayFast.packedGroup 6 0x3b4c76b81811db9023e3838639010a143c29485490e020644336907102a216b42c3810504d21e140b584a1045613e41f2808f05f61c341a5825700f602a4262838f1cba3a647118e11042621fa1c7cb2b1cf2382c73d88310abd0d2e1c780a9117e3afc7648ec51d763a8c1a58ec6871f0e441de83b31f1509a60828269071e221c1c8ce37076238c21c7c07b026e392472181811c9d09a60548105117e23620d7c38f0022004c34d4189831209a411a822b035d09a634581db0cb21bfa0d7c5d1035e062431c8121010a05e4857852908a61144838850f0cae1bf483e86ff0d6a1a240b880a306ea1fa417085e509de215c13481d9033a001c0cf90dd114909a608280a91fca018c13488c9117e3afc7648ec51d763a8c46a834b8ace0e42134c0a904ae10e40a18eed07623bc20d7c189024202140bc850f0a52114c0d780630cba1fa416e857d02e906be0c48121010a42bc082845120e2114c32b85d10dfa41f439a90230cf60dd410b88c5066e2004452418991e60212090c5d10586048430185fb030a1bf2090c12102fb41c444641218cae048489485bd0cc211440be4121824206243f4412182420d2c3d5868905be0b7416180a3030a06ba090c1210313143c0c44121a23605f432b87e905c2179427482fd05ba0b7c88d83050a821744330843503b609a4229837504560b0c8bd86b922ce045c08281790242032c0ba81b9114a01dc45984bd04ad22ce4648255117e1702452c1050152228410b8257117e3aec7518ca51d81171e75684971d490d2e33f834b09be1c3a2dec5bd0b8e195c13b8da30cfe0b8445946578cae02123fcc8a50ff1195e32b88f38a1e14d42948066918b0e0c08a8116917f23748e847aba28a16e40be47878fea32b2261ca73195511966508ae314e632b212dcc67166e317c2d18c5c84ab231451b88f70eee204c3c388f314aa23d42618a4b04aa0e0c3d5825b04fa11923d5c8f514a61ae4232c4b91499096e4798a550f0e176447a8a530cba294421a82c10bce1bf42d7864d0c4222fa12ac8f70eea1eac3b987a30f0e23cc52a80890cee23d452990af0986095c23289dd143a0aac11d825504b61a9418389f710820baa248c10d022212441c148f788ca277447a8a531d4237fc1408383021a124452648c5a3a611963c38177146e11943978a5088cb23d4529878711e629540bb8a37215e28748388475064e0c8c3db874d0faa1194526827d0f9211445258257020a291c05488dd149213fc6ad88c488cb23cc52a878711ea294c8578a1d02ee28dc19383230f6a1ea42db838308ca12e452548f591ea1c9c52848f5846a1cac51b48f38e4a28dc3c3872114a205dc116823313ba283423a801f149122fe1148a0c870723cc61488bf11ea3104515817715760e0c47d8b2d061a23f461e912911ee30d247eca2b11f62cb404c88f3185222fc0bb8383157637a461b48fb91e630a445f88f5188205dc55d8525145641c40da8c3d186a08943178b9291eb28ac4798c29117e23d45c988fb165a1d6c3b2877102ee209c55d48fb91e630a43908233187923d64798229185123ce47988bf0e5630fc8578be1145623ec596907111e923ee04c83270bf923e634485b891ef29cc61b48f58e5e30f2479c725188111de23b803291e30de48cc83769123095c7fa8c048bf314d40424361a2ca0d822edc3131121160e3928d0a809f013c3b2455f8abe176c2fc858291df19dc47448b7916e0bea474c8e90aa90fde1ee843b07ed23b680f8c5891cf044c08a8abc91c71c843938b0e86b3150c1ac48e1915e472246fc71f160123760f588310132291a46dced10276382246cc8d9028204dc70348d99d6e04ec70248d78e02158239dc8d10e7521fe43f8bb491a71c7c63b48759062475a37cc83110ea026451c46bf8df21afc50d48d186ae011c8a145538e7203d42a948cb8c8a18fc74e48c991923e241d88f9291930e9c1cd8f8a91831c9c3978c6884df0b1413747298e5a1ca463548a9827a3db2443c13b077a05047b6487190e23f0409d8e6490e304f40a28e44887320c421c4249824a0922418c09b013a11d2305cc6f013628f22f9c60b0be520b674b86491d191f9e0958399066d1e867e1813b1ccd1df63928cfa8edb1db41dc83b707423a0a3b6c8a9077a0ea482b474b886e09ca33cc72f1979151e2a390328c1b40ac81b83ef1de5166e3928b0c8aaf15fc2cd451d8c3e2f0a21bc6210c3e2eca05fc0bf18bd0ade139872718e909ce3b682730c1a337c8578ce10aae31cc163843719ae0adc57581130666147452f8433226a33440798691005e123c37f812b0b560cda21bc55718e61db4860874b188a0cb433c8ce10eda09cc29281110e3e337c52f8437226a334407982d08e9719e467082730aae31cc3b682bb02ee2bac19985250c1a337c35c8a5f05c61bec0868691226a03dc668460d8c1a19e63b682730a1e23943f9874a8c1b1c7c67042b78eda155c0bb8c7284e71db42ab8c730c1a05dc5758111188a0afc3b6855718e619e467087390c1a04340bb8aeb0226335c0888c450922337c15b827303861df423d86e71ba11df62ab8c730eda1834086817715d6044c66b8111188a12443a5ccdf098e3342139c4910112143c88d8579066a0a6c13982f108f61a7a248c2c10d72124233cc76d0c1a155c639810d02ee))) (q (q (ReplayFast.packedGroup 6 0x6c40608adf04522a8c0db822f152106de12a83110ed61e542f6809921e9030616380c083631a440d840bf817e08fc13482c704720e0c35c81b70df909a6042804f04b705dc5584239810a1d943ed8177047200541168ad715462d3456c423984b61d9205fc7650ee208fc05f81f99d420e0a05fc2c10d721bf405f81b783860a3205fc6b9010a1d943b88dff021a1e0c0db404f8eca1dc40fc804f017e081e140823e817f02140bb804f046a08e2027c04f03f21d943b8808502ee2e0c05f8add036312e456d40bf810a2e0c0bb8315003e37fc0868399017e0cd416082070d6e06c212dc77104b507e604281f9070608d43b487a50eca1dc412a81770aaa19dc044825b9d4208e656f872115c507e60428527046a092c02782c10d721bec37e8573047214340fc84ef09e6118c2978a8084730b0419a824b04720b0435c850084731ae437e86fb0ae621a411c824d88aa084211cc01f017e1a82027c15b010a05dc11a804f0e4e2b7a027c235009e1c9c65441f985821ae442a86fc836f149c16086b9095e07e422584f3036d0876571808504aa0ccc1408cb70a4e12d4232421b8136086a101c83923b9078e39381e283ff3d640288fde837f007c0158ac8829b007c00a88b8803f1c940a681ff15c606fc5a982031762007c6564203829a1cbc1158cbe83ff05343978cbf037e2d4c042852904aa07fc3b2879904562ec40ee8cb9195907fe0428413096a32820dfc14d0e5e0d041188630829b02140a681ff04aa0214383872f064e1b2c02581b5215e06fc3a28c00829b05340ffc72b02b507d636f86e70daa41ba0f5c1eb0d9a1b747d341eb9f4a1b4c7d541e180961ec20dbc6fb103a1bf20aec15d0a4a0ccc0ad8085036607843f9872703d606dc12a86ab169106de1129071175a34843b98757036d07ae590907109f907860d9815b03c207ac38f822d176107ae2928d210eee1d245a6871f195907860ad81e103c71c7c65f41e18e4e056a0dbc18704a906ce042815d0353056c39587270e522cdc8388c6682bb02140ad816104aa1c7c18683e7066611940f583e70152095404f815d0ee6056c39381611bfe04341408ea1070606a408b8235196506a6380850b0a4e118c3c182110d7a1aec0bc85d9011213041b484f90dce359a0aec757082609520adc15d02b631a20aec255035232f40ae823316a105760d98cc1062214242ca8099195605dc570804f02b906ce12a859502ee2b84199850f035232f40638b512252327c18684c2835316543908cc1035205dc5708333036a2d4412a80991bd232aa0d4c59504aa05dc5708525193e18bc0ff415b84aa165433c872d20e22d44180850f064e056c64f88dd02c61644283876b0f2a06a45d788b1003609342f390b7180506a6115867882b7165433c872d20e22d4404c8327068206cc2fe8c02829b012c1a081850e5e05340258715195d02fe0c08255215e095c08280bf18c22ff456d8c9901120c24283867702b623a41998765070644cc3b881e3044a06a205fc255009606dc0f081f518ce317456480bf173907d685e87650ee20c2428180890cee23a425c838303c70b042ec804b03c62b7c56b8add15460ed435c862100ee22848cf86fc83c7209c6ff849117510786857804b0e722fe45588b8b0a4a18ba0dbd0af036e08a45f441b784aa140c28790bd0eca1dc40d4908909960c6c1758a69044a19dc56488e9097236f46ff838318c602bc08686b7036e118419d41a984aa08a4025825a8303060412a90af009605dc12b81050352319c5f48c6118ba0c2427f818701361dac3ca81e3173a07840548b371d7e19bc1da82d9028a22520f0c177215e2fa484482eb03c219dc11c88e9097212041c18c63054e049442e41e3809605dc8578be9030e1dac3aa809b09fe319c3fd821d166e02bc844867711d212e41c1816d18c506a6025872f195e012c0a6c25504fe13fc8578741029906365fc90bd19310616857804b03c605e4847804b215e076c34582550f92080c1348b3718c61d6417082fd05ba179c2948283013210d40ab85c10eca1dac03b87a90eaa1e542db80df03ea43d41c180af031a2e74161884b0352088437d85cb0bba0612134c7c904aa423c02583270e5e1d14055420381ea078e39c872f17d106fe5a78b5100962d4a0d9cdfd0e5106be26f8fb88313149c15a418186ea3cb447c408f9cc2126471f404b846a021402585b90302023c32e81e2830302142878588811f0214857808f009616e42fd860304ae06040b384bd022d060602585d10ded023e042804b0b7217ec30182770ba21bdc0b3808f06ea3dbc435845302431f9444e408f811e021402585b90c0617ec85781890ba21bdc0b381050cae09dc09084530dc5048608b8639010a41c40549023119222fc25c8ebf1d923b1475d8ec11946158c31591a4811f06fc0c4404b831206fc31c8121010a0624857868b020a1bc433f86890ba241c432b808f02e2028c330830508a2114c0e881c501520dd4134804b02f21e14091834b1ec6085c12b408f8c720484042865703121bc428790af0d16041433f86890ba241c438086cb0a9216b40bc81510a5212d429a80a908a60dd40d781b3011e020400483e509f212840c08203117e1314109c83114b202645ab42039d7e3adc7628ecb1d760ec410141818152095c09b84c510ea) (ReplayFast.packedGroup 6 0x10c426b842c834b06943d0427fa2d6118c4244277898a007a00ec7e9003a1c3a138c117223608fa134c6b10e25096e12d82690c7a346474b80d31e0d09a674c8f5d01a63c2212dc8cb0c7e19147b080d31e19040608088ad04b61bfa080c0e70201095e1618796820300ec0d382a90201095607385d504aa0b2c85a8893034d095612a825704b70f5405f844d0129095e073839500e61bf41608177024d095637f82c1058e041444d850b095501ee03d801e849b134c24e423b8702007a11cc40510d908ce4408860845b3f1409d8e68844f1c943958ccb0096332210fcf15026e3c7a10ec03f030108660098007020207be0f7813d066d085e07b8c8683f3188428e41ef866e04dc09d8e2e834b05140d241bf837e04dc0a08e4683bf38ec09b8e4c837f3dac09d8e34836f15b41ec801e83671cbc56941a987e235220d2c13d1c8d063609e8e4c830341d42ab8378800300043e1810f080221b20aec0f501ee2c8a0adc4bf1131055e2948084829b114404240bf87ae1db400f40938c1a3bb41f68eee809f085c00fc04f003e0534633809317d202fc3f9872118d5053600f804f01262fa445c80bf0fe631ac62f860102b9024e027801f11720604635814d02ae14a462f80931182319a049c521012619dc00f804f117202fc2858255029612d429a870f18ba087c21a85e71f5e141c1ee86c482af013c00f8c5f009e007c12a818118d6024c33b80bf029a2b240d98c5d0f1e2cdc04c815b061222e40df87730ef21d5c41d81570c4a03cc30f91d518ce139c25a4181812619dc05f804f003e22e412a8c5f02ba1c8463384b509ce14a48ea81bf01e6406a0aec52104aa14240498677003e013c45c80bf0a16052c62e821f1fee0f743b5876f09b61f5c22d909107ed024e027801f012631ac38088b9017e142c0ae81510a52060423184f9034a06345f441a588c61a5418c8def06ae101c246418d817e05740c0801f009e22e40498c6b030a0e0c0a6825501ea15543d3907f0c6a06a20c2c12502da19d413c8baa8303007c027809318d605340ad84bf18c5057600f804f017e024c635814d159206cc62e815b117209540da8b3718be0c3404c81bf0ee61d5c0ab80f3006a318c35391850e4e2e741158c66806b149c2318211074600d20a6c01f009e22e40c280be8127053412a85090622013c00f88b90e42319c62f84b508a214a40df87730eae20ac11e870b01261fda0a6c721009e007c633821f18ba095462f823d0eca1f6c5a6822b173902fe027801f18c202fc25c8c62817f02fc0ad801f009e131c630411ba16e041205fc11b009e007c05f8ac904aa318428188b9215e0604025827d17d2199c0da8c67086a0c243b2876b0ed22cdc62f88151066204c3d280990a42187c057816d07060cb42aa821904761c7433b82a50d4a07bc50486f68237013c00f825518d6046c59b872118ce053462e875b0ed61f5c3e7411b8236007c0278c6b0e42089c633411b803e013c6358255173a1c84633814d18ba3fdc3b287db169a317a05fc055009f02140bb8085036e02fc0c68b83009e41c40da824d02b9013e12a804f017e02140db85d90bce0d940d2818d1706056c08d81df164244a40c38b46834b0c3404c918b21ea13440d2879283bf1c9c5a7418d836e046c027825504ae06ac31a818d036a2d2c85e8b2082bb056c0ae84bf193506de08d804f010a09540db8891180a08f404981df16423fdc5fc81f9041a350c39086090e7107e608d8255009e3fdc5fc808508a21c8460041df813209520dbc04f04aa0c2487780f502ae06dc04c8b52836f013c12a90ef0cb632b426a80bf046632fc112861f17621104148411b823606dc042850f11ca056c26380850a1e23940ad804f04aa07e464c8413169641c40ef41f9810a143c472815b2252077e3938cae836f046c05f804f04aa06dc272875b16961c841198cae836f32c4027825520260b4c24d8b5301ee06ac6508085097232dc11280151762077c65f411b8626046c12082bb036e1a440f1c6ff039209c20dbc15b0fe608d40f1411b84aa013c08d80f31fea1fcc05f8383065602142928ea10eee1de43a4883b036e149c2318211086a06ac65084b5195a32fc05d861f086221dc38e41b784aa013c08d80f31fea1fcc1c180bf196e1e243568cad230a187c5d8822d197d046e05f8383010a07e409587f3047e046c0db83830d5a056c36182b1058a3f1a0fcc08522861a54348815b0a16118c24591430a4e08748cb85a703f2419a10ec50b08c6122c293878303f3456c47884b503c505c61a48e5b1a6e034c6ea40bf810a013c12a80bf15c643bc5588ff501e6139456d81b702e2056a0dbc50b0d220b1c01790810dfe09d40e787e682e302fc38f8ae2817f013c12a80bf15621fcc56d80f709362a440da81ab15ad02fe02782550612196c07a850702ae2b5c0da80991521013e042804f02e205dc5588085017e05c40bb850f11ca1fcc0ad84c715b505c604280bf0a1e06dc472815b0eca1dc46ff8727021a07e4042850f11ca056c04486850fe6176401082e30b5205c485141b7809e1d943b88dff05022ffc248815b0e4e08d439c40bf836202fc0ad87650ee2078c38f821d15c60b3c3c341b182ee0212060cee303e902fe042804f0eca1dc405f828104b602143b28771017e0a040bb8ae302ee)) (q (ReplayFast.packedGroup 6 0xeae1d5808487730ee4042405780ae0212228c4510109095612a8084843b0874042418183020212168c2d10109005600a8084820304040424667a176021232dc851010919668418084806b00d404246518ca202120d7c1af0109195e46880848c9f23c404246318e7602120c4c1890109083610680848c5f1f24042427d84fa021223dc47b01090a0e141808485d70bac042412d825a021218fc31f010907960f2808486af0d5c0424625a2960212306d151010902260448084896b12d404245d98bb20212304d0890109180e89f80848a4f149c042450b8a160212226c44d010914ce29980848a6314c4042450f8a1e0212286c50d010914d6152902488f311e40424431857210c21eac5350da1013e1ea804e8c03126409b8e3c806f00dc36345fb8d222f1a2ebc1dd0bad17de35988728bdb001c884443d822a10f446145e591c62c2c38f8b0c80d72fec03545dd82823c5202cc0592301172663c88bb20e2321418d850f036a1fa463785e7147a086c3ec876f030e17245f74025804a36f22e6c07b073e28f418680990b8a170464486bf0b930cac2e443eb80f60faa2e4c727190d171680e823c8b7b1cbc63b415582aa054c0114305860a234c63a41f983f2218a23fc39d07060a9473943718e7e0de41b8847e8b73077485341e78fd2079c2f9845483c70b0418986910482078a2d6c82f0e15109625c8328857b0cd421281c3057916661128235019d16268a791c08ae7012c3958a6c8ae320c45aa809914ad15b6838804b20ed079e28786a28187030c0f342d585fe1d843b187a30f720b52219c3330865151603a84128a531004023847f201104a62cc88390251115e76c813d1de507ce1cf83a704e505de0bb82330a4a01ec0f94449a056007c73543858a522c7a1c0d027003e399a0eec08503ba15b42b885730b9217342e585b9202215840ea836500f63a3c7498e910e1215120eec5c90b9a115c0ee8381045211221c0c5cd0b96172422b85710ae616220eec5cb0b9a172480884570ae215cc2dc81d30ada15d40ea8561045e0d94114845702ee16e412c81dd0b5a206c1c083850c42218a1c2cf610e123d921c0c54519fa38947a78381070916b622b81770b72376438f817a8b530cbc88f4367806e0d9a2cdc7211a1516562ca8e75073241122cac01f06c23a022c4c5b90ac1161e8d590228adb17341cf85c90ae215cc2e685cb0ada0e942bec71f19f115b604285b9074a33ea2b3ca630d0233522b1c8a708fe157e29f8371002243722abcc6f0a0628e22a3c395218e0a7229bc72f13b514d6397859a83671c9c0d9452f8efa31f2294c7390bde2faa28ec51d07220d2c742451d9d2e0e6482e448b891639e41d48e968917007c1a5905087cb0f9474283611cf10f9600f839920910e3e2458670835340e4738838f2065024e30681a901250dc62a0837107c9116622c84750bde231a280ca7901ea13f660e80f7144d05760ae847489ef071c0d385da842f085c52144258d721092209c0210fd60a32060d0d50182437204fc50708263fa404f44f5880211fa18ec151063a22da277cf5d0c963d521cbc231015100c62b18031072d114e229808489bf148405d90410055136e0778f7a89af220c24c84951fa909461288f9e89a73d4424b8f24899b3a6c1d48e7e899738841b08e1e898b3a541c18e8a8987130c7a583a91ea5130e1b083911e9912f600f839906963d2c86a8f4c89570e641a58f528947128c77e83611df5128e1c883a91ded127677c83a91e01126e1c8836120a5124604d875d091b1c84139448b8d4e23b2240ce8b06c239fa236c78301090846108808488cb450c042446199b2026c53e44518a4e21b2225c1af075511260bb80cc8887163c14386cf0cca1abc411919d00b910fe7ec86491fc110f63908ac6886313d424b8546885b1ce4079842087e7114c13e43ef87de0fcc747440787da382a1f4c1ef012a06da1ecc11511ce02f454f43d781aa036470d43bd9cd20bc47334385997218ac3ce87b305210cc609e8ea486530ca419888df16050cc645e8331152a0ca4580907107ad0cc61de8b03066207741ec8acf13c6142404c83850bda08d457f43bd866207741948b0107b22b3c45e85d90bce278c21f8ae722520f5a198c3d906ca2b3a194c3e915fe0f6456782cb117a101c58185d9065608a42f38ab3154e0cc431089e302960c242168a95013243d40ee879306520e1455f84d1066a0ef2216c3d9045e2b3a203c3e90e422bfa1f4c3d9046a2b3a1ecc72b16021cbc57f804b0e4a2c0a1ebc72715fd0ef641987990b8a1eb21dcc44d221d027e04f85f707f50ede1d08277190d0ed63928a888767223c3fa43b19dae125c77e4397872e47aa1d6c3970a6d007e1d9801e87530ec400f43a78886007a1d2c43d003d0e86266801e873f112400f439d8772007a1cdc4bd003d0e661d4801e87230e9c00f438f874a007a1c1c3a1003d0e061cf801e86d30e7400f43618736007a1a5c3bd003d0bc61db801e80d70bc4035433b8b1e0d82137c31304dd032628280c8849f13dc12743378c9e1b6a179c4a308d90b9617282f2800b0fa4002432ba15e0012007c68d001d0c6638f8c7e860b1cac3928ce285b31cac3928cfc85a7449488a81b6859f15d445342b58026225a158c32f0d390aa608b8b83047d0a961d6801e8523) (ReplayFast.packedGroup 6 0xe0c625810d0d7206221c5c1b10d460dd421d877d088e0dd21c1c3750876111c2be8cfa86eb09cc2208721199501762c585b32256017207cc55301f21cdc35f43698e423202088c8c318a204445824367887e19147ed4319820a44bc1898e5085b308a406640f989fa092c07c8500859b12e4684428f9c6e0e44719406d9c860ea47244045836e113400f804f0d3601b41ab84630a16149c1478403056a1a6c02790dd0b4e11b434e804506ae22bc2ec90d102f2061416681d8851f13e438088af056a4372036c3570d0e118c285883501fa144407f8527089a053442c85b9009e4344143801f09f21c1434688d7036201b41c58413219e11b200fc28f0696007c6f2428f9a8a0ea469d428787be0f84051838b00450736309883e83530894066417f822610f2099c8a302560914881402d8e4233f2013c027073204ca013c133005a009c1ce9058826700b40138e8507063a3a013c07b004e00b40e9851c804f39ac016851d07ca352c01381431c7214c4019c529059d00b6016835b091644542cf8ffd005a0d6c01985330266197c2eb845503ba1072099c02d21aa00447fe801f1c9604cc8d381371c7104ce016859f026644540198533003e3ff472590d106b6009c1f3814d080a175c8d58029035207340bf41a99cbe0a1c2cb835b1caa15bc0d48e9f09b211cc40f87df06cd06a637a817f827a1122019c2a5006504ce00f8d4a8067007c747402d835200cc016817f051e0b6486890210a1a009c1ce90630802075c01481331ec609c424c8fe08267165c013852709f212847f0828700ba1e2c3f8813309b23e8c802906a85b30a3c0d48033005a009c88a90d5000e4024228840104210a3e01990511ffa3f3c09d817e83bb149c13483df0b96028a0d4c033005a05fc013818f20a206a41ce904e8353197c22a418f871a149c0c7864f0012001c86e84270a7e0dd423e8630805b37dc6f58575005905fe0198e791d2e15d42cf81a902fe0de20d4c50d0aea352c013911521aa149c00391bd08a210042fc4033804e0d2c73c8d4b05e23a3c0198e9f200a38e40ee850d0802075c01481a90a4e13e425081371c9507762bf811906f20024003838d084e14d2019c2f11d1e352c0138033005212940eb85a72046063c86e80070c9d075e28684010b0d00ce1788e8f1a96009c33280330a1a10048688e5f0352124c29384f90942110c72541a984e23d8c24c8e4a80671b846a580270f8639543bd846f006638e41c68527031f158c39f40e585b20c646404075873606a403a80e503ae417c1c1849b031e41920ebc39107520bc4825905b031f00fc8f1808100ca12c411f850f04e103960728e8b07223a6a072c3990696417a03ac07b03520e8403a8527051e075c74d84cd1aaa0774000840b081a395c86880291c2a15a40c78e610efe163c072428f835201a443d91c1051e050c0e881a90dba0ea481f428f9f4e0ea47c74075a24a0e6c11f81170bb201d40d481d7099a0a3c3f141dd8a4e06a46ab84cd1aaa077428584630fa213e42af868e83bb06a43bd84cc83af075c832834b1d29075e178839d1d3506a60eb81d30351075e1b4807303ae11b488a41d786d201cc2cf800703ba07540eb91bd0bda39fc72782a5026e04f474a8e3d1ce2053408382c90bad0da60e990d5035306a41cc8145206506a60ea81a90a62075c286839b1aae355473884810286102c2008e3d04e221b41dd41a98352051426241d783ae0f1c1b481d708c217b21b4c1d7222a075c2cf8ffd08da393c09b83691c7917b600f813b1ffa3f4a230c5ed03af0e6c1d081d70dbe0e641c184811d2a202c80381e50552118470a46df9d16050400f8f97059e412a0ebc5ab03ae1b741b09033027a050c7eb91831f2d1b76816813d02863f4c8c18f8e822b045451746db88c603aa363c1a5070621c2308cb3b0e4a2db2302c50b0fdd0ede8a781be86d3453c86e4253874209dc2c183b684a3084488a41fd8e5e2cf20f3c50f0215045608a811113c9073e3938c7e8317185430881fd031506061b4825280770e9423f81810736045c01d819981020194225403b835e11e41d5847f0076189429386b1039e0a540eb81e704ee17e428781790b1a04940cc825117c60ab45f745ed8bda43521bbc21d04220e3210ec80b06ea10641bb853f02fe02fa0c0c39b0302087430246258a4e189210ec527043a02fc20c86258a16216210ec2111015060611f850f062a06c430281810e2e087419781be8c0b11fc0ea86b08b2b14342fc852707361894302823e88ff11fc2ca436986d20d84814436986fe0da436342538db640c2128c25304a11b6e1d490248b7b16f413946b389c217e2358c6b305e21ac2359c6b307060a9482346b38d6641322dec7210b791b4e369836107523e4a369cf8b07223e22368cc590e5e30c2367cb4101322902366c5270bf11b1e1c890248d8b1bac72d46b386c2415a358c39107524112357c44104e50ece10d87d30fb21dc43b783b28d471a8c139844118d91a8e223843b18f919e629386788b73149c2eb85b910dd1a6e231805687030e04152839d1cc519e628685f88a57175c2dc852a8ceb3ad47ab80d91c4d14d6293847c83cf079c1c1853483cf409c1b0902e810b079c042456d8ada02120bbc177010919c685c80848cdf457c042444b889602121f9c3f30109)))) (q (q (q (ReplayFast.packedGroup 6 0x57e0f7839b045a0e441a583a91cca390469b8d391cc643440eb90051cb201d42218e6e829b053401f815f0c4a46f443d91010f7a12c40ea816f02da1bfc42f416f82f2053401f910102be18943de83a103aa071c13b81b104520c6419486ff108a087a0afc39b007e440408b823f036208a40449005070e087a0a6c15f07520d840a68137084e0f1c7e0414d82be0ea40a6806923820f1c7c2415f9f7e04dc7bf91c100d205360ea8180828306c40954135831a39b2098c08108a904261cd81168103114c03d8067029a114c32f865d046a04c442181d1045608c4031815f010204243d58671028204d42514141a3be4494312918e8213057c2298109224a1894129410988a6053442181408103055c0a8887b01b200fc08b911f01020de40ba80110afe0d6417382dd05da0cf41b881090861057e229814d1086012c37e86ff1fca10140a0c14d08a6128c37c8725028104c6229814d0742057c098856d046205020afc14d046a1c9409882310df104c6229814d0cbe019c0a88397026105060a088310132298a0a0c83116c104d60a6840d0ad904c67088d2307220ea4706818f1c1504866a383a91a79041e86783ba81b3189420c40d78fc20bd42b840d5836e0ddc05f405d80ba1a82036c54b0dda09a202ed0d10aba14fc2bc857f21ba009c039810700da077c07c863d1c6e38f402e8e2c808b118c2dc8044819706cc568406f80de068c58340a794ee321c6858b7519a604c45e540958a1216b2001c2350006114c047c00b0419022e78c81431e8901e619980790501000e00185cf08a60b0c67b86fd0f2e1adc0bc8157096a1fe2026c32119e900e628584208017055c0bc40038456173c02584530072133c026857f0006002c00a821105161a841188b271f6e1982001c453009a00e4267857f00b206240014059819a067c02c400b801604ac02cc60302ae17e2001c04b0b9e114c01c804d099e15fc001889d06de152c14586a08007114c01c84cf009a15fc30185f902ae012c11f85cf0006074411a82c900b2022c24c81351ebd022e7248f2701ae3f6202cc04b047e173c2298003007201340e880bf0f96133c2bf86cb0c720eb4401863300b20b6c350854b164e43243308107082a035424c81bf0972029c0e68e1880b302540df808b014e023c7278e190b2e01640af40a78282035c788408b82761802026c4530dc6000a01cc00308a61b8c02686b50b9e114c01c85410af6099201cc04d002a114c10885cf046a012c435837d017e00e402383950462032c46c404d8b9e114c39a834d009a055c25a820d10d604841be404da2e6114c2e78661046a0d3439a804b00061bc4365812b019a04d40e880bf0fca1b2486485510cc6004400980a70cea013416d82c9038a43ec0df808b08ee0f5c753408b9c2e0364751404d84621862001c5cf00961b2c22986390dfa41f404586cd0bf208fc40391730cf6055c3f285a7046a04ac06681c7000604d4269804d02de125c7a98f3d0aca0cea0b7c4971e7d01367918f291e4e013478e413587e205ea045c50d072e173c37e84530a1614344298395046a33dc26e84e301160fa40e383c10f9619dc0258231019604d4777813d1da904d60258235019618e409a85e70ca605bc198815f017a10ec5078fb3177505be7548ef50846057a065c7310df220c406581fa826b1cc409a809302de1be40fdc7250acd05be7788eeb1dc23bb42c78338826b032c22b813d1da63b5c76783ed0b1e0ce476640cb8df20ab41a1408b846a05e422985cf10a633dc37e839507d201a40e383c100961b2c31c88eb03f6032c0b78231034e022c18e824b026a10f422288a91f0911161d688050fbe1dfc2228eb90ad63dca222c8291dcd04d609a8295075a20a42b287c6887b050c21383ad100a1f7c09b87bf1f7d109e09b8fc488271b543758f48881b1cac37c440787320d2c25580d31df9101601f906c854b127417882a51df50fc639287c48777149c37240d58776111406a80d91c510eee70a81411d950e9e1f8840687170e940af42278a12141c665415f844e0eec1c1815f07160e9c566815718fe1c7c2068c80874f06c45728af7074e1c7c57c83f309722bca1c5c3bb044e0e2c63681b115c90e2e11383bb07060e9c1c58acd18f2055c18f438b82be0eec0d8843515ee0ca410884bf15e5057e1c18235080a089c1c1804b077631b456683a702ae0c7c63c815f046218420afc0f7009632040af90f30cee2fb41648cf6868312e408b422787060d04025838b044d0d061a083bb0e562bdc0ab840d01c90e2e2028303064e0d041c18435035e05e40ab831f082608fc8d9838b20261d5c3db872519ea3132209c4b90715103621a8282880b0eec1c189e1080a29bc0d88573147510160d8872514750eee0b083bb02f10f961158bc287c30c2460b43bb846a0e0a1c5c72519d5089e1d3822687070dd41c18a6b07060dd421a82070a1e0e2c3668cec87170e0c139850706ea081c1c58af509720ccc673913311990e0e22383828717081c21a838a871b1a54079846487070dd4103843507062b941c5c15705050e0e1ba8207086a058428787070d9a331439384b9199222140bc437588761aba103c375088e0e2c1ba843b19f62bd4535831102c61d943b8820706ea10ec67d8a6b0622058c3b2877107162bd421a8ea11bfe) (ReplayFast.packedGroup 6 0x40018006803b000400181f30422081c0bb82cb00ee0004001808700ba03dc0c740078972021a000c1d3000e000405f86b105960074161808f007e46f43de88b4803b074c0038001017e1ac401f81988003001c0e9800105960b2400e800105960e6c08b862504ee020401f8419237a0854043401d8736045c3128081003a1cbc2c486bf0da500761cd81170c4a16242a986d280030b2c084800703a6013c098840b0002020400e805e8003001c0e987ab0de2000200ec00703a6013c2008251003a1bc41cd821d08a21c1436c405f84ee021a02ec5590e5e06fa003c0070515004e1cd8270800f074c29382cb000e004c02e887b0c4a01a48dc8667054a0a0c0eb809b04ee29e4392860a80bb001c0e980d5000e19e2009c5270d66001e0e885270102115428682cb02f2484c16182c903a60a9c003810d11161fac03984a10f0a05ac33b916921ba14fc009862f00f6017402f840b0806048427c405f80f601d402f807b01021154293850d086a13e411c83db0802096c34d873901e6051c3af82d510661f6c5d182ef18f9017603d807321ba45a4293808108aa05ac08690d10442088c06182f7119e048c11c837304b61a6c39c80f3028e1d8416a8757148218d45a040138596149c04084550a1a484c868806d0592017435082210e020b8440684f8800f074c29382cb02f20b2400986f7083612bc236828500ba0314003916900f601d438c81de80bb020416580cf046e074c37b808108aa149c03682c905961b2c0da807b00b9004e293808108aa14341658179242601b40e986f10d6a09e486e828f1a06004c003840108060a1c19f8585032e08da147d1ab02f20bb46814087810e1cbc3908c8885170b2c08442698726009a011c07f00fa008a132c0f305a1094e67c84bf19d9087e70e81431c2d07ee36d83aa838b0c0c0e241f1803631f20adc4b9097e160c0ad415da356432a08dc39f074a33e207cc21f028604f4788402783aa060200ec1e50459000605f8533009e079423c854f08d2000437e80270f5615fc00e402780021bf402780bf03ca11e423486990c1e1bf40408fa904ee166a000c04f017e11e427891bb04a214c429980810002009c07c82530ded03e61628560804f000423c846b009e079487d804f017e153c013826501f207ec14740f9817e02041a480f88003013c05f81e50a9e09442988001096214cc2ec811b0dd219c40da817902d2013c05f854f004e129c1328407009e02fc2a78027094e394c708828f03e20572132c0bf010219141a58553051d094e164853884a3094c1c8825084a735141cc8dec84a30d2c69f424b88ce015a0c0c04f03a2060412581430da5092e02791c1056a453c3f9822d873608fa0d9c7270e5e2fd407a8a42819706cc585872b0195087608b8089047d07ee1cc8f9283e7113433c41cd8e4233aa087c10f200a0c620e2c311192901ae150914d0b6a01aa0d4c3d308fd05de0e281d7035208740fd81d50baa08bc1b281f302ee009a0d4c21d03ae07ec13981cd0c2e0cdc11281b1070606a421b817b1ea908760fd827303ae073410e81b10692092c11682510c9207cc81d8143027a3e8c080843e84a340d40a18145027a3e644168251087d092e0eb81cd043a0d240fd82730c8a192c12590370286051409e8f9b1d1e0d9c128c1012305092e0fd81d7036208b630b8225045908760eb822f049607ec13981cd0c2e02a410e809907063c043228f02849707ec1398a610e66298a0e2c1fb038908b60fd8273039a0334067817b086e13ba10ec1fb04e62d843998b5e83f708d40ebc30503ae000c2de41d78b7a0e6c00a8116839b02042de8081039a09cc39081d6839b073404081fb08aa1494199808104e6332c30f87f50ef220ec444871c83f7020424641e18c2e02a444087e11db1075e0d88aee839b02040e2c2730e4e1c8467141bf876a29020d1c447031f026c80e81aa831b1c843978c808313167c2eb40e58d4e03920bec17b097a132a0bdc17b0e4219520bac87d0c3e188450840e58d5a311a007c847001e185a033c8e70c8d006e033808100361b2c0ab81b105060392060c6cb00d23f94060415f80160a0a00dc0810036000c00a814d02be0ddc0b7c235001612d20afc01b002a05342e8808102be0834083c15700cd005600180810a4e084400a821d0716041c036816f01aa477c7f2853f051607820b7c08121aa0f1c7fe83b6820f000c040810682bf020400180bf007e1ef40e886fe829b000c04082d3020f174435840c7a29e041a00dca6d02be053400d877301ea1d5c60a87f319fa1d6c1188b6a8037031c00d8c7f029a1dcc3ab81631fea33248948cfc829b02040af821119de05341408af682bf006c63f8ce9018e053480987650ee22bdc6de82291035031e00d8c7f06220c3467e8b6b0a1e031a0a6c01b036231fa00dc72519fa05f45b5832714da02642fe8c150ce237f42f38cc900360f92023c32b020900ce019814d03de011c0d28381073a0b3c1de4047826200ce0a681ef008e057c2988033045a0d2c1d48d371a7213d4731403382be07bc03d80811a6e34e40198e6306c2399488a859f08a20774295415f834a1b1c1ce82510779011e0a681ef02be06941c0839d05e2011c8048e6882bf05340f7853102be05bc438839906c234dc69c80331cc505be0f7914f21c5)) (q (ReplayFast.packedGroup 6 0x4ac083811514f611042988f6a80bf149c003823f00620cac154821d0cee055c02f8afb156a2084560405f800e149c11f80310656137413885e7043a19dc19987f507661dcc3d1805f18121554621405f8a4e08fc0058841001900c6083852709ba001c13885e7047e002c0ab8029071e113c0cd83b30666017c3a881b50a79001e00582350a62023c04a807901860e6c0058b830a4e055c273813b020205dc01880f30286196c0038fc3025208bc03640078de21bd4003403180160b2c0058b83027604040bb852702ae00c47b58129028e3b0c05d809b021900c60058b8302ee13742738255034a3f0c01888350b56224a018c00b04aa080c01884871ad504ee0058b8302ae13b427584e909ba126409e8137092e05fc16081e31f0640e481782b502b9030e03c8095011e04ec39080c300162e0c0ab8af914de305c1999133044e04041cd40c38a4e002c0ab81e3058e1a4409586fb01860e6a03cc08f00f2053409d84b9065607320a6c00b011e01e4163809502ae0e6c0a681130176051c16c8f24828f149c005815700a2095441b412d83820082086c9e90e4227b203cc10d025a01e41cd412d829a0a043b98757031a12e46618187181d01e60868095029a023c0a3812d0016187c4448078828f0ccc0a386ab226609cc26a861f09bd051e39c87110972301a086c14d011e04340a682810ee61d5c0c68147086643bc607414d82ae1092086c095011e145c015811301760ccc3b987770eae1d2408686a500f212e430f8a750e7206241af8d08821b057c38c810c812b023c1c1814d0736110404a8101025b12e453a410189d2139c0968d17077217ec102880e812b0534047839b0882025401587730eae0e0c273818f0bf604041848738831f0534005808f0736110404a802b0ee61d5c19980bb0a4e044c1c181570a2e0624166843321de44d43ad873901e602ac1638225019a033c5e4862b0115062629381b5065602ac2a98634812b0e0c0ab842502ae27a400584e909ce2e0c09685fb178e2c342f38739061619dc04a414d8706023c0058157027605340c78b830311063e0ab814d084906263908af8829b05340c4818d897229920c4c00b17061c84537414d80160a043b98757073e139c3908147170604042fd83e0828f0a043b98757097233ac0da832b16c6099c607413b82ae2bd4535811305021dcc3ab813b0972339a09dc15715ea0ccc005851709ba139c5c18cfb21de10b489a408f811e055c09d872715ee29b414087730eae0e6c25c8ce9028e30543f9802c828f0c240c38101199104ee2938252811f04ec04786a5097e002c0ab8b0b00f208a40fc408f8276055c0a3814d07060e6c005852702ae00ac08983330ee61dd43ab8747031200a403c8071083e1ce404784bf22662a1a0c4c527071e1a9c0388a870e720c2485e81011a0d051e09d8157028e12fc585811301761c640afc52702ae07fa0a3c13b02ae051c0a6c4bf1615051e293833300f2137c1c786a709aa01c454391330e7104ee1cd852702ae110430f813b005602ec03c87770d4a1d24148837f09ae0144455413b8a4e002c0ab84dd02762fec09184bf0972238c4f5832901120c5408587f31f62169c55c83d101ea121c7ce413b8a4e002c0ab813b005241a403890a1213e238c39384b91572176404489eb065203d417c84871f4104ee29381570d4e1ab456289eb00e22ae407a849902760cbc34e8f9d092a09747c8413b8a4e3f7426b8f6b056a0dea091c5270d510486005815705b10466005852702ae071c29d826e821b125414840718016149c0ab807106260aec14681bb1b6d0406226864081cb158454381b523162e12035c52700d50356712813b1e51031604083c30311001e00386fc8187183406183cd0de60692061c0070dfd023e268824c8097076c345808e800b31bc0eb83411472155c0258c750a1e05e400287ab0fd219dc16f88e918560b0c408404b8096131c637404b82f2075c2878a3901ea00143878209009619dc59c80af0c6a1da43d284bf0aaa045c0b68c2a809728e407a81d70a1e082459c86350ed61d543b287710df236f456581570096045c108843501bd012e1cd8727063e09ca002c157000a01d40eb400583ae001433b870d056e055c51c804b05061d64139843518de155c85e84b911d21d9408b8c2b0fb605b409280af237e31b41bf861f0521023e0bc800582ae001403ac0810505001651c800517d603d432c831b167218d43b588130f2a1d9441986f905fa179c0fb82d704e6179c63683830a42187c326871d0e4e16bc35286f718e900de3b38a2880630f9c1cd800307060e6c2ea84b9027a050c1538075013a3f647e58031006e1f7c14a8805037a38047de40759daa0404761406f80021bfa014c02900de1c9c11a8110805308d409586c306923f1c37580c3011e01d47ef8029161633e48c2836481870d247e386eb046a08942cc81f91fcd01d62268074811f02a483b8edc80531924321864b00523f9c39e8fe280bf03941a840158006005402f814c80db10ec4188eee807f41dc01f8c5680d30204330405f8002202c08c86fe807f10ec182401d9fd60e9c70983ef1cf1001e1a4800702f206dc1ad80010006055c14185f9041a194402e808709f605dc04d80f703561dac3eb83f7031a14ba003c2cb02be007411f82cb011e) (ReplayFast.packedGroup 6 0x84a009c013010200ea047c49100b9022e285855a810b006c0e54029800600a203cc50b106901d600186c280e7003405540718a1e29a2036c081213101ae00d8ce680cf006c5b440658036312a030c01b1781017e00d8a6a808f006c67d4041803633e201ec50f041100c62858410801b001c25a800c804f001c03a40258af2062a00fc50b09110076286841c802b0c840f6401381021652006c0070102083400a400b88ca0d5c1b783bf0d3a07ea001c2cb000e002c0018b83036208a4006814122b6004c3288d2d000e1944066820d010205ec03d80070a16349c692821f09ea1fbc34e4013800e000c10680810452002c0068141019e06c40668b8308aa206412a869b079622840bb817b02ea087c04d801f0bb900360038229000606c4066820d01022e0c0068651003a19bc06783c5078607bc449817702f6080c06a81750136004a00ec003170608fc0038003041a020411480cf001a19440d880cd1706002c0bb817b02fe3ca407c851302ea03cc33e9195035500360068003003a1a44231862504320eea00ec0070006083404084550452142c37d86ff0c4e16740068463055e0d5c32b81dd019e1f043ff400d80062e0c11640038452001c01386fd004a002c006839505e6194400181b9003a098c0d88f7b0256054c35a817b0e02143c18a8592803b001c01386fd004a06e400e86ff001a1944001800b072a098c42681b1072a1b2c40c8b67019e022c0ba874b01363ab47518eb1202e3aaa012c01d036208a406680f9000e009c37e80250d6a003400e81ef00fa01fc0d88003001605ec380850f0bb20c54195824f02161784078803d068a19ca012c007001a1944028822f000e00740d88027001a1944001800b100e009407485d8803b001c01386fd0dfe0034328800b020a453c02081b104da08a48a081d906ca08bc03f81a701d6308c00382550362011c3288003003a08fc865805f006205da02fc1b10caa02e41ec81e0806320c42e3401d800e194400183831eee05ec00e8eae804f1754006401f827e3a8a009c33111b5003600680130ba2007c2c4914f021e06c4114822d0b86174486e800b219e07ec7a1817c803f004c00f800b004e06c43c2822902f601ec10f402780ca06c4698401f801a07540f74013801a02243778841000e022433f8012801b001c37e8031004e1764141854f00be0bac006801e80bf1ad42d38180803f001c00586ff0062009c18a82830bb2153c0238689065606c428787010dfa03a40548615100e093c2f0878d17ca0d1417d801f1a5a181c21c81371abd00c600384b50029009e37e86ff001606c4013812b2046060480280b503dd009e00581b10dfa1bfc01387231fca02d40d884c3045205ea013c02703de031c802849f009d009e8ad84a90f7a013a005c00700161ae437e90b104fe002c35c86fd0386001c00586b90dfa42c415e85cb10821bec19a85f70d42004e1a3850f010a0a0a005c0070062194428685f90016449401391e30025002e00381b1001600c432881ef008e08b2018c00700a200c40408283000608b2028c22f015100c611781b1001600c40798047047e185c00e845708b208cc14087730eae06ac0bb40479706011a018c0070362002c0f78077004a1764044828317060cac34491e301d2462421a826903aa0f1406b80310a32154c1d8863f005d00c675e813d1d6d00be76d84971dfd009611f8617003a235411981131d6e050c768401d906205da005c00b00621754017400b800e007401886510006002c03b887907960f3c11790b1045235ac0a980ef16ee015c01287010a1e0c541278484804b0144067817702f6022c28988310049007600380310ca2083400e8065216217546b590cb109d00760038283041a00c43288003065e1e0400e8073108e4322018c007065e0cd409985a900be00c410691bd03510076003828302520cbc02f837d02ee024c0a2801c806302040d8800b0b5200c4450822907360d8a018c229019d00be197802f00621bf414c81d880bf0cd42e586ff0dfa15fc149805e806300c42bb85810dfd00c6117819c805f002c197800704820c4c3a7802f066a00c4328837d0baa017e2a3804e8063176c2a291bd03920602005c32f0562078c0564007801608a4293800700ce00c415481050a32041c0ab80cd019e0d8c1c38f188063017c01881070016149c003815700c214c415f8365045202f406680cf0826451c68840618246149c003821d00ce137413885790cd21a7c7d885312392169c05f806d09ce216c030810717f6002c018833502ae0d24090829b00d609841b18387011501b6033800b00620cd40838527000e1374138821d02ae13b427584e701da0ac42d48d171049019e0188527000e087411f800b065601c412086850a6247247d880610b4e008408c80be80bf041c2938007047e33b402f8c1106561c9c677405f800e149c0ab8af30016017c3b28771104e08a45df405f8a4e001c53380f5047e061c31a8cc5036a2d92018c1070a4e001c10e8677047e055c28b803119da2bcc0338a6718920ccc0b287270ee633bc3d1832b0aaa3042018c1570a4e04ac0838007043a08fc28b803105520cac28c810500da017c2dd86f103de14c403b8079160a3144088873906660aac05840798882187c7ce406d8a4e001c11f803106560aa4082851902ae))) (q (q (ReplayFast.packedGroup 6 0x17542908048809b02bc05d813302da017406c8d8f0eae1edc02640358012000c0f880810a4201640bb80350172044c10080690fb900d602c813b0012000c08b81f1041600d40bc40698eae3fdc02e4035800602040bb850507ba148407c805d011e052c0a18035013e05343b2876b0bd217c438488330fb61ebc3eb845b07ee46cc1ad80d7065a23a4084815f0c521814043845f061e01a41fe40598012000c04081f1002601ec1d2805900ba04fc2e2408b800605e202cc009000605e406f80090006045c0f88013074a01ec040805d006a1dac3aa8059015e038202cc0810a120cfc0b680a100b2035c2078277010e118c07f808b11de02ca06fc009002601ec0008003022e07c404980b9022602f406580cd00c705a40318134819701ec712808d8c4a059201ac00321de13947fa815f04ca021a013c00900060da2008c725008d00260048011004e01040778095036204bc05d8dbd0ee61d5c3ad822f0155009e00d822f022200b4390817b1515006e0d8812e80230434004c01b022e032c01a80e301be1fcc10881310016046c0a286830d26143c380815108c602c42ef808d0982461c075810302da0e240048011004e19b423c82970905051601e872f01e1046e05b80910e8602ca06fc08501c6032c01a80df007a179c08780b701220c0c0a6410f807a179c042817502fe03b60a6821b06061f642e4876f06a90216076808481cb1cbc04840df827641dc07283550ed61d5c3aa87b701be02bc078816d009a0512078cc7f016e31d42d18b42809b0c0c02640e599d2031c66985a316e9038e0b98a42806b00d439780e2806b07cc08d81b514862d0c03d830d013217040798035042d038e0f9811b036a032c05b80ab00f60c0407280e301320252072c0b703e61d4c3aa87570f7601340788185018e039428180948197032c02080b7017e148c05d8325021e07cc08d83ea821f02dc0208d770ee61d5c0488d8f0129032e08780cb01da1c440bfc72f18e905f657b8aed1536168c4f5410f83e6046c0658333030203b639781ce8037143c0d8801b086a04ec36681b502fa03b200dc1b10bb2179c00d804101da025405f83b3017600ac0488777036a07cc3aa80ab00f6026406e401b8362043c0da817d03e606d40d885d90bce006c0bf8a6d13d60ccc0c0c52501760faa0bfc17f04ee2dd20bfc099061a060402d817f06510606674817f80f603dc2e0405b861a02643a883ff00b505f66778a7d160e2dec0bdc3330ea1043e11481b1103603340878093045e02a483b8eb282eb1cbc3c841738e5e02520b7cb3d0b9a03520b2c277010d057e5fb87210165057605c872117490366397872501b1056e098821082af0f8c058414f8baa095a0a6c1631fd2086a012c4db08f10036006802481cb00340724037801a00da0a3c00d04a5051600686d0810f0034043400f801a003a0a1c00d0389046e006811a8283003429640cb801a032a003c00709e904fe00686ce827b00341ba413b801a0e0a09bc007050504ce00683d4825f00342f2412b801a0e12047c00d011d04a60038f768247001c13f4121801a154a08ec00d08f504660068232822b00340ba4113801a1322088c00d04b1043e00681f8821b00342b0410b801a12ea084c0070851041e00383168207001c0c8405d801a0172074c00d01d1020e00380828203003484f40f9801a250a078c00d18b103be0068d1c81db003468840eb801a185206dc00d0c2d03660068c5a81af003461740d5801a3212068c00d16e5033e0068a74818f003468340c3801a2c12060c00d15a102fe0068b0a817300345d140b7801a324a059c00d0e7102c600384f8815b00345a040ab801a2e12053c00d148102960068a16812f00345444095801a2a1a049c00d019d024600682728103003464a406d800e17e2034c0b30306053c05980b70512034404b83f6808b0034001853713d1010e5368a2314c100fe04c872f168500c600685e30c59009e003846322d64484256401b801a001c001862508c608441d180448027001c328400d8456009c00d823f046a001c009831f001a056a00dc007006208d40bc8169004e004c18f800d010207cc366816d023a138400d8231008602a403686c1007e07440d38023038e02440f483530c6e186c15c80691dea1e7c777403f800e0204009800d006208d40bc81690d9a07cc013804302da01b436082310152006c18f85d3036e227c34c81f5007d01b600985d3010214fc1c485bf0fda180a034c00700260c7c2e9800d20ee10e40f54059800e12da021c22b0462004c2e98fb7164e01a2018c0070062004c18f800d01020a0c11f823502b500c600380130ba6003404081f307e606bc25780590062150c35d8231045618642d080688063001c00680130102112c1c481af095e1b0402c80a30d9a07cc1f9831f0ba608c411a822b02f218dc31d806900da02bc475819f0062410c08181b70dc609d403b804280b3001c040801308960e240f981af095e0fcc2e9800d0aa215043608231046a08ac0bc863b015e01640db86e300ee07040b9804382ee1c0c09780da8077001c02184090149004e11a8109000e08c400984b50151004e04082110026001c00d822b046a08c413b800d01020a0c25a83a5014e01ec10980c11c1d004e00d8231002605bc06c83a504ee020403d8e0f0422) (ReplayFast.packedGroup 6 0xc0048011150a1ddc3a485d90bce187c388804300b608bc5af4011801a001400485d90bce000c04a83b300260242006c39b0001002600480050006006a004c003001200b402040098002147c54287770e9202ec004823b085e004c0bb40098006050400483110c3e03ba004c0030282000454287730eae058c0068176800b000c0868003026e004400a80090e5e085c002830d168606d40874005802a004421a8003000a021200ac00301c500263f98003002210d4042872f17ea06cc1848005800a00fc07880090b81001600181b5007a001463a4011886a000c05b80950606004406387f3023602cc0da844d01ea02ac03d80990b810026226807a800b179c0a64003804e0074004800d000600c400a804b000900560068009003a009c01880030002124c019801500e6029c1868017029a145406a4015801a022c0008009003a009c01980a900061be400a806d0262124c30f80350d16076c3ac85e701d20b7417e82e104d6053423a854d141635ac0a49161058643243c2802e806b12e43fe8a3c8067000c38d84b90b9100c61958003143602cc5f5809b0b462c7c38d803d0bce03b2013c009065600740018bed001a31b400a806d0262000451d81870eca1ea42db8c2d058635ac34584b918f10076397801d0012009c38d801100d5009e013872f003a019c04e8009065602cc19385fd00bd009e00680e4803b0034072872f00120cac05982ff001a005403681310006000400e80a9004e1a2c0ed85e7029a0c9c19187b50f5235ac2db82c3006d009e41880b3056604140908034803b002419580b305fe000438d803d0bce12e40a680ce801300740068177000600241ee80010a361cbc193805d0296026c2838d8f0eca1dac22e87af0fae021c22d83f706b601e42fe80b2803b000c02e800d02ee000c00483dd000204ec249809b003a0c4411e809f029a1d942f587db006201ca00ec003004e021c00681770012000428d813b0102168c5a2801d0eca1f6c018cb4d0446057200ec5070136000c2d281ab17ee03cc3488039091e116c1ad801c804f00340bb8507029600040018009041e11743b2401d87ba068200ac50f0006142c043801189720002006c00100260e6a004c0090e5e0042004cc810e4207c2000c009000600340098027036a000408b862f04ee05ba000c009001a004c00080270006045c317832b00f600543978105016604841598e2e802b004c0008215036a18bc0ea881700de41f437e80b50d6a059c2f983df00390036018872f006600340188009004e04dc0988003022e18bc19580b300be01ac0338015029e0192019c0090006045c013832b00620034019862f0e5e0acc08280a90122048441880359ab620c41ee8521009211d406881870a0e1d943b587af0fae00d2024c521064e164425980cf0f6e1d3427f87d506d500d623883f680671cbc059400d8012000c08b8027026e04c41758389007a17fc19580711816059c258803509e61824006817880630024013832b000600cc059809103e200c4056803d0bce029c022c309029900c601980090006045c0138707027220f4053832b01660c1c048809d000618bc06a84ff03e20f7429080f9026e04c40a58bd9029a1d942fa87710f5e00ac22d845f018200d41a78030806700240138003022e18bc19580450bce18f401e86f9025600142f78b3b08ea07f4290803307ba052c5ec850308b60a8a022c0090006045c01381370262011430e8113009218bc085863f086a0cac380850f01521be430f871917da31b451d835d09fe03ec0d1876b00ee1f5c2ea83fb07f2359c78583db06b646ac027404985d606b443340458012009c09b81310006045c02282eb00e200d4279804c808b0024001804918da045c013862f026e0cac59d809d020a1afc0548044809300240018117006613cc2348049009b05e40048003022e009c09b813105d60e24195803d0bfe1ad42588609001b09240b5800c8093002401381370006045c317832b020a1afc05486f9008b3b247638101231100ce0048027026e04c400181170c5e00cc388803505d600c454785a3008900c6175832b0e02143c00181510162041435f80a9106200c476440358712020a019c32b000600145f540278012000c08b8033006a009c220808b00ba01240bb808f07ba013402c8463082e01a40a6821b06221f4c619861f00c501a623181770a0e0f7422080030c7a17ac61980630eca05642d280f305a2057a031c00310661f6c0844059800601740bb850707ba023c0a58441010e083c3b2876b10661f6c3eb814f01921f34619863d0a422194084404d80920024001811702b60592024c0490012004c03d80010006045c0198035004e022c049815d022602f403180ca80930024009807b0006045c0198035004e017422087210092088c5a290b30132170407980f705a21732024c0330012000c01a80270882022c390801300f601740a88bf7101203d42e08099168a0594004801300021434001811708c6041c02640358e5e00ce0048003022e00d40248013000201ec909817900660174057816d01b20c841568681010e189469c845107be013636c81230df900ce000800300660acc15680b30b620362019c08d00f638740b48032809300240018117006a004409d8177009a017404d85071b1e1dac3aa80dd00f6)) (q (ReplayFast.packedGroup 5 0xc012800f11c2000c00d8029004a00342ec86932392004c2a4822f01d500861e5806c801f001400d8029001a009403a83350cd200443f982410d2e0aec0e0802110f214ec00c815308ce092c13d800905ca003c01d802b8fc2046446a4029801a009403a8027025a0034012802700ea004429d8028804f000c8c78026804b00440068025003a0cd40158879048a0afc0e0829c8057000c015800d0022009400e833505c6097c30d918f0bb215e40518247053d00ae002800d0022009400e802b05c6006c016844d006217642f3803313ca2bcc55a804515d100ce25f800080630014001812e8057000400d800d0022007443c853b08ce092c15f8d17079a0f2c09d90f6804b006c01281e5078a0842012c01b002200ac017827d078a0094258402f800a000c008812e8057000c006802b0c360b8c08f84f7001900ae001801b001a176413e8579078a12c423c811f0cd6069c34f8029838e176a013c0030c36097c18a81e6803b00a4002800100061a9c0cd4011836200360008011001a1c9c05340178dd6236a006c0010e4e00040068011098e0352006c0010e5600041d08003002602440f8813b0a0e026c1ee801d001a1d943b587db0fae0fdc1ad83570cee009c06b88e9002e02ca013c005018204940b6866f015e0dfc290842a803b000425f8116802f1fcc086400d9fee061c0d58081071a02ca002c161000a03341148054800b05840bc8017000a003400d801d089a024404d80bb0692014400086eb1d510076000800501761bac00e80271e8200ac016c50b00d900ae0b08005017605e401592051e2d00ae00682c50241009e00d80130275007600e8013003500760008161000a1bac0068017027a02441fa809b22c63bba00dc3a10001005e0068005003602441ee813d09be005c08a401b8002003400280bb066600ac38f8777012e1e6c0da8475002e04548a980a4802f08a400680a700231cac0004005800a0004393805e800b00140088000800b00040028013074100160008055000a005c37580890d061764380850b015215c407484c10036118c05883491ac5006e00180010e4e051a00bc01500021c9c0354015898e0002002c6d700020014008c72700021c7c0234005800a04ec01e85e7001a07c404882250a0e026c1748060801b1c9c0004009832a09ba002c0010e3e000439381b5008d000e36580018002000c00280090362003457b8a6d050212e43b98ce90eae1fcc60a80f5030e18d466481b516d5003600280090bb2179c0d88003002227ac00681b5044a2bb455685070136188a006c003000a06c400880bf001a004c0be4011801a004c00080050176) (ReplayFast.packedGroup 4 0x4117800c8003003c285800d069201b400681b1000a000400184bf0742001c226869b01521f841e486c4800700340d8800d0006007400880030562006c0098203001a0afc1178014800f001400087270185000e00083a1000a000c00680070022041415a81f30406005c34e8c5500160004004800d06921bac6b98d3701a6358a00bc00300020844004800d0cde031400b90ab0dd605c200bc00500060034005c11d025d001e0018011020a084415a90cf0cde11b42d3805300060ad4082919710be195c1ab800b0c6205540034015800a000400480130fc2005a008c00f0fe600ba004c0050022002400a83288013002400d850b00320ebc0364019803601f40048011003214ec07390cf06ae064c1b683c10046079200cc50b00da006c0048011001a0f2c00f835708ce007409690b4801f00040028011004d002600280210036003c0128669002200341628029005a1a5c011801901fa090c13d92250012036c015402388c6142c03e807f02aa008c01880a30d1a055a018c3890d7a049c337402d804a00a400680210022006c00782c50b1a001400081f3045e1f8405486c480530014000802100221fcc013c4c70651008600d800f004a0034013850b08c6008403f805700361b3434e8128801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28552 : (runProg 6 (evenMask 217) (s28552,get4 s28552 0) p28552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h63 h64 h72 h76 h78 h80 h84 h88 h103 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,Z7519,(R u1 Z3 1)⟩,⟨(R u88 Z1134 88),(R Z5097 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1951,Z5613,Z1951,Z1951⟩,⟨Z2770,Z6684,Z2770,Z2770⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4183 u78 78),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1369,(R Z5183 u78 78),Z1369,Z1369⟩,⟨Z2172,(R Z5730 u103 103),Z2172,Z2172⟩,⟨Z2975,Z6848,Z2975,Z2975⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4442,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1502 29),Z5295,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),Z5843,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7010,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4611,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,Z5500,Z1770,Z1770⟩,⟨(R u113 Z2557 113),Z6172,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3493,Z7239,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3855,Z7618,(R u65 Z32 65)⟩,⟨Z1200,(R Z5121 u78 78),Z1200,Z1200⟩,⟨Z1984,Z5643,Z1984,Z1984⟩,⟨(R u63 Z2796 63),Z6739,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z283,Z4226,Z283,Z283⟩,⟨Z1410,Z5224,Z1410,Z1410⟩,⟨Z2230,Z5759,Z2230,Z2230⟩,⟨Z2997,Z6876,Z2997,Z2997⟩⟩,⟨⟨Z555,Z4491,Z555,Z555⟩,⟨(R u29 Z1554 29),Z5433,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z5954,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7058,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R Z958 u20 20),Z4658,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u44 Z1823 44),Z5536,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2612 113),Z6272,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3563,Z7270,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4123 u78 78),Z7725,(R u65 Z66 65)⟩,⟨(R u93 Z1281 93),(R Z5144 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2040 8),Z5670,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2846,Z6768,Z2846,Z2846⟩⟩,⟨⟨Z326,Z4332,Z326,Z326⟩,⟨Z1446,Z5252,Z1446,Z1446⟩,⟨(R u44 Z2253 44),Z5786,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3047 u127 127),Z6908,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4535,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1606,Z5460,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z5996,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,Z7120,Z3325,Z3325⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z4703,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1848,(R Z5562 u103 103),Z1848,Z1848⟩,⟨Z2662,Z6408,Z2662,Z2662⟩,⟨Z3632,Z7344,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4155 u78 78),Z7789,(R u1 Z104 1)⟩,⟨Z1343,(R Z5162 u78 78),Z1343,Z1343⟩,⟨(R u45 Z2095 45),Z5710,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2887 u128 128),Z6816,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4392 u103 103),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u93 Z1486 93),Z5274,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z5812,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3066 44),Z6948,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z724,Z4567,Z724,Z724⟩,⟨Z1733,Z5479,Z1733,Z1733⟩,⟨(R u49 Z2524 49),Z6046,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3433,Z7163,Z3433,Z3433⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5065 u78 78) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),Z5588,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z6534,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3686,Z7383,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,Z7525,(R u65 Z20 65)⟩,⟨Z1146,(R Z5103 u78 78),Z1146,Z1146⟩,⟨Z1957,Z5619,Z1957,Z1957⟩,⟨Z2776,Z6720,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z226 65),Z4202,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1382,(R Z5188 u78 78),Z1382,Z1382⟩,⟨(R Z2183 u108 108),Z5736,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2983,Z6853,Z2983,Z2983⟩⟩,⟨⟨(R Z510 u78 78),Z4450,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1506 29),Z5301,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),Z5848,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3169 64),Z7023,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4616,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1799,Z5506,Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z6189,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3500,Z7248,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,Z7691,(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R Z5127 u78 78),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1998,Z5653,Z1998,Z1998⟩,⟨(R u63 Z2804 63),Z6746,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4239,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1414,Z5229,Z1414,Z1414⟩,⟨Z2235,(R Z5764 u103 103),Z2235,Z2235⟩,⟨(R u63 Z3006 63),Z6890,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R Z560 u76 76),Z4515,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1564 29),Z5439,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),Z5962,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7064,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R u84 Z967 84),Z4664,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u44 Z1827 44),Z5545,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2616 113),Z6284,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3572,Z7285,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4134 u78 78),Z7736,(R u65 Z71 65)⟩,⟨Z1304,(R (R Z5149 u78 78) u103 103),Z1304,Z1304⟩,⟨(R u8 Z2049 8),(R Z5681 u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u64 Z2854 64),Z6773,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4343,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u84 Z1454 84),Z5258,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5793 u103 103),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z3051 u127 127),Z6913,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z618,Z4542,Z618,Z618⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z5465 u103 103),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2511 113),Z6010,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3335,Z7126,Z3335,Z3335⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z4712,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1856,Z5568,Z1856,Z1856⟩,⟨(R u84 Z2667 84),Z6436,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3641,Z7353,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4163 u78 78),Z7813,(R u65 Z118 65)⟩,⟨Z1350,(R (R Z5167 u78 78) u103 103),Z1350,Z1350⟩,⟨(R u109 Z2121 109),Z5714,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),Z6833,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4403,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),Z5279,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),(R Z5820 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3070 64),Z6953,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4579,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1749,(R Z5484 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z6080,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3454,Z7178,Z3454,Z3454⟩⟩,⟨⟨(R u93 Z1088 93),(R Z5069 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1930,Z5598,Z1930,Z1930⟩,⟨Z2742,Z6550,Z2742,Z2742⟩,⟨Z3719,Z7490,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,Z7540,(R u65 Z24 65)⟩,⟨Z1166,(R (R Z5107 u78 78) u103 103),Z1166,Z1166⟩,⟨Z1967,(R Z5626 u103 103),Z1967,Z1967⟩,⟨Z2781,Z6725,Z2781,Z2781⟩⟩,⟨⟨Z244,Z4210,Z244,Z244⟩,⟨Z1401,Z5212,Z1401,Z1401⟩,⟨(R Z2188 u108 108),Z5741,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2988,Z6859,Z2988,Z2988⟩⟩,⟨⟨(R u12 Z518 12),Z4462,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1510 29),Z5421,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),Z5857,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3206 u128 128),Z7037,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4635 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1814 u103 103),Z5521,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),Z6224,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3525,Z7257,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,Z7699,(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z5133 u78 78),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2002,Z5660,Z2002,Z2002⟩,⟨(R Z2836 u103 103),Z6754,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z303 8),Z4246,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u12 Z1423 12),Z5237,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2239 u108 108),Z5772,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3028,Z6895,Z3028,Z3028⟩⟩,⟨⟨Z564,(R Z4522 u103 103),Z564,Z564⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5448,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u80 Z2470 80),Z5974,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z7086,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨(R u84 Z971 84),Z4683,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u44 Z1832 44),Z5549,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2649,Z6358,Z2649,Z2649⟩,⟨Z3595,Z7310,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4143 u78 78),Z7754,(R u1 Z90 1)⟩,⟨Z1321,(R Z5153 u78 78),Z1321,Z1321⟩,⟨Z2070,Z5694,Z2070,Z2070⟩,⟨Z2869,Z6798,Z2869,Z2869⟩⟩,⟨⟨(R Z352 u103 103),Z4354,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1469 29),Z5264,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),Z5798,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u44 Z3055 44),Z6921,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4547,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5470,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6018,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3392,Z7137,Z3392,Z3392⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z4722,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z1865 u108 108),Z5574,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u84 Z2672 84),Z6510,(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3651,Z7358,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4171 u78 78),Z7844,(R u65 Z128 65)⟩,⟨Z1355,(R Z5172 u78 78),Z1355,Z1355⟩,⟨(R u44 Z2138 44),Z5719,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2934 113),Z6837,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z455,Z4415,Z455,Z455⟩,⟨(R u93 Z1494 93),(R Z5285 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),(R Z5826 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3082,Z6986,Z3082,Z3082⟩⟩,⟨⟨(R u80 Z759 80),(R Z4591 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1755,Z5489,Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z6088,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,Z7204,Z3460,Z3460⟩⟩,⟨⟨Z1114,(R Z5089 u78 78),Z1114,Z1114⟩,⟨Z1940,Z5602,Z1940,Z1940⟩,⟨Z2751,Z6584,Z2751,Z2751⟩,⟨Z3737,Z7495,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3843,Z7544,(R u65 Z28 65)⟩,⟨(R Z1172 u24 24),(R Z5113 u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1972,Z5632,Z1972,Z1972⟩,⟨Z2785,Z6732,Z2785,Z2785⟩⟩,⟨⟨(R u8 Z261 8),Z4218,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1406,Z5218,Z1406,Z1406⟩,⟨(R u44 Z2199 44),Z5754,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2993,Z6870,Z2993,Z2993⟩⟩,⟨⟨Z528,Z4479,Z528,Z528⟩,⟨(R u93 Z1533 93),Z5427,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5864,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7049,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4644 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1819,Z5528,Z1819,Z1819⟩,⟨(R u49 Z2591 49),Z6252,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3536,Z7266,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,Z7710,(R u65 Z62 65)⟩,⟨Z1254,(R Z5139 u78 78),Z1254,Z1254⟩,⟨Z2033,Z5666,Z2033,Z2033⟩,⟨Z2840,Z6759,Z2840,Z2840⟩⟩,⟨⟨(R u8 Z308 8),Z4326,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u12 Z1432 12),Z5244,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5779,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3035,Z6903,Z3035,Z3035⟩⟩,⟨⟨(R u12 Z573 12),Z4527,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1582 93),Z5455,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z5988,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3290 64),Z7091,(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩,⟨⟨Z988,Z4695,Z988,Z988⟩,⟨(R u44 Z1836 44),Z5554,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2653 u20 20),Z6370,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3616,Z7318,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4150 u78 78),Z7771,(R u1 Z100 1)⟩,⟨Z1328,(R Z5158 u78 78),Z1328,Z1328⟩,⟨(R Z2082 u72 72),Z5702,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2878,Z6807,Z2878,Z2878⟩⟩,⟨⟨(R u8 Z366 8),Z4363,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1477 29),(R Z5269 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z5804,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3061,Z6927,Z3061,Z3061⟩⟩,⟨⟨(R Z693 u16 16),(R Z4559 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5475,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6030,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3401,Z7150,Z3401,Z3401⟩⟩,⟨⟨(R u84 Z1039 84),(R Z5059 u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1870 u108 108),Z5579,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2681,Z6517,Z2681,Z2681⟩,⟨Z3679,Z7371,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4176 u78 78),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1359,(R Z5176 u78 78),Z1359,Z1359⟩,⟨Z2156,(R Z5725 u103 103),Z2156,Z2156⟩,⟨Z2965,Z6843,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z475 12),Z4430,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1498 93),(R Z5290 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),(R Z5832 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3100 u128 128),Z6993,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4603,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨Z1761,Z5495,Z1761,Z1761⟩,⟨(R u113 Z2553 113),Z6152,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3465,Z7209,Z3465,Z3465⟩⟩,⟨⟨(R Z1121 u24 24),(R Z5093 u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1947,Z5608,Z1947,Z1947⟩,⟨Z2755,Z6674,Z2755,Z2755⟩,⟨Z3756,Z7514,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3793,Z7520,(R u1 Z11 1)⟩,⟨(R u88 Z1135 88),(R Z5098 u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1953,Z5614,Z1953,Z1953⟩,⟨Z2771,Z6704,Z2771,Z2771⟩⟩,⟨⟨Z194,Z4194,Z194,Z194⟩,⟨Z1374,(R Z5184 u78 78),Z1374,Z1374⟩,⟨Z2179,Z5733,Z2179,Z2179⟩,⟨Z2978,Z6850,Z2978,Z2978⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4443,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1503 29),Z5296,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z5844,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7011,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4612,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1788,Z5501,Z1788,Z1788⟩,⟨(R u113 Z2558 113),Z6180,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3495,Z7240,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3857,Z7625,(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z5122 u78 78),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1987,Z5645,Z1987,Z1987⟩,⟨Z2797,Z6742,Z2797,Z2797⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4227,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1411,Z5225,Z1411,Z1411⟩,⟨Z2231,(R Z5761 u103 103),Z2231,Z2231⟩,⟨Z2998,Z6884,Z2998,Z2998⟩⟩,⟨⟨Z556,Z4502,Z556,Z556⟩,⟨(R u29 Z1555 29),Z5436,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2397 45),Z5956,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7059,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4659,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1824,Z5538,Z1824,Z1824⟩,⟨(R u113 Z2613 113),Z6274,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3564,Z7278,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4124 u78 78),Z7730,(R u65 Z68 65)⟩,⟨(R u93 Z1286 93),(R Z5145 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2043 8),Z5674,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u64 Z2848 64),Z6769,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z340,Z4334,Z340,Z340⟩,⟨(R u84 Z1448 84),Z5254,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z5789 u103 103),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R Z3048 u127 127),Z6909,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4537,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5461,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2508 113),Z5998,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3327,Z7122,Z3327,Z3327⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z4704,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1850,(R Z5563 u103 103),Z1850,Z1850⟩,⟨(R u84 Z2663 84),Z6416,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3633,Z7345,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4159 u78 78) u103 103),Z7803,(R u65 Z115 65)⟩,⟨Z1345,(R Z5163 u78 78),Z1345,Z1345⟩,⟨(R u109 Z2110 109),Z5711,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2893,Z6829,Z2893,Z2893⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4399,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u93 Z1487 93),Z5275,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z5814,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3067,Z6949,Z3067,Z3067⟩⟩,⟨⟨(R Z746 u16 16),Z4568,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1735,(R Z5481 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6058,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3434,Z7165,Z3434,Z3434⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5066 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1917 109),Z5591,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),Z6536,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3688,Z7386,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,Z7531,(R u65 Z21 65)⟩,⟨Z1148,(R Z5104 u78 78),Z1148,Z1148⟩,⟨Z1962,Z5620,Z1962,Z1962⟩,⟨Z2777,Z6721,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),Z4203,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,(R Z5190 u78 78),Z1383,Z1383⟩,⟨(R Z2184 u108 108),Z5738,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2984,Z6854,Z2984,Z2984⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4451,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1507 29),Z5307,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),Z5850,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3183 u61 61),Z7025,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4623 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1811,Z5511,Z1811,Z1811⟩,⟨(R u49 Z2577 49),Z6190,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3503,Z7251,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,Z7692,(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R Z5128 u78 78),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1999,Z5654,Z1999,Z1999⟩,⟨(R u63 Z2807 63),Z6748,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z298 u78 78),Z4240,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u12 Z1416 12),Z5231,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2236 u108 108),(R Z5765 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3009,Z6891,Z3009,Z3009⟩⟩,⟨⟨(R Z561 u76 76),Z4516,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1565 29),Z5441,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z5964,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z7082,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨(R u84 Z968 84),Z4666,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1828,Z5546,Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z6288,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3575,Z7290,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,(R Z4138 u78 78),Z7739,Z87⟩,⟨Z1307,(R Z5150 u78 78),Z1307,Z1307⟩,⟨(R u8 Z2050 8),(R Z5683 u103 103),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u64 Z2857 64),Z6774,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4347,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u84 Z1457 84),Z5259,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z5794 u103 103),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3052,Z6915,Z3052,Z3052⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4543,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5466,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6012,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,Z7128,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1029 84),Z4714,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1857,Z5569,Z1857,Z1857⟩,⟨(R u84 Z2669 84),Z6496,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3642,Z7354,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4167 u78 78),Z7834,(R u65 Z125 65)⟩,⟨Z1352,(R (R Z5168 u78 78) u103 103),Z1352,Z1352⟩,⟨(R u109 Z2122 109),Z5715,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),Z6834,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4404,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1491 93),Z5281,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),(R Z5821 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6960,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4580,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1751,(R Z5485 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2530 49),Z6082,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3455,Z7180,Z3455,Z3455⟩⟩,⟨⟨Z1095,(R Z5070 u78 78),Z1095,Z1095⟩,⟨Z1931,Z5599,Z1931,Z1931⟩,⟨Z2748,Z6552,Z2748,Z2748⟩,⟨Z3729,Z7491,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,Z7541,(R u65 Z25 65)⟩,⟨Z1167,(R Z5109 u78 78),Z1167,Z1167⟩,⟨Z1968,(R Z5628 u103 103),Z1968,Z1968⟩,⟨Z2782,Z6726,Z2782,Z2782⟩⟩,⟨⟨Z247,Z4211,Z247,Z247⟩,⟨Z1402,Z5213,Z1402,Z1402⟩,⟨Z2189,Z5747,Z2189,Z2189⟩,⟨Z2989,Z6860,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z519 12),Z4463,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1527 93),Z5422,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z5858,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3207 u128 128),Z7039,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z908,(R Z4636 u103 103),Z908,Z908⟩,⟨Z1815,Z5522,Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z6238,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3527,Z7259,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,Z7703,(R u1 Z43 1)⟩,⟨(R u88 Z1242 88),(R Z5134 u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2003,Z5661,Z2003,Z2003⟩,⟨(R (R Z2837 u103 103) u127 127),Z6755,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z304 8),Z4247,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u12 Z1425 12),Z5240,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2240 u108 108),Z5775,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3029,Z6897,Z3029,Z3029⟩⟩,⟨⟨(R u12 Z567 12),(R Z4523 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5449,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u80 Z2476 80),Z5978,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3275 64),Z7087,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u84 Z972 84),Z4686,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u44 Z1833 44),(R Z5551 u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2650 u20 20),Z6360,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3613,Z7311,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4146 u78 78),Z7757,(R u1 Z91 1)⟩,⟨Z1322,(R Z5154 u78 78),Z1322,Z1322⟩,⟨Z2073,Z5695,Z2073,Z2073⟩,⟨(R u88 Z2870 88),Z6800,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u8 Z354 8),Z4356,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1470 29),Z5265,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),Z5799,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3057 64),Z6922,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4555,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5471,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6020,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3393,Z7139,Z3393,Z3393⟩⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z4723,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R Z1866 u108 108),Z5575,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u84 Z2673 84),Z6512,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3671,Z7360,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4172 u78 78),Z7846,(R u65 Z129 65)⟩,⟨Z1356,(R Z5173 u78 78),Z1356,Z1356⟩,⟨(R u44 Z2150 44),Z5721,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2939 113),Z6839,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z459,Z4422,Z459,Z459⟩,⟨(R u93 Z1495 93),(R Z5286 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),(R Z5828 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3087,Z6987,Z3087,Z3087⟩⟩,⟨⟨(R u80 Z760 80),Z4594,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1756,Z5490,Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6126,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,Z7205,Z3462,Z3462⟩⟩,⟨⟨(R Z1116 u24 24),(R Z5090 u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1943,Z5604,Z1943,Z1943⟩,⟨Z2752,Z6610,Z2752,Z2752⟩,⟨Z3738,Z7498,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3847,Z7553,(R u65 Z29 65)⟩,⟨(R Z1173 u24 24),(R Z5116 u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1974,Z5634,Z1974,Z1974⟩,⟨Z2786,Z6734,Z2786,Z2786⟩⟩,⟨⟨(R u8 Z262 8),Z4219,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1407,Z5219,Z1407,Z1407⟩,⟨Z2209,Z5755,Z2209,Z2209⟩,⟨Z2994,Z6872,Z2994,Z2994⟩⟩,⟨⟨Z531,(R Z4483 u103 103),Z531,Z531⟩,⟨(R u93 Z1535 93),Z5428,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2393 45),Z5866,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 (R u63 Z3218 63) 64),Z7054,(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨(R u84 Z924 84),Z4651,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u44 Z1820 44),Z5530,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2602 113),Z6256,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3540,Z7267,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,Z7718,(R u65 Z63 65)⟩,⟨(R u29 Z1255 29),(R (R Z5140 u78 78) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2034 8),Z5667,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2841,Z6760,Z2841,Z2841⟩⟩,⟨⟨(R u8 Z309 8),Z4327,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1440,Z5248,Z1440,Z1440⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5780,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3041,Z6904,Z3041,Z3041⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4530,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1590 93),(R Z5456 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z5990,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3317,Z7093,Z3317,Z3317⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z4699,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1837,Z5557,Z1837,Z1837⟩,⟨(R Z2654 u20 20),Z6372,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3617,Z7323,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4151 u78 78),Z7774,(R u1 Z101 1)⟩,⟨Z1330,(R Z5159 u78 78),Z1330,Z1330⟩,⟨Z2083,Z5703,Z2083,Z2083⟩,⟨(R u88 Z2879 88),Z6809,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4370,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5270,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5805,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u44 Z3062 44),Z6928,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4560 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6033,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3405,Z7158,Z3405,Z3405⟩⟩,⟨⟨Z1042,(R Z5062 u78 78),Z1042,Z1042⟩,⟨Z1871,Z5581,Z1871,Z1871⟩,⟨(R u49 Z2682 49),Z6520,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3680,Z7372,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4178 u78 78),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1360,(R Z5179 u78 78),Z1360,Z1360⟩,⟨Z2161,(R Z5726 u103 103),Z2161,Z2161⟩,⟨Z2970,Z6844,Z2970,Z2970⟩⟩,⟨⟨Z478,Z4432,Z478,Z478⟩,⟨(R u93 Z1499 93),Z5292,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,(R Z5833 u103 103),Z2329,Z2329⟩,⟨(R (R Z3101 u108 108) u128 128),Z6995,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4606,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨Z1762,Z5496,Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z6154,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3467,Z7213,Z3467,Z3467⟩⟩,⟨⟨(R u88 Z1124 88),(R (R Z5094 u78 78) u103 103),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1948,(R Z5609 u103 103),Z1948,Z1948⟩,⟨Z2762,Z6676,Z2762,Z2762⟩,⟨Z3763,Z7516,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3794,Z7522,(R u1 Z18 1)⟩,⟨(R u88 Z1137 88),(R Z5099 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1954,Z5615,Z1954,Z1954⟩,⟨Z2774,Z6714,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z207 1),Z4195,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1375,(R Z5185 u78 78),Z1375,Z1375⟩,⟨Z2180,Z5734,Z2180,Z2180⟩,⟨Z2979,Z6851,Z2979,Z2979⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4446,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1504 29),Z5299,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z5845,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7014,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4614,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,Z5503,Z1789,Z1789⟩,⟨Z2574,Z6182,Z2574,Z2574⟩,⟨Z3496,Z7242,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z7688,Z35⟩,⟨(R u88 Z1229 88),(R Z5123 u78 78),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1989,Z5647,Z1989,Z1989⟩,⟨(R u63 Z2801 63),Z6744,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4231,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1412,(R Z5227 u103 103),Z1412,Z1412⟩,⟨Z2232,(R Z5762 u103 103),Z2232,Z2232⟩,⟨Z2999,Z6885,Z2999,Z2999⟩⟩,⟨⟨Z557,Z4506,Z557,Z557⟩,⟨(R u29 Z1556 29),Z5437,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5958,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7060,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4660,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1825,Z5540,Z1825,Z1825⟩,⟨(R u113 Z2614 113),Z6276,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3566,Z7280,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4130 u78 78),Z7733,(R u65 Z69 65)⟩,⟨(R u93 Z1292 93),(R Z5146 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2045 8),Z5676,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u64 Z2851 64),Z6770,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z343,Z4336,Z343,Z343⟩,⟨(R u84 Z1450 84),Z5255,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5790 u103 103),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3049,Z6911,Z3049,Z3049⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4538,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5462,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2509 113),Z6006,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,Z7124,Z3328,Z3328⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4710,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1851,(R Z5564 u103 103),Z1851,Z1851⟩,⟨(R u84 Z2664 84),Z6430,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3637,Z7347,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4160 u78 78) u103 103),Z7806,(R u65 Z116 65)⟩,⟨Z1347,(R (R Z5165 u78 78) u103 103),Z1347,Z1347⟩,⟨(R u109 Z2115 109),Z5712,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),Z6830,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z429,Z4401,Z429,Z429⟩,⟨(R u93 Z1488 93),(R Z5277 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),(R Z5818 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3068 44),Z6950,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R Z747 u16 16),Z4575,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1736,(R Z5482 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6060,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3451,Z7167,Z3451,Z3451⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5067 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),Z5593,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,Z6546,Z2731,Z2731⟩,⟨Z3707,Z7390,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,Z7533,(R u65 Z22 65)⟩,⟨Z1160,(R Z5105 u78 78),Z1160,Z1160⟩,⟨Z1963,Z5621,Z1963,Z1963⟩,⟨Z2778,Z6722,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z233 65),Z4206,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,Z5208,Z1394,Z1394⟩,⟨(R Z2185 u108 108),Z5739,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2985,Z6857,Z2985,Z2985⟩⟩,⟨⟨Z512,Z4454,Z512,Z512⟩,⟨(R u29 Z1508 29),Z5308,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),Z5853,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3202,Z7027,Z3202,Z3202⟩⟩,⟨⟨Z883,(R Z4627 u103 103),Z883,Z883⟩,⟨(R Z1812 u103 103),(R Z5513 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z6192,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3505,Z7253,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,Z7695,(R u1 Z39 1)⟩,⟨(R u88 Z1236 88),(R Z5129 u78 78),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2000,(R Z5655 u103 103),Z2000,Z2000⟩,⟨(R (R Z2834 u103 103) u127 127),Z6751,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4242,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u12 Z1419 12),Z5232,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2237 u108 108),(R Z5766 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3018 63),Z6892,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4518,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5444,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2435,Z5966,Z2435,Z2435⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7084,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R u84 Z969 84),Z4667,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u44 Z1829 44),Z5547,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2626,Z6350,Z2626,Z2626⟩,⟨Z3589,Z7307,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,(R Z4139 u78 78),Z7742,Z88⟩,⟨Z1309,(R Z5151 u78 78),Z1309,Z1309⟩,⟨Z2067,(R Z5685 u103 103),Z2067,Z2067⟩,⟨(R Z2863 u24 24),Z6775,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4351,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1462 u76 76),(R Z5260 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5796,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u64 Z3053 64),Z6918,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4544,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5468,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6014,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,Z7131,Z3339,Z3339⟩⟩,⟨⟨(R u84 Z1030 84),Z4715,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1860,Z5572,Z1860,Z1860⟩,⟨(R u84 Z2670 84),Z6500,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3644,Z7356,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4169 u78 78),Z7835,(R u65 Z126 65)⟩,⟨Z1353,(R (R Z5169 u78 78) u103 103),Z1353,Z1353⟩,⟨Z2133,(R Z5717 u103 103),Z2133,Z2133⟩,⟨(R u113 Z2928 113),Z6835,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4410,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),Z5282,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),(R Z5824 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3072 44),Z6982,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 Z757 80),Z4583,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1752,(R Z5486 u103 103),Z1752,Z1752⟩,⟨(R u49 Z2531 49),Z6084,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3456,Z7182,Z3456,Z3456⟩⟩,⟨⟨Z1101,(R Z5071 u78 78),Z1101,Z1101⟩,⟨Z1936,(R Z5600 u103 103),Z1936,Z1936⟩,⟨Z2749,Z6578,Z2749,Z2749⟩,⟨Z3733,Z7492,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,Z7542,(R u65 Z26 65)⟩,⟨(R Z1169 u24 24),(R Z5110 u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1969,(R Z5629 u103 103),Z1969,Z1969⟩,⟨Z2783,Z6729,Z2783,Z2783⟩⟩,⟨⟨(R u8 Z250 8),Z4215,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1404,Z5215,Z1404,Z1404⟩,⟨(R u44 Z2197 44),Z5748,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2991,Z6861,Z2991,Z2991⟩⟩,⟨⟨(R u12 Z522 12),Z4470,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1530 93),(R Z5423 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),Z5860,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3208 u128 128),Z7042,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4639 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1817 u103 103),(R Z5524 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),Z6244,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3531,Z7260,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,Z7706,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z5135 u78 78),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2030,Z5663,Z2030,Z2030⟩,⟨(R (R Z2838 u103 103) u127 127),Z6756,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z306 8),Z4248,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1426,Z5241,Z1426,Z1426⟩,⟨Z2241,Z5776,Z2241,Z2241⟩,⟨Z3033,Z6898,Z3033,Z3033⟩⟩,⟨⟨(R u12 Z568 12),(R Z4524 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1580 93),Z5450,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5980,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 Z3278 64),Z7089,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z979,Z4687,Z979,Z979⟩,⟨Z1834,Z5552,Z1834,Z1834⟩,⟨(R Z2651 u20 20),Z6362,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3614,Z7312,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4147 u78 78),Z7761,(R u1 Z92 1)⟩,⟨Z1323,(R Z5155 u78 78),Z1323,Z1323⟩,⟨(R (R Z2079 u72 72) u103 103),Z5698,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2872,Z6801,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z357 8),Z4358,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u29 Z1473 29),Z5266,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),Z5800,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6924,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4556,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5473 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6022,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3395,Z7148,Z3395,Z3395⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z4724,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z1868 u108 108),Z5577,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u84 Z2674 84),Z6514,(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3672,Z7362,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4174 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1357,(R Z5174 u78 78),Z1357,Z1357⟩,⟨(R u44 Z2151 44),Z5722,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2942,Z6840,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z471 12),Z4426,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1496 93),(R Z5288 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),(R Z5829 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3093,Z6988,Z3093,Z3093⟩⟩,⟨⟨Z776,Z4595,Z776,Z776⟩,⟨Z1759,Z5491,Z1759,Z1759⟩,⟨(R u113 Z2551 113),Z6128,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3463,Z7206,Z3463,Z3463⟩⟩,⟨⟨(R Z1118 u24 24),(R Z5091 u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1945,Z5605,Z1945,Z1945⟩,⟨Z2753,Z6654,Z2753,Z2753⟩,⟨Z3739,Z7512,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3850,Z7555,(R u65 Z30 65)⟩,⟨(R u88 Z1180 88),(R Z5117 u78 78),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1975,Z5636,Z1975,Z1975⟩,⟨Z2787,Z6737,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z263 8),(R Z4222 u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1408,Z5220,Z1408,Z1408⟩,⟨Z2215,Z5757,Z2215,Z2215⟩,⟨Z2995,Z6874,Z2995,Z2995⟩⟩,⟨⟨Z551,Z4487,Z551,Z551⟩,⟨(R Z1552 u78 78),Z5429,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5869,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7055,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z934,Z4655,Z934,Z934⟩,⟨Z1821,Z5532,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6260,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3542,Z7268,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3888,Z7720,(R u65 Z64 65)⟩,⟨(R u29 Z1261 29),(R Z5141 u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u8 Z2037 8),Z5668,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u64 Z2842 64),Z6762,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u8 Z310 8),Z4330,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1443,(R Z5250 u103 103),Z1443,Z1443⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5783,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3045,Z6906,Z3045,Z3045⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4531,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1591 93),Z5457,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z5992,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,Z7098,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1018 84),Z4700,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u44 Z1838 44),(R Z5559 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2659,Z6382,Z2659,Z2659⟩,⟨Z3619,Z7324,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4152 u78 78),Z7782,(R u1 Z102 1)⟩,⟨Z1336,(R Z5160 u78 78),Z1336,Z1336⟩,⟨(R u45 Z2084 45),Z5708,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u88 Z2882 88),Z6812,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4378,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1484 93),Z5271,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z5807,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3063 64),Z6930,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4563,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1729,Z5477,Z1729,Z1729⟩,⟨Z2522,Z6034,Z2522,Z2522⟩,⟨Z3410,Z7159,Z3410,Z3410⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5063 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),Z5582,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2708 113),Z6524,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3682,Z7373,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4179 u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1362,(R Z5180 u78 78),Z1362,Z1362⟩,⟨Z2170,(R Z5728 u103 103),Z2170,Z2170⟩,⟨Z2972,Z6845,Z2972,Z2972⟩⟩,⟨⟨Z495,Z4434,Z495,Z495⟩,⟨Z1500,Z5293,Z1500,Z1500⟩,⟨(R u45 Z2333 45),(R Z5835 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7003,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4607,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨Z1763,Z5497,Z1763,Z1763⟩,⟨(R u113 Z2555 113),Z6156,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3488,Z7216,Z3488,Z3488⟩⟩,⟨⟨(R u88 Z1125 88),(R Z5095 u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1949,Z5610,Z1949,Z1949⟩,⟨Z2768,Z6678,Z2768,Z2768⟩,⟨Z3767,Z7517,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3797,Z7523,(R u65 Z19 65)⟩,⟨Z1140,(R Z5100 u78 78),Z1140,Z1140⟩,⟨Z1956,Z5618,Z1956,Z1956⟩,⟨Z2775,Z6715,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),Z4198,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1380,(R Z5187 u78 78),Z1380,Z1380⟩,⟨Z2182,Z5735,Z2182,Z2182⟩,⟨Z2982,Z6852,Z2982,Z2982⟩⟩,⟨⟨(R Z509 u76 76),Z4447,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1505 29),Z5300,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z5847,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,Z7022,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4615,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1791,Z5504,Z1791,Z1791⟩,⟨Z2575,Z6184,Z2575,Z2575⟩,⟨Z3498,Z7244,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,Z7689,(R u1 Z36 1)⟩,⟨(R u88 Z1231 88),(R Z5125 u78 78),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1996,Z5648,Z1996,Z1996⟩,⟨Z2803,Z6745,Z2803,Z2803⟩⟩,⟨⟨(R Z296 u72 72),Z4234,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1413,Z5228,Z1413,Z1413⟩,⟨Z2233,(R Z5763 u103 103),Z2233,Z2233⟩,⟨(R u63 Z3005 63),Z6887,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R Z559 u76 76),Z4514,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5438,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2409 109),Z5960,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z7062,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z962,Z4663,Z962,Z962⟩,⟨(R u44 Z1826 44),(R Z5543 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2615 113),Z6280,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3569,Z7281,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4131 u78 78),Z7735,(R u65 Z70 65)⟩,⟨(R u93 Z1293 93),(R Z5148 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2046 8),Z5677,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2852,Z6771,Z2852,Z2852⟩⟩,⟨⟨(R Z347 u72 72),Z4342,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1452,Z5256,Z1452,Z1452⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z5792 u103 103),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R Z3050 u127 127),Z6912,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4539,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5464,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2510 113),Z6008,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,Z7125,Z3333,Z3333⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z4711,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1854,Z5567,Z1854,Z1854⟩,⟨Z2665,Z6432,Z2665,Z2665⟩,⟨Z3639,Z7351,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4162 u78 78),Z7810,(R u65 Z117 65)⟩,⟨Z1349,(R (R Z5166 u78 78) u103 103),Z1349,Z1349⟩,⟨(R u109 Z2116 109),Z5713,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2916 u61 61),Z6831,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u65 Z434 65),Z4402,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),Z5278,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),(R Z5819 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6951,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4576,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1737,(R Z5483 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6078,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3452,Z7177,Z3452,Z3452⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5068 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z5595,Z1924,Z1924⟩,⟨Z2734,Z6548,Z2734,Z2734⟩,⟨Z3710,Z7393,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z7534,(R u65 Z23 65)⟩,⟨Z1161,(R Z5106 u78 78),Z1161,Z1161⟩,⟨Z1966,(R Z5625 u103 103),Z1966,Z1966⟩,⟨Z2780,Z6723,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z239 65),Z4207,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1396,Z5211,Z1396,Z1396⟩,⟨(R Z2186 u108 108),Z5740,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2986,Z6858,Z2986,Z2986⟩⟩,⟨⟨(R u12 Z516 12),Z4458,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1509 29),Z5310,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z5855,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3205 u128 128),Z7029,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4631 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1813 u103 103),Z5516,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),Z6214,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3506,Z7255,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,Z7697,(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R Z5132 u78 78),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2001,Z5659,Z2001,Z2001⟩,⟨(R Z2835 u127 127),Z6753,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z300,Z4243,Z300,Z300⟩,⟨Z1420,Z5233,Z1420,Z1420⟩,⟨(R Z2238 u108 108),Z5770,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3023,Z6893,Z3023,Z3023⟩⟩,⟨⟨(R Z563 u76 76),Z4519,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1567 29),Z5445,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5968,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7085,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨(R u84 Z970 84),Z4679,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1830,Z5548,Z1830,Z1830⟩,⟨Z2628,Z6352,Z2628,Z2628⟩,⟨Z3593,Z7309,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4142 u78 78),Z7743,(R u1 Z89 1)⟩,⟨Z1315,(R Z5152 u78 78),Z1315,Z1315⟩,⟨Z2068,Z5689,Z2068,Z2068⟩,⟨Z2867,Z6777,Z2867,Z2867⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4352,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1468 29),Z5261,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2263 44),Z5797,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3054,Z6919,Z3054,Z3054⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4546,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5469,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z6016,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3382,Z7133,Z3382,Z3382⟩⟩,⟨⟨(R u84 Z1031 84),Z4716,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1863,Z5573,Z1863,Z1863⟩,⟨Z2671,Z6504,Z2671,Z2671⟩,⟨Z3649,Z7357,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4170 u78 78),Z7840,(R u65 Z127 65)⟩,⟨Z1354,(R (R Z5170 u78 78) u103 103),Z1354,Z1354⟩,⟨Z2136,Z5718,Z2136,Z2136⟩,⟨(R u113 Z2933 113),Z6836,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4414,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),Z5283,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z5825 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3080,Z6984,Z3080,Z3080⟩⟩,⟨⟨(R u80 Z758 80),Z4584,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1753,Z5488,Z1753,Z1753⟩,⟨(R u49 Z2532 49),Z6086,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3458,Z7202,Z3458,Z3458⟩⟩,⟨⟨Z1102,(R Z5088 u78 78),Z1102,Z1102⟩,⟨Z1937,Z5601,Z1937,Z1937⟩,⟨Z2750,Z6582,Z2750,Z2750⟩,⟨Z3735,Z7493,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3837,Z7543,(R u65 Z27 65)⟩,⟨(R Z1170 u24 24),(R Z5111 u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1971,(R Z5630 u103 103),Z1971,Z1971⟩,⟨Z2784,Z6731,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z260 8),Z4216,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1405,Z5216,Z1405,Z1405⟩,⟨(R u44 Z2198 44),Z5750,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2992,Z6869,Z2992,Z2992⟩⟩,⟨⟨Z524,Z4474,Z524,Z524⟩,⟨(R u93 Z1531 93),Z5426,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z5863,Z2382,Z2382⟩,⟨Z3209,Z7045,Z3209,Z3209⟩⟩,⟨⟨(R u84 Z922 84),(R Z4643 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1818,Z5527,Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z6250,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3533,Z7263,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,Z7707,(R u1 Z45 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z5138 u78 78),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2031,(R Z5664 u103 103),Z2031,Z2031⟩,⟨(R (R Z2839 u103 103) u127 127),Z6758,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z307 8),Z4318,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u12 Z1429 12),Z5243,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u44 Z2243 44),Z5777,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3034,Z6901,Z3034,Z3034⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4526,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1581 93),Z5454,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),Z5986,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3279 64),Z7090,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z980,Z4693,Z980,Z980⟩,⟨(R u44 Z1835 44),Z5553,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2652 u20 20),Z6368,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3615,Z7314,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4148 u78 78),Z7770,(R u1 Z99 1)⟩,⟨Z1327,(R (R Z5157 u78 78) u103 103),Z1327,Z1327⟩,⟨(R (R Z2081 u72 72) u103 103),Z5700,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u88 Z2876 88),Z6804,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u8 Z360 8),Z4362,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1474 29),Z5268,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),Z5803,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u44 Z3060 44),Z6926,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4558 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5474,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6024,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3397,Z7149,Z3397,Z3397⟩⟩,⟨⟨(R u84 Z1035 84),(R Z5058 u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1869 u108 108),Z5578,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2675,Z6516,Z2675,Z2675⟩,⟨Z3675,Z7368,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R Z4175 u78 78),Z141,Z141⟩,⟨Z1358,(R Z5175 u78 78),Z1358,Z1358⟩,⟨(R u44 Z2152 44),Z5723,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2946,Z6842,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z472 12),Z4427,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1497 93),(R Z5289 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),(R Z5830 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6992,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z813 80),Z4599,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1760,Z5494,Z1760,Z1760⟩,⟨(R u113 Z2552 113),Z6150,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3464,Z7207,Z3464,Z3464⟩⟩,⟨⟨(R Z1119 u24 24),(R Z5092 u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1946,Z5606,Z1946,Z1946⟩,⟨Z2754,Z6656,Z2754,Z2754⟩,⟨Z3741,Z7513,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3852,Z7559,(R u65 Z31 65)⟩,⟨(R u88 Z1184 88),(R Z5118 u78 78),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1983,Z5639,Z1983,Z1983⟩,⟨(R u63 Z2795 63),Z6738,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z267,(R Z4223 u103 103),Z267,Z267⟩,⟨Z1409,Z5223,Z1409,Z1409⟩,⟨Z2229,Z5758,Z2229,Z2229⟩,⟨Z2996,Z6875,Z2996,Z2996⟩⟩,⟨⟨Z554,Z4490,Z554,Z554⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨(R u45 Z2395 45),Z5874,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7057,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨Z936,Z4656,Z936,Z936⟩,⟨Z1822,(R Z5534 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z6264,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3543,Z7269,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4122 u78 78),Z7721,(R u65 Z65 65)⟩,⟨(R u29 Z1266 29),(R Z5142 u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u8 Z2039 8),Z5669,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u64 Z2845 64),Z6766,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z320,Z4331,Z320,Z320⟩,⟨(R u84 Z1444 84),Z5251,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5784,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R Z3046 u127 127),Z6907,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u12 Z579 12),Z4534,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1593 93),Z5458,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z5994,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,Z7119,Z3320,Z3320⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4702,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1845,(R Z5560 u103 103),Z1845,Z1845⟩,⟨Z2660,Z6392,Z2660,Z2660⟩,⟨Z3620,Z7343,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4154 u78 78),Z7785,(R u1 Z103 1)⟩,⟨Z1341,(R Z5161 u78 78),Z1341,Z1341⟩,⟨(R u45 Z2089 45),(R Z5709 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u88 Z2885 88),Z6813,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4384,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u93 Z1485 93),Z5273,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z5811,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6946,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨Z696,Z4564,Z696,Z696⟩,⟨Z1730,Z5478,Z1730,Z1730⟩,⟨(R u49 Z2523 49),Z6038,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3432,Z7161,Z3432,Z3432⟩⟩,⟨⟨Z1065,(R Z5064 u78 78),Z1065,Z1065⟩,⟨(R u109 Z1905 109),Z5587,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z6528,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3684,Z7375,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4182 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1368,(R Z5181 u78 78),Z1368,Z1368⟩,⟨Z2171,(R Z5729 u103 103),Z2171,Z2171⟩,⟨Z2973,Z6846,Z2973,Z2973⟩⟩,⟨⟨Z505,(R Z4439 u103 103),Z505,Z505⟩,⟨(R u29 Z1501 29),Z5294,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z5839,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7005,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4608,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,Z5499,Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6170,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3489,Z7238,Z3489,Z3489⟩⟩,⟨⟨(R u88 Z1133 88),(R Z5096 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1950,Z5611,Z1950,Z1950⟩,⟨Z2769,Z6682,Z2769,Z2769⟩,⟨Z3773,Z7518,Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28552 ok28552)
