import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s28262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 7969822198936891752496) (lf 57349)) (node (lf 131403384938639) (lf 1116978477548552220) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 7896161332227578953792) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 1062963870396416080) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1155085) (lf 117653516083230) (lf 1155085) (lf 1155085)) (node (lf 135802102669491) (lf 954875276826345502) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771141) (lf 675618011243266062) (lf 134704738771141) (lf 134704738771141)) (node (lf 13798705064518622167094) (lf 8781478918390379118604) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 3691241495) (lf 900819991971561526) (lf 3691241495) (lf 3691241495)) (node (lf 1548349) (lf 1135023662652096552) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 1062946279485440048) (lf 1810643) (lf 1810643)) (node (lf 25770819704) (lf 8560262105793049591822) (lf 25770819704) (lf 25770819704))) (node (node (lf 819750800901554310) (lf 1135043453861691459) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670170696942895236) (lf 7896125293534955274286) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 1062930885047582740) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 9076861016248450646038) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 85766403506204) (lf 9076680890955053170744) (lf 7158066364012550996100)) (node (lf 3288703017) (lf 138546786926622) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132676) (lf 9298122893429356281928) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040730801) (lf 6051171644292049518604) (lf 16040730801) (lf 16040730801))) (node (node (lf 7527046286980775231620) (lf 783720904101576748) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737953558581) (lf 864785690750451752) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254295) (lf 738675560972320788) (lf 65426915254295) (lf 65426915254295)) (node (lf 2039929) (lf 6789068429939049660430) (lf 2039929) (lf 2039929))) (node (node (lf 1261056277933637652) (lf 918839882200670272) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 16980091061) (lf 7527091331768779194412) (lf 16980091061) (lf 16980091061)) (node (lf 2072797) (lf 972886381565771846) (lf 2072797) (lf 2072797)) (node (lf 3440913) (lf 7674584206371291693076) (lf 3440913) (lf 3440913))) (node (node (lf 3154485291) (lf 810733698323644444) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 9150449850652492824628) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 828752500516913188) (lf 7986798663) (lf 7986798663)) (node (lf 3375433) (lf 8707655926492527198244) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13221666949) (lf 918820090991370268) (lf 8560262135479863541828) (lf 13221666949)) (node (lf 31339638464533) (lf 954858784151683102) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 85221681725454) (lf 44535523156041) (lf 44535523156041)) (node (lf 1108019665060905138) (lf 6124994649384040972300) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 5435940877) (lf 819750800632234030) (lf 5435940877) (lf 5435940877)) (node (lf 4362543145) (lf 864790088797028392) (lf 4362543145) (lf 4362543145)) (node (lf 135804116066455) (lf 936833944711200790) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 7231862345302922264590) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8117414155484147122316) (lf 954873077803057219) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 7896125292435443646508) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 828739306377379852) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 8560172037099036901396) (lf 3440927) (lf 3440927))) (node (node (lf 97318390243469) (lf 7895981168451274506268) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013063) (lf 9298276004821570879540) (lf 119311039013063) (lf 119311039013063)) (node (lf 13282196222757368004648) (lf 1098969577671262246) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244369) (lf 9076680879959936892964) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208417415) (lf 98966985670686) (lf 9076843038133824847960) (lf 11208417415)) (node (lf 9002839869819446395028) (lf 1116992771199516702) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610181) (lf 698136016963354636) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641205973) (lf 6494001588452941152268) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46732801187861) (lf 1135014320159031342) (lf 46732801187861) (lf 46732801187861)) (node (lf 516147) (lf 954868679756480552) (lf 516147) (lf 516147)) (node (lf 14564384981) (lf 1062939682415673380) (lf 14564384981) (lf 14564384981)) (node (lf 1007731) (lf 8707655914397899292686) (lf 1007731) (lf 1007731))) (node (node (lf 88255274414894044227608610) (lf 117653516173379) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630403) (lf 7896026214343152943150) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 936826796946096142) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 8707601875600417259542) (lf 3457327) (lf 3457327))) (node (node (lf 61026184060943) (lf 7527091322972686172188) (lf 61026184060943) (lf 61026184060943)) (node (lf 7969930299079227113608) (lf 1135007169977630774) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1071986469458493610) (lf 1107986672530669624) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3318163) (lf 9002983975657512042532) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 7969876242132420296752) (lf 1204357)) (node (lf 8781442908838841073806) (lf 9298122869240100470812) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082885) (lf 9298122889031309770816) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503516619794991923246) (lf 1062968268442927192) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5167620109) (lf 138546787147806) (lf 5167620109) (lf 5167620109)) (node (lf 135802102669463) (lf 116553870327838) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 792718756098211854) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775538359) (lf 8707745985290935238668) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47832447049751) (lf 954863187500105782) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389140541) (lf 6715398563727063498796) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 972878684984377400) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 6051207677487115059220) (lf 3187075) (lf 3187075))) (node (node (lf 8486322024707295297670) (lf 810733698323562524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848834) (lf 963865983540903982) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906676933) (lf 747680010642702358) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 7305658340891777351716) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 878296495806578716) (lf 8560226100085774745656) (lf 4630618117)) (node (lf 12953460911) (lf 900814488306286622) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898083468) (lf 1135019264605536332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638077617) (lf 7305550241306580729868) (lf 15638077617) (lf 15638077617))) (node (node (lf 3154370575) (lf 900814494413422636) (lf 3154370575) (lf 3154370575)) (node (lf 35737953558569) (lf 954857684640038952) (lf 35737953558569) (lf 35737953558569)) (node (lf 103366625961301253300994070) (lf 882790749048438804) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147481) (lf 6124994650483552600078) (lf 8121147481) (lf 8121147481))) (node (node (lf 253979) (lf 954868679756505152) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 1062963871671484496) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 9002749779680795328532) (lf 3408153) (lf 3408153))) (node (node (lf 8633859947400709554314) (lf 918820090991149084) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 7822320306140008218676) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1044925282631090212) (lf 16577798375) (lf 16577798375)) (node (lf 3490121) (lf 7305739405685070168100) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2617368583) (lf 954852741669879836) (lf 7969930297422576746566) (lf 2617368583)) (node (lf 93091568025198314593337364) (lf 864790088797028382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513254010252525640) (lf 91269868093478) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 66528305913909) (lf 6125057699778824273932) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 149538950201356) (lf 918829986596020270) (lf 149538950201356) (lf 149538950201356)) (node (lf 106115288719541) (lf 1116991671687872552) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108004270018969750) (lf 1062934734277804054) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905775456441) (lf 8560027918612425900046) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10551960982613777399822) (lf 1117002666804314179) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691389105) (lf 1116987273641574444) (lf 106115691389105) (lf 106115691389105)) (node (lf 942183) (lf 972854494453497868) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 8560226080294565445652) (lf 3178789) (lf 3178789))) (node (node (lf 130304812884133) (lf 7084333436405832597532) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125705) (lf 7822284278442500816950) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282196222757233557544) (lf 891809492369981488) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3539285) (lf 8707755005684329529380) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9195012228) (lf 105564055535646) (lf 9076897090125446414440) (lf 9195012228)) (node (lf 31339772796967) (lf 105558351282206) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 747682759690207244) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 7969741114352389636108) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108525670533) (lf 900818886352986164) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558540946620442) (lf 954873077803057192) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 136903762043081) (lf 891803996086911014) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389566525) (lf 7969822180245194080270) (lf 8389566525) (lf 8389566525))) (node (node (lf 99517413499013) (lf 138546787237955) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 7527136368864564609070) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 1098956383531728910) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 7969786155846221561878) (lf 3391797) (lf 3391797))) (node (node (lf 91276186993368266130636814) (lf 864776895597117468) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560262142083443753096) (lf 7527172407557188288576) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429788191944442740780) (lf 1044942874817134660) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3211625) (lf 9003074047650059616292) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 8560262124484747264048) (lf 1204359)) (node (lf 1450033) (lf 100059182333982) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 9150503904843137646664) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 1108013060809736296) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049477) (lf 100066497314856) (lf 95118293049477) (lf 95118293049477)) (node (lf 135801968320663) (lf 963886874261880862) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834406036) (lf 936833944174329870) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775440055) (lf 7969930265536739541004) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 963870385950048390) (lf 1116992774085738550) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107757) (lf 783720898397323308) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 1107986673805738040) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 7674521155976508391444) (lf 3326211) (lf 3326211))) (node (node (lf 31339370061863) (lf 918820090991067164) (lf 31339370061863) (lf 31339370061863)) (node (lf 98531217821735768159698950) (lf 9150548926545760272430) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369543845) (lf 891795198718820374) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 8707610890496253411364) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9463472261) (lf 819744752848519196) (lf 7674737355146901635140) (lf 9463472261)) (node (lf 3691421747) (lf 963864884028997662) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806735) (lf 1117009263874179150) (lf 61028331806735) (lf 61028331806735)) (node (lf 130857454665904) (lf 8707502790911056789516) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 43433863667727) (lf 918841537910636588) (lf 43433863667727) (lf 43433863667727)) (node (lf 66524279136297) (lf 819750793317302312) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441748167) (lf 1044920335634071572) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131097) (lf 7305586271203111387150) (lf 8121131097) (lf 8121131097))) (node (node (lf 1286173) (lf 1135012670153392192) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 7527172396562072010796) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 1099008061853302892) (lf 6376054863) (lf 6376054863)) (node (lf 3375389) (lf 6789194534027151147028) (lf 3375389) (lf 3375389))) (node (node (lf 59926672416781) (lf 1134992876326158364) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745221) (lf 7822338320538517733428) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 792724803009511462) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 8707691955289546227748) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4765048839) (lf 1134996726765027356) (lf 8707836089169320017990) (lf 4765048839)) (node (lf 134702859493557) (lf 1116991671687872542) (lf 134702859493557) (lf 134702859493557)) (node (lf 1712329) (lf 108862054137926) (lf 1712329) (lf 1712329)) (node (lf 136905641320661) (lf 7305649320498383061004) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1543675923) (lf 107214061289518) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897460) (lf 918834384642424872) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401685) (lf 828752501791981604) (lf 5973401685) (lf 5973401685)) (node (lf 136905641107641) (lf 9076536752677232869390) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 303139) (lf 112155421147203) (lf 303139) (lf 303139)) (node (lf 12953559217) (lf 9298122878036193493036) (lf 12953559217) (lf 12953559217)) (node (lf 1925349) (lf 666610819303374862) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 6125057705276382412822) (lf 3326245) (lf 3326245))) (node (node (lf 8707655931444491223180) (lf 7895990175650529263644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455598217) (lf 900819986267308086) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 1062946278210371632) (lf 15638241481) (lf 15638241481)) (node (lf 3473751) (lf 8560226089090658467876) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13422895238) (lf 109964249595934) (lf 13422895238) (lf 13422895238)) (node (lf 30239992635415) (lf 1135012667535654942) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974708232082422267924) (lf 891797947766325260) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9298276040563618513076) (lf 7969786150348663422988) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 954848892909928580) (lf 954862087988478004) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548443) (lf 112155421147176) (lf 1548443) (lf 1548443)) (node (lf 16711885001) (lf 1062940781927301158) (lf 16711885001) (lf 16711885001)) (node (lf 139104060407996) (lf 7305793436785970806798) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1026915284114751620) (lf 1117009263874179139) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 9150449847353957941294) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 747678911131074580) (lf 7047258181) (lf 7047258181)) (node (lf 3408183) (lf 7674728322658879438870) (lf 3408183) (lf 3408183))) (node (node (lf 97318524510375) (lf 7896107269240841109532) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 918839882334961728) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 936857583271673926) (lf 130307900154029) (lf 130307900154029)) (node (lf 3195245) (lf 7969786164642314584102) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1335435) (lf 3211649) (lf 7305793459875714990136) (lf 1335435)) (node (lf 35737416622121) (lf 5234819102) (lf 35737416622121) (lf 35737416622121)) (node (lf 130306155323533) (lf 1135017065582280776) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960209) (lf 1108016359344619630) (lf 16040960209) (lf 16040960209))) (node (node (lf 774704907278172292) (lf 116559171977256) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076626847213796245654) (lf 1135024762163740702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 1071941932995690510) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 9003074034455920082956) (lf 16577781975) (lf 16577781975))) (node (node (lf 5973155863) (lf 900825489529700416) (lf 5973155863) (lf 5973155863)) (node (lf 12953559197) (lf 7527082324569524437036) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 1044942876092203076) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 6493992585651732906004) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128485) (lf 1116978477548159004) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035937878814244998) (lf 7379517383576880857140) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986815079) (lf 1062931984559210518) (lf 7986815079) (lf 7986815079)) (node (lf 3227975) (lf 7305703376888051138596) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 900809546141335580) (lf 9002902928456405270596) (lf 10000375941)) (node (lf 12282388627) (lf 864786790262095902) (lf 12282388627) (lf 12282388627)) (node (lf 100948774286038799349235726) (lf 9150548947436481200212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662547) (lf 6789068428839538032652) (lf 16443662547) (lf 16443662547))) (node (node (lf 11678113930) (lf 963864884029186092) (lf 11678113930) (lf 11678113930)) (node (lf 66524816023605) (lf 95662746484776) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441649815) (lf 792718756635082774) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121032761) (lf 9002686725987477143566) (lf 8121032761) (lf 8121032761))) (node (node (lf 10478164998020038606860) (lf 109962102161480) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 9150485875051465343020) (lf 12953575599) (lf 12953575599)) (node (lf 1810649) (lf 675616919046504460) (lf 1810649) (lf 1810649)) (node (lf 3490077) (lf 9002839851673342902292) (lf 3490077) (lf 3490077))) (node (node (lf 97318390292645) (lf 7379472334386467536924) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101532535098593321028) (lf 7896161325630509187124) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15503777959) (lf 936839991085629478) (lf 15503777959) (lf 15503777959)) (node (lf 3457359) (lf 7969876235535350530084) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355786375) (lf 94562496643102) (lf 8560262142076933308496) (lf 13355786375)) (node (lf 134702322458773) (lf 918834384642424862) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 129752775065708) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 8707601870102859120652) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1220629) (lf 963865983540813870) (lf 1220629) (lf 1220629)) (node (lf 136352328261812) (lf 1116992771199516712) (lf 136352328261812) (lf 136352328261812)) (node (lf 5973385289) (lf 936838892849070116) (lf 5973385289) (lf 5973385289)) (node (lf 1121531563521802424) (lf 7231916388498450808846) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1400995) (lf 1117004865827602499) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 9150395804158429397038) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 792711608869978126) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 7305649325995941199894) (lf 3326247) (lf 3326247))) (node (node (lf 1433647) (lf 7527082315773431414812) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 9298059833138968330294) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 936849886690279480) (lf 15906726091) (lf 15906726091)) (node (lf 3391835) (lf 9076734923155465437220) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11476770955) (lf 5235040286) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 963880277192015902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771155) (lf 1062926485121359884) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040562678857908) (lf 7674674273965792755724) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 954862087519248516) (lf 1116991674574110772) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466539) (lf 117653516173352) (lf 1466539) (lf 1466539)) (node (lf 1007709) (lf 891809493645049904) (lf 1007709) (lf 1007709)) (node (lf 2015422) (lf 7674737325460087685134) (lf 2015422) (lf 2015422))) (node (node (lf 88859811120685952419553314) (lf 1117010363385823299) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377247941) (lf 7896107279136445759534) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 891794099207192596) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 7969885235038023893014) (lf 3391803) (lf 3391803))) (node (node (lf 131403519221927) (lf 7822338307344378200092) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388872717) (lf 954868679756595264) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 1098987169857306694) (lf 16980484301) (lf 16980484301)) (node (lf 3277173) (lf 7674737338654227218470) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309943) (lf 8560118009296671146032) (lf 77978150488493595035746308)) (node (lf 131404458745999) (lf 9150539909450900865052) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344237589254090412032012) (lf 9150539929242110165056) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 1098992667415445584) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 24740957888523) (lf 117660831105054) (lf 24740957888523) (lf 24740957888523)) (node (lf 135802505339063) (lf 963882476215304222) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307415701) (lf 698140415144149006) (lf 119311307415701) (lf 119311307415701)) (node (lf 113038991888536552793096246) (lf 7305793435686459179020) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838725143) (lf 918834384642531382) (lf 5838725143) (lf 5838725143)) (node (lf 4362575925) (lf 1117010363385823272) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 1098975076504469552) (lf 1810635) (lf 1810635)) (node (lf 25770819648) (lf 9002983963562884136974) (lf 25770819648) (lf 25770819648))) (node (node (lf 1035927981531652258) (lf 85764591566876) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670172895966150788) (lf 9150503890549486485550) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1098959682066612244) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 6494001601647080685604) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 89620666974236) (lf 7674737348549831868472) (lf 1089541)) (node (lf 4362477613) (lf 783720896249823262) (lf 4362477613) (lf 4362477613)) (node (lf 8117504253868195217548) (lf 9298276015816687157320) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906709713) (lf 6124958620587021942796) (lf 15906709713) (lf 15906709713))) (node (node (lf 918828892453707908) (lf 878297596391964716) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339772813353) (lf 900814488306286632) (lf 31339772813353) (lf 31339772813353)) (node (lf 65427317907527) (lf 747682760227078164) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147509) (lf 7969660050658608447502) (lf 8121147509) (lf 8121147509))) (node (node (lf 153937533927446) (lf 105564055650368) (lf 153937533927446) (lf 153937533927446)) (node (lf 12684992669) (lf 7896026213243641315372) (lf 12684992669) (lf 12684992669)) (node (lf 1810589) (lf 1044943975603830854) (lf 1810589) (lf 1810589)) (node (lf 3457297) (lf 7969732111551181389844) (lf 3457297) (lf 3457297))) (node (node (lf 11745468587) (lf 819740897712603164) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 9298023803242437673012) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 891802895300214820) (lf 7986798631) (lf 7986798631)) (node (lf 3408201) (lf 9002803831672416895012) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221798021) (lf 918841536836894748) (lf 9076770969544670511172) (lf 13221798021)) (node (lf 64325255864357) (lf 963865983540641822) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465229) (lf 85222084378644) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 6493929530858903093260) (lf 2007157) (lf 2007157))) (node (node (lf 5436219407) (lf 864786796906020910) (lf 5436219407) (lf 5436219407)) (node (lf 66524816023593) (lf 900818886352863272) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108004270019068102) (lf 972862741730230294) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775554777) (lf 7305649321597894688782) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10551816850382935736334) (lf 954873085252239432) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 9150503889449974857772) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 882782501905924108) (lf 876645) (lf 876645)) (node (lf 3473695) (lf 9076680871163843870740) (lf 3473695) (lf 3473695))) (node (node (lf 130304007577765) (lf 9150359765465805717532) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 7379562420672666271798) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282128667113555558440) (lf 1107976776926019622) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391829) (lf 7674737337554715590692) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355901063) (lf 98960543219742) (lf 9076861052532334362712) (lf 13355901063)) (node (lf 9002857884217955877012) (lf 1135007169977434142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 698139315498287116) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641205941) (lf 6789149493632830849036) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516339626131) (lf 819754099167117364) (lf 99516339626131) (lf 99516339626131)) (node (lf 516139) (lf 963875879145439272) (lf 516139) (lf 516139)) (node (lf 136903762043093) (lf 1071946881670430756) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007723) (lf 7231952417295469838350) (lf 1007723) (lf 1007723))) (node (node (lf 88255274378863047984037892) (lf 117660831105102) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 9150404811357684154414) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 972855593965125646) (lf 1925315) (lf 1925315)) (node (lf 3506479) (lf 6789149499130388987926) (lf 3506479) (lf 3506479))) (node (node (lf 25841409253391) (lf 7896026204447548293148) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560226109437932765320) (lf 9150539923744552026166) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 891820487486259268) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 9076770951952484466724) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 7674737344151785357360) (lf 1335429)) (node (lf 8781505959783715651726) (lf 9298275991627431346204) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323595) (lf 9298276011418640646208) (lf 130306155323595) (lf 130306155323595)) (node (lf 1958123) (lf 1098997065461956696) (lf 1958123) (lf 1958123))) (node (node (lf 5167751181) (lf 94568939094056) (lf 5167751181) (lf 5167751181)) (node (lf 100617327796375) (lf 117653516173342) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 828747553117241358) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130791) (lf 7674737324360576057356) (lf 16712130791) (lf 16712130791))) (node (node (lf 100065692762246) (lf 954863182198366262) (lf 100065692762246) (lf 100065692762246)) (node (lf 4094074909) (lf 7084333445201925619756) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 1044936279022436408) (lf 1663131) (lf 1663131)) (node (lf 3195139) (lf 6124994653782087483412) (lf 3195139) (lf 3195139))) (node (node (lf 26940786663461) (lf 819740897712521244) (lf 26940786663461) (lf 26940786663461)) (node (lf 98530627489893313900199942) (lf 1116988373153202222) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676901) (lf 792716006916489238) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 7674593222366639472676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 783715955829489692) (lf 8707800052675719594040) (lf 2483200005)) (node (lf 12953460909) (lf 918828887084204062) (lf 12953460909) (lf 12953460909)) (node (lf 44535523139655) (lf 9150539935839179931724) (lf 44535523139655) (lf 44535523139655)) (node (lf 130857723298000) (lf 7674485122781442850828) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 5301854223) (lf 900814488306475052) (lf 5301854223) (lf 5301854223)) (node (lf 4362543159) (lf 963864884028997672) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 891797948303196180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295513) (lf 6493929531958414721038) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1286299) (lf 963875884313002048) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 864785691690139692) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 1062968269717995608) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 6494001592850987663380) (lf 3424537) (lf 3424537))) (node (node (lf 1417261) (lf 85767141785628) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 7896107282434980642868) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 1062939681140604964) (lf 15638257863) (lf 15638257863)) (node (lf 3539273) (lf 7674674287159932289060) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4764852231) (lf 954848888547205148) (lf 8560226107782356140102) (lf 4764852231)) (node (lf 101716973740197) (lf 900818886352863262) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432137) (lf 96767426232368) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 6493992581253686394892) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1225023082331226124) (lf 918841538044854318) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 136901614297269) (lf 1135006070465789992) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108003719927611542) (lf 1107970730551590934) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775325369) (lf 8707601871202370748430) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86441664369572064459407374) (lf 1117002671837872200) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575609) (lf 1135001672419491884) (lf 12953575609) (lf 12953575609)) (node (lf 942115) (lf 1044912088491556876) (lf 942115) (lf 942115)) (node (lf 3195173) (lf 9002947938064399990804) (lf 3195173) (lf 3195173))) (node (node (lf 130303739076749) (lf 7379481341585722294300) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 9150449851752004452406) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016103) (lf 936845488643768368) (lf 16712016103) (lf 16712016103)) (node (lf 3359063) (lf 9002902910864219226148) (lf 3359063) (lf 3359063)))) (node (node (node (lf 109960357789828) (lf 105557613084702) (lf 9076870070726705397868) (lf 109960357789828)) (node (lf 31339772698647) (lf 954868679756480542) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632900) (lf 792718755963994124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 8707610877302113878028) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136348821) (lf 918833290969448500) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564861) (lf 963880277192015912) (lf 1564861) (lf 1564861)) (node (lf 14564368585) (lf 936839992360697894) (lf 14564368585) (lf 14564368585)) (node (lf 114852565098911132447113276) (lf 8560117990604973473806) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125906229502117) (lf 963886879429279828) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 864786791201767470) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 1107963582786486286) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 9002803823975835500566) (lf 3424565) (lf 3424565))) (node (node (lf 91277957943850287122169894) (lf 7527172387765978988572) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663051) (lf 900825483825446976) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 1062957273326649412) (lf 16980484331) (lf 16980484331)) (node (lf 3228009) (lf 9076861023945032040484) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 9002983982254581809200) (lf 1335431)) (node (lf 26941189365801) (lf 105557411561502) (lf 26941189365801) (lf 26941189365801)) (node (lf 130305886871693) (lf 9298077857433082495048) (lf 130305886871693) (lf 130305886871693)) (node (lf 1958063) (lf 1071986462813962348) (lf 1958063) (lf 1958063))) (node (node (lf 112710479093893) (lf 105564055535656) (lf 112710479093893) (lf 112710479093893)) (node (lf 7010591510958326464662) (lf 1117009263874179102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9002984002601856041108) (lf 972862741193359374) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775308983) (lf 8560226075896518934540) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117659959222406) (lf 1116992771199623222) (lf 117659959222406) (lf 117659959222406)) (node (lf 8389107741) (lf 7822203208151649861676) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 891820488761327684) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 7969669061156398088212) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128487) (lf 85767141703708) (lf 57727649128487) (lf 57727649128487)) (node (lf 118210990497927) (lf 9298122879135705120814) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003074085041038983332) (lf 936831194992607254) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 9076545771971115532324) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 819740898585133084) (lf 7969885260326791331908) (lf 10000343173)) (node (lf 12282405043) (lf 1116987273641295902) (lf 12282405043) (lf 12282405043)) (node (lf 43435743043599) (lf 1117010363385823310) (lf 43435743043599) (lf 43435743043599)) (node (lf 129757943038128) (lf 9002650696090946486284) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 95667109314694) (lf 94568939372588) (lf 95667109314694) (lf 95667109314694)) (node (lf 8120639543) (lf 864786790262095912) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 1062934734143586324) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121131065) (lf 7674521152677973508110) (lf 8121131065) (lf 8121131065))) (node (node (lf 10478020865789331144716) (lf 1135012667535679552) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 900814488709169196) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1108015261108060268) (lf 6376054815) (lf 6376054815)) (node (lf 3391773) (lf 7969786154746709934100) (lf 3391773) (lf 3391773))) (node (node (lf 59926403915789) (lf 6420241642551826022428) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 7896125296833490157620) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 828753600028540966) (lf 16040911015) (lf 16040911015)) (node (lf 3490125) (lf 9002839860469435924516) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597689991) (lf 1134992876326379548) (lf 9002983994349209714758) (lf 9597689991)) (node (lf 101716973625493) (lf 1135006070465789982) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 114359612276816) (lf 5839167571) (lf 5839167571)) (node (lf 136905641320629) (lf 7674584201973245181964) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 954858789453594670) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120780468) (lf 100060793061416) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526426882121) (lf 882795697320525860) (lf 66526426882121) (lf 66526426882121)) (node (lf 136904835801273) (lf 6494001589552452780046) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 319523) (lf 954875282128011340) (lf 319523) (lf 319523)) (node (lf 12953526449) (lf 9298276000423524368428) (lf 12953526449) (lf 12953526449)) (node (lf 1990885) (lf 675618018558132238) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 6493992586751244533782) (lf 3162407) (lf 3162407))) (node (node (lf 8707709976289488486540) (lf 9150368772665060474908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906181) (lf 7822320307239519846454) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712016073) (lf 1098975075229401136) (lf 16712016073) (lf 16712016073)) (node (lf 3539287) (lf 8707800041680603316260) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13422895236) (lf 112161125400606) (lf 13422895236) (lf 13422895236)) (node (lf 65424633159703) (lf 918844280247222302) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 936833944040112140) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298276040563618382004) (lf 9002803818478277361676) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 954862087519248530) (lf 954870335466537012) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564851) (lf 963882476215304232) (lf 1564851) (lf 1564851)) (node (lf 1117012018962530504) (lf 1071947981182058534) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 1139544861982818492) (lf 7674728318260832927758) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1026919682161262724) (lf 1117009268907638868) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 7527172397661583638574) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 792714907404861460) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 7969876227838769135638) (lf 3424567) (lf 3424567))) (node (node (lf 97318524510351) (lf 9150485866255372320796) (lf 97318524510351) (lf 97318524510351)) (node (lf 1053954476615417994) (lf 7822338327135587500096) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980484325) (lf 972886380290703430) (lf 16980484325) (lf 16980484325)) (node (lf 3244399) (lf 8560081975002093977638) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1597579) (lf 3244417) (lf 7674728341350577111096) (lf 1597579)) (node (lf 3288719401) (lf 116553870016542) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629957) (lf 7896161336625625464904) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960177) (lf 1108019657879502964) (lf 16040960177) (lf 16040960177))) (node (node (lf 918820095354028164) (lf 136350381572136) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653869361651826838) (lf 1135043453861691422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106587207) (lf 1098963530759962638) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 9076861010750892507148) (lf 16577781943) (lf 16577781943))) (node (node (lf 5973155861) (lf 900825483422752832) (lf 5973155861) (lf 5973155861)) (node (lf 16980123837) (lf 7822230229749414133804) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 1062957274601717828) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 6789140490831622602772) (lf 3547567) (lf 3547567))) (node (node (lf 57728185999397) (lf 1134992876326076444) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486466154191170060422) (lf 7896026217641687826484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1107967980832997398) (lf 7047274567) (lf 7047274567)) (node (lf 3260743) (lf 7674638258362913259556) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 900805692213452828) (lf 9076689904751377694788) (lf 11074117765)) (node (lf 16308953267) (lf 900815587817930782) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929465358) (lf 9298276022413756923988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 7305577262904345001996) (lf 16443662515) (lf 16443662515))) (node (node (lf 11678113926) (lf 1116987276527599660) (lf 11678113926) (lf 11678113926)) (node (lf 3825639465) (lf 954858784151683112) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415255) (lf 828747553654112278) (lf 135804250415255) (lf 135804250415255)) (node (lf 8120901689) (lf 6125057700878335901710) (lf 8120901689) (lf 8120901689))) (node (node (lf 85837127663780156267462668) (lf 109956397858883) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 9298059827641410191404) (lf 1581247) (lf 1581247)) (node (lf 1810641) (lf 738667313829806092) (lf 1810641) (lf 1810641)) (node (lf 3522845) (lf 9076626827968315326484) (lf 3522845) (lf 3522845))) (node (node (lf 97318390292621) (lf 7527046286976412385308) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614661) (lf 9150539922645040398388) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 972868788104658982) (lf 1908841) (lf 1908841)) (node (lf 3539279) (lf 8560172045895129923620) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10134610055) (lf 107213926793246) (lf 9076843033735778336848) (lf 10134610055)) (node (lf 6936804533563976614036) (lf 100060793061406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 130852286693486) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028069) (lf 8781388846397831544844) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3557007381) (lf 1116988373153112110) (lf 3557007381) (lf 3557007381)) (node (lf 516157) (lf 900825483422728232) (lf 516157) (lf 516157)) (node (lf 8120901717) (lf 936838890701586468) (lf 8120901717) (lf 8120901717)) (node (lf 1121531562716496056) (lf 7305703364793423233038) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1466531) (lf 1135019264605519939) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 7084369475098456277038) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 828740405889007630) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 7674584207470803320854) (lf 3457325) (lf 3457325))) (node (node (lf 26941189349415) (lf 9150395794262824747036) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035209) (lf 7896125297933001785398) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 972878683709308984) (lf 16040943819) (lf 16040943819)) (node (lf 3440987) (lf 8560262117887677497380) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13624254603) (lf 116559171977246) (lf 13624254603) (lf 13624254603)) (node (lf 93696104703966975552176150) (lf 1117002666804314142) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470319301) (lf 1062934733606715404) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 7969822179145682452492) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1135006073083625524) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 136347495546920) (lf 1466523) (lf 1466523)) (node (lf 1007711) (lf 936845489918836784) (lf 1007711) (lf 1007711)) (node (lf 1949886) (lf 7969885230639977381902) (lf 1949886) (lf 1949886))) (node (node (lf 88859811084653856798556166) (lf 1135024764781297750) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 9150485876150976970798) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 936830095480979476) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 8560181045397803286550) (lf 3506491) (lf 3506491))) (node (node (lf 131403519221903) (lf 7896125283639350624284) (lf 131403519221903) (lf 131403519221903)) (node (lf 59929625501773) (lf 963875879145553984) (lf 59929625501773) (lf 59929625501773)) (node (lf 16980484269) (lf 1107994369112064070) (lf 16980484269) (lf 16980484269)) (node (lf 3162487) (lf 8560262118987189125158) (lf 3162487) (lf 3162487)))))) (node (node (node (node (node (lf 1106053) (lf 3342711) (lf 8707691961886615994416) (lf 1106053)) (node (lf 7010555477762724118670) (lf 9298113862040845713436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947084) (lf 9298113881832055013440) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 1107999866670202960) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1946263557) (lf 136347495456798) (lf 1946263557) (lf 1946263557)) (node (lf 101717107859607) (lf 1117004865827602462) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771093) (lf 738675560569667598) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130803) (lf 7674728317161321299980) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838659591) (lf 100066497511478) (lf 5838659591) (lf 5838659591)) (node (lf 4362575917) (lf 1135024762163740712) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 1107982275759226928) (lf 1810587) (lf 1810587)) (node (lf 25770786880) (lf 9003056021156922195982) (lf 25770786880) (lf 25770786880))) (node (node (lf 1035923583015338118) (lf 774704900767727644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 9298077843139431333934) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1107966881321369620) (lf 15638241445) (lf 15638241445)) (node (lf 3473729) (lf 6789149506826970382372) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 774708756574732316) (lf 8560181064089500958776) (lf 1409392645)) (node (lf 4362477609) (lf 810742494416699422) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898132620) (lf 963882476215320652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906709681) (lf 6789041407241773760524) (lf 15906709681) (lf 15906709681))) (node (node (lf 1171471) (lf 810742501865848876) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 918828887084204072) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 792718756500865044) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393833) (lf 9002677718788222386190) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 153937533927444) (lf 105558351306816) (lf 153937533927444) (lf 153937533927444)) (node (lf 16980091053) (lf 9150404810258172526636) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 1062958374113345606) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 8560027921910960783380) (lf 3490065) (lf 3490065))) (node (node (lf 11611234443) (lf 864776894657396764) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 7527172400960118521908) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 936838891574001700) (lf 6912794663) (lf 6912794663)) (node (lf 3424585) (lf 9076590807967389319204) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1105927) (lf 89620667285532) (lf 9076843027138708570180) (lf 1105927)) (node (lf 64324987297813) (lf 1116988373152940062) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465225) (lf 85222218596374) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 6789077436038792790028) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5436219405) (lf 864786790463569966) (lf 5436219405) (lf 5436219405)) (node (lf 8120705081) (lf 954862082686615592) (lf 8120705081) (lf 8120705081)) (node (lf 972895731106496662) (lf 972859991139221526) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905775554745) (lf 7674584203072756809742) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10551960965571011592206) (lf 963880277192015939) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362543153) (lf 9298077842039919706156) (lf 4362543153) (lf 4362543153)) (node (lf 942181) (lf 891789701160681484) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 7674737328758622568468) (lf 3490079) (lf 3490079))) (node (node (lf 103915728511117) (lf 9297933718055750565916) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614601) (lf 7527136373262611120182) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751456828358694338600) (lf 828759097586679856) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424597) (lf 7969885242734605287460) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13356032135) (lf 100066497314846) (lf 9076897081329353392216) (lf 13356032135)) (node (lf 9002857885867424645268) (lf 900825483422728222) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610133) (lf 698140415009931276) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641074869) (lf 7305658327697637818380) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117108525670547) (lf 864790095440904244) (lf 117108525670547) (lf 117108525670547)) (node (lf 1007679) (lf 1116998268757737512) (lf 1007679) (lf 1007679)) (node (lf 14564384969) (lf 792724804284579878) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 7305739393590442262542) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414891845003001860) (lf 136347495546947) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 9297978763947629002798) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1044913188003184654) (lf 1925283) (lf 1925283)) (node (lf 3522863) (lf 6789194535126662774806) (lf 3522863) (lf 3522863))) (node (node (lf 61026049810471) (lf 9297978754052024352796) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262138234951729288) (lf 9150548930943806783542) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 936856483760046148) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162467) (lf 8707908128071660404772) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 7969885249331675054128) (lf 1597573)) (node (lf 8781505959783715618958) (lf 94560953106462) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082829) (lf 918844280381472840) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943791) (lf 1108004264716714072) (lf 16040943791) (lf 16040943791))) (node (node (lf 42334217805837) (lf 95668450738216) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968418967) (lf 136347495546910) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406084) (lf 882790748645785614) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130775) (lf 7969885229540465754124) (lf 16712130775) (lf 16712130775))) (node (node (lf 117657878806662) (lf 963870386754863158) (lf 117657878806662) (lf 117657878806662)) (node (lf 8389107765) (lf 7379481350381815316524) (lf 8389107765) (lf 8389107765)) (node (lf 120960373571738) (lf 1062950677531951160) (lf 120960373571738) (lf 120960373571738)) (node (lf 3219847) (lf 6493929535256949604372) (lf 3219847) (lf 3219847))) (node (node (lf 31338833174565) (lf 864776894657314844) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217785703672605851654) (lf 1135002771931119662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 828744803935518742) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 7969741127546529169444) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 783712101566103580) (lf 8781587028970692018232) (lf 4630683653)) (node (lf 105564995961004) (lf 94563234840606) (lf 105564995961004) (lf 105564995961004)) (node (lf 61028331806791) (lf 9150548943038434689100) (lf 61028331806791) (lf 61028331806791)) (node (lf 130857723297968) (lf 7969633027961332547596) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 5301985295) (lf 918828892922937388) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 1116987273641295912) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511405016791359471638) (lf 936833944576983060) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66528440295481) (lf 6789077437138304417806) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269907) (lf 963875879145463872) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 7896071249239915102252) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 1071975468972752984) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 6789149498030877360148) (lf 3490073) (lf 3490073))) (node (node (lf 26941055082509) (lf 954848888546983964) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852101) (lf 9150485879449511854132) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 1098968478159634468) (lf 15638257831) (lf 15638257831)) (node (lf 3391821) (lf 7969822192339821985828) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617434119) (lf 963856087936163868) (lf 9076734941847163109446) (lf 2617434119)) (node (lf 103916265447589) (lf 954862082686615582) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432137) (lf 101165472743480) (lf 14027432137) (lf 14027432137)) (node (lf 112434528969722038816768052) (lf 6789140486433576091660) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 149538950479886) (lf 95668451000366) (lf 149538950479886) (lf 149538950479886)) (node (lf 136902151184567) (lf 864791188308672552) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 747687708499165220) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 8781388847497343172622) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1581213) (lf 1135017065582231619) (lf 1581213) (lf 1581213)) (node (lf 12953575601) (lf 7896161321232462676012) (lf 12953575601) (lf 12953575601)) (node (lf 106994141370981130044981282) (lf 1062926487001071628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 9076861015148939018260) (lf 3260709) (lf 3260709))) (node (node (lf 6936768500368374268044) (lf 7527055294175667142684) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311039013061) (lf 9298023804341949300790) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257865) (lf 972874285662797872) (lf 15638257865) (lf 15638257865)) (node (lf 3408215) (lf 9076689887159191650340) (lf 3408215) (lf 3408215)))) (node (node (node (lf 109960357789828) (lf 109962102112286) (lf 9076897092324469669996) (lf 109960357789828)) (node (lf 65424767508519) (lf 963875879145439262) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762089264516544363790356) (lf 828747552983023628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134705544077493) (lf 6789194529629104635916) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283269) (lf 98966985883700) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548467) (lf 1117002666804314152) (lf 1548467) (lf 1548467)) (node (lf 16711885013) (lf 972868789379727398) (lf 16711885013) (lf 16711885013)) (node (lf 139104597410012) (lf 8781478919489890746382) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 810742502000967812) (lf 963886874261880899) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926090784102505085681668) (lf 7822284274044454305838) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 675621317093015572) (lf 7315726437) (lf 7315726437)) (node (lf 3506485) (lf 7674674279463350894614) (lf 3506485) (lf 3506485))) (node (node (lf 91277957943850287122169870) (lf 900805692616146972) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302231115) (lf 7896107289032050409536) (lf 5302231115) (lf 5302231115)) (node (lf 15906726093) (lf 1098986070345678916) (lf 15906726093) (lf 15906726093)) (node (lf 3309929) (lf 6789194543922755797030) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 9076770958549554233392) (lf 1597575)) (node (lf 35737416622125) (lf 109955994943518) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323589) (lf 954873077803106376) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943791) (lf 1099008060578234476) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552835717) (lf 109962102112296) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925158) (lf 1135023662652096542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1044920335231418382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880279) (lf 9002947933666353479692) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825393685) (lf 1135007172595253302) (lf 3825393685) (lf 3825393685)) (node (lf 12953559221) (lf 7895990184446622285868) (lf 12953559221) (lf 12953559221)) (node (lf 6241820701) (lf 936856485035114564) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 9002686729286012026900) (lf 3449251) (lf 3449251))) (node (node (lf 57728185999399) (lf 954848888546902044) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575462789314) (lf 9298276001523035996206) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 972859992011636758) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 6789194542823244169252) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 864780749122306076) (lf 8560181070686570725444) (lf 11074084997)) (node (lf 12148170899) (lf 1135001672419213342) (lf 12148170899) (lf 12148170899)) (node (lf 52232104501263) (lf 1135024762163740750) (lf 52232104501263) (lf 52232104501263)) (node (lf 7986913395) (lf 6051198665889813790732) (lf 7986913395) (lf 7986913395))) (node (node (lf 9597698182) (lf 107213927071788) (lf 9597698182) (lf 9597698182)) (node (lf 35737953542185) (lf 900815587817930792) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441748119) (lf 738675561106538518) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077785) (lf 7969669057857863204878) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10478164980977407000588) (lf 918844280247222339) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228243487) (lf 7822320301741961707564) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 639588122027474956) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 9002803822876323872788) (lf 3440925) (lf 3440925))) (node (node (lf 90671650296583557193433100) (lf 6715389547731715719196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12101460473106039095364) (lf 963869282075787316) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577781959) (lf 882796795557085222) (lf 16577781959) (lf 16577781959)) (node (lf 3359055) (lf 7305793448880598712356) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 10939072542) (lf 9076843028238220197958) (lf 10134560903)) (node (lf 134702591025317) (lf 864791188308672542) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 118757658787928) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 7969732107153134878732) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 954858784151855150) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475188) (lf 954863182198259752) (lf 136351858475188) (lf 136351858475188)) (node (lf 5973401673) (lf 891802896575283236) (lf 5973401673) (lf 5973401673)) (node (lf 1121531563521933528) (lf 6789149494732342476814) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1351843) (lf 954875276826345539) (lf 1351843) (lf 1351843)) (node (lf 869299194305118384) (lf 810743595673223214) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876163) (lf 738668413341433870) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 6789140491931134230550) (lf 3211559) (lf 3211559))) (node (node (lf 8707709974640019669132) (lf 9297942725255005323292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 7896107283534492270646) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117020816129425608) (lf 882806691161735224) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277145) (lf 8781587017975575740452) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1006739467) (lf 112155286855710) (lf 1006739467) (lf 1006739467)) (node (lf 93694038668630720082395158) (lf 109956397858846) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400518164) (lf 972862741059141644) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9150688575524852891828) (lf 7231952416195958210572) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 954862087049461892) (lf 963869287243235380) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 1117004865827602472) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 828759098861748272) (lf 778333) (lf 778333)) (node (lf 2015470) (lf 7969876223440722624526) (lf 2015470) (lf 2015470))) (node (node (lf 1368103) (lf 1135023665269669972) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 900815588220796974) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 828743704423890964) (lf 7315693637) (lf 7315693637)) (node (lf 3522871) (lf 8560172038198548529174) (lf 3522871) (lf 3522871))) (node (node (lf 105015240155303) (lf 9298059818845317169180) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 7896125303430559924288) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 1044943974328762438) (lf 15906676941) (lf 15906676941)) (node (lf 3285391) (lf 9002803832771928522790) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335443) (lf 109962102112323) (lf 8560172056890246201400) (lf 1335443)) (node (lf 4362477615) (lf 117653515862046) (lf 4362477615) (lf 4362477615)) (node (lf 121509793800333) (lf 9298113886230101524552) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040927441) (lf 5460875833932270125068) (lf 16040927441) (lf 16040927441))) (node (node (lf 918828891447050372) (lf 138549404860456) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653868811560468630) (lf 783720896249823272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254343) (lf 1107970730014720014) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 5534689832924518449166) (lf 16577650871) (lf 16577650871))) (node (node (lf 153935386165268) (lf 900827140743299136) (lf 153935386165268) (lf 153935386165268)) (node (lf 12685058221) (lf 7084369473998944649260) (lf 12685058221) (lf 12685058221)) (node (lf 1810645) (lf 936857579513495579) (lf 1810645) (lf 1810645)) (node (lf 3375377) (lf 7231862348601457147924) (lf 3375377) (lf 3375377))) (node (node (lf 57728186064937) (lf 774704900767809564) (lf 57728186064937) (lf 57728186064937)) (node (lf 1035945575395639430) (lf 9150404814656219037748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 747687707224096804) (lf 7047274535) (lf 7047274535)) (node (lf 3293511) (lf 7969786163542802956324) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 900827138327379996) (lf 7969930296323065118788) (lf 13221601413)) (node (lf 8929043885775664726162) (lf 918829986595848222) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929432590) (lf 9298276023513268551766) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 7674512144379207122956) (lf 16577880275) (lf 16577880275))) (node (node (lf 95667109314694) (lf 1135001675037114412) (lf 95667109314694) (lf 95667109314694)) (node (lf 66524279119913) (lf 1116988373152940072) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116164807) (lf 882790749182656534) (lf 135804116164807) (lf 135804116164807)) (node (lf 66527500640313) (lf 6493992582353198022670) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537312397) (lf 109964249645128) (lf 10537312397) (lf 10537312397)) (node (lf 12819292335) (lf 918828887218683948) (lf 12819292335) (lf 12819292335)) (node (lf 1777873) (lf 747674513084563468) (lf 1777873) (lf 1777873)) (node (lf 3359007) (lf 7305793440084505690132) (lf 3359007) (lf 3359007))) (node (node (lf 130303739125925) (lf 774704903049543708) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125765) (lf 9298113875234985246772) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500509225) (lf 1044926382142717990) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178833) (lf 8707745998485074772004) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208351879) (lf 95668450738206) (lf 9076861048134287851600) (lf 11208351879)) (node (lf 9002857885867424759972) (lf 954863182198259742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 134150821576820) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 9002749775282748817420) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5704491029) (lf 1135002774548742190) (lf 5704491029) (lf 5704491029)) (node (lf 499763) (lf 918839882200645672) (lf 499763) (lf 499763)) (node (lf 8120901705) (lf 972867689868099620) (lf 8120901705) (lf 8120901705)) (node (lf 1121530463204868280) (lf 7969786151448175050766) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1351717) (lf 116553870327875) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 7379517380278345973806) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 882783601417551886) (lf 1892547) (lf 1892547)) (node (lf 3506477) (lf 7969732112650693017622) (lf 3506477) (lf 3506477))) (node (node (lf 26941189316623) (lf 9297969746852769595420) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906121) (lf 963870381587415094) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 1044936277747367992) (lf 16040943787) (lf 16040943787)) (node (lf 3473755) (lf 8707836070477622345764) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11476787339) (lf 116553870237726) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 1135017065582231582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117112149942421) (lf 1098963530625744908) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440148023) (lf 8560117989505461846028) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 2080563219) (lf 864791194952532022) (lf 2080563219) (lf 2080563219)) (node (lf 1400987) (lf 138546787237928) (lf 1400987) (lf 1400987)) (node (lf 680011) (lf 972874286937866288) (lf 680011) (lf 680011)) (node (lf 16510730430) (lf 8560181040999756775438) (lf 16510730430) (lf 16510730430))) (node (node (lf 88859811120682653817520134) (lf 1135024762163740739) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 9298059828740921819182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 972858892500008980) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 8560226081394077073430) (lf 3350935) (lf 3350935))) (node (node (lf 131403384971431) (lf 9150503880653881835548) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 1116998268757852224) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906480301) (lf 972891877848842320) (lf 15906480301) (lf 15906480301)) (node (lf 3211639) (lf 9076861025044543668262) (lf 3211639) (lf 3211639)))))) (node (node (node (node (node (lf 1138821) (lf 3424633) (lf 9002839867066505691184) (lf 1138821)) (node (lf 8781505959783715651750) (lf 9150548916650155622428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939107644646129676) (lf 9150548936441364922432) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 1044953869933412440) (lf 1957999) (lf 1957999))) (node (node (lf 3020136461) (lf 138549404860446) (lf 3020136461) (lf 3020136461)) (node (lf 135802102669479) (lf 1135019264605519902) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 747682759824424974) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775538391) (lf 7969876222341210996748) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5838921751) (lf 100060793167926) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 1135043453861691432) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 936849887965347896) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 9076861011850404134926) (lf 3162371) (lf 3162371))) (node (node (lf 1035927981061849222) (lf 783712100156686364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 47834058006599) (lf 954858784151945262) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443613413) (lf 738672811387944982) (lf 16443613413) (lf 16443613413)) (node (lf 3506497) (lf 7231871364596804927524) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 774704902311346204) (lf 8781541992974418231352) (lf 2483134469)) (node (lf 106114751783085) (lf 819749693805658142) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 1117004865827618892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906513073) (lf 7231763265011608305676) (lf 15906513073) (lf 15906513073))) (node (node (lf 3154239499) (lf 864785697394393132) (lf 3154239499) (lf 3154239499)) (node (lf 66524279136309) (lf 94563234840616) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151174) (lf 828747553519894548) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147497) (lf 6051207674188580175886) (lf 8121147497) (lf 8121147497))) (node (node (lf 237595) (lf 954868685058244672) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 7379562415175108132908) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 1044949473161969744) (lf 16980353237) (lf 16980353237)) (node (lf 3375385) (lf 8707601874500905631764) (lf 3375385) (lf 3375385))) (node (node (lf 15772000427) (lf 900805692213231644) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 900818886755680308) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 972867688593031204) (lf 16040927463) (lf 16040927463)) (node (lf 3457353) (lf 7231952429390097743908) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1543626759) (lf 85767142006812) (lf 9076861041537218084932) (lf 1543626759)) (node (lf 93089501971846011145191444) (lf 1135002771930857502) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 90170356465700) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867061) (lf 7674521151578461880332) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 149536802717708) (lf 900815587818102830) (lf 149536802717708) (lf 149536802717708)) (node (lf 8120639529) (lf 963869282075574312) (lf 8120639529) (lf 8120639529)) (node (lf 1108004270019068054) (lf 1044920335768289302) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775456473) (lf 7969732108252646506510) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10551960982613777399830) (lf 963880284506996808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 963864884029276204) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827459) (lf 936825697434468364) (lf 827459) (lf 827459)) (node (lf 3522847) (lf 8560181044298291658772) (lf 3522847) (lf 3522847))) (node (node (lf 130304007577741) (lf 6641611578635998052380) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906183) (lf 864791189248278582) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282196222757367775272) (lf 882802293115224112) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3473749) (lf 8560181053094384680996) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7305658333200028598407) (lf 100060054863902) (lf 9076861061328427384936) (lf 7305658333200028598407)) (node (lf 1499191) (lf 918839882200645662) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 738675560435449868) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461525) (lf 7674593209172499939340) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516339626117) (lf 900818892459933748) (lf 99516339626117) (lf 99516339626117)) (node (lf 417835) (lf 1135012667535654952) (lf 417835) (lf 417835)) (node (lf 16711885015) (lf 828753601303609382) (lf 16711885015) (lf 16711885015)) (node (lf 8389566573) (lf 7674674275065304383502) (lf 8389566573) (lf 8389566573))) (node (node (lf 88255274414894044026257412) (lf 138549404860494) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 7379562416274619760686) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1062927586512699406) (lf 1990819) (lf 1990819)) (node (lf 3375413) (lf 7674638250666331865110) (lf 3375413) (lf 3375413))) (node (node (lf 61026049777679) (lf 7379562406379015110684) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769480) (lf 9298122883533751631926) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788191944845393964) (lf 972885280779075652) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3178857) (lf 9003056033251550101540) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 7969930285327948841008) (lf 1138823)) (node (lf 8781505959233624260750) (lf 95660598951966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 7822338331533634011208) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958119) (lf 1062977064535949416) (lf 1958119) (lf 1958119))) (node (node (lf 95118293049483) (lf 98966985670696) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015642742935) (lf 138546787237918) (lf 105015642742935) (lf 105015642742935)) (node (lf 8117540287063797563540) (lf 891797947900542990) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130743) (lf 8707754992490189996044) (lf 16712130743) (lf 16712130743))) (node (node (lf 117659959222418) (lf 963870381587324982) (lf 117659959222418) (lf 117659959222418)) (node (lf 4094009373) (lf 7527055302971760164908) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1098979474550980664) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 6789077440436839301140) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241189) (lf 900805692213149724) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 9150539919346505515054) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 882787999464062998) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 8560036937906308562980) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 810737553593761820) (lf 9076861034940148318264) (lf 4630814725)) (node (lf 1466419) (lf 954857684640038942) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 9298122895628379537484) (lf 44535523106831) (lf 44535523106831)) (node (lf 130857723101360) (lf 8559928838321111941132) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 43433863536651) (lf 918828887084392492) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825655849) (lf 1135001672419213352) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038389123694614) (lf 972862741596012564) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131113) (lf 7231799294908138962958) (lf 8121131113) (lf 8121131113))) (node (node (lf 1269899) (lf 1116998271643877440) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 9150449846254446313516) (lf 4362592287) (lf 4362592287)) (node (lf 16980353181) (lf 1062977065811017832) (lf 16980353181) (lf 16980353181)) (node (lf 3522841) (lf 9002758786880050085908) (lf 3522841) (lf 3522841))) (node (node (lf 59926672416805) (lf 1116978477548240924) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 9298059832039456702516) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 1107975677414391844) (lf 16577847527) (lf 16577847527)) (node (lf 3440973) (lf 8560118002699601379364) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4764917767) (lf 1116978477548462108) (lf 8560262136579375169606) (lf 4764917767)) (node (lf 103916265447573) (lf 963869282075574302) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712333) (lf 107762542510148) (lf 1712333) (lf 1712333)) (node (lf 139104933028083) (lf 7231862344203410636812) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 149538950479884) (lf 95662746656814) (lf 149538950479884) (lf 149538950479884)) (node (lf 136902151184565) (lf 900819985864507432) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882133) (lf 792723704772952100) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641238713) (lf 9002749776382260445198) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1573020) (lf 1135017070347386952) (lf 1573020) (lf 1573020)) (node (lf 12953559225) (lf 9150548925446248644652) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 1107962483274858508) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 9076897043945958047764) (lf 3309861) (lf 3309861))) (node (node (lf 8707709976289488486564) (lf 783712102304301084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035269) (lf 7527172402059630149686) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016101) (lf 1044931879700856880) (lf 16712016101) (lf 16712016101)) (node (lf 3424599) (lf 7969930278730879074340) (lf 3424599) (lf 3424599)))) (node (node (node (lf 109960357789828) (lf 109955995164702) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424767508503) (lf 1116998268757737502) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400632852) (lf 882790748511567884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040563618513108) (lf 7305703363693911605260) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 810733704834072708) (lf 107214463942708) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548459) (lf 1135017065582231592) (lf 1548459) (lf 1548459)) (node (lf 136903762026697) (lf 1044926383417786406) (lf 136903762026697) (lf 136903762026697)) (node (lf 139104597278908) (lf 9002839848374808018958) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 1026919682631049378) (lf 1117009266760155220) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 7896071250339426730030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 738671711876317204) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 7305793441184017317910) (lf 3359031) (lf 3359031))) (node (node (lf 91277957943850287122137102) (lf 7822320292945868685340) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772262603) (lf 9150485886046581620800) (lf 15772262603) (lf 15772262603)) (node (lf 15906726061) (lf 1107993269600436292) (lf 15906726061) (lf 15906726061)) (node (lf 3342697) (lf 7305703377987562766374) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 9076861030542101807152) (lf 1204363)) (node (lf 3288719405) (lf 112155286634526) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 1117002666804363336) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960233) (lf 1108015259832991852) (lf 16040960233) (lf 16040960233))) (node (node (lf 112711552966797) (lf 112163272884264) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925142) (lf 1117010363385823262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834291348) (lf 1062934733740933134) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880247) (lf 9002983962463372509196) (lf 16577880247) (lf 16577880247))) (node (node (lf 5972877333) (lf 1135007169977540662) (lf 5972877333) (lf 5972877333)) (node (lf 12953559213) (lf 9150368781461153497132) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 972885282054144068) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 6125057704176870785044) (lf 3482023) (lf 3482023))) (node (node (lf 31339370061861) (lf 963856087935860764) (lf 31339370061861) (lf 31339370061861)) (node (lf 963880284776317062) (lf 7084369478396991160372) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 1044917586049695766) (lf 7449944167) (lf 7449944167)) (node (lf 3211591) (lf 7231916400593078714404) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 864776894858919964) (lf 8707755023276515573828) (lf 13221568645)) (node (lf 16308936883) (lf 819750793317302302) (lf 16308936883) (lf 16308936883)) (node (lf 61028197523471) (lf 1135043453861691470) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577896691) (lf 6493920523659648335884) (lf 16577896691) (lf 16577896691))) (node (node (lf 95667109314694) (lf 954857689941966892) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543157) (lf 918829986595848232) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415303) (lf 747682760361295894) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121032793) (lf 8559964868217642598414) (lf 8121032793) (lf 8121032793))) (node (node (lf 10478164998020038606868) (lf 918844288233209928) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 7896107278036934131756) (lf 12953575607) (lf 12953575607)) (node (lf 14832836817) (lf 666609719791747084) (lf 14832836817) (lf 14832836817)) (node (lf 3473693) (lf 7969822183543728963604) (lf 3473693) (lf 3473693))) (node (node (lf 90673421238059478307651596) (lf 7084324429206577840156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12101532535098123534404) (lf 1116991671688085556) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16577781927) (lf 891803994811842598) (lf 16577781927) (lf 16577781927)) (node (lf 3440975) (lf 7674728330355460833316) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208302727) (lf 94568939094046) (lf 9076861042636729712710) (lf 11208302727)) (node (lf 134702591025301) (lf 900819985864507422) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 127553751810152) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 8560027917512914272268) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 963865988708352046) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 963870381587218472) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901719) (lf 936838887815544859) (lf 8120901719) (lf 8120901719)) (node (lf 1121531563521933496) (lf 6789194530728616263694) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368227) (lf 963882476215304259) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 7896017207143898185774) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 747675612596191246) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 7231862349700968775702) (lf 3309863) (lf 3309863))) (node (node (lf 8707709976289488437388) (lf 7379508363183486566428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595131529) (lf 9150485880549023481910) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 891813890416492600) (lf 16040960235) (lf 16040960235)) (node (lf 3359067) (lf 9002947946860493013028) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597722763) (lf 10939383838) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855654) (lf 954873077803057182) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530437) (lf 1044920335097200652) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298262528114529304756) (lf 7305739392490930634764) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7822230220957683957892) (lf 963869282075697204) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564827) (lf 1135019264605519912) (lf 1564827) (lf 1564827)) (node (lf 761939) (lf 882802294390292528) (lf 761939) (lf 761939)) (node (lf 16510730430) (lf 8560172033800502018062) (lf 16510730430) (lf 16510730430))) (node (node (lf 30239724216359) (lf 1135023662652096579) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840344261) (lf 7822320302841473335342) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 882786899952435220) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 7674737329858134196246) (lf 3359035) (lf 3359035))) (node (node (lf 97318524477583) (lf 918820091125661724) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162629) (lf 9150503900445091135552) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 1062958372838277190) (lf 15906676909) (lf 15906676909)) (node (lf 3482023) (lf 8560118003799113007142) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597587) (lf 89620666892316) (lf 8707746009480191049784) (lf 1597587)) (node (lf 35737416605737) (lf 136347495235614) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886822541) (lf 9150548940839411433544) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927409) (lf 5534662810227242549260) (lf 16040927409) (lf 16040927409))) (node (node (lf 918828892453707914) (lf 138546787147816) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1515577) (lf 810742494416699432) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 698140415546802196) (lf 48934106488855) (lf 48934106488855)) (node (lf 9150697582724241866934) (lf 6051198666989325418510) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 153937533648916) (lf 918839888039215168) (lf 153937533648916) (lf 153937533648916)) (node (lf 12685058205) (lf 7379517379178834346028) (lf 12685058205) (lf 12685058205)) (node (lf 1810637) (lf 936857584546742342) (lf 1810637) (lf 1810637)) (node (lf 3408145) (lf 7305649324896429572116) (lf 3408145) (lf 3408145))) (node (node (lf 1400875) (lf 783712100156768284) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 7822284277342989189172) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 792723703497883684) (lf 7449927751) (lf 7449927751)) (node (lf 3342663) (lf 8560081973902582349860) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 918823944650850332) (lf 8560226106682844512324) (lf 11074183301)) (node (lf 1482805) (lf 95662746484766) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 85221547507724) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 6051207673089068548108) (lf 16577880243) (lf 16577880243))) (node (node (lf 3288457229) (lf 810743601377476654) (lf 3288457229) (lf 3288457229)) (node (lf 8120639541) (lf 819754091852234792) (lf 8120639541) (lf 8120639541)) (node (lf 118211661586583) (lf 891797948437413910) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643491687329514818043960) (lf 6789140487533087719438) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14832345229) (lf 954873083104755784) (lf 14832345229) (lf 14832345229)) (node (lf 1564855) (lf 7822338316140471222316) (lf 1564855) (lf 1564855)) (node (lf 14765719760) (lf 792710509358350348) (lf 14765719760) (lf 14765719760)) (node (lf 3408159) (lf 7674728321559367811092) (lf 3408159) (lf 3408159))) (node (node (lf 103915728511141) (lf 7822194192156302082076) (lf 103915728511141) (lf 103915728511141)) (node (lf 110514274869385) (lf 9150548929844295155764) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004680) (lf 1062940780652232742) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211601) (lf 8781532974780047196196) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355835527) (lf 95662008287262) (lf 9003056061838852423768) (lf 13355835527)) (node (lf 9002857885867424759956) (lf 963870381587218462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 135250333204598) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028021) (lf 9076536751577721241612) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5704687637) (lf 1135002771931029550) (lf 5704687637) (lf 5704687637)) (node (lf 499755) (lf 105558351282216) (lf 499755) (lf 499755)) (node (lf 12691900403601495457864) (lf 1044925283906158628) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1024123) (lf 8560081961807954444302) (lf 1024123) (lf 1024123))) (node (node (lf 29140078370853) (lf 117658683621454) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 819750794927980590) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 891790800672309262) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 8560027923010472411158) (lf 3359023) (lf 3359023))) (node (node (lf 61026184060967) (lf 7379517370382741323804) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443769540) (lf 1116992771199713334) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 1062950676256882744) (lf 15772246187) (lf 15772246187)) (node (lf 3539291) (lf 8781623046772594769956) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13624500363) (lf 117658683621406) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730988573316399126) (lf 112155421147166) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007239381) (lf 698139315632504846) (lf 134705007239381) (lf 134705007239381)) (node (lf 13798705064518622167126) (lf 8707691942095406694412) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 5838659603) (lf 864791188510081078) (lf 5838659603) (lf 5838659603)) (node (lf 855787295240175770) (lf 1117009263874179112) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 104576584825608356753915930) (lf 1044931880975925296) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389599297) (lf 7969930266636251168782) (lf 8389599297) (lf 8389599297))) (node (node (lf 88859811120685952352403462) (lf 1135043456478969976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 918829986730311726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 1044916486538067988) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 9002983967960930648086) (lf 3375425) (lf 3375425))) (node (node (lf 131404458746023) (lf 963856087936253980) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 1135012667535769664) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 1044949471886901328) (lf 139104127590605) (lf 139104127590605)) (node (lf 3228023) (lf 7305739412282139934768) (lf 3228023) (lf 3228023)))))))
set_option maxRecDepth 524288 in
private def p28262 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe061af8380a3ef3eac03983dd23eb3f3c08d91f2a38f46a48968267238e3f628c5d18b02fd47ce79091f1806601a28f7c03100d147b62c085d4a3d700c403551e987ae46da8f3c26b02f947361af803d239946ee3ce91bb0d05479621b8608a383120c24291c11f6d472625d91c8a3c7095c16c51e185120b5a896c1532259477e30f8fd4a3bb04f404d428185020a0c0dd51db84ce0b5a8ecc13d22cd475e09e814ea3ab07dc86f455d8aba157c01051d386b20e3c24c90daa3a30d6413991652352473e8c5879ca39b107c1bf441d883a104428651cb897a14328e4c289021d471e25d8110a38b076489c51c3827a00e404d51c18af23f5a8dfc6850ad146f63be8804a3771f8440151b98f221f844018680a36f160c2ea513d808244f28dac48b04ae19d28d9c0b71d8946c609e80f0a25b168c8964187850e061a8d7c3410df546961af91a4a35b1c9439f51ab82a6168c139817ca34b01048d251a982a616940be50e18b5a43828d3c157030d46961e98380a347076405e51a18f3a462c0bd45a186b2168424e838ea33f1adc2e2519d8f3a1f843f686b70b7d45a68b48758a337001400a858d09020e028ccd191232f1abc7eb41bb838a06ec17f5195820e0e3a8c9d0990f2d46460028011090a463e12b80f4a31b1a7c2d790f8a3171f843ab5189a30a1e728c3c6a71fb146163f087ed0b7d460e0e3841f013912d625a850ca3031714893917fa21e1f9a8bec2891fb145ee2b0866ea2f30d5c2bc846106e145de03290b0a2eb115426351738c6e16342b4517188c60dc28b7c58d090244523b2c35f0ec945b601c813d226545ae139867ea2d31df43f785c0a2cf0d4c0a751658b4212941c7429b8b6a01641cd429985320bcc14d51638b021b342ea515b808e01d4001510782a2441a33fc15322b515162a2867ea2c30024002810aa2bf0014086515d8ace156c0fb805d0309456e2ce804d02f9456631b86c50d3d0e561b08394a2af0f74039515580be0e62132c68d0d1e043a130c26505da09823e5c0650f95454e25b8394a2a30cfc37c4113806201a4007809c821f044c008810e890f1a3c243514f856a452a8a6c155007605b28a5c2c705822e8233cc64b0c8e280a339c6790aa619ca8a4c2eb0df5451e22584298a3e10a2409c8130eb71fdc3ad4c058c8e192460251458b3617128a1c1a103d911f623e850ca28301dc04c513f8d723c020b1c151004e06cc0b1513d81a603d289dc0eb04bd44e603b80b2a26f18dc33a513586be147428f83828ee720243b9513380ee026a898c12f0256026a897c077016944b6136817ca257004c2b451298b4a449e1ac838c8ff31d343fac7f50ff1449611982fea2470104078512182ae16cc2b4511f81ae12d422d511d8b66015c0c2511b8b8605ec88cc0bb0fcd445e88787bc8f8b20243e2511586be0f5401b8380900f0acc1628bc28e2b1c54403511386ae0dba1c4c359071144463a4910f90161e52886c15102c5442e02a806aa2130d5c2b883af06dd18e631c850ca20f09042b9802b02c944162b883b10b8901f603e80b2814719ac377409f813e001c05151038d3a1be2880c129066604040a350ff82520cd40588148a1fb0cec87346558cce19542b450fb86761be42d7831b0a421bc42eb80f8a1f30cec37d50f78a6604a4081814521eb12ac879d0970e8143c629586f081f31bbc37886370b0e15a2079c0f3001203e2877c155006a163c12a817280e701cc0028070a1db015403850eb80820df2386c0030e1a1c2a874c5db07e50e76031839ca1cf1a1437c472b90121caa1cec361098216d41ce50e58b060dea871c57302c543860ab8285030d121e19f86f688f711ec243850ca1bf055c2d68184a1bb1a0c2a285c4a1b7043400b80b4a1b3148c0a7423b84760bfa86bc525084941be83780b2a1ab010407a506f802e04324fed06f13fa022c4e150d381a604421cbc361072d43461af815500860082867c4550a1943362c4841b0705326664c850ca1971d2c3f450c9877642fa863c59100860dfa862c7e10f21430e085801701651d2e406874a872f12e41e083968ea30f0c389c5ab217d07d6389875083e307d40f882fe8fab1fd43ea50c186c20e5a85fc361073142f62d890bb8b72081a858c361216142e619c8354a16f10e485ac7170e8542ce05a8017021542c62dc8398a15f16dc0c3418982ae0622856c0d3021542ae2da90a986c20e72853c3610b720e72852c1570b720622851c51f0896108a3dac8170f69428631b866ea13f147c211481b9002206a84ec52121370c843785099901a1e3a3e5c5b9030d1ee640b87ca8e2f1c5c3dc50978e2a1f3a84ac7910fc21d3a844c3172111424e3b588090e6942463c7880d0fd1423e09780b4a11b0a7417c820ea11705640ad82fea113068c0e95087800e02d2842c7170e46032a399c7810e4b204439947198e321c923b4c8110ed1420e1b183650a19420622984aa812b02540b481d4a0ff092c83c507d846641e283dc309060e27d283cc1a3063a0bfa83bc1270a3604da3f2c32d06562d723c4c23104f11d962c683808177202c3a940b98172003c05d471b8e361e22384c71b0ec9153638487e50a991d863fb87608ebf205c3af507588aa1242407c811101d41ce3bf873d902e1cf23a2c7e30e8941c639988110e3d41be04380891685) (q (ReplayFast.packedGroup 6 0x3e2c0a981171f9e01cc1ea8fb7005a48f406880711f86166c1ac81bb0efa1c443ac915b23f6394a0ddcfc306b21e7c3c9918b06de3f540dd8fd2871b02bc7ad84ab1e4204541c644a39eb612ac79081171f9e48f408a8fab015e01c46d284a31f1648e48c344ab815e48447e780af241636947d5803300e2466403444a39f8601c40c9859b06b21fbc3be87592352041c913438d871a3eaa233d20b015d0e366d29239234102be6d280710b7602bc1c68f5b00aa01cc22fc069006e0f7a1c6c0711f8602bc7e783ab0b360d646d285bb093e045c08c838f1e423eac3ce80330fc201cc03487ed07be00442df856f1fae122c8c743718b124732057cda5240236940578f5b0956488c7db805521a63c847e1807100e601a400483710d961b442748fd91fae46e408843719b4a02bc255829f099a048c39388170fae15147cd835321a63c847ad92231f6e00b491e80711f86166c1ac8cdb19ae47847ec85bf0fd21f9c406880b0f1e1e541b8836f071e0e34233845f07da128c27f45459b4a02bc7ad923d0a8a054c0388fc30b360d640c991450fce202c3a9879502f60e3c0ee849921b63b12057d0d31e4212ac91e854500e23f0c2cd8da5237603448ca81931f360d4c03982d707aa099c7db802d0b7e054c0388fc30b360d646d287e90fce2034405870b0ea61e54001817f071a076405780711f86166c6d28069000e00c4729912d236546560a9859b06b245143f3880b0ea61e548ca817ca1a7369401990d31eb6470602a8068a1a7369425590d31f3601cc1ea8fb72382014c7628fc30a8a48f40a980710b3647647298029225a16fa83ec33d20f947068f88da4a25b0d643f487e7101a202c385879522b603fc1c750d3a47a15140a980711f86166c1ac8da5032645143f3880b0ea61e548d4817b071e099c0ee8499020e3b147ad805321a512ae255839f23ed12ae03885451f56065491e84cd1f86166c6d28cdb19ae470489691451e421f9c08a880b1eb612ac3a98055238e3edc00491df87aa01aa2a2c0711f8636947c580570a8a0e7c1d291de8e731ce417487e30ef515167c585451b4a3c84019921d80ae01a2401c0d3246915166d28f8b00e23f0c2cd921d24723f64910879d0fc21fb4401923f1f9e12742a2523f80e248f42df52219b4a48e47ec805700e23f0c2cd8359071e459424c8f5b050a488290ecfab02363f3c08a8f5b1b4a01cc272921ca47b3694038856f0ae23f5c8b78fb6a4771adc7e7522f874a48bc7db523980ae061a91bc77d0eb1479e0ca91e6a46b0a44088523387e210927e9c61b1fa547068e08da500e2166c0ca85c50fce202c3a991e71eb6015406991c6a3833694038856b0ae24702918c03700d148be8b79196a45b014c915c069244b001c05b40af815e48920ddcda519b20fd41ff81bb1ca51fbe038859b0fde170a88dc15303be446a914d1190b85489e1c7879d0fc21fb42e1522580a63b128ddc0710b360d6436586d11fb23f5c31a84a5237645928dcc2672371488e01b83d5221546e631a856f0b360d64016846923720dc22a2c5450b7d48866d28111001201a2882c5af0bae15a23e7c02d220a42448b844ab805a0d643f487e7101a202c3c7879506de0dc41c7838d08ce117c29883ed09fe1f3c255512d832a1ab4896921fa23217120ddc1bb022542be0ab8291215d48766d2921b80aa01a4004810ca1b7015486d5087a10e01a290cc6b92289485e0ab82870b6e060a0c3c157030d454e2da91528f8720443e151b58d8a46d28b8c3570ae245c2399c733068d483e1ac920e891316dc143915888fb122423e48058b32201290ac35706e148360a9817ca3cf054c2ce91e6a34348347ec50dd82a6462c0f391a0900b1fbc40290dca4271adc2e352118d6e01c23e5c1570f95483e24f838e8f9f1f3c40487daa41b1a9c03847cb850a1f2a905c6b900e1482602f90a8a40f15c42cb85c2a36b18dc2c691b4830f16dc0c3520580ca429a1ccc3611b4a01641cc52038686053a038cda500e248061cf80728fe320343f851f780e636923f9c8010fe53f462c18fd0a38f01448e351df9f6e469601b806a9fa3120c8d24777902e1ddc174407180e23f4402c8da49fa301c40228fd11f860d648fb8da500aa015c0298f5b1f163b142d292032402455c7e7849f071e1e743f0875702a60d4c16b826702fe079c8ef52038b4a1a8436986c90d9e3f3c7ec8fd7093e168431a91bb84e646ea900c0571f16014c7628f9b03ba011402a8f5b0b4a054c1ac8005001e455c7e7849f071e1e5c3ce880d0fc21e3c3ab817f04ce09cc16a8fd90b5247a47db81171e42095c7eb917908c215e4014836b1ca60fd48ee51c1a38244547db51fb82a6099c14082c902fe076411651f79b4a3eac02a8f5b22ae47ea8e9c13d01e20dd404d518b8b3e10dc893517d84d646a2038cfd11b4a47fc6d28fd11f860d648fb915700e201a47e783d70012008c01980311f6e3c84729846323a643848be8f8b00a216948c5838f1f361e5c406878f06da0ffc3128fd2a3a736947e8806900663c848ab8fcf022e3d6a8c5c5a500a2054c00380090062394c05f8ec50166042c8e981d904ce462c3ce51ff86c216ac1e58398a37b055c3e544978d0646f43ac44938926140424b51fd806601aa8fdc1191f9d47e608b91f2a2fb126424e917d0221) (ReplayFast.packedGroup 6 0x39348c18fb1238f15b42df51b3a2b60e7c0ca92270fce471c13591b2a44f012405d910f23ce3e2c7ac475980e201643ac8ebb244747bc910c0c11c911d6603983bf00b20e7c03887591d923b042ce857123de38843a990c2a43f16c485452198fd2426486191ef1c41484602691e68eb301cc02c83c900e21d64905d1ef2343030472a475980e60e7c0388759234147e608b8e34a3ef0c8c0a0475980b247c43ac51f584ae12323acc05923de47542ce857101821d6471a51a180e60efc8d08070a3e747bc8ea51e5838e3ec28eac0c11cad468602c91ef2341474608c8f5ea39f14742474fd980923f628e6c3d51f69438e87190daa38f0e7c1ea8f5d0d7a15028d9c049236546ee28f8420a3730fd41fb809d038e3f728d9d20d01761f9c2a051a99ca239247278f8b0ae2443c3f39218a343030472750e980ea00a4874516ba2d63c6c08b8faca3333c7408b8fb886df3ebc726836f1f4d430e01490c2a32f1f84768518f8af248528c5d18714f204045ea5187820e040c52b5185820e0e3a857cf59085e42ba8becf9d022e3c628b9c571050545c60ee817aa2d7045408c8f22a2cb160c1bf515b8b3a16947e351558b521b242ea514f82323f12857cf5100923d647af8f53032642ba896c07b013544a65c4810916bd447e02b806c9fa73f4c7d78f8503263e52874d0e9218544768c9838e86df00a4861859b06dd172602b8fce8b8f38fc7af8f591eae166c217804b00520dbc86145418b9215042e3511b9c7e127c72a454782a609ac8f3819502fa1d542a3870ca20f034401280750e19440e2458764a1ff016486050fb94f6307c0848bd6a11b33542864757867a4232387d20d0e1e1d5a875c0c30182392a874c0030f19439684890d2a1c7446486950e180f6104440650dd8b36449a86dc04903ba16740bd50d38ae2170a866c5b10735431e35285c09ca7335c8e78e52a1870fe488450b3804a118c1fc836ca15f16940ee8fd59faa335a852c58906fd41be3ce8ed09fb33e2c2d281dd1fa93f5e217842d1d993f563cf923702f53f4e7e98f9f03223e3a7e9c195033a3e0a7e7c1f91f8716cc0c24fb78b720e6a7d5c5ab0735128e01c84a2850716741414f9b8b3e437240bc59f23c9204602d90c29017016c837480980b642ca03ec35f00f9200e02980689003018440147f786be45ca3f1c05123a11f861ac91648fbf01448be47dd8686453a3edc15121c51e2e87d90f8826f049c09b41438252050a0a4c12902911bae36f86ea82c305440b0416782a2059a0b2c15102c904e609381388277049c09d4133824e04ca09ac12702690dae1ab836a86db0d5c1b6437386ae0dca0a5c1290295051e0948146828b04a40a2417f82a605fa1c7c359071d05ee0a9817a82f3054c0bc438b86b20e2a1c8c359072112ae1d884aa8eeb1e2c3ba47478f161d1a39dc78b0e751cbe3c5872e8f671f8c3d947a98fc61ea2396c7e30e591c3e3f0870e8f631fdc3d847a78fee1e9a391c7f70e451e9640487a48ed720243b5477990221de2383c8110e0d1eb640887ac8ef7205c3bd476f902e1dba3e0c8010f81000e405800289ff1f7c27f47d98fb613fa3ebc7dd09fd1dee3eb84fe8ef31f6427f42e98ef60ba2383c77905d1000e38380028e1f1c3c0014f8b8b4a014421791269eb716c41ca4f218096462a762c05523dd394e02891a89b4b0d848aa4cdb82ae44720b1c57702c533661b2911e99af0144894480d86c643a23fdc53521fd1fbe0cd91068fdb0d7c875439780c60e5a3e7c35f21991f2e1af90e4835305640d4418582ae06120c1c15703050fce1b183f2828304ac0a0417382aa05ca0b7c15502dd05c60aa81708303055c0c0437d86be0df21c1c35f07050e6e1b0839a847b056c11e445b86ca116a0b6c15502d90dfe1af837e86f70d7c1bd479d80c242ba3cac06121c11e4602e91d48f1f0cfc881477d80ca4292260c35f218d0a6e02580511d7501f620b837e80e301c47e1807d1b4a0a6c02a804b0f1d0e6622a84c280e3369403884c11b4a0a6c02a877d0f963eac1cc83c923e91e3e8438ec48efb0a6c7c58da523ee0efc7db83c91f9e0e7c02a91f300e215c42ce875989561d4e8c28790898313047e780af230d1c461d887ce8c13150c30444c1853601c435e86ab0d6a3eac7ec8fd7098216d414491588e1711748c7417d8b3a054c90f817c83af015c0ab81f7030907460e882ef03ad0a6e6d2829b00ae1c2c7e787530e2201f23a9cda50e163f3c14d80571eb6013c7e187118b720f2485f470b9b4a0a6c02b91f91eb50a6e7ad8f8b05363f3c08b8f21009a01f46d2803300b201a2341c3b122e1152e2da90be85373694026829a8a8b1fa43f3880d10161c2c3fd80030a961a0a1ccc5b9073113a602c90be895700b48b844a3827a119e077838d802e026214dc07d079201ca141c1932235094602c81f38b6242fa0ddc599243e45aa057c3c906c212dc14d407d815e01c491d84671f5601c4057807d2392461a03ec0af00e23f0c6d28f5b09563c8408b8fcf245e02bc0389187015e3d6c2558f21022a3eac2518f9b03e61a841a982d905ae08cc14181bb00fa3b120f9c6a106a60b640388251232d01f66d2805319b20bfc0f9807c86df464c89341bb99b23d6c2558f21022a3eac6d284a31f3602bc350835305b20b5c1198283071a))) (q (q (ReplayFast.packedGroup 6 0x5fc0f38fe69ca7393c7628f5702323e9c8ec81171e39171e03983cb00e21aec7d480c11ca23b148ec8f59022e3c7a001c7590d4201cc1cf8071000610bc02585c7199a3e3c2cd91270182392435c86a71f8e3e147c983f506a60b5c14081128b8f01c42178073073e3e2c3cb879921321f0478485c71fb60f547dd80c11cae00c48f780111f7a3f940e3811307ea11222e3c39f00e23e2c3cf92370f2e42642d2804b085e0e143508e531e4a0d4c16b82d904ce05fc0ec81e7045a171c7ae8f5f0062071c7d68fc70d4e3f027e3c7990f8211227e0c3f507ee44c48fd8fea9f5f071c3154fad99a647ec3538fc09ebf0d4c0258f8b0f3e48dc2d286a105ae099c0bf81e705b23d7c12b80c10d5e39727afcf8b0f2e42640a98f5f018238d472d802d0c3644241fb8e589ebf426402583591e3a393c068807523a21c327aec31d06be00dc1ea806919ba3f7c009861b0d5e1a9c7f08fe30c6e16348fd85af03aa17742b445c7873e3d741ea8f570b8e476486a8fe89e4b0e7c7298f8b0f3e48dc3cb9099009610bc79291e71f5a0f541b78fa7006247bc2b880111ebe44241b5802d08ba46c478d4f5f87ea0fdc8f281129e4b1ae47aa4e53809610bc02a8ec52382002401b811104ce394c0ca836f051203043538e5e9e1301cc0388385099a0f7c01b91c10d6e3d7c08c8faf0182045c72b91d91e49000e03880031f120164911400380e201cc3ac90b32236000c7e383c91fb5000e784916b07923d6435c8fa906a63f340018f1f23b2205a001c59d06ae01240a980d1005a43a472891a922121e3405d8003014e05fa8b5cfc500b2482a88dcec5018239541e48e50a16701c435b8fc700b247ca7f4d1d31fbb0fdc8844f099e120f248e64f099f8a0efc7dc475980e60e7c038875907ba0f2c1eb8f091d763b1c7618ec1053616947df8ea7093e0e3c3cb9099022e3a7c01980690022046475f870b23b23882385c02907f245e41b6870b1d9d3efe76291c11c42008c01983f91d3e118c1b6878d221e335c30f8fd69e1301cc3ac83dd00e23c247c68fb11ea203047248119022e3e148ec8f169f633b149104f0980e61d641ee839f00e23ec47c5879721323efc78480c11caa00c48f7800f002246e47ee8f29827a03c404c845d038e3ca41b54fdd9e463f2e016862522263ca62ba8fdc9e1301c4039839f07ba3efc7c5879b0faa1e5c84c85a5085e42cc0608f09006601a400780111e5204f407780f10136026422e83f5038e0dac2ba85791ec23fa424f866518653ca671f911b0232393426f845d08c203d412b8e5c9e1301c4039839f1f161e5c84c879b0faa3efc1ee842f0b4a42cc0608fcb1e12127c08b916b09be118479486cf1865453e1a98e4c9e133c24016846306da0fd41fb8113038e3d827e5d1f91f9542ce3cf92370092015476291c100120444133817f03ce03047f3c61f1cb53f2e71f90b31e113efe039839f00e23e2c3cd87d507ae0f747dc80c11c9e00c48f78ec500223d5c24f84df233211748d84fb180e61d641e583dd1f8a3ec47628f59229e3ea41a9811723ae3c7a7d8c0730eb20f2c0388817818239423acc073073e01c43ac8fb1102e321475d8ec91d8e3b0c8ad83d505363b042b887532186388476285bf1d4e1f9c05d910f23ce1f8475f8ed106a61b2c16b91fb05b13ed619f82fe902f3ec43ac8073073e01c48c183df1f6a0d64217804b2312054c8ad8f8b0f2e1e7c0609099246e205c7dd8e5700623b148f78f5f001e00447de8fe5038e044c04c83f5027a3c9401680d122261c342bc80a71fce05fc133826b1f5e0d4c36882d69f7b0fdc2ba836b2226117401691b11e49205e217804b23123e2c88787e70f3e48dc3cc87f322b6471c8d08ec523663f2c1a98fc91f7a071c116861b03b216fc7df8543102d4686217804b23123e2c88787e70182456c7e48e4ea3133e3c7c3859b0ae2462489350d5805a3c227e5cfa71f9315c42df4fb5873e3f1c7c48fb50b3a012486a85711f520d4c0608e511d8a47bc2df8f590fd21f9c3f8909901763f340bf81d9045a06ac0e38fc907ee17a488486e7005a3f2c8c88f1e9f9b099c13982d70d963f328c1c39f006e0f547c68fdb1f8a456c7c5910f00d21f9c00791c71fba460c8d051d39eae3d8488481c707ea044a8e8d0c3004a3c728d9c04921aa479c7ab51a987ea0fdc08981c71f9143a61ab804902a643a286ac571032a17143f487e72132489c861805523de46a27d8c75900e60e7c03884cd07be00dc7d88ebb1d923b0c8ad829b23823a9c24f838f0f3e443c91b87e723ce471c75f8ecb00d2004486a861b1fad4356761849f071e1e6c3ea81171d3e30cc26f845d21aa0b2c545810117b93ec60398759099a0f7c1cf80711f623e3c7c4842f0096166c893910f0fce471c7c880c11c92071c20f81129f6301cc3ac84cd07be00dc038915b1f6246cc034800f002201547af80c11cae045c8e98f24a36700dc0398069001e004402a839f00e203048d98117245e3e2c24f879b221e1f543f384df08ba471c8e880f121aa04f412b8e5d0ade16fa917ce5123a63c7a8d9cf5923663e2c2b69188a3a33c9c8c18e34a36738fc8c18f609f631d6403984cd07be00dc7d88faf00d201548e84fb180e61d6426683df006e01a402a800f22b60e7c03891b31f523e2c88787e70182) (ReplayFast.packedGroup 6 0x5c40b981bf0372092c17f83490daa0b5a1c5c59d20c60124015857307161fbc3ed902f0356467c3f380bb02f607641a9822c871716743a587e9233d044e90081d71e0e05fc7a6807307aa0f241ec83dd208e415c82e9067005a3e2c3cb90990e96442486183f51d36044c0d581c11fd6063c3ed416d806a05b20bfc38b20ae01640bf9063079247f21c5c033243a3ff4039817f20c60f5482383dd20ce0f6482e81d71e0e012c2cd839f085e449c3cb909921863a6c3cf9237006647c402a8f8123ce40bc8c8906d0716063c7f581c104a605b21c5c04b0d5e0e2a0bfc03302fe47047c0417f8066075c0bf905700b201ac1e2870a89bf0754116417f806648747fe85a50eb201cc1cf836b0f3e48dc3cd87d500d200441a984cd01f60e14264849f03ae3c1c02384df241a05fc0f3906b08a2187c82e9067085e063c35b8c331fd643bc36a44df80e60e7c019826705ae0b44350825709be41b422e846101e2411c09e83d11d361f06060905c8eb3046481741d780a6205c02980690eb23ff4039839f03ae014c0038023006a00cc7f58f4d0afa063c83383dd07960f6c831905720ba118c90a878d221e335c21680b703f641aa3acc05303ee48aa0ebc05303ae1d64823803723bd1d660eb880300e60e7c1e483dd07b2415c833905d0b361d620ebc05320c61f7c7a681d720ce1e447fe8e53208e00b42318803000e00d47f5857d00e6014c1cf83cb242a1f0482b4e53806e0f5c03641d7a0c6014c0eb8817a462411a0ebc7df1e9a075c3f9c6b70e211f7e02991f083af16542ce81d71ff91f062cf878c8f33005c07a475980620e2474d470ba0ba3c1c034803101823a6a356d1ef1d3519fe2ce90e28c1300d403441df8b4a01440ef842d1fa9167e2d280510176468c0bd445f84023f0a1c4d0e521850a6e2cd87e90fce426488791090886449a001c00300ae0a6c1c490a71d850e2614d800300ae01cc1cf807100d200240118037006200cc7608e211d3e0fe40628ebd1f9e3b347eb859f08be3b241ee8ec708c60db43c6910f07120dac24e906f1d4d117e2cf857121861e3484c910f0fd2449c2df804f1d4e1e740888ed1050a1ab475f436b809e483a14dc00300ae01cc1cf807105360f741e585ad07ae06140ec91ef018243ac8f880691ca2393c72a836b1c6a008c217859f1e42118c3cb879921321fcc304921486df046c71a429b8006015c03891ef23aa0dbc001805723de48e414d804b00e210bc039839f0b36449c88787e7018201a472f80371c9e15c422f436f8536012c038842f0006015c039839f0cfe0f548f7836f0182393c72b859b224e443c3f385710d7216fa382c23304b519fe001829b070a01cc1ef80372439171e2db818488bf1a9c2df429b80e60a6c1e4800300e2015c8f788168537000c02b80730536117a245c48b07050e2e2cd857123010dae02b8fcf23de396a14dc00300ae429a053c0790351000e039839f00e2000c0538ebb1d7a0dac761829b0b4a03147108ec51d4e0e2c76383dd07aa3b24760819321a61f9c05d910f230a19fa1c5c0a700063af403880c51c423b147538ebb00e60dac76185a505360e7c24f838f0f321e7c40d923707163b242e38ebf0e16086c112817f04ce09cc76885a922b23b3c35887048e1748340808a1c8b8f06443ef438b80e60e7c0538ebb00e2000c1b58ec30b4a0a6c75e80c51c423b14753849f071e443c3f3819324250dae75e839f079601641df8ec91d8216740c9921921a5029e0018071014e0e2a0e3c6650919029e03880c300e6029c1eb83dd073e071c0388f8b0f2e426400185c71f3a3e5c7a990eb022e046401891ef1e323e540078011027a477407780f107ea095c22e8fa30af20daa053c071018601cc1cf81c700e23e2c88787e70f3e48dc3cb85a502a6012c217838506b2000c7cf85c7215e479c7ca90eb006247bc007870b1f3a0f547cb8fc90d423f1c1fa91dd01363c6401680d10e1a029c0bf814d23b51c2e7cf8385073e13341ef870b099a471c7d0841f23ba45f2385c6ab0d6a3e947d191b522f9171e76290ea8717030c7c141c780e2000c0e380c31f31071e02c91ef21d5000e039839f00e21d643508003190a3aec1c58ec3053616942e38ec707ba0f547648ec10d723afc1a982d905ae1c2c75381c70f82476474f802d22121e3405d910f23f6465a3e0c6a106a60b5c13382d90b4a3884861878d017605fc0ec822d0d5e0c747678257029e43640a041c787f2071c710470b8d420d4c8f086a71da1171e039838b1d8616941cf80710d763afc2e383d71d823efc753849f071e1e5c84c81171d3e00cc8ec80691c42004438545c78d6e3b221c5c3c9079601647638ec90d5642ac76841c787ea0fdc08981c71d95000e039839f00e2000c1ee83cb07ae171c7c48f8d1f0e10bc0258fb11ea2127c1c5879721320304724803123de003c00881171e2e04f48ee80f101320fd422e81c706d615d47c845c780e6000c1eb83cb07ba1d641cf80710b8e3f147dc8f8b0f2e42640608e55006247bc007801123721f047948f228f8342647e545c780e60f5c1cf80710b8e10bc7c587990f8203047298f09006601a4007862508920fd41fb91dd1cb13c262d28f8b0f3e48dc0608f090f321f04217862508920fdc79381171ec13c2602480551d8a4704004811104ce)) (q (ReplayFast.packedGroup 6 0x440c67081ad0afa062c88690eb0e91440e2aa8170a1d702ec8b8817b2346325a414c50b025a1414097815700420d7c2aa8427105231ec875817119c143ae09581ad220520a6282850b06be109c1b090eb035e15dc458882918de31c4017911b18ee166c1d281990faa1f6a88dc5050a160d7c21381af116220a463783f70c3a31ca414c12b035e20a2875c555025643ac0d89103916220a60448828a1d705c463348a3825a04bc45188a1004143a60d78c66a1cb040c0a240a38a4e0c8405150e3811a04e286ac5ed0bea15a2859c3270a5e419c378864f0be5176e2ed850ca15f05640ab8204a1570d7c1b184208be717cc2f585688cd3195c3348568a14f156c2a78674a1230fa41f085ab21511f4621c87170fa1024e2c68f1f0702024c0a0507d8a0e131a837c30f010e04e2836c3a11bad41ae294865d20cf0c9c377506388a61344237505d9ea214327eac52f1fa9415e182821520ad083634686f88413083417a8208a0af06840db50478642178c37842b98c2646ba156c2b9175a0ab45cc42b985720a845eb4f178a223c5a817c5210de116de2db8182a02f192c1244ffd86361bc27f5c501098d3fa62c581708e1307b4384843a9fcf18f422d4fe58ec607b27f1c061030105be2c5816e9fc31a3c37c47638e8a1d8a7efc75f03d93f5e2f285170dd53f5619386f0880b0fb4202465f8cbe1bba7e6c67b05313f061928fc09f9708cc12f4fc98b120e027e3c5210ddd3f163b987409f8314847da4fbf8b66060a7dec73b0f91052e29a80b102953eee22a84c49f7305dc13b4fb58bf61bc27d8d0b508753eb62da83949f53036c09b4fa784c63e9617c81ce9f431f14235447988f214327cfc10704f13e467c8840282773e4409d4f978b5a060a384c7090f753e4e394811c9f231ec439b4f8f8b6a13a27c5c3f30a191ca639287289f131244246804121493e1e38b84389f0b018c8604f838e461d0a75dc57d1d753e062c28ec69ec316940bd45dd8bba0bfa7afc05f03e53ca6234918e88bf017422f45918b223ca2783c03f1e0d18ee31d823c894f1f342534f5d807a0df27acc5731d753d5e2c8804307053d4603d880c8bbb17740d44f4d84663ed272bc03f04b2395a794c04307013c9e258850c9e4b017c8974f23877601f2790c583079e01f278fc041220501f601e807c9e3b14442298f17880a1ec43eb4f09827a4502783c58504a605ca768c0630e253a9e2be911283af16ac0eb4e9b82f6385e0ec80b88e170fbc2f043c380b644ba1c5c05f0e25075e1e18da4804b009470b41138b720612012c1d700e63a6c0898025202e0f7483381930e15044e0eb8e9b0226415c02c83c923d5044e74d803103ae044c2cd85a520ce3ff41ee911e8227075c089915720cd044e0eb8025202e3a9c1c5805700a63ff478390db01761f9c765811287173a6c018806b1d4e3a6c0eb8025202e0e7c1ec83d520ba411c765838b0fce3ff405d80511fb205ec8e28f069d9b48940354ecb8752170a74dc1d71d36044e089905c9d9317542d3862e9d37009480b80c51d353b1e01a81709d87444c84885c287170ebc1c4838b1d353b0602b91ea9d77009c0d6910c9d4f075c2b8856f208e45bc8364e9f8f8a1f6272bc58f02e5394e2a790be8eb300d402b87588fbf16140b847d58e961fa42e146ad8f2607d40b241d7a0c6009480b81d70faa415c7298e571fd61ab40118037006600c48238f4d1d360e8c23181ad0fbd396e23192149caf00d43564e53804a405c7298feb006a4702729c1990316065c8338ffd0f2a40ba3eac1d700aa418c01290170d5a008c01b8035006600c48238feb1e9a3a6c23181ad0faa06b4729871320cd394e0cc83b10fbd1f560129017073e0f2c3ef819920cd1ab68e081d78faa415c02c81d70d591f563ea906300e63e0424f8f07008e009480b839f1ca6419c2cd838f0f3e48dc72b8ffd032645c272bc39f1f02127c78380471ca6419c2cd838f0f2e426402b8e5720ba0f4482384ab23e23d3272bcf07004a030c80b4e539e0e009480b83db018641723eac1d71d361f06018880283af3e0483187c11e0e1f540eb4817806a01aa0ebc05303ad1f7e2be910d212a48523eac7c11e0e014c7c09063073e009480b80c520ba0f143cd83db23e2415c82390671e9a013c24f80290b36447434147c1804a02fc80b47598b5a16148d3818502e641f40b843498b2205ca0ebc06b0066045c7a6417f85ea074a012d20103ae3c1c3ac8e9b0f820094831811387b201ca012c1131ffa015c3cd904702fe3d343ac8e9b004a075c78385c920d60d2482b8f210f2e4264341862920cd1e6e01b83d100d91d66089870b9ffa0e2e02b91ee86db16440b8434982263ff402b86ad06920f14039434983ae1f0478341138226418c900817f1e9a075c783834920ce0e2c02a8e53208e00b4231807307b60f2c82e90571f161e5c84c921506da15ac2be83f91fd63a6c01a81c102e10e2e1c58f808a8f01648ff438b82fe3d34089811720c50d26089906302fe3d341a4818f1fd600d48e081171f010d262ce811320c648040eb8f07009205fc7a6838b1fd600d41a4902f0d7a1c44823859102e2070474d8075004a47047c080d10a8d0d260eb8f0702fe3d34900811307163fac01a859d0b76418c0248d3321de41b435a856f0e2205f482382670b22) (ReplayFast.packedGroup 6 0x1d4a07bc0f70b32167462f8187189103de0148571025a04ac2e287110fd2310c84c874b242a45e475d845d18ba311c12b803f01ed05e62b8812d025606740bc85c50e221fa484c874b187e310c0148ebb242a45e4623845d18ba00fc12c80f682f306740bc87e90a8105e62ce859b033a04b409790990e9612ac61f8c511892310c75d8157188e00fc1b080208107020c178812b05ee0d540a7408398d21a0c67f8163025a020c086810b04ce0a141448ce51a0a05e42ba83731a2e3f743f48c4b213234620bcc509099a130c1b08d050d56167424c812d025e33dc0108155199e15cc0c7817d100a012491b8c89234605e2041cc69025a04bc65c90e90e1e0d7c041802102ae3392387c4cd216206ee096812b0a0a142407891f501dd020e65c804d0d0633fc2ce816318d243a467b8c6b05fa04b4178812f06be434401081cd199e009c2b9818f037634140418117189632941df91b519f2340c35a9194810701340a9812b103a20e4454886d010603f4080870e99ef0e7c1d883b319ee33ec875c58918f943a68748c688aeb0ec42ba41bb8d5606ea1b9c18f06e543a665c8c4b006642c608b8ca49fbb166435585c49a3300dc0198cf709563292634c68319fe31ac67e8c691a323f7467c859b189600dc01a8cf7199e0e940cd818f0a7a33d46728cfb2472430c4598d050f1a32e4887804f094a0e3a7eecc4b1a3231a467e868319fe00d41e48ccf031e42c46724d198d0633fc6348d17004633f4635850b025614146258037006a00cc29e8cf7199e329467d842321860fe43c981f502ca036c4d44d178ae215cc67b8043199d31a667e8c690a7a33f263ec41506fd31a63418cff18d604b40978cfb18d200840aa81570aae333c67280270ae616740c78c7d1a2e170c3f4874b02ca346488a8c4a9a33120c2408ca5048a340a68bc155199e155c2ae82f105f60e7c1d48381189633e42418481015e0e6c65282631a06341427182450d4a23e263eccfb18d633dc1d7838898d333ec3418cff18d6142c282835f06c233dc21183af07f224dc03483e29633188c0b148cb8cba1bba42dc88b010e208a2aec12d025e15723a4c5590c091a0e0b181678c2e22c20b1c74902c6059c2baccf7006e312a0b3c16318d634043a4816703660dce1b98cce82cf058c3a4816706e700d462541678a0a142c1b3842702c631ac68083ff0aea1d2417882fd03a6312c667812b1376008c0198ca501b604ac0b3874f218a31f41b945bd93720224598416382c631ec05f908f192d058e3a482f105fa074c28585050a1222c434185bd119600dc0198427091e2c6463488b51a2e216c1ed83c51a32058c6894c6983620ffc59f8fdd017e423c63f4b198a12141401b8033091e142c2138683036231a41ff8b3f1fba32bc58c81f319553f760958c7d81ba26ea634c037116a345c42d81f31a26058c30e8d1882c715dc0cc859b0756058a5a1d08f18812c66285850506ce0e8c2138b3082c71f540b148cb8e9222c417882fd03a6232a470c0c518a516f617882fd03a61d2445885bd11971a0c84780bf188116f634185bd0a7a00dc42dc0c51a2916f6282850b006e109c01981b10aea0ffc2de885b018a32b242dc3ff0a0a142c21383d903e62cc465583a50c3a32c22dec53d006a2a942de83dd220602fc062845f192116f64658b31006e00d4019885b025626ec0118aa501b6037458c8373167e19943c98b4303ea16f40b38cde919700dc01a803310b6169c8b1485b825626ec178850505f6142413184951632038459f46838046142c2828c3f006e00d4019842718de216c6338c630d0631dc2d388cb0c3a228c47083dd22c523866318c6f0a0a142463a848f08c62cfa465cc6318ce31bc178850505f6142463e8263092a232a341c57503321f6c3a7874b218a1fa47ee868318e631d41ec81f318e20e942cd85c2919711a41228b1a916b22d40218037188d22d6627803519a522ce14291608e931d24458c2f70df5216e42d90e918f5216e0d681b119c1210e09780bc8e930bc417e81d30a1604b4282812f0e9234046358843199e06cc42d8425084e0d7c010815719ca222c0c7861d19fd216e66781b3025a04bc45983fd07fe33ec67b835f0042155c1bf83d11895210e6358d0105e20bf40e9850b025a04ac282812f02aa4344010842719ee0ffc4588087108520a6096812f11691d263a482f105fa074c414812d025e216c0d781b118ce055401081b1025e04b40d78c6721a21414285842718d20bf417b908f040a318447081dd0bca232a470cc6905fa0bc417b8505040a31840ee86f111c122d60b881550aaa008242dc2f105fa074c414874921d614142858427211e216a459c12d025e22b445880209147228c1fe83f718dd228e63983ff1a29216e17e812d05ee04bc10288a310b600844598857223622b242dc8b51162216c88dc0b1191a0ffc63050eb85e20bf40e988290a1604b40958505025e0d7c868802111662094875911b084a22b4221808918e54476623818b1891446e1e7888b2207440c0cc81931999440e66f818b19dd43ae097812d06be00842ab850b0a0a0dfc212812f025a0d7c0108557089e0dfa3a4c2f105fa074c414812d025e31ec67887490042055467081ad0316222a3a4c2f105fa074c4148cf118f604bc1af83611a36349401485a500a2)))) (q (q (q (ReplayFast.packedGroup 6 0x15740188005010a0d4c014455d8dfa04ac097804708c344c42fe809887a305c40e5804684af070c7f441f784ae33b20ddc1f71a5215741cf83d11a361184670802f0afa31641ec83db078a34ac6978d250b361af40c7819b19e234343888cc906d61e5c84c8e5b196600cc0dd47119166470235ec55d03ee34a462c83c51a4a0f6c697859b07b234ac1e88d1b08c233842be839f025a1c443c69099221e1fa41b58fdd228a332469986bd00aa3434144810a8e2315740fb8d2918b20f6469583d11a361184670857d005e0e7c096812b242a396c22e8cb3006603c2230c461006a3162230c55d03ee34a42308d2f07b63162230c3d10aba07dc69485050a1231641ec8711091a05e40fb8d290aba31641ec8d2b0e2234c435a83d11a3611842848505091a0f14692859b0ae205541cf812d05e20bec0978cb3005a396c3c6910f06d6332402a80210aaa25cc0b9825f0596042a388c55d03ee34a462c83d91a5643bc6868711023632ca388c12d0256096407743d183ee34a42ae83d118b11bf609591668d5720ac04388a0830f16340c34675807a105c89845c585fa0bc4095812f0136027c01d81ce8aeb120433a41f783ee15760398c5883ef1aac64b81f71a4a10bc62c86fd0b8a338428483d707aa34bc695855d0aea015c02a8cf1199213140c7849f15f115761cf86ab192e07dc692842f0096316437e83d71a5e166c893879f246e1714670815710ee33c4054818f02f507de37e81f718f600f462c83bf00b2157485f470f825a04bc0ab806500411bf621f85050a1610840fb8c7b226200c462c46ab8d56423a0fdc1fb01711ae6285812b0a0a04bc04f8099007a10822e2c1f718f610fc285812d0a0a04bc01d85c503ee31ec3558c970d72030c68046b9807604ac09781c101311aae0298c588d070d1456f45c5a1a2108489841f78b8a316205ec1f70179171606084ab192d165602f8842817b04bc02e80bc8957014c84743cd992a0ea4647411380ca044a1c8c75b0f09081e6208c3f0182314a0fac50b0a0a14246488c99085a323a042c12b029d020e34684c2808f020c0238085017e30fa042c047187e011c0418029008a03146298c4100be017402d8c51189231142d2853d18aa127c0fa879f246e021474d41f59892169417e82f7071e0eac05c8c570c3a081a042c0471892020c014800505fa0bc488e819318ae1f7c31181d2808f020c014805500b2014c04281f50a7a011c63880bf191d07d60fa8c61018a32420fac0bf018631ca042cc65017e320a023c0830052014c023812b029e0bdc178849f06aa020c0148053008e015c00285050a7e07d40428257822e328a042c029000a04ac0a785050a7e07d40418053008e01542848059098a0bdc17e8057040a021408b8c7e808f011c63a41f583760f440394085825a04ac05f81dd1486045c0808c6316c20b2407740838052011417e812b05ee14246358083191203046258cfb00aa015c02c853d197233941028cf919fa13140a985a5093e021407eca43015a2a2a042c35900ea02ac054839113a21e5c07e80850e19058e6728cb905ee0bec67a829304d6297c0548b608107014c625402982c600a41e68083035b162401b83d118f9020e34182f105fa00a43558035039a17141e680830d7200cc011812b0a7a07d46318ca9195e06b412b83b1133a1d3c04490c51d4d07d628485050066123c2b98035004604ac37e8595035a31d425584630f2626b40fa80db02c91bf60958aa901ba267235cc033006a04ac2828509116a319c650853d19ba123c2318aa9010e26b2341c0290d5600cc01a85c50d060f34041819d0332440c6688ca10a7a3374459811719691aae03480288b8b1a0c63b8083211e02fc64a45458b4e15122dcc089154916562ca8c6e8aeb04b4097835f006e00821e6c5750106423c1e680c318c10f361e6857481ef0bf417b80f68b2b06b4669457598e6020c05f908f1921034601a88288053020c01480d0879b0314041402980522c6462b4187879a061a2a2c5a90df903de10388428053058c014861901ed122662883a5189d0e5e62983af189d00a601480f7810603464708c3e808f02fc6494029805203dc1cf808302c630fc62d8c470b2e15cc0cc8f590e961fa405f85c11882122462883ab074a31546278589082a0dec24086af18b900a607b839f01060bf409682f7025e434461f8c5b189e165c1d283b118a231542448c41041600a40c98113189100a6097812d02aa0d84010803f188601d48688c4f005215c41ab9153072e430485f8c5f188a12642dc86a7008e034462485c104e61512244c2fd05ee04bc05e90bb1b49061e240837a82fb158430240f781ee315429e817d0b7618c20bec163187e05f462780f718aa020c0c3861918a50dce17b86f8830f15c486190990fd20dcc86985bf032606743538c49189a061c62f43738b2a16642cd8c5f18a212dc854425783323d620bec0f718aa30fc041812d025e4344623857303323d643a587e902fa170c2cc859b0b3a1abc35c8c5f18a2312462e8c4d096e122207bc083025a04bc07b8c3f189e434462381991eb21d2c3f486b702fb04bc09690d1188e06642a040f781061adc07b4179825a04ac01f80f081ef05e42b88c3f189a00a407b81990326311c624817d095645e46218e5718b905f60c38c5f0b32) (ReplayFast.packedGroup 6 0xa0e78186af1e01078655e821d15c9077e12281648397426417d4167800a42fa0a9d22902f503de43880ab127902f61dd80bd18a6312c0a980c3188102f60dd815305fa0bdc05e8619041502f60b381cb21be072c0ab81670776054c62080f718aa312c02380bd0376315c0ef8c5b03c2165c1418c5106c21c3c1ec8039189e1fcc6214283825a04bc1c283ab086e23445ba8021007a0f920efc6190375072e1dd8153188203dc62a80bd0376312402481cb18a2077c62b83ab1f36186462d41df8c4606ea0e5cc49008e312c1ec8619189e316c0e5862318ad072e2b883b10505059e02381bb000a1d3a0a9c047037612ac002874f01ee141429f40f781ee054c02c83c90f3903de0a98361017a06ec095804702ce0e7c1e083c7077a314c62b8c4f0ae203dc3878023007200ec6218c470d5a31742c381cb0fd2481c2e18c5b0b32175c890863718bd072e84c874b221211842be40f7877a313c1e38c5718960e7c624859d0cfe434c62087e700be02ec07b85b10b2a42a40ec84b902f6013462240f780be03da0b3c167008e06ec1b881530396315c29e83968397011c1ed878c82cf011c0a981bb02ce315c79283db188214f46298c4b06c20bf417b870f189208140ee861718b610c45ba41678376011c1b88c4f02a602f40ef8571000a0e243f492070b86316c2cc90cd096e317a0a9c53d02a6072c0b381bb008e0dc42448c4f0ae231442cd80bd18a63b2c3f481df07131d2c84c8571004600e401d921518860f4462341df808e1e340dd415383961e7429e81670396014c1e681531a3e030c6474153817a072c0b3853d079a0bdc02b80530a16015400980150f2206ec28285090b36054c6488c8719060ea40ef87e3193232742eb85af0f1a31841c48c8d0b1245bc2b48c9b21ce1a5434b86af21f5054e05e81cb02ce14f41e6805700aa01143c881bb025604bc0a9804701860dc404c809b078a34540d583f500e215c4388415386b202f40dd83a5075234546758cc10b1244541b8815321b6120c6398755220e32b21e6c2f700ae0bf4029820519f233ec64483a9085e2dd40548a7482cf14f40b38d2318ae33fc0e580bd1a4e1e74029879701860f323ced1eb00511e5e02b805319de3f6464a4791800a00c40144711805e1c42356cf29048a1ab20e5c39f02ce06ec0e583bb008e312c6288c57189201443c886750c32313c8b98c5a8f230eec0b3804703760f8c01e878c8777011c1dd81ba839706ec0e5805700520eee018878c83970e7c0b380bd037604ac0238c5118ae166c0e5867508321e34627809f0076434c0d58c470fd21d2c2be41cb98ae31442cd8157073e02f40dd812d025604bc1f18c5306be162401e841f00420e0c050804500ba120c0d581cb1882310c623842f00560eea0b3c167037515f6017857d22191e36095812f013217f404d43c5825604bc1e24753802a44aa388d113212a44322aec3cf21d512ae897802888c30fd40d5809e87b7001438943d98b123c8a1e8c0df02c90f160e5809887771f6c888912685f715c488940d1877643aa05ec1bb017a059c06880471896315c0b18199188d058e01d816283ef447462540bd8376189405e41f5807e095a05ec1bb0dfa034405e8c4d03ea315a05ec0d1017a095c01f8c4d1886046c62a40bd81a21bf431282fb017a07da17dcc571892065462641f78a7a07dc12b803b01a2081a0fbc6fd01a231340fa862518ad07d60cd8c4682c7162c0e5817081a3058c06880550aba04b42828ec50052043435e807309ca14fc1e2879d0f1903462ae80d100660f640b1c50500e60f6c1ee853e81a312ac8ab87530aba04b4284812f0f2e058c1ed83d7079613140fb815700ae008423081f500ae1424282848f0aba327c6618cbd08c60bec65c8029032e034465a42fb85e20bec1e8446180ae1424282848f0aba0bc417d8cab1a42344c231846107a31af41e8825b048223ca230c50b0a0a142467c8029032e034484641f5825e04b402b8157004215740fa846119fa00a40cb80d119b9118665782f105f61af42e4879107a2096c6968c93048210dc47741f5825e04b402b81570042127c44184610b921e444b180ab03e91186095812f08c200a21e8c6bd0f22000a0fbc81d03ee06440c6811919fa1af466e41638aba1d4c3cb82f105f6142488f806d00a60164262881d02c6328c6768c8719d2127c1e886bd0c3e096c6668cf3048210dc5da43d18afe33940cb83d11999058e40e8509098a157417d82f705260bf40c8818d0e220814402879f1912127c0b1471185fa0bdc35e861f19aa3214107871119c5207665b8191031a32e435e8cb4900b33f40c88cec8f3f33a40c88cf88f2f32ec6538793822e34223a9c0050062189401444ab8aba12ac3a9478d8f1a342c66f818d19dd1e363c6819b032a33323c6ccd1031e339a255c0310f1a1e4c65d8ca718da045c684853d0956341c0608c8a8f2700d40cd8cb5022a32823c6ccc71962045468547538aba0f663a98d0b07b21af466f818d243a33ba1ecc55d1a160f6467f819119dd1d4e2ae875307b21e34672819519e91e360ce819319cd0f6602b83d88ea7157435e87530336063c90e8ce68ea733440ca921d19991d3e20c91308e23079c21b9129147d0f668f7802881a3072c06843c58a1201cc1e283d909851af601a82568abb)) (q (ReplayFast.packedGroup 6 0x5d63bf854c814b0ccc3b7873d04ea050c0ba80a50409423605587f28e8b1d1439a44678072119a842c32b0a991ce618886df024e1ce44214e3ba3fa38ea840c32f068d05ce2c5803502e541fe1108d30a02f038480b46518cc219443084c658a361f8a2d6c5ad18c941e633086dca0ef0c2c28a80e1026d220e19988828693010c1a450678e6a1dac1234fc5821214cc13c8fc5028d417611490b8a0af1604338502fa1260922802c009002201a2682c51b0626341413f4ff38032002c04d4fe5800a03c201fc25f007e09727f0c01b001a02627efc32b068d15862b085590d3d3f7639587409fb340147ca81b31cd93f5e7e282749f6f02d48574fa984b60e440b84fa5862a42e27cfc03900760982292c525219d3e6e8f78031001e02627c9d1f123de05027c1c67d1f3d3d863a087458e560482294c6650a521d127acc33f1fc10e4612d858f04bd06de1c881b6891714cc268848a8e8b03ac76242e98e8a0ba2794c7410e560472791c6b905fd1e460d087909e071d6c0db4ed385560d1a765c2c7024906d60d081b49d8b138c83a4ebb8d1e0a5a753c5d30db93a6e89c80052281204e16381228f230c443c888131039396e19a875f19e207b272bc75b036936760cd8ff29a0b1cec6824d3386760d52698c08719f934be2c385810c5534b66d98d9d033636f2695c60f0ded1c2e305870a8197110c05680ca8e531ca40924d238a2a348a674d1ef006233a2690cd211b9d34a639581249a4f0ccc2444d258a2a0c1c691c0dd026d34866cf818f1b61347e06e906299df0c740b48cee99db0cec676401f801a007c0784d1ba3e200cc00880f0826b022409a4d1986260f92684cd090e81323618990768d0f115c34386531919122e229848a9553178c5544d178e7a050a68ac0ab19f9344e6ff8de51a1b0e946f84d0b84660a4a684c72b0245341e10d81771b61341640a86ea9a07356469f80c11b9534066aa8d5b0336359267fd161238133f613f9071018d33ee1898f9320ed33e66b48cf78dce359a67ac177055e36ca679c2330d1e0a52678c6070df533be01881cc99db08ac1aa42e182d60b82675cfbf0b6e1bda105c20b040a16cc02b91a699d3003c04d4ce589a24202671c10104f1338630381ec92c714a44b1477d8b6e1df40c080610991337e0568cdd888a03323fcc7f90c9917a61908cbc8bcf1ccc09945438bd2150c2f34cd585be0d1a385c5ed0e15334e1c89056999f46b41f24cc9a10603e265ec5f921e132e618383e499670cbc4b94cb181f60a4a641c15b19050ffe1ff901a84e304a439e875f04e21dda656c64304c131c604b8c70995705dc76a4c9582d6198c130475da10a1d0a38cc0cb0e321d7227ecc95070e13f42574c95888a0e1c21c42e7888a122213bcc95068d079617381e504ed32a619a814891a302a419a88d08eb71d6c39b4ca5863a17dc0b581d4827f04fc04b905c994301840c24c6f98de1cfa64ec66f04bd31ce0d08c731085326e3af873081c7038c0738020993319bc1304c978a6a440264ad0730285324e18f913a91c3145c2f288e09923041c0904c8f810209fa646c2370c81322612e825f007e05c2641c235004131f618e9079211608dc2b44c7b82ee3b4a63bc22d0c5d31d63fd83351fc931ce7ef873084e307a4138814298e314b40a04c6f8e4a210a479c69b11e531ae5da8005006e42a41f34c698e321e1a35cc3ef07e206a2282c5050a161ae42124c67807a0fa23efc03b0fbd319602e91a698bb174c31847538ea615a400d80b698b708dc17f4c598212050a62bc5530a9e1a7a414c82904c5314e17f908b034e15a2625c16b03a131268398346988f00f41c14c43802e044261fc63d0ad12ed61f483df00b242a258cc05703012aa60d1831d017a41fc0e641eb85ce07aa4b9c0ab0a6a0522125c24b05fd258e075814091e71a5c2b448ef815a110c06648e1811610162218404903b179440e48d18a66052245ac101028522ce3bf834691070424299814690e3141c21048438a3641ba414c2f903a9207604581b68f671ecc3ae46118c1a18442b4429b87420a6a402c59b1d95024e2c6809283bf15ec0ef47f38a6643923f1c30b1f511f8602d810c8fb700b472d47d1809245c2370c30f0dc109fe189827e8f3f00bc753479d80a23d823cbc02d1e511e461888fd68f1b064c86d474f86c2454a027c04f0fc10eee2c683ba86db010c1b64711863640ba387c52f20cd01960328fb68dc70cec87c91050df11b8628c90e28d5b146439990e28cff13041b881cc8c07144c06e8313026d165e344869121a9165628f844f0a7d15361828223068d024e1bd852d012512ae28a906e87cb14641f2448ba1ea051a244c1491f060332230c5330206051a170c31d1f4a097213fc51b027107be19d8beb03de0cec1a08b6704362b6a0f7c33b14ca0d045b387fb0e821dcc3a1876101520cfc1948adb05c207bc0f486070dea0cec173867b067e2f0c5328329020209fa20dc04108fa3f22207c60321e10f96044813887b70d0430986f687b31a2c8df426985ce0cac1a3826903d10b865b38177178509f6207841b0a1909ee13e82e104f50f461a080b8879b14d485b8144878b1b84371854c878314c422987d109510eee020848a872f16a436385d48713355c6ac81931ac90e166ab818b1aa90bee081810714c1) (ReplayFast.packedGroup 6 0x39a42cd8e490d6e00d42df917f086910ce02991a50fa9061e0d7910c82770f142288251089e027c8e8861d0c3204ec0c387d5006e0dfc2c684330ad63a647478e6b0d5e166c0c991690f1910ce12887d5006e0dfc2c684c10ada15f4724915b03261e342198e5c8fab1f541d283ab10011f5674183b123a515f62b68251033206bc40b8e650b3a1e343aa80bb0e961f9c2be85c11d061adc3ea48178b360e941d587d5100314f474347d5806e0dfc2c6853d1cd23a5c3c684338d5e45a20c3ce291c620e941d58e271c5a130401b818706fa14dc71086ed1c6613b40d786e70d5e2d4a09dc44f013e114421f8433033215cc3cd859d0092170c71887e9035e1d2c09d479b8ae606647358e65035e166c3ea813a8867113c22884331cd638c472c8049098215c474444338ada1e6c7328e2900930124219479b8ada11442cd879b1c4638840c980350b861f9c887853d221638b41b58e1e8f37166c2b68451009610cc72480350a7a10d48ce8e68886b14f48858e6906d63902219c19303ba054a1e2c45104a2113c04f91d10c323b3440b879b1546166c1e28e211cb2012c2b6853d1caa1adc2df87e70866443c727836b006e442c71f44338fd21f9c84c910f071e12641b585a10fb638fc72f88011c690f162cd8359013e10fc0a881990ae6170c3f487e721321d2c88783c5027606bc63c8e31009643741c78433086a2cc401792151e3a1e7a598c057234a3a2209dcb3113722ccc0b0910d0afa0fb428c830b005604ec2014aa3902e3a3c72881af03322a8a3cdc05723aa0eac1d8879b1d05475602b91d3074a14f43cd8e86a3a714f4746481780ae205a8e8c6211a7e473622880729d9b015c1008ecca38f14dc79347d18b1a41d23cec1930b3a17043f380bb0fa21e7469a8f5f1a89054e2ce815283c70cbc1818231068e078c3bf51c58bfa18ba32fc3210a42197a8dfc33b0df146e629d850ca36b1a4c085505383821f7a828d0510dce414a88fc033223d46ce28e853ea3630c548b583549fcb00447f251ad9c121b9c70551a98a3e14fa8d3c523028141d628e84e120e9468e64691ad028d46863f191ad08c1467e18d8cbca33316ac1ca519781623ec2679c2cb19e504d628c813498b30ccc62c41df8056077a8cac2fd017a178c17881d28d5b0c3c35642e18b020b828bcc4b922f146466fe8de7075e381a8c7c25d1e3e096a8c4c30f0271461619482fea3070bac14b5181865e1182654c0a9195145f668180bf0186351a8bdc0c51a6945e6031839aa2e7003c0028098a2e303140618d34a2df00f41bf4c479b9a45bc6b1441f883e311a585cb0b1ac5010e021837ca2b3379c8ac8e069b9f373c6e383a51b9144ae8958494a2df02fc6a4516b85e60bac12e516782aa459a899c52f0de5449e1f1835f06ee15a27cfcf9f2265258e18f89629b7b36f4893516782b2073a8acc3a51be527264e489b7043a26ca4e4c223042e27228a9c4c106f61fb42c68260a29b161c8bd86048ab732242ad866ea28b16042c2825ca28303146a448298b060e02021c043105144fe6a08dc5018a376289dc30f043e1ab26decdbd032606746d94dbd9b7a06446ee4fa981e23ea20bec55302f9320e18f8c8304be09740aa80e2a27336ec0c58da6a2571304130512981122612450c223043a228256dc88312551d26119833f052511fe2c58ec684ab153c3a4425384a6095223cc47f08f12ad655a822504362d9a55acab5043a2b6a629c31d18a50ffe1ff902a9147228c0dd4fa7863a3e9a6d4c58906f5311e2c48c46849b022c0438990849709341254d2d9b5244a46d0818f1a5944a66d481951a5936a66d48ddd031a34b2414c31d007a010441451279b62373c0ca8dc49a1716148aa405d80b601746855113842e2dba550d1131541095626082550925448639e91009617030c6fe4aa19616086c10b8aa096172c2c1108ab2a23b156c2a7866ea237446c10e8225141d446e51c821b14254456111821d14451e760c9879c993b097c31b83911939444e111821d044a2a72621c00f1885078e19a812903c54256293909482df0db40b7914d0851444626b81031ec21182817c649205d078e39e876f0eee050c0f18274a2131c5c21d4cc9825614bc66450db8666436a3a9c2b302451aee35d8eeb0d6e3ba235dc6bb227d17760598752851b127c76d4239802e08e42ee423d851a08f2883c64b01c2360a843c053210d423e003908ea20b001c00280b4987f420c61f850ca2073b5475f818f1dd50a760ad801d0026043414e423d81aa18fc11e50fb84623f161998fc483d705dc15881eb1f7131c61918c70814b040405250f58152122285ad0b508753ca67948146a1df1a4c08650c3866e430a875c31b119543a61818248a1cb111c06750e381be418a86dc7410ee6338a869c4dd0249338e11882a519c5434618686eaa19b0a941244799800e1e62667cccf12e53ede00c80131f6d40be185902f20ed43168d688d08167006400980b2816f005c00880b6a1270a9413c4c9189ae3242833c30b01b6419c3f15017861641dc84990168ceb19d4247440f864a103a861c2cd06a9232e29388ca88770fb4221843aa05f038481750bb8bf21bb20bac73d02e942e600c800b013117fe29585fea163146420250af86361bba2ffc5ff0cb7196c37650958cba1bb2847c005016d))) (q (q (ReplayFast.packedGroup 6 0x4ac7b080ef0526042c17b824110c220bc0808cbb196e327c136811b01ba332c6228cc311e202bc29e86c709de32fc6608cc70752239a120c01d00260a4c085815702aa09046738cd11976329c13982451a22343c36187928483055c0aa8ca3048232d41358ccc9947328c1358c9e85ef007400982930216002c0958f6101de219441888e301b6329c64f8119020632bc273890c85270bdc0ab8013003a056c1494f61801600740ad815504ba096c33280f09e3b04ac193908a9e17218405488be917b22ec452864711793c2645280db10490a4e14990ef05293b3647d82b712613aee17582929d3f08c484946858d161a142f990948bc30a8487d45038bd61bec17582f50de2140c2f046998d321bd2681cd0322fa45ec6b04e999b2635ec08a8dd89d2f1f6c6f14e8f81ee222a746c00f000a026a3a2c74519191e2608482a70cfa0ccc3c44e898a3a0dd485184eb0a0e123a743c6df0a261de22d0c5a107c910f62988445070e10f2735c5812141314e62986f89cd3181c87c4d9d8d321a542b44c4f9ec2051a09bcc4f026d1bbe19086ee9907148437c8c530df531568cb87fa891714540708c548393040c24541bd837a072417f4c7d8752112488b90dc88ff0db423f842898a716bc37885d701f123ce02f90c08273031c8388138919713c42e986d48def232c84a82eb21ce1bdc30785f2916302ac1f684430799228e7a6869e912f00f420f83830b1a1bca2ecc5d900f60fca006c00d19051f560068c5281c700340714651801a19423d7c00d18f91e2e00688f287b300341ec4597801a165a308c00d0c211b8e00686e28cd3003485945f3801a17ca32ac00d21a9181600686688b8f003432a45a5801a1e2a07cc00d01f115a6006856880430034010456ba17e15641f945638d1a1bd21c7c5990ade431a028c5a500a20a6c1c74555890644f201cc0391e110a5e01b837c8303171c14b8180891b1154270848c8a6f05042478491007a1634208837e88670be4177825a878b375c6ee83a91bb10d8e1b182bf056e2b921b1cac1058a2b221b0c43307890d7e004915e803f1f143d7400d803e14e400688b12105065e19f86fa82e3036c4a540f79fa6006e00d81970332062c7fb401b9cd206346ce40158752378a006c0f706c60d7c006844f0a3e1f5421185fd1fc100362aa8015001a053c00d83610c3e08ac7e78171112e01a41a98d2c86c3007c1b0856a803739ac0a7801f001a006c29b85390136158c1158e868ac7158c2aa835f0c0a228c8414537803e003400d85370c42026c743c0150052420a735c01f0a720054006801b1f82420c05082f10052186c3784e699fda063c8014e658a6a42d43fd4e5fa16a25ca72ccc492301394629e82068ebb1d740a44e35862a38d2727c0db0462419c786818b1e1510ae21587788e53348c06e87289c83086c6c14e3f815a10ea71dc335234138d616783549c670b243ce4e1781b604826c1c33521e933ce39e8ca898f30cec17f4c758bf23f52633c3251f69315683b8c4f9f7a11ba5a9c4d902492d0e8c081031ec12cce0d08b31816231d2551c64b1b0517ee2fd8ffc935b174c037494f863634ca4a5ce391c6e38d412181af0dd5251e19d820c92870c9c0a04937862a24da49ec233067e3aea49bc2330592097a48ec233059220f619b8292902f174c31945a188761ed43984365867e33ca00fc5a1003d0d8600a800d226200a207bc12b0a46420a041c2272111007e07b853f06c2020c48e814d107a003400a806b0036147428f8943003e24dc04d80dd011234da07bc36501ee003400a806b002a2d0a07bc36101ed020e04183650256480a041c361127a0d842ca853f126e143c29085230a3a0fb44a7907b107a250c36f86ff024e252c04189470a62114c3bd873107c920160cc818b1ff515de17a81cc830f15dc0c345bf8a4214fa1b0c361073e16fa3edc3a3075637a23cec3151a650d861af87db0f3a0d841d18c4f06c920061d88df486c31f6c3ce836118a20d923edcc550fb60d961b1836523711f6e1b0835f1bce37cc1d08dfc8fab147c855479d86c20d7c3ce8de3074e37923cec3ad074637c23cdc59f1a3116fe00a800d00d516861b08015001a0d7c228806907c1126e24d877a81070d841b280828b3f02247c8457d81b232322b6c7350f8a11b22b5c539210510d60188c668867037c06d89ac878b2b1406e89a0871f15cc2e1436b9c0e369c0cc8dcc852315cc0cc880484a31484857415388a63a7c831413b97ae0aac5f7404b89723e12024c44f0c3a027c02491cd1a950126227809f0c32188422891d10276011c024804b1a6a3d7c0a9404b9a9a15b402581539a8a0eac29e8d48809716c40f99177072a003c69e880d03ba1e748e386b71a910126227809f0c3204ec6a6856d23a211440258d451ebe45dc69a80491a79012e227809f0c3204ec6a6856d23a2166c0a98d350092012c69e853d1a921adc2df87e7221e0e3c1b585a1093234e46a78291021d054e227809f0c3204ec6a6856d23a2385c0a9845f1a79054e0c9805102a504ee227809f23a218642288251078a04ec02991a5086610d47478e6b1d12166c0c985710b8615ac3f344358ada027c2198053234a14f421a81930b3a170c3f487e7213215ac7418e8d0fb638ea2b5c19300a6167c003806a886b14f421f8e650f36) (ReplayFast.packedGroup 6 0x76c0a680ef02ae004c0aa826b11e20e6c149888f00d235d46b7818d1ae10a4e005801306960d3c44780690bc109ae120800b03b60534149801304d60a7c1a5834f059a01a419285e1113a22643c988908bc3055c0ac815b02aa07dc17f43258016004c03485570ace19dc00e80ef109221441cd8aa284d7155c2b382930cee007400580ef002601a4135884910460e6c192426b8016004c03480db064a09ac44e432582ae055415d8da11e62062c796426b8016004c03491071131090600e800b03b60534077829302ae004c0ad826b021a0c9433a881f110e21fc28d82410bc22194166883c8bc3055c15281071c9e2152120c35306a2178412088648ceb19d41a98351104919d60098019016a1c1c00e826b021a13b428e814d1056430c417908b0cea14fa417c329069609044188915121a146c8d0482b8016004c0358019069e0c5c2f08099188e20ac08082a51b1920ae48684d5120119d62848675008d1c1e276851d09dd1a4e2288c5c815f02bc17f45e182ae056c41e4325803a004c135810d0016006443088f5020602d447680ab00d2354a135c4ed0a3a1154192853f04d6123a0edc1db09ce0a4c2ab8013003a159c86c85e10cee14fc7ac868d02161b543a884c88bc3076c86c84e7029e0c9429f8455025615942af8013003242fc2258f8a8abb157c0098451217d0c962738013003a3eec8da839884d7157c00990c883b715742f0892b029e21a408181290d26249c2768293105e0c3436f85231eb214fc47e8325087e09ac11883330e7e1d0c3a08fc50e0e1c8c3b9867b04ea1be41a088c30152076c06642498c8609222f0c293029e20bc18686df0d263d6415b801d002604342f0887f121a0ae4080882b11ad17867ac85230016004c2f0887b10ca13b4083853f08a221b403584d51b29178615b832f08c21cf43bf8347042208742f083411f6d17861088f590a46234c45088c109da0c8c2f0853f22ce19ec30c86f4905f23ec7668931110e25ec181832f23021cf43bf8347044a22723c9c231202d1a4e349800b003a117407a85570ace0a4c33b855d0026007400c8793110e3d6408589150202259c05a80ab1d3920ae10e81e28f27192c3c981571e5e004c00e8f590216219478a810704e621fc3468f4e8f27192c009801d1eb20ae408580b31e2a3a9408080a911811a4e06f855d91ca0a4c47d830910c23d64471810104d60ae4430832f117e3c2c10e827688331474276853e8737037406f882e85270a4c29e84f10016004c03584190abe139c1cd84ed0aae0e0400e80f502ae055434988e70aba0374417870f0da21b34696888e8d2714f4278800b002601ac2af84e7073613b42ab838102aa037c2ae8d6f1f8222a40af88948abb35e46bb83a11af5106614984ed09ce13c443d896b0026157c1cd801d0206043449f855700160e04009806b1b1e36441d0853d1b250a4e149906b064e1484005801d01ea050404ec00b00323f0465e809c85270a4c005801d01de157420c86930f26036c0ac815b081620ac631814f06360bfc19b834b04822422415c087011222dc20789528f270c2c0ac815b01c21e4c657814f063631e23c9c5211a461364398873d029e0c6c29f84510026006405a8793127120961a680af21151e4e0ac815b015625cc63f91848833148420c853e8d27007400580ef052614843c9884901be1a4c26c84ef10711e4e875814e8d2705640ad8caf029e0c6c17f833706960904418455d8aba207a32ec825011620fa20cc4190cb9157600e800b01de1574149465d8a42155c005865d092613bc1bf455d8b2a157404488728abb002c00980690816036c69b4419a12a197420a84928817002c00c8099081e3fca0bac17512e50c9656d88fc8527102c1498325053e055c0ad855d0d26106414a455d853e238c120831b04d510662058325053e0bac7ac8792864b0534135855c85270a4c478840b053e055c009801d11ea21841928f1d029a0ca4086826b03923f344714325905e0a4c478840b053e218419284190e621cf4441855d9eb2238a20cc82f052623c4205829f02b2056c2ae82ff0832239419b87938482238a2aec40b053e02ba20cc4ab19721e4a192c51505d60c9418d88a511ca0cbc20c873f0e4a41ba20cc53302ae056c44181471962238a149c40b053e002c00e906b01de0a4a205c5bf10c2106447a81030a660074009810d025214840058567087e311432e88f101ea116c22984d1198a3c4c66180dd0a1a20bc1f583271faa05042f1840b01023c5c47544198016007462284190cba03d220cc5210a7e002c00c855d064e3f540a084191f8202722aec521105623c441780dd0aba327c2078325001605640aa8019029e026c1a981cc993f20bc06e800b003222940a78099010e0d2c18d8c63211531163878251029d20ae32e8ec48f27229420788ea8abb3cdc290800b052623c426c88e709df114429f42938a42425432e84ed09261b742ae853e8483053c7b0829304820074057815702b2004c0ad82ff0672042c43088bf02023d8c0bb888e85ef0cec84542938526090400e80af02ae0564009815b05fe0d04085881f105604047b1817710450a4e00e800b1ec203bc12080db02ae3cb4009810b1e1e0404083827310fe1a3479d426b854a0aac4724241854a3d84157888e815f055c0058013003a)) (q (ReplayFast.packedGroup 6 0x401a14ec0b3053a11922eec6f70cdd119608b8d8a853b056c0aa806d07ae0a74321824508ca124c478892705ef098c18f9202853b02cc2af85570ace0bdc37b866f05390bde05986cf053b045c7b54159813a056213bc33f0539056644e815911261bfc44d82b91eb2223410e827682b302cc050c15902aa028418b81cf0bc602f417b45659b56383c0c78dbe87370844598429d8f1e1a3c14e4319856a44ea107c4e70b2902ce059801982b2055c3098341041e004c00c80b483630cfc84540b3863208ac059833f0736053a059c211013a1aac13b85650abe155c0ab800b0026159c2ee80690362237448a80b3108906c6160867506120d1c3bf873d0362159c2ab85650abe177405982c10cea2144184881f068d21460ab8865108b05dc6ab481f8efe1cf44b981430202241213bc89d111a2244184832d10aa02a408082ab04ed1aae18c822b1186224c47e81770aca157c2ab81570016004c2b385dd10d202a40348d56873704ac191908a863308b41a885650abe155c005856700320c6417b80990bba0e6c3558850873708b41a882f721f2159c2ab85650abe17740058019063202641a9821102ae055440f88570152321c6428c8b0736318240fc607034221dc40f8b31108921de043885181663182277c51d09dd00362ab800b0026159c00c866f001a214218cc12b06320bda42ec45509c2131a0c5c18b1b89175e7df85b70de90a3e31885d70c650a2e147828b05fd216e2e79078907b0abc5a947978a4e1e5a41ac32722651e5e2c0857f0dd91bde28e85d509df13ac27743cf891a160c2ea83cf0649044600480050221013e02791930f2d1a1634286f6903b0ebc68643258a3a0c921ccc4e10731123628e848c8cef0f7488f45d9859624f2209c4130bb109c6198827083d70cc40f544fd8a6213f209fc12b027d09a616e8268847304b411c40439b52010a32ec2b31f0515d61598c908abb0c4440e41e586620792170c57f05c1102e1998ce2880b367437c433d86360cec62990f8853b055c14e4293924e24c42ab81570ace055427883dd125e19bc32282928317055c0aa8da1031636ca078c2a1046243a2059c0b3015a02ac42e40b3919a02a443b409d802614840788f1d064e10147e0809d197a05043878fd50776102c19e88a1016615d48f88d030aba114431186768aeb0d0c116440b81e20c9c2908fc1013a05042028343111e216c15c88a1045a004c8f88894880b03c41938f1d111e14840ab801302aa3f54202840b1f8202743128141045a0cf444991f105ae34b2205c14d01e1101607883270e1e02740788327111e14840058159002605540a0814d039a24bc453806911260b1c11091e31b8903c6205800b02b2004c0ad840501e20c6c388888b20ba02cc313834d00d2081c17f4405881620f4078c4052406102c0788575123e3f0445388e50cba248c41a8049229120d6221815500e2057c4494405a40620d420580f10aea247c7e088a70dc21cdc3d885190cba148437885e3080903c67e09203081614840ad81550642028c3788cbd0bc61974078825b107a229c41a891f0a321b8439b87b1080b1014491483d86a6222a078c00b003a03c232ec83d0cb915d644785210aae159c2fc844f0b2a10a42ba86ec912b0b5c6e2488f8cbe02ba445c15902aa0c6c0e680a090e736dc0c78df490db036c15d8cfa90c31e3c16b485b858a0aac48848518aae002c00e856702aa03c464c42418026007408584c70992140412048499fd614fa41fc9750dfe25ba41ec087011222b241cd0c5108520c633d81c8905f08541a348238a5642ea33ac32f06562192192c4e10a7d09ae043813284870c7c8d341b190ba25cc46641af8a5e250a050c33b014105c623b841c8143002c0ac801302b600640b8831b1e3a0bfc05e80290bc643c4050417182e20564009815b069e06c20b8c675064a05c412183150aae159c3838671117622f40d7424382ae055474741af862a229418c826b1e120afc79c41718cea0c94121815702aa05c407b8319062a42e40d787078ba601b6005801300d906c617f812b217200a20d7c5570ace05543388707036220bc0d788231c9920be2f1815510463f620d8c155036606c47ca88238dce1acc4bf47078e0e06cc0d88fa28e0f39740d78e728ceb090c192834f06320c5400580191046222c04c87070cea34fa411c319001600640b8882f0132208a417c155036606c46cf482382ae055469f81af1b420644724417186320c54180800b0032208c44e851b013241bc42d873b102a208c28d888f001600740aa80ef02e10c960ac815b064a0bfa3c9c79312fe23ec32489748f271e4c478864511f10a4e6d682931ba520ae7c681931fb520961d78ec28f27191c325896e848702f48458319062a0c04005801d02aa006404c82430bc203bc383885b1046223c44e888b04fe146c06d873b102a0d3c4a54707803a002c077815702aa08847848d6f031635c233bc15702aa34846e7889484870c64005801901320c540ab81550bc20d3c33a8e4b1cc239b40c68823111e22741218d048ceb055c0aa885b1b8a367c0c68db08bc3002c00980688737063442d43258016004c00c812b013200a2149c18b1b8109ae005801d029a03ba120c55d0a7d076e098814e815f05640ad81db04820d4c1a8834d015d0906120801d0016) (ReplayFast.packedGroup 6 0xc9c2b3818b10ce0ca41a081070cfa217c256821d0fa61c6c3ba834705ba1972309c61309e219a2342c725191d184e34291a90b4a083443a861308e51a16106853f0a462082334c5a5041a1bfc442465b8a3614544bb45a5841a11442d2886a8c23146c1ab835d01ba15b430145a5841a1574106835706b6169428d86110a7e147c43a80891a321cdc3d884030c27110c43c4611841a0c4c26684eb10fa18447de8d228c23146c2eec35706ba184a2d2c021041a22222aec14d10410836106855d08a216fa2cfc327031511ce1ab835b197214642cf414986b20d6c29a90b7029110e665e8327029d0f361ac835b088610e2106c451079a157410691b30dbe04a41ae835b0bba11cc4b6884d0a26180c398877b0a1f14d44b044738dbe04a41ae835b0a66040c287884b0a3619a43bd814712e21cc41998f5908e5143e299812906ba0d6c2688e870cb508362ae853f0a46143c280832509320f3410685a50a6a211c4ae89650ca2037426d82b302021d122d2c6df02520d741ad877b09fe1cc43a391010f1e11ce4198603121508361e686df0aba0d5c1ae8947041a1a3419484c701f6051c29a8925108e257469280dd0e6a1f143088472828f04a41ae835b09fe1d1c0a343cd8aba0f344be85a50a7e0c9428f852312ee256c42980dd0a1e0d5c1ad8089026a1cdc3d88403088625a22d2c3cd12fa0d64225895b12d222c4080878f122d0f362ae835906b6040c2d2853f12d210fc05583cc8b4b14cc287851d12ee134425485a50f9919d6299918109ae1d0484b84a88cd304a41ae835b0a66135c3bc865b8f9a12a232ac0ab108d19464b0878f120d184632188ca8be7146c28b88408b8f3e1c3eb455f815625a22aec4eb09ca13c4266835706ba15743e1855f0a6612a43e987472302171c2f980210c2220dc28a861381ba11b2308c53309521f4c3a383270316181619484608be7171c27884e509d615743e1855f099a14cc25487d30e8e460401089288b8f13c427284eb0aba1f0c2af84cd0a6612a43e98747230216942e389771252146c2f0c14d1095171e094835d06b63a1c28a8933029a214a2d2c53309521f4c3a38129082a0b94230455f899a0d5c1ae896d12f2157c4be85978c8a144c235455f8abe144428a895718ea21322aec4eb09ca133439f87cd0aba13d4254896d0a2614542cb897c8abb13ac27284f10aba14d429989608abb1f3439f84cd025212a44b689790aba25f42af87c90e7600844968d250b2f4404426890f0ad30c9c2b3c33f0315157e266835706ba11ac236864301ba1c3c426455d86ae0d741ad86df0c8a3e843ec44a986ba0d6408184a88aaf0aec0924475862a4492238c47109ee11d2232c805105507a61988177043607a220ac35b06ba1de2202c2a505562e8202fc05f1f550f6629086f2879f14841e783d90cb60dea1ecc521079e1bc437682eb0642163489b86f8879f10546d4427186121b7c19782ab04e222ca19ec08b0342085c38c855c85ef085c0d088e10f661572165c2cb01b6037c4f742cb93ae03745d4429d848a1fe40b242938332059213bc57303321702005c00b0d090906005833c83ef002c20241b1801636720c5c00b1905056e005912682b3002c61f40e38016038a0abc00b1991055600586508243002c3c540f980160f62059c00b0b2d02be00586108143002c371409d801619a2037c00b0be501b60058654809f002c302404d80161fda014c00b0b8d008600585a4803b002c07c4019801615a2009c00b0041003602691aa8017027405980a10032002c0ac82250016056410d88c2801700740058861003a1a3413b84e70481002e00682770166055c0ac815501ee002c00985d3005201bc0c5400d8166055c0ac815501ee0074027855f0ace0f3c006402982b20b0415788fc803b0074027806d05b2093c16b81590166055c0098155036200a48f781f680db007414f80af059601b443f897b12be243449583090a6a0ccc1a39073220101b600e80af009e0b2c14f80d900da480c33a80eb02b60c241a3877f0f061cf4395918110ca21ec08384d10241056e443897509a22d0a036c92310d223f429a833302123ca200ec55f002642a402781590166055c0aa80f702b6007403681590ba60b0448c8923070e24aa00ec0b302ae05640aa80f7009e157c2ab801d02b202cc0c5815702aa1c1c07b415b82b202cc0ab81551f323fbc0c68ffe80db02cc0ab815902aa03dc2af8557003b1bdc006c00b003a003407a404f809e01b413b8013003a042a036c04f02b202cc2af855702ae055403680f702b6159c37b879308ca3e8a0adc1590166055c0aa80f70ace0982036c2d705124542027c1590166055c0aa804f0bc23482027c155009e01b40ad86cd04c202ba0adc06d02b202cc2af855702aa17542b386f707ba098414987dd031501b60ac80b30abe155c0ad81550c261b4c2ea86f705260bdc16c404f82b202cc0ab8155053a3ccc7ce8ff11ed206346e6900100da184c1cf83d70796404c2499009201a11a4493804f107e1b2480a429d82b202cc0ab800b0026055414e8f191e5606346b98f310c263cd435889ad0abe155c2ea892f08a2480c2eec5230a7d0a7614e85dc8c271b3c2b345dd82aa02cc08b8f52853b02cc14e811702363d922b3c55f0aae159c2ee446582b202cc0ab8ff5031a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc861068259107611144234259829a0506005820d123605042228924842b096410a8141801621ac492814106661e3c47f42e586ba0d641ad8141015614d417285c684b3085400582590b2a248212cc21500160834223891a842b0c843c7814d041a085422384431275085601083f5042a0ae412c8889094e0cd446f425986ae0d6c12c879b104109661e6884704b220ca1e6c35706b61e6a190c59510ea0534420820d126a0c84010878f12b6240c308833312aa14741e68950864313744a3895885df0fbc00c42598666050210ac5f310a614644ad40e98642159a005c20d0016085449a851f01d212d4266825909c2251433a886e84b30d744a082590bf243c43768fd50642190c41d848b11d1085610a80e900160d7443a86ff1112165465e8823099a0bbc19383212292190c385882110c6183c014848b10f9085607483cf042a1a3c42386ff18ea25a21e7c00b042a25421e6c2b9119214fc21f86aa828f25f426a894c81d312d4106814709ce03a20a3c4b5090a13341068f590572132c1e784d3028e1c1c4374147888a051c15583cc89a71c1c43c43cf841a25144408961088a0f3a10ac445042912d6005820d096a165449a44b5801612d422282150b2a21d225ac00b0b2a2542242c20d01d325244b2844501d10f3626a8107076a048c39787aa81d303a4442414790ce085448340e9842a2592072c7a70769024e1ca90c10a9e00141bf400b80161e3c04983f5041a051c09585230a7e0f3422a850d090a0394307880d001e005c26940e58256148c22a850d0f1e1bd434c86fb0ac61a54175853701d603a407284b50aa20fcc00784d3821642fc26244b58ce212ce1bf848c890b1c3c7ea86670bd611ce30c81b10de90f3e0a08651096a233a1e6c20d0572024c0a384cb0a4614fc21f84d30172002c3c783f50e8a0f3432e84d9090a1bfc0a088cf12ca02a410e85630c423b720a3c2b9041a051a1e6c8d512ba0f3443e400b857208340a3820d0126110415c84cb00160fd41ab83590a4614fc21f84d308e640cc1e7837b1b5219742c6905088e7136426a896c88d71fb47ae91a688830e547d68576828f132c0a38473088e20840a08846879b110435541479276169441d400b8126147429f843f0572132c005888112c21aac46c400b841a0ae4049851d0a7e10fc26584d30016197436f8517028e21e442f8531015a0f343db84d50f4a0ed20a3c4cb0a66040c0a3400b841a0ae4049851d0a7e10fc26584d31f82002c259846b1109134e38c886e8967134c33a8859222a12ca32ec43f094f22240a08968842b0cbc0a0414986fa0dec0028e52828302ac0a44093899a050415c84a70dca3f04049865f0686083410a883b104e272422384b381161c6a049c4b3094e1b9415c8093041a13cc051821489970cb4197885e842b146410684730e42231c4748215065a1b8a259c1410126133442687071041129e25381410966213c37f88528967083425384b308e62532259c20d0dfe11cc4a444a78282024c26684ed094e25b432e884c894f13b40a084cd0e0e12ca20ac415094d12ce334882088e7111c23941418282024c26584cd041a13cc259870f013a1b0c2bbc60f0de9132e15c81410126133410684f31eb212141978707128a23644878447096b0ed405481011a2e1e82242c2b9041a21bc42f8447043a0cb41848485068e0aac4334485841a1e143d3886f076b0d5c1ac83b48283050404984cd09da25e43838884828304ac04984cd02821bfc25984798e1e3f54209c48508f2104c0d744b392fa1c1c44441418d42024c10684f28127138427384cd041a0ae4049867d028211cc32e82dd888e25020a0c20d107620b437f8447043a0b7438d8fc10116209a049c2b90f1e138427384cd07ea08341ab83590e8a024c4a489811226236c223830906560aac10e83b50dee0d1a049c4cd09ce13841fa8745012605043c78343041a0d5c1ac82c504b2111c1da87ab0e5e434c06c8243234e14f416982eb204612dc37c42598dfe25320a0c4e10e8a148c095878f09ce08341ab83591eba05047a8850d1e4e12d42598f6f207640e435182588283148c09582b906ae0d6437a84b7096640e4286835706b2104c05c90371de21b9c44480a911bd024e1fa84e10e8a148c09584e7041a19cc18f80930282132c03d8f510dea42842a883f289971e3c1ab83590a1a3c9c25a863909663dbc81d866f0b0240d43538259910a04044894141841a138427383f50e8a19cc18f80930a4604ac0a0853d04b21bd469790a084b319cc12c911d0f1e0fd430585770eea12dc2658f268eeb0d5c1ac90311d060ff481b44cb8a0e0fcc00790ad217e132a2bbc60b0b0e453430d857703ed1d16291812b0e1e3f542c385eb03621bd4307806f009e18e420983f30f3206ba33ec67d109d1c86106894d1f8222aa38dc35706b2033c1da87a50e4111ae4b286ab11b51006200801f803e11aa38cc8c70d5624ea383c533095243cc8c046f78f521e1a378c56b000e0dfa371c307056e1ccc3f146ab81620522309c34103150b76429865d12ed0836228820d0c260b742df88888d1f0d0c0ed45a5888611ca16ec4cd09d6169416e467d8cba25c22d2c5a5041a19a643e865d86ae0d74256c51501ba15b469242dd8c26139427884cd0b4a08341ae8359110a20844408889058a) (ReplayFast.packedGroup 6 0xfc424186ff00ce2a5c58183cd058234a43a0406781b20d0c0a780b906b6112c7ac83b5088201cc08785d7068e019c16082b701c62b1a1dac7830e561dfc39e844b1eb2134c52f8a91143a20f453c42e585ca0e020edc1db02b5002e005870c83b70d0c0ed83b485cf02a429a82e6876b100421083b50dfe30b2210c6ff17210ed637f8a971866110c29a83b488030c241ad840117022a0c10e8f5917b6134c1558c4888030c2405c840113a2290c29184711eb20e340878b61020201cc6a944019eb208741ad840109a61d0c39e87230efe0d1c15588ef17b9100610e8a8b14be0aac1e2c34718d223ba1c6c45109090d6e197832d1485056e23084a70572056a17bc38d0219056e17b84a9078a100422790f9237e183c30584ef06b6140c398873d09a61a5c090806d0ba20ddc8a3917323de42a40ad4401889e17f411586330ba218bc22591bf0b2a182c090867b07a6451c040827f0e621cd439e871509a6143a1e2c4a905ee1004265844f0a3e43e48df85950882183c30580b906b613cc1e2852f0e621cf426986971c66048403683790c66108421490570a0e128c24a452f84fe0204293c0731a050f1623882110c3e0d4c0398d31169e2cdc55582c70789132e22785fd045618cc18b91bf0b2a34cc05c867b1a160744040827f0e621cd439e87150a1e11c426583cc8a1f02e45218a97151602b426544018a1e0d6c7ac82dd080231bc269450f862e08ac69991bf0d9616521adca43151628c41ad80ad1a61140e4218603169910065a38b4d164614d424543cd97221fec61942f789520bdc15c83cd17022a0c200827f0e621cf43fd8c248803146c0438b41045602048ca831701520cec87c91bf1a66183c61287fb0e7e1d0c39287610fc62ecc16483cf17b6067c0f48af2879b346439b872301120c4c28d90f90c0e0f3423884010a6a1682200cb8915f2086c09c43cd9486143c10d8a1c85ef12a415c82f717022a0c19d91bf1eb2309433d8bdb0a6a1fec190873f17661c941e6840085ef346404487310e6e1cf43b7872305ed13fe2788ea684f30c5c13c42f7a1f246fc7ac860b01f20bdc269c4710a0614d45c48bdd066a22d217bca4309a60bdc54544d3a37e19ec7ac8a3109a613fa287ca4301962a2a281cca922022d8227fca4314be28745278331054a08c47dc44d39eb2175c2e7833b1c6a0b3c3318c9504221b7487284ed09e22de45ea8aeb1a3633d225ac53501561682254c2b90952265c4ff89d10ff61d0438a80b90156113c87c91bf0b2a181c33d84b5140e132c4e082171665132e2668317045617f46998633053e455c2dd8cf70d7d12d68df899701563d64225826513c627c4257c101088a3aca254c9fb132e43e415c860713a211c473289fe894f11840a7448b8666040406e91a28897147c225848589e214fa230c14d08c111c605480ab1711118615c8461089e29b405c8bfb090a2dbc3fd873f101e1f0c227859509de13342788c01180e144c3228471165a0c4410b86eb1666178c3038c7688e317f404b8c71228e03641b38470890b2dbc0548bed088a01cc6b0446185722fd45368b6f17f614d42218e4115c510561ef85b51769101e1988e9e880733540f64401908634645a043cf98b6228a1e6c22b1c690eee1119112876b3904581435d843631ea1adca31042e290a1acc6271fa90d5e34586f48643436c88042e58012116a16ec4ed0b2909e611590c284d316341bd42598ba218ca120c665126d085611882a7205d08363058502835f110c74c4175856e0cbc0ba4147834e06947c540299faa1c3c2f580290c1e1a620a0c60f0ac5049e134827881cb149c120401f864e14bc44b81af00820eec1c185891069002e00580e510d6007c00580e5125a14cc106891b09aa12a43e9874708c20cd415c88c481cb05348df867b0042007c10680e5110221bc2ae888909aa049c28d86df028214c443c414186ba0d6420a40e5a37e19ec010801f041a0d74072897d028e157c87b40e5803e1b7c072884d0a36143c094835d06b613fc3a3873b220232a43f1906f121e236447b88b9044e38ca072d1bf0cf614cc36f812906ba0d641ad8103095e1f343e987790e8e146c32a87f2803f050410a84e1099a096400f83cf01ca25541da87a30f860c8417240e5879e007c0a0821509c2133407283b50f461eb42f0835706b6022428c840281cb007c0a0821509ce133416e80e50f8e05341908853079a213a072c3cf003e085426680e4879f007c12c8141042a1384266820d126a250416e848512990b762888141042a13341ab835d06b61c4412885e30c86100200fc20d042a138412c82dd02820f3c00f844712b605347e08841115e0c847de84aa803f09640a08215099a08341ab835d06b624d44a687210a221c44128808b0bc6190c00f8406879f083410a84e104b20b740a084cd079e1216308814d10750f3e106821509c2096416e8141099a111c30882e5829a210216ec2dd12a9096610a84e1041a09644a082e5088a2572172c21509c209640a0919f029a21f442581290cb60b944ae4259842a133412c86110282085427383cf233e26021e7c25906421f243978215099a0f3c06e8ecb113d0f3e8cf81408643145410a84cd0bb9096612c8141042a139c266820d109e20ec19083b50f461f0c1e6802110a50f361ab835d0b2d)) (q (ReplayFast.packedGroup 6 0xac40f581e503d11d761978e588e8b1a6c34b806d05dd052e19a814a8e5f08c40bb888302123f5a177c42921ae0de41774471a3221cbc2388dfe8e5f0eb41d98de88e4337fc6fe83ab1be11bb6020837e81a7034c891464f8b4e17522ffc5af003114ae00280ee81f314ac2fc86ed0c9e32f417585ff041a03e469580188b6316c485f471b85da3aea32dc30f0cb51c66214804d0df104de28a82330e0a097406c8643026d1c5600880051f511c363b1914289f71dfc27d91208e1715442ea41bf88a606fa384c5cf015d195e29a86568923147424847078b9e17dc3194485a1b2121232bc60718a90486090915080df195c037470387da02b422185310e110d5e3078356805300a43a246f78b4243e2046c08d1cae1b82379ce9722b116c62d8917704110a762bd829c8dc7041c0818a588d871b0c4ec80df13f11b0e06d80dd1761121e24387308c27021c59045d9860a0cb441744878f7233921b2c48706ca184c2ec46bf862e33b20c5c23103151aae5e383871785084e083810314a906d610981b48d33448c130467f8c96438a203c107080d19f6164870488670b6c1f2418b8662062a0dcc1b908650f3e2d783ce83170abc0c54675820e19c615781228cdf022c4da466b81b23f2a1b1c3630576452a334ca1f02be28ca333c1010666178232ec1010566313a32dc6e1011a3c0a32ac08b225119462fb8c4a8bbf177c1f946138b663282308c2bf1c2d17ce044808b1365177e2ef82fe8a6f010429b4385870a3562142c2850ef9128e18584a28a5f0b1c29742938ae60a4a23ac33708e917c63608e6a8bcf089c7d241e38542078a193c5711049055e19381568bc3036c8d141a7834a069c1f945dd8d0e198c00c45c7806a00cc2198cee8b8b1e3c2eb42858226485c14284c8870700dc1c145a5898219fc0e745a18c1607da2cbc60b003115de02b90de895312a45c580ab148907de19d81f68abf02f402385e30b8915763248a948a8702b450c445788ae09f2297c2b3057e2afa287c4550a5e143c0354537a14a3c7c379452f806e00cc247450f80aa01647dd446588ca3e747f8818f2021138e05484e28827104c80945039da2130a271c0ab1719134e74691ea81eb02b454440b7816e423c07a44cb83a6162c0e6423b84760b9a254c0ad01522a32253cb59171e03844e944a38462036c8664471876237920e3c45509c6071a237c17715b911865e48bc506d22f0a210c461084229a2230c0ab015a28e204ac31d0129116628088708897198c2e786dc80870dec2c6804288471154261806322e910860548b6a883716440e844139e6611a480441d58b223f240ea440587ce0f842c183828803016c85643f1815202ac5c3435b88020d6c1f88bca81e303c4549440186b61002201cb8d0156291a200c2c5056e2e721f8c2bf172d0f361e68ba11816192c60143cd980a2e8c3228b9e876b0acc566435b85661012173c6010be2006213ac423083610920dfc64508dd005e00b84591f1502460478090831705dc13a40f18c96191452840e3829a007a028c011000a03d200fc0670872007a027ce951d0a11a471e401f829e019c7e082b9037e03f405c83270ace03c40c58fd50bd61c3c095801f01c60b4c76b861b0c4e1bd42df81570826429a00fc067057203f405c83270ace3f542f5870f0cd6013c00f860f0dea16d42d48067021e3f0415c81bf05ce08b4318402f805e0142173c4510c4e3aac76c8edf1db60e948c540f18316019c7e080f1044a0b9a078c0f100cd062e03383271f822fd4596808b17f629b41da80ab0a6a110c3ae8329031509c615b80db0bcd03c63878643064e184c32f906b06b603f47ac83cd04e20c0c1a3877f0f021cf43b484d31522297c06f80f084e30f345ab8a4f04e22e6a1e6c2ab056e2e6a138c32d04e10ed61da8ae28123024400943bb8576048a1dac22504422cb2173caab04462b8a0dfc3bb037d076e42d80f8837f2c5410e8b2c82b706fc323815a837f2ee43228bbe82b7192c61c40fd88e203f2065c1b9037e0bfa033c06702b60ae4065844f00ce2e4c54c80a903b60cb41a18595029e30d43fd87430e7a1c8c3bf8cdd184213c461e82c5068e153416f8b51166217f404b8607228e0f4c31541db80ce30245c98a990152032c1fa90f90c0e1c0c61a80b910322ccc3f88b510a8617f41158ee08197019c0658c0903b6089458241db80ce032c6048c2f15320cbc0ed8b93235e30d430380ab0a6a397a0edc0671532032c6048c2f01520cbc0ed833f17ce0aac138c101024f049c0a1867b0e861cf437a87610efe181c20141db81521bec3038e651869049e19782ab0202050c3a187410e7a1d843b9877f024d032e03380cb02b7056c10d8b048197019c6178a9901962e4c19c814d03b62822065c33b029a032c50441db8196056e15c8b92819702240ad80cb1869056e054871d0e3e396c39282df07c9038e16282b7177d019e15c815b03b6019c2278271171202e40714271843a0c2437f82e7152e2d3c61980a903422ccc1388607032e2f92173c21d065a112c7ac83b5068e0aac5ee8a5f05ce2f521dac7850e461dfc39e844b1eb2134c5458cdf14f1019e0ed815b089e02e40338b8901c7108452180ab08963d645bc810f095e2d82033c21d0bfa113c28f8309068616540a784cd012e31c4212842901b2) (ReplayFast.packedGroup 6 0x49c4c742ad8dfe27ca094c0ab13d903e607c8bc3025200845ec412981f22f0c094814d13bd09c61f6878082530c4c1388bcf07ca1cc439e812914ae1fec5e8427181f22f0c52b90f90c0e09c458f82b916ba1654227822b0bfa2f4405c86330ff6455c39f86851a0509c628d877b02530ae45ae40f981f22f6409486ff17ad04a60948bcf14ae2f4415c8b5d0a6a110c7208ace825303e45ec86df14ae04a415c8595089e0b745ae80b917a2139c0a58bd30ff602a429a8bd5021e462c28984530e7e3acc2158eb081f3295c197827117ae197c5cc830301f20d5c5e88bcf013a333c4ef42718a420d0c6338b1f060a088c13889df100e00a452b875d17a909c62908c67163e0ae45ae81a104461f943508271179e1ab432d9047055909c62908c67163e021c11182b90fca17a41388b988cfb0dfc3e8837c8cf304c41658c8d175d15f6034807300b20f7a245c7650b1a013423d83ef06fd0f36908819522d10606119833703010ad62fb816b0cda3e9a0ecc3150cf9056e2be824081e303c4245815b03b2192c0a68a0b0616348c398873d0eea0ae45ca41d982b61ba40a68a0282b70f3424582b5187619e40ad81d905722e3a15ac48b0c960f3419787210e7a1dfc15a8b068e4325cc61b41d9843a07643c78be28dd3122c61d851b0fc61cc439e82b9171e30c43fd80f08cf3122c61d830d05722e3c3908679029a1ba2390c2b9171e30ec28d848b1c761572374c3cd0aba0adc2c9448b8dd2122c1e646e997820ae43908b5901e22eec0938b9d0f1e4544418815a89172edc5e086e9177605344ed8d230aba1cc429a873d091642340ad878f17391c8619682b916b101fe03f82fe814b0ccc0948777033e029227ec72109fa1eec6f946138c261fdc58347f98206041c52d47b78f6e1b8c5ed47f78dca184c57f864b15911fc60d587d7010e27aa259c7d909651f765bd84db16ed1f6e7388e37022e390a3ecc48d008241d209dc807027508f62708399047a3eea3ebc08901160422237c46f16d1156e196855a8fa7043c8c587a48f9b13c41f346018c020dda3e4cd651aae063c6aa47bb89fa0ea470346ef832e175a1bbc377228d13f639083b3074e37d218ec3c921fd07a637781e882d3098c11982d681a7120c069401589fa344c40e801481db0c740b480ec8f730b0416382af17950fe680f902b07f239fa3dbc6e302022a0a3d9c7b305820abc5e247b395ba0aac56846ef858a0b041558ad88ab70cbc50743d98b1a0f6227ecd131bd20e846fa414b8e9e3d6c37a40b181623ec40a5414785fa051a145c28b1fc50c1e2a7855a821711540859161215a005c247855106fd09c6183827089f719ec8df44af8a421bba20dc66520e9087e6d4841a83c7037459f41db81b6076c6464109821226120ecc101043e13ec0f14109829e07643d9810903b307644a389c283b3076428e84e109de26e428789bd0572137405580b91ac5076615c81d882133d644da8985138214cc8808741212e1d0c38b8109057226f44d980ab024e26dc25791bf09de19ec27e89b88f6726144e08103137a42343a0872b1386135c409899c895f27043d989be83b326cc4df90f90f66181c4de89c10a6a1fec0ec874313761c5c71f41d9930a02a40ec859509ca26e422791bf0f1e12ec4de80b9095e26d23d9d1bf0cf60ae44d98985066a07223d6c14d1d351eae0a689cc8be717cc04389cc8e1b0cd4054870d11a11ea629e87a59b1a365408d8d6c8abb157407847a3889e18ca3d0cebf06a63af23cdc5830b1218ca3ccc3d7006e0e023bdc0a9066a41bc64d844c84d70c3c135412785560404197821d0152049a1c9cbb507260f7a3a3c06300aa0f8a2a5c54b13d611144fb454b888e110c4f644c7898a152c263465d89b61972399c519011204e210cc30904320b04840472f860e1ccc69245b98b72267404589a88b73021c2dc417f85d605fa337c6ff14f915762ae8a4d0c8a294a2aec6470ab9105e20b8f5c8c93334c2ec46159bb2030c6ad46138c262c043238ac48c2719143248aca81e303c454d44cf8d5e4182174c129061a1b7c11882e918b106fe26781be8b2708741968c4911a1100e20189868aaf0cbc3bd423b8346089c18b8083232a08ea201c0ad13250a8620180ad01522a3a10fc2a1043d076e39a872b0aad03d607a8a4082ab18540aa81db0db1073e05580a9171506963dd87472119026e0e781d10b26069401e841701350d76056835c8633184c33742b586060ad41128346843f0c0c7ef408d843e0c640af82e301190a8e4d8899b05462792176c2ed23050a8e15183350e5d1e4e4c2815f13051e2e4e289dd02be26c23c3c60f0c610236187808c837f144c0df47818a6a3152014cc7500511df628a8d1e83d717d40f5467f8a2619fa00bc12d002d0a76015829c8cdf19bc4f0477b865a291a3bcca5302be28823bac7fb186d19567b3900f093e402a285c50b1e45093632a824d14551da623b827c8e0b120438246138112184a3b1c30f1e064622382c36d09060982379d1590de61f6c40046d59c1a36542528df28d0f2c2c6e645dd8d9a0982243d1451911113610b9142876b18bc31885cb00d90506343868d0282158c30585dd0032173c36a42b1810e28d20c0c181123909662438d2281db03b438241eb889a09620f4c3b515c907963b7875f0436))) (q (q (ReplayFast.packedGroup 6 0x196411b863d04c6097c24a8d0b06a6130409d836c82f304dc0db812902f229f46328a4b191a03643018a7703ca02c48df90f90b5e0cec18a827f06260f940438a73145207bc11982c90d2e0e443ea8a1500e60b1c62641efa37e07bc0f2918d03e3113c19241efa37e0c5432c823704c6097c68583530275079628e8665059e09042768ec500e61f4a0bcc137036e04a40bc8a4b014629dc06e84ab1452103c09a8a7282f304dc0db812906161f8c06d8519026629cc2078087145104de0108137016207bc39891bf0cf605e452582b914ea28ec05c8a1500e602b416381e51ab60b2407c41798e621cf4124851b02f207c2124c78f01f2440429a851b03e30ae45ba41798e621cf4846806681d34474074413783de1cc439e82cb055a292c398873d05960ab439a87c50e5606dc0948a7d0626092413c84cd09da0e6c1678a150686285453b8453036e04a406e831500e60b8c08f8233126e04dc07d871502f224740f88180873729dc22982cf062a06dc0948a15068601cc1718337046624dc09b817901950d0e719867501f109e639a87c504920b3c18a844b00e62854171823304f23222171c499230e1a12124c1b70252190c33282488597251c03342ad91060a9e7ac80f884931df453b4219836e04a461084d70c22040c53e41ef83de1e3c10c86e500ce07bc12481b70252036c39a872b057e135c09242499eb202c210cc0210e621cf410aca7d057230643fd8b7c83df1cc43b780f903de027410c41ef83de03e411881b702520c2c11f87350ed602c41538215055a0b2c1248c1c855b02c40f780f9047e1cd43b5872b0e621dbc0db81290a3a0ab406d84a30aea190c1288c2120ea1f6425980ef0aa2005a156d19f089e0c9453e8789184107be07c87350ed606dc09481ef0162191c25141ef83de03e439a876b0e621cf417182ad09da16546068c9714e50b8e07c81b70252192c25142ad981e083c53b8883183507be0db812901f21cd43b584a30dce07ba10cd1bf0572251c33d80670816101c51d41ef8e6e1ec4398876f237e19ec20581b7025229d404490b0836f05340db81ef0df606dc53282b9036e2fac055860704320ab42968b67066a146c3a18761089a2c9c191809718e2113c303853f0bfa10a424180411fa2075409d819f07350ab60db814d17d20ae45b38beb08860fb40f786fb0cae299210cc1b703de167a0dbc2b9055a02c40db920305c631d410c42e3855a02c437f8343055a480c0db80b118ea0b1453e842b0776007a0dbc2ad01621a3c09482e3058a29cc33782b9147608747e08fd51452178c18281a1011606dc2ec42e3855a02c41a1868f02520b1415c832f05c6007c37f91810e7a1dfc2a6849b077746043a18761065e087405481270b2603e416f8ce1032d0b8e05882b9005210ac10c42ada4060ae4171809d055a2df2171cf5901f20274156812714f90ab62918f5906860ab429f83bb0282462a10cc6ff16f905d635682e30cb504ee2fe87a281d303a435886a3099d03a607490690d52417a074c6a70d6e4192058c0b1025203a4608813b14f502c60748a7b029a02c45f7413b81622fbc87c80210c0e308c18984b5182d03a653d8c170a4e2fbc659873d0efe03a461182b916f6086457640e994f6305c2938bef19661cf43bf832f081e2ce40ba854d175a03a409d45278042305c53d8527192e423407c878f00cd149e53d814d0252008461191bf0cf61a345d6833b0e7e1c94421827f1672020429385e7044e2aa40414527829a04a40108c230e7e1c9413f808110862ce405c844f0456149a28dc0a9066a23440a180670202146a346cc650e621cf43b7840b01f21e3c60f908d182d0b2e0a682ca8d0b03e408782af1b19092612482508a03140429f42a393aa0a8c4ee409d8042053c1ab809c852b040c0808ad681ab0abc5cb406382260a6414a806301aa04322dec0a901562dd22b1ce291c3e127c716454b86be442a28bcf0d1e22030c74e43038fe216f2058c30318220d0c15c8b7b032e1e3c303801f182e14cc08183ed088602c2181c30305722dea24dcb0d1f822df21ddc35705723d6407c83430a46027429f8141077629f40938b7c87773d6408783ba82831a342b181410c3a0b4436d43bb8612165415c8f5901f20aac19580e308820eec539859316e50eee18486df0172145c1dd8a3b14ea08741f68531015a0d1c75a8eb11902126c3bf43bb86860eea156c2b909ce038c7ac918b099a0c2407c82ab06860ab41ddcab50eb90ab618480f905560cac51d821d068e1e0c3958671142904a609489f50042053a094c68513ae152c4f882ad13ce46fc33d898f0a66040c09483210fe603e43a08f590e5627cc26b83bb134d1a1615689e70a9627c43748e3301f2041c19d8e3513e6263c3428fdd11051ba6108854b13e20ab44f391bf0cf6263c299810302521fcc3a0872b212e33944f7868513e63d6420c80f9087e349a342c54b13e2135c40989a68bd316448c7454b8bd227ac2a584e713e613844f78645131e0ab44f390f9237e1e3c15c85a10b5e12ec07c89cb017217d408082b301523ab475c835322c61e8a2f4c98f055a279c87c86070572272c4f683ed08861e022a5c2ad13ce43e4303898f057216544e589eb0a9609c44f6451b8f1e03e2215c78f0607049c07c42ad855a0ae44e58f5901f2) (ReplayFast.packedGroup 6 0x92470442c3859e1afa154c073002907ae30687ae82eb0904394408d82ea2a0454481eb14d60ae4520832d14360aa40468a95061208941e2417583d629ac50d82c1011a2a5418482250572165452084cd065a0d1c3c1872b0dfe2a4c7ac814114ba19d4548408d83d6023421c8a80811b286c0f58a6b013a2a4c1618fc1145e1484112835d132a05d404685e3213629321aecfc1145e022c50d81eb14d6027454982c31faa178c32482b9148107ae1ae81eb145e286c0a682b9132a03d483f435d80422a520f5ca1b1f8208ac54a814d132a0c4c87c91bf0d7e0ae43059217151202e407a8a4106ba086c52e8d590e66048403981eb15010aa615482c314ba3d64549431186260c440844349860a1d72125c24b06910f3e89a853e879b04cc1b48efa8773473c1dc8490877718dc2ff43b98b5e01321dbc3cf0df50ece15c8b8c87630224055844301921c7438f873d0e4a10cc4b943af9d163a4424f8e46875b39c4721849f1cdd097e12f8fba87572db410d8ae0873f0e7c2e143a9873e48521d3c39f0a81004e1db8012874b0ee400943a38762004a1d0c44700250e6e2228012872313740094387875e004a1b4c4d500250d861d5801286870ea40094339874e004a190c3a500250c2e1d1801286070e8400942ef8766004a09ad0bd02690b262ce83cc83030b240c042e9842e1c32173c33305d100be1d4802e843f3d7410f42e38282110216dd1af0ddd0b2e2c18798805f063c01741e383c60422156c2c1054f0adc1558abe851b43fc8cc81b084f7160c3764279802214aa132c01f21d6019a12fc51d10ba115483a85b5091e42fc002848a84bb007c010806684af3b741468eaa8283139c12b85230a7e3d644a3814084af251c0a74249875a004a0adc15b1bb1091e8ba84550a05090626c8012847b007c7fe80668477177c286422f9ab635540c68d56844f089c2a18a0e844f02a40558ab8844310f400942198be61f5c5874215862a121c2c085d50c4a1c4418341b9863e053a0bcc1790371081630a8dc483f7030c6a941f183f6046c0f841fb9af6031469b417982f21e920f8d1411bf907be00a8f5f0c6102c66ec80b11ab507a66b98d7b018635420abc1e91faa17ac2e6861702ae1bd20f4c4790e1e1b3401484f283cb0794552822315b9079611082251651075675081171d59073601b81548397429c85f41bd89ae0b1409141b98f4a376c08b8d74836f37f46bd81171b2502960528012836311c41f4801282f3045408c8d7c82ef0ff41ff415b9bfa04646c94155a14a0f641bf4137898216442048524826b4814904820482670e1c009412f9cea39e46a0842d074231b4224812f0f7e1ef473e9099221e1e7c66b8e4d0eb2398a097c44918fa1efc00081ca825b085c6394129842e34c207cc0db01ba2c6a076c67306c2184c79c406d88ae01b2065c7b903d102c60608d40814b37648368dd48143030c0628e24812b0db48c7408387ce13f4009407d8f360e0203cc3f91cea0fdc73c401587c60054009405d8de6004a023c369002500fe3a291508027004c0db814e807711dc22c40138042004c0bc8137036e04a401d80b1007e0c2c63287e320ee036c15f84f90a3230740998c13010209ac59d831700ba2df419c82270346020c02381cd02ba06f411782470ece1db4052872d01f2086411d90bd0479017609b81b7025200fc63287e30a32304c83b8c1d007602c415f80db02f20cd488881f1184100fe00981b7025204dc33c803b016200fc26684e117562e9c0bc8103002642343a0872b10262b0a01fc013036e04a409b8baf1a3216545d2403b802604dc0db8129007619e45d7851d09da14fc00981b7025204dc68c844f174900ee15381b7025204dc3f184f502f213ec1904013804205e4009803f059e06dc0948137007609fc0408c8d01b20c5430191bf06763d644a390fd0d16346442182651c6a462c6078b3503720b9c039809503aa1ea4214403f836e04a409b803b191a036418a803f01f208cc1648c9d237d00fe05881b7025204dc01d860302020acc8df867b007e44043a0872b0ee609ec574867102ee0ae43ee403f8a6a305201dc137036e04a460e8d2301ba12ac16d8b3b007603e48df867b039230844a380b10cba14d460c403b845638ca009c31500fa08cc16480a31c66004c02e8c130076199427686d90dba00fc12e86910d12095c829862905dd00ee009807d014638cc09b81b7025200ec03c81d8807702c403e80a3002638cc09b81b7025200ec050807981b209ac1158b3a807700ec0e08099025e01e423a40a180fa24dc32c8315059208cc1c8801302f2028c719805d0142304a02ec2c9026e06dc09486e1026a022459d80d903720764120847515de070405882c718d9004e03e8e33059208cc19b851d062a04dc0db8129191a09fc0ad80d9010202c449b81d9072219640aa8303098203b40658073025e14240968013091e01747284155836e04a409b827f010205e4050d1bf21f20284057869b0c3e07ec177853d0b7a1aea03ec1b7025204dc03e80d9191a03e40bc80a3067643e410a87430e8204d4391872b182607c4610857501620b3c27684191c6a055421f821109c6033203ec0f90a3a46fc87c81e5016207bc83a832509c21154287866d091e06c403e85db0566011c1a98c4c83df46fc28e8315231a)) (q (ReplayFast.packedGroup 6 0x141408e80a705fe18fc00c815d011a04a44cd82b10a2a0c3c09c415d889e0c94277837900e6110400a41299a6226244c189871e9a33ac4c582af1955029e35c80a70849047651a8a25021233f40408719084a10a4285836d0e0a08d434c40e186da46ec0b1909e810f0d4c11480b9010e00d48cf812900ce14cc070811d02ba08ac114816d031a057c0c58b16831b2af45568839029a26ba0b6c229045600d404380e102da467c0948067023a057411f844f0c8e06340c781a115720afc0ca41a190720534323823f057e26ac0cacee71dde135c1cd867309d63ba20c7c53303162a720c6c11d0c8e08a41158035010e03840b6919f0252019c0ae823f089e057c15e8ee71dde19cc0c68b1109de0e6a094c0e1010e04740ae823f006a113c28f919f045608a4192853f0ce6139405c80730252191c6b4816d8152089c055815f162104a601a844f0a3e14fc27280730452467c0ae80b9047e0c94339808701e2073c6b440e1810e057401a822b089e08fc0b7919f0452038409483250ce603c405c81cf1d9d04a60708035089e08ac11f816f00e205740a68113000604a41e283d921f1038601a822b045205b408e8647006a113c115823f02de05748cf83250ce60afc7d94087823a0c340ae80350456113c11f816f233e08a40a6835301c2021c32382bf031e3ecc1928672810f29145198999010e287a0c7c229045600d48cf815d023a05341a980e102db113c11f816f057e02e40018da0825303046aa40e18172113c33486470f2608fc0948067064a19cc04680f301c23ce475282bd044d04a60b68a0f141a089c094416d89ae076a08ec0350456113c11f816f233e08a4108811d144228d415d877901720a843d0411d847e05340ae80350456113c0b7851f233e08a405c82a1023a019c192853f0ce603cc27280731aaa35a41228d50823b040c3f9873f0e821c94395811d141626c426b881282bb0534114822b006a467c227815d02da08fc0b78195031e3d645b24195847e266c5108a350562298c06d815f05760b3478d84671c99063e114822b006a467c227815d041e019c11f816f0422040c46880a90e7e1d04392872b023a04244d8878b031e0aec40587a0823b036c1358aaf057604720b6c035041e113c0ae919f045608fc0b7822904ce043c033816d047e0534151416d854a041c06d816d0a660ccc794416d9442063c51a415d832a05740b681a1006a083c7ac810f233e019c0da833104621ce408380350456113c11f816f031e05344c141b5861a28440af814d010e262a0cac15d02da068401a820f089e3d64087919f00ce08ac11f816f015220e41738103031e05344d1416d806a083c7ac810f02ba05b401a919f00ce14cc115844f047e05bc1148103031e2ac4333814d133d063e0af82bb06a63d520b6c035041e113c7ac810f02ba467c033822b047e05bc1148a0f146e057c0838d870766000a0aecf59006a467c1078067045608a40ae8b09144614cc0b6415d806a467c1078067045606340ae416d8cce05b20c6c53303170cd408185e102db0534084415d941a289c083818b0ee21f0c33f82dd145d044e11480b8810f021c0da875b108504363228790806b08ac0f1814d013e08a40ae8035021a0ecc08987d7044e063c71086bd1f0218aa089d1cd021b06340ae822b03c605343eb809f1a76351c1b683a11a860fdc1a98d4d1a8218947f481f5036200240028d3709ca043408a8d38806b08ac0f1814d0fae027c1b7836d006a350c11483531a82044c31484510a7a352c1d18d488227350c6a383f71a9a18946a58015032a044c69e403584560dbc1b681e3029a1f5c04f822902da1af47c08ec7006a163c0398609243a11443a383530c5615f448e84ff0c0e14e42728079055e0b1c11e8b6314c20ba4592436f82ba08ac0f1814d0fae027c69d83b306de453a1d9c22924590dbe0ae822b03c605343eb809f1a7608ac04f807308a2000c19284e51a360dbc72a415d8456053404f81e30452057405c90f9031f089c3eb86070c3618847188e2b07f60f8c22189ab14321dec553415d8456078c0a687d7013e05741f4818d8c4243e20aec18d07ce057411581e3029a1f5c04f822908a2063c221802121f20ecc4e78b1109de186c0af85e516aa353468283531a3632b20c7cd471d26063c0cd8e671cf248e48df43e980e60e846a3418d8452078c0a6822b013e1f5c1a9818d1a82066c6a583e78c3e43e20c6c7d7245a0f9c712819b031a38bc2bb8e2287cf1f5c05480ad1326084428c8a2d03421d8c2f185e50e222a3a0f1c14d07ce0fa4115821103c62a941ff8a16837f03740df41e387ce0fa4115821107fa09340f1810907ff39a459941e384560fa41f383fd049a14d4720839b0ff61cfc39280870456078c0108b4483c7323427781e287fb0f9c11480b90456027c1f480ad0422031c38e83530e7a38943fd82c713222a1467e809d150d0f9e1f4822b04222cf40a689f7061e021c1f38a7e87d308a43d5822904562c3c1088087004228f45c28d1516fd0f9e05480c702721c7427a8cf287c72adc2218ab887b308ac8b982291f86187c30383d9042212a47cd87c915f62ab455e8b33143d0f6611582290f590f1611480b9045212a41a98e25089e0f14214861b21f10f162548d3500e600dc1ea91c106bb38b408c8e1e859f) (ReplayFast.packedGroup 6 0x1c415c81e080e314f46ed853b00e2198406a8dd507463774360824681ab14ec29e82110abe0dfc02080050216097a038c6dd1d8a09ec24640398302084400c8073089e00e4168913f012e053a01cc44f042204ec8e285a70072175416b82e08073084422791c50276169c0398001041e1c1c00f807101aa021401c40d5841e007c1b48073089e000400c881101aa041c566821b16b503566c686d31b2901c61b48019043a089404280391562041c09187270e7a460488d4039840607aa00cc17b068a032c03982110342139c00f844f000223cc00c80d50276064415785ad0d5636da00cc07302f6113c00080cb034202ec14f82111542077401c8553046e3224178801880730ed438480708033113c01c850707de03842e585cf0d8e190400c40e18a0e113c0f7827d0f4500e628f80e100710776366865300e100e6130803904e906862ca817a83172b342468493003e03ac1b48107134a36540448c43238635220bdc1a1031605ec8d941a183161ecc1a280bb053e01cc8a981a083171ecc1d08345019602ec14f807309da454c0c58ae1008e14f46f2418b8196139c00f80bb053e13b48a9834500e6064415784611b6a46f43558de282f71ecc06580bb0cbe0d140bd829f00e6112c0c5837b0343067409482af15c1067612081a08317112c33284b30dba007c3118369235903560658345159a02ec32f817b00e60844227820f027617f48e28001003e117c1b48107021e36246ca8d9904da1b3436386e71c3502ee0578225054d02be0578acd054a2b02057c2bb01a901c60f786310f3602ba000c0010422340c0f186a1017618c4319807109e2139c1b8818a80e308440618dff1a06058c0388199010606c48de8371040e0e9c88c878c817708440f1809d0002030c05d86d30d9a1b1c1028e03068a05ec3738e010c2e1bd20bdcbcd055e2b9a05dc21103c6173c2e980010186340c58580bb007a0dfc107801f233237c4087849f03f502ee585821103c6027400080c31a0637948d4830b1be20da48de8067040e0c940ee853f032a148c74685b0800300046b28d610422340c05d868703c618cc2788371070e357205dc0011aca13341088d6105de340c0fa81e2800308440008205033a35840f185d307361a0a000cd610422340c00081e30ba61b4c2e585cf16160ce41248d5f1aba00f41bf820f072900066b281fd237a081c2ce819d0422340c0f182d10d4208fc31981631aaa09dc2b987e90fce1d2c05d829302c2000410b817a83fb35946b082110106357c1a184f103c5067610881e3044a358410881fd040a06746b285d3073607fe1578bc683fb35841088d0303fa18c42e986d3161618bc12483711ab907f61128c410422082c1c48d65237a3efc0cc801503fa07fc1258d54841702746b085d30c2e1b3c1cd8cf917fd081e6ab80c31b7107ee0fd8d9283eb174c21a81b10f360f3a0f1c2d7019608120f0c1e1044a086c5b841d99df2127c75941bf9c220e8c6f741b59c0e379c1908df28343011c6f3419b83363bd477d83211e01066e0cd8ef107463bf20cdc30b06c23bda0cac16d008e2da41128ab6831f089c1128420823f37bc1818dfa80f701ec08f418d9bf20c0c701406f80de12ba090c1210c16065a0c5cf5b0029060615c8aa082bb05745fc416f82de0d84185904482df4184190904282db0eac10e82251575057e6fd8e0d061637ba0aec04717e104a656a82251791047e20683f28227372c1248dc681a730b40448a06814f14042624095801a09cc24b4087827a3f92031c005070100d61b486d4805f421c1054003845608a401a919f0a3e113c053814d000602a4055802f09c62c444e788430a7e13bc39a84e509e20fc43e28067037e12a2017c0030452089c1a6835306a2029c00180ab015205340438035089e147c8cf822b045214fc26684e31622273c5aa88430e6a1cac0698b5f00c608cc017850b012a04a484f40d3820219c2001c003006a113c28f853f09ca01cc11490f9237e02e430f84b71ac235941a18d5e80c700d4227851f0a7e1394039835306a20c94107814d233e08ac11482330e2a0c1c2f48215030245e400a402f829a08ac114818122e608a418a8337006a08ac119844f0a3e142c21285ed0bea0482001c035233e019c05382110fe61d0c39180d3045200d4053919f00ce040c031810f089e08ac2ca81131d66354c23f807300062c641e483d507ba3aa47588eaf005e3ada031c035233e019c05387f30e861c8c108806301a70204063406380c600d48cf8067014e1fcc3a0872b0e7e1c94081814d010e113c115822906a6165405c84cd1d5a047c6a980d908fe01cc00181d907ba05740cd8eb680c70cdc01a919f00ce029c3f9873f0e4a0534043844f0a3e08ac114835f02520d441a9880b2382081c0af842501a61894041839d00c5057e35c8475051605bc117815c81a700d42278353029a021c28f919f04560384212909f0c4a034c68081d902bb268454f8843159504a61af917305ed047608381290ff1029e08e8035089e147c8cf822b04520a84113814d0676165487c91bf08060c441a884cd0c3e186c307860b0a0a029c17f863f003205740468729055e0b1c2548f5914b604a60568a36823b05340438035089e147c8cf822b0452084405c833b0b2a43e48df835106a6187c30d860f0c16)))) (q (q (q (ReplayFast.packedGroup 6 0x4b4228843f020602243f987430e821c8c39580c900621f5c14f86be8113040c096802121f2114405484e3139e3464044873500921cac35f829f0061063675a854b1ac504b628e90f90c0e000c01080b9089e11440c689f716fe30a419a80a9025a2cf435f853d053e064412e88d102061d0439580308323157c0a090cf0a1e309c7a88391188d063622780030abe147487c860b0c3a181c19d91bf0172114421f80ab031a063c0a0878f08aa07dc2708017219e2e0c1dc86bb07e604441a780790cda18ea0c7c0ab21f2181c228825d034a08820c6c0ab0a3a1fec3c0874307d61c5c867822104b9062e29a81011a1244020c3cdfd06b237320c0c51d09d6120c23b8481225505ee03c823a815f0ab4057412f825e38020bcc409008211f441441778b72086418c8fbf1a0d05b628f923282d30e44254416185421bfc210415ba3fa47ac8d340958b4602520accde51be20c2c6fe413da3963eb209ac107006104be6fb83031bd504a6376847d00bf153c02f800f217d044e0b482d882231154259848d0a9e017c00790bf098a130c34e90ac821735fc1a18d78821337646ea83871bb903e637f8a1e81db040c299830f04b212ac33d87310df21cf430240e9858a0d22070c6d30bb902ee7d68f5b1f0a1d5a050c3871c01026e7078df706c2382203fce091bd60e8c707407980fe143203bcdf71c120c2c6f54071831a37b2034c3f902ee01e202fc55106f20fca02dc3b70df1014e50280db008b2ef406e89dc808703e408440398006053a01ac1131b9900ce38980e9217d00c61b48122805f40a480d8321204500b618b90c2805710b42178eec803303cc076400180321144000401b83b23bfa000c0190422060400d8341034600b40008135005e0b5c015402f8ba61f32015c02d0056032c6ec4001805a000400c821109ca050416b80cb227e00ac1e1815a805b006c0c081a304220d04017401b803213bc016922d031e121416b80cb00363b9a016c0b90001006e06582d7003600ae21f8001005a00ac00c803309d601dc897805b006100ce27583751e4a0f82018d1c302f100ae015802d842210fc89f8019019600b40198180805700ac0a78097030100b600c84f10195006e01583f5018a10fc00c821100620f741ea83c9005a39f473a8e770142166c097880300a6182474080231c9a48b4100801b064d00c606180350f8200c47744035818a00c473d40338ba61a4c27f86db0e0e0a3c1dd402b8186031400c8211005602ec06584f1006606042e38069100601541ae8e8d006a3ad408d813d1d3900d608c8115027a3a8a019c02b0032032c27880c5087e000401981f11a9204642008d38805710fc108802b099a00c4000913f006745b403840318186031401880a1100600cc71c811719fe3912018c7c123de015404381d48057030c0628019005600c477487c11cf500c606283dd07aa0f2401680a11cea39dc73e880300a618242b880230066393471c82910fd242643a583a901be0a4a016c3c907aa0f7406187c1006247bc7718ee51dd6487402280870b3615c476a8ea1032600b414d839e805710fc00c8211000244fc6ed916d1aea00d41e983bd1eae107c6ee8dd71b42377c01581990522432c0c34035887e0004108913f22da35d400c8dd5005a00d46ee80150ae246f46d98dbd0b3a0e7c19387e907ee42643a58ddf0752058c06f81651b4100d6108843f227e00042af8019078e375c03b84f109ca14e400f88091b1a12946f085a918ae15841f981588033084403980190072010c000803500be44fc6ec8f5d1baa0e1c1818ddd0716375a02fc14f05a200d40398043000200e418f846b00be089404d8de51012364c07080470252040404640e1942e0404568409b80be089401c83a107362bc202fc0730072010c00082d1006a0c7c235805f1bca20241d08d8f178a0404533405f80e600e40218001006a118402f88091b26040453380470119017e1d0839b17e100d60398043000200e400c8211006a0b5c89f8dd900ee470c04d84e101aa37540f7805f0606375a06ac79b22dd026e16b8071901205e201ac0730086000400c84ed006a0b446ec8ddb05de0ce46ee8dd70b96369201ac4ed00e6010c0008039003208443328035227e376c7cf83690a52007a01ac665047e13b422e80430072094c01a8325003d00d6021803900e60da401a8dfd074203540d581e4808701cc01c807105ae010c27682d104a6026c00f80350cca197c070810a806b0da4108913906d646f43ca86c90069042e00f836915ba2b34573818b020e46b485281111b29026e27682530cca1474108841b08aa14a40e384b304f6093c7c4809b03ca18b43eb804881c313b4129866508ba08fc111822501c203563508e0b1b4e15ec0b0874d0e961fd43f4864d0a9218d42e08e0d0d92381a021c07105ae0b4432f803900e6042c06a816d04460874112853d02f606740218da906f62abc33191ac82f70ae455b416d81aa042c03882d7007201cc10882b91542087c0b684e7050a06746dd846f178905b6108803905722a8410f80d5021601c416b843f00e6007c171816d04362dac0ca81331bc505b656f8add159a2acc1f68133020e02b41e0410b80e20b5c070c3690282007a038c01900e614f46ed824100e2035615c816c80e301cc01c853d0032376c1c88369003e) (ReplayFast.packedGroup 6 0x160c7048df70f96455428e80250732127411e40279bbe14f4704800d013601dc0dd811b1b0205e413d400d801a0d9c013807f0a7a009c00680a11c1d009e2d58da5001a009c6b38095013218a46a680bf1ba102663898027001e3b446cc8e090132470c08b8d808133009c006844f012b0b3c70040278b5636943a7853d004e340c30f86f4804f1d3c8df874f07b61c4c2d5919909ce06ec29c84b10a1a02540138da50062359a04ac00f0e160fca049c5230a3e3a32013c005001e3f542078098800f024c068867d000e001485f856b0a9e0dec23d84b2801b00346f58e0f0b0616ac013816706fd009e28f85830376466438980050702138429284090a7d00360dd8deb001a38241778e01004e385478f8d8101a6147c2048095004a02ec28684bf022e3662069c58d04d20dfc00380050ad611ea013c00d1c120bbc70081bb004e009404a85b51f5a034485f80050cf9025628f84090279009e0068e0905de38042dd81bb0c6a009c28f840922ee36fc05d8499026e14342b284bf012a366205dc23d1f0a12846cc4027801a382435a85bb037613046d5814908ba45dc2b2829d01a23602006c0bb09c2052405d84e10b2236ac2b984b91b3212dc01284b109ce12642dd81bb083a35348bb80271b7e159400687550e96059411f80951c2a466c0e540958d4a025205dc0651b7e14f40318e0109da120470a88f31ace012c3a78f5b1b32009470982730d4a079c2188bdf01762e2a068c1290fd9018e86083950a9e018a035c06b06860e1c79e406b9e8e0c0c7a04055821635ea01bc07300aa00dc706853d00bf06746fd405580e6384201bc4cd06d2034c02f80d100aa415419c816f006e416a02ac4cd06c20e8c177903b209a00de01b81ad00d6015426480670a4208f2068cdfb06c2384202fc0d306d201cc08c81bf00be019c00f82510e223c7c0688d8506be045c6cd405f80e6057c06984cd037e317c0c6851d08aa108c286805f0de106360698149037d057e0698073089e046670282ef1c21034e08c9199099a091c08c8073099a034c28f87131da2001483e88291bde366c12481171c0a36143118087084d04660398dfb0672381430e86f481a7034c2a3815f01a638346f782491c0a466406981d71ad6383412085ab1da221746cd8117023236146f08f071b5e187485f91770c4618a470c80871b8600940e882091a9e079c0d98b1282bf0634069c1eb06d20e440398dfb0672057c70287cb1e420e641328d4f01c6034a08fc11f1c0906461b48190822304445fe82b3178d07d628e851f1eb9025631a8094836f3f940db41e183c23d220f8c3431ee907be6c98d8f070e365a0f0cf4506423cfa0c6c18d0e2507360d58325012506ae3e5837b052e0df42a78167010505560d581550156073404182970a3a143a0e6c3250f9505560338521063602ac0aa8537039a0d7c0db41ab86d204cc824415983c206aa055c07302b202ac0ac8de7060637ca0f5c0731c1907962d386f4814f029c1e5863283c702346158a03076230c20f0c1e305de07820f1c1e30672092481a41e3a07e0c2c82541e183560d841d1903083bb1bfc57a41d98b0e42820eac455239d071e14186b10d6e3c120dec579059106ae0d5903d20660d0c82041ab83564124190905883570c0c1c3904e834b44748f641a38ed23f220d0cdef1c0a0e1c708419d868638120cacf711eee0c847be419389a23dcc7bf84691e2505ce26d841281ef03dc0b98dbc832304cc7bc418f82c61f7c319418d800a45920c5c451102d05861818d9082b70da4092414383f6362a096c5890705040622984d10959032635980f081570ce41248de280bb0ccc45a40178572005a018c1610951005e00b805d029a02e422880ab063e00c40a0878f00520404064811185560b145ef41018a7a10845fe8bc7072204046b18eb500aa056a064c0c9171603be0938bde81930e4406481010dfe2f82064c32f02461c9c39e81430dfe138a018c01701c6040c2288369015614f402e814d01720634054842123021d043958031037a0aac254836516bd02ae29e801700ba053405c84510156038c1b48103031a02a42108b5523020adc68440ab802e01740a6845102821e3c014835b05a602ac5e38be10dfe2f7a055c0ab1716049c5fe40ab81720e440b08ee880bb005c05c8451015603bc05584510a6a005c0a68523089e10fc0a0878f0052044409687fb1b061d0c3a08211042e1c8c39580c90102062c0bb8bc500ba2c720bbc10102ed062e0a08017029a113c21f8bf7165e0176138805d19e105de1c88752825b2dc45ad83910566062a088c0ab0a6a0cbc65984890e861d0410e82230e461cac064808102220aac08081231e520e4406c91f7162d04465b186ff16c903be22080e306d204cc29e8efa802f005c0a740898dfe2e3202ec2eb05ea05fc26585ef08e50076106801c802f005c87c860b08a202240a0878f03ee14f402e8073000643e416a86bf01dd0176228844f21f21874307800300e603bc10f865100ba3a3485f40ef889e05dc02440898a7a113c001855f002e43e430591bf0112001c00483f31fce46e2044c44f04ba11441b48441002e43e430e837d00e606d200bd0f90c16000c22784510abe005c12e818f0111005e28e91bf21f211540fb84e1002e433c1dc83f30222001c33680ee8113)) (q (ReplayFast.packedGroup 6 0x13c400986d30a7a01cc04e86d10d96139c35080630b22012c01b809b004a009c2c88c511bf2368c6fa863502a216640cc8dc900ce041c07f81050d021ff43ff881b0e021b9c004841f1f9216246d4827d1a8a008c172800b22ba01d46af4025804a009e0758066804b21cc6d1401f89e201cc04e853d00261b2c36984f109ce13b4033804b00c600dc013809a802714f427384f1002646640298065003e04bc0528f59004a0aac160811715a5009600984e71eb213c40299199025e0294032801f004a045c0ff4025822e2b7a009c05309e2004c17180148027004c02984f109ce0c7402580608027139c18e84e709e2014c009806509da009408a806b00a2197c0238057010e007c84f842902060fac04681070206009408a80fb0d4202cc3fc8a63026614c41cd86df0a2640c48258d1d1ff206f40a9404789e2014c012811523fa01aa009c4f109ce052c2788053021614f4009807301a5004e03284e7008e004c050801f09da040c083808d02023d644c540a180ca139c00f810309e2139c27680d10119004e03284f109ce13b400f8103011a0344050853d09da139c032801f02060234366870f0d8e042c02984f100261edc5438513015d004e02986c709ce019400f80e101b213b4081808d08a616ec27884cd0a2211b43e387a700e6004a070c0e1094a406408a8f3c81c3408408a8f42815f114c2dd84cd05320bb4057846d0f8e1e9c009867700ae47bc8d34013823e129400940af81b204548d38ec10149011e05086c70d9a16ec085806509e2139c27684cd015e1c3c00f8103042602345338a7105da114c023851101c21f1c33f846d0cd62922070c7a707420e92057c0a10d8e1b34085806509e213b426680e10206084c046898d05da03747e380af14e1038603284e7003d02be081808d131a299c22985130c06011c2b6406180c20652050c0530a7a13c4085806509ce007c050819501c204cc05740e1820613b4046853d00a613c4273903101a3011c7ac87b6815f3d643fc40a18736018408183a114fd018609481191edd014e278807300a614f409b84f109da0184050862a80c3014c29e813709e213b403080a181423f22030c53d09e2014c09b806509ce007c276859100c234b4025809b0206045c50c409b81ca3642030c53d00a618cc03284e7003e04dc27881f90b663d640c480610135014602891fc81430104050409b822e1fe404d40a180960342029c4f109da14f402980a11051014e27682cb00a63f4429e84f1105200f42c880e10d8e01940a791a705da02bc058413789ce13b4278806280cb000c03240d381a6364a032c12f021614f427884ed029a04dc03280d1002a03cc78f85912361019609b84f109ce01947d686d723364302032c12f026e13c427380651b7a042c29e8fad021207bc14c81a1052a09bc50840a1800a028209bc6c7237d04be278807282530e1c1818f7a8217139c7ac810e80a7139c1af84f109da20a40854045808a08fc06f8052823714e4286411983e2065208bc133073614f46f840b381660a6207ac3f101e9044e272853e821714f402540eb894a03966cb83431b25034602a80951d3204546cb83431b2102d66fa86a10b821fa43a587ef03be02543688df881430284882837c8143441489780b51f9205b2025c04b0f1e012c7ac8099805e13ca025c04b021d017e02f8e108097026402584bb09ce00bc8df86f9029e0b5c17982eb234e17a42aa4099805e012c01e83810aa633647ae841103ea043c25d83730a1901ae03581e0809743b40258014805f13ac039853d005e028404c80e501a2026427684eb09c214f401780eb072e46fa075c00300e615fc2c08585001246c48cc80a500e21acc3738bc105762c1a068c09909da13ac00184e10a7a00bc039834b01a203ac2a9854f0f2e15fc2c080670012042c8cc80710dce0ae437c82a10172485c14483851aa6040c510410b8d3e46fa075c099069613b427585450ba9034e0b08d8e81a302642758d0b237d026629e84ed09d6034404c82d9029e258c069858520a6058c76440d389da026416c814f063e03ac16b823304c619b4090409989da13ac068853d005e01cc04c80a506c6032c119814f09d614f44b18c9301d60c7c8b1825b0b4e414c0b1862e813313ac04c40d189d614f4039802f0143005404cc4e1029500be2758073013214f401780a0817711dc28e850d02e244b2050c4eb000618cc3cd85e306e202f4681910503460dfa04dcd931b2e0d0c7ad8d90813314f404d8483090213b40a78c7106da026416c831f0225026604d8483029e31c41b6802f090213ac03984ed09c209841b180988137120c24084eb09da130404d82d90372044a04dc181005e13ac03984ed06c6138404cc14b012b37646eb83431bb900be27584ed0b0617541cb81e4804b0094017407f95ee077456e407795fa2b7c37f8afa80772d2c5a486ff1655009e2528df0804b009418183872049009680e834320310036081855c801300947008009001a04bc0138df7067238240dd8077007a20a401d841c80ef009470080271a9a03040628d671ba2187c1e886fa80130034012812f004e37dc70083391c12160c8b287cb001200f428e84e11a9a08f41d080c11ace1f846cc8103020e048452c4027804a00346fb8e010686383a012c44f004e003429e809b00ee) (ReplayFast.packedGroup 6 0x43e40a740138c0e10fc03986f505720b6c00b80b92236053c6e681871b76358c31381e70542108450791ad058200c43628dda802306c40e680828003014c00d801305b20002006c4a9058a1082000c01300220ae422880010c36183c30b800d01ee17149028cdb030600542c48120801b0ae400080b90022185c30d801300a6006c1b184ef001a3f0455082271dad003605c83630ce6089c01c40018026014c00d8363002213bc15c84510dea1bec16d82eb0002189411681c31f5e3f042fb85fd00a20034096804b0829003669680b1003202dc8d340018df60bac0cb86f50026014c00d836309de114431885d10b9a014400e825d021e19cc0008f65001a401a021c4311dc9008e21684371dcd0076290801c8027008c00d801100a6010c022804b0026058c7f480e70485011615c80b90bea17f42fc8121045a2a8406582d700623b5a009c4510046010c291831f0256139400d801109de0ae4029804b045a011400981570f0d01160be914d04aa011434f833f032e08cc11c805680971144272825d0572006c00880531f8217dc090810f01960b5c05c80311d5a3b9c3db84430ff101168a886f905ae45aa021c01b029d008e228853f21b2006e00884ef0572014c228800321f200848df814d0c1e185c0ec80b9003638cc2db80230b2a14fc02580510f36162c2fb83930362027c8f88045038e010c4fe8e1c808b000c25480f5044e136c2324043813e071c4fe81e31c5a118c71340238006006c719831521f2183c30580110bc602f48df833b0572014c272853900b61a7c17c863d00f205ec2fe81a880370ae48df867b0022178c0a6802109de014c00d804500461334272825d0086013c04681030fe643dc39f874109ee203c3958123053e032435f83110dd5013e22980dd01be43dc4c4404381ea037406f84030152271a011c4ef029a006c07982b90172004402991bf0042076487c86170c1e000c22885950a7e1b0c02580510f3617dc1ef809f00861f5c1ce87db042e129c0e380f50186013a00dc4ef029a03cc15c80b90022014c8df802103b243e430b800308a2006c0788023038e0a8432280f480470ae405c84ef029a03cc029802108a2000c00891bf03b2006c0f4855d09ca0974081921b0a2d006e05c8f351d4a030c7a540118022174409084ef0572014c028825d021e006c14f80cb000600848df879d0be202e429782fb095203c475c401b802217440908051021e014c228802300360b5c0a785230a7e0f746c6401b804600442e8812100a2043c12e82b909de014c228800321f200848df814d0be202e400d853f07ba050a00dc0b90a3e14e402a801b1a06346c0c980f503c6135c75a40558a3e024c674921f212200f4202405188a2044c37b90d8804700442e6845101f60154272811310921a54028802280ab00442e8812109de0ae4029825d00aa020402f82d7004205340838103023a298c0468a11146e262c289821b062604e202fc05504ba00442e8812109de0ae4029805f00c6097415c85d102423e5c277805308a2000c35f814d0f3a253c0c78f9b0032040c08e838480c7041c081821305f600040468a37065a1cbc37f898b1faa298a02fc2b90171015615c80b904ba00442e8812109de0ae4029845100aa0b5c0018021237e05342f8810702060bec681808d142228dc1ee83d71a36086c0b940558022174409085cd00a6114402a91e90161015621480690dc5004627782b900a61144315863300aa139412e805f002202e403180b107aa1724214806900ca03ec08187b7147a29fc38d8749015a159c339803880cb0044228805500c6017c15c80b90162139490d8e451eda0304756406380221144319805509ca097426680030c56181c27782b900a6018c09091510cf60ddc03281030a66019c21090f7028a114c3a18bf322122fe2033c533058a460419784a90e86072438b8c2b087630c2032c065058a0b0450f4065800629bc1638a1280c7000c02980ca8023114431980030572004411640399dd63bbc35780f08023017c228863300aa1394001862b0c1e13bc15c80531f8207040e280390256148c04b80b91ea204fc03180111fce116c8a886f90c72032c2eb916b0062440c3098eee80c711442918097011e470c7e082b900a606147c980911a5a035c03f81af00ed00e622880390c65017e02f84510c66014c15c800305ae08b48a886fd0501017e228863300aa139412e8003042218ac30384ef0572014c16c82d7045a42740909151050e18040b58ca50cf6067c17e81a700be40147f3811a80bf02e401887c900fe01dc02f855b00c603e4510406383922cc455d405f9566284c19a870280af3f9c0bd405588a218cc001804080a7114400585d302820d5c1c684190096062c028c00321b1012e63587cf1769011e1958ed28083436429f401b9a0601041df801b075e030c2b1401b817e031400d40419a060efc32a83ad0182095a013cd5d1ac60c2c6af402594fe02b451e402388a218cc31785d10b2d007e227824d0091004e037909c8017139c278814b00261b4c005853d09e20aa2005c53d00261b2c27684f10da601cc09b805f0016007c2c886d10d42008c1a185991bf2368c2b7838f016a1fac02a881b00823f2400486e70e01008e09b853d00261b4c27880730d96017c04e84e71bea012c013400b89da))) (q (q (ReplayFast.packedGroup 5 0x534500401780262ff40018007002e007c00e80250e7e036406d8725176e0f940518c27186e210c13f8b4901020ad48e2813b1d12193a012c01700262ff400e873f0e4a0f946468c27233e30da00ec007003e0c946198a8d003a1fca00fc017151a30c469187310e7a007c0128b4901da1e3c61940258262004c5fe80031862005c69187310e7a007c71980f3176e0cdc39d88150e6a1f1428a8007062e3f0461b83550ce603c457d829f21a219fc0ed886d02ea178c6199107099a03ec053401f951a2f7c02e801d857212a200bc01317fa0c4c1878c37169214842fd4013951a0ae45c5832d002630c4077878f22a220c4619401385722e2c0008007064a30cc8c085330e861c8c0e7821d1b06049c06383a117be020401f8c26801f35846af83031ab90036007880c800f0ae400b800d22360534003400d800e053400b84510172007400684210026007c537401388a20e440068421017214f40398d62801b007400b8451089e001c21f8013004a02b4013800d02d200b40188fc10b3e288c194854c805b148c3c287830e461cac06781250102022c06c91f71445009e00b8451001605041718f5904ba043c08e81908027007400b8451087e033438e87230f6a1e140138013005a29841559085008e28cc1848fc1153500b6228878f032e097430382208027005c228843f019a1c743918785000e1d7c05c8391058a1bfc0168557148e0d1c16f81ed0a7a004a016c3590a7a3b72013c0b9003f002c0a082e3079a097200ec017147e29a4196844f14fe001c21f801d004e28b4182808b019e1c8c3c28347003e02740064027887e113c0038451002e29a451f8a7f003a3f04191801f0f0a1e0c391872b019e02048d380d9004e296c1558135024a03f40a08168804f11443c78f5904ba00340ad401f94d22a3c1848047003e00c200ec0cd0e461e1400e8a2d1f822a3c18486ff008e2a3400fcf5914b50076182833d008e2a3c2b48a5a80330064595821d16210066111821716d5001e0a78017000e007c87c40078a7a14ec0a78003000e113c2288fc1062e0a8400c8369048205a407e80f5058600b422a81470b4a075413c90ad098d00668e6853d029e000c228844f0172311c74690f9237e187430c860f0c1607cc0da804d2359001e00380b9002e0062003c451089e02e474684d31882001c6af801d082e3c8401e8d6506c202ec6b1401d88a2113c26980b91d1a001c29e8026800f31042278451000e42fc86087511aba15646b2807b0746471c6b1401988a2113c00e80190c4218640e884c102fe187437c814f062e074c29d853d028e066c25e8fac803b113c12680490033) (ReplayFast.packedGroup 4 0x1a84008800109e61e3c0888bf9003213343948301062632f45ff401d800200440a7801d0e9e454400f401d800201cc00e401f803231d400f401d8572053c05c801918ea0004009801d0dea183c01280370dfe1a9c1508d64803b0ae40a780b9000200742d48025803231d400380130d421bfc15091b7001d007600c8c75000e004c16280010022025437f91c9151e009404d810301c5006600880130d42000404c814f00320c8c00380130d42007415c803101720004192846b004a2fc40ae83a11de500963c7801f857200940094019800e053c009801d0572000400f83250f1e0064012c6ff01122a3c0938be0803300645fc8bff17e22dac0868b2a803f0064350803101c600ec00f8bff17e22dac1d0833c803f1bfc0748a8e803b000438780070256004400986a10ad200a42208157021e038c27987f90902018200bc02f0023000400980170b2a001c19281ab0a7e148c2df90d9000602ac00f8011006a16ac389801d1b4a024c8b8401f8d4201647c78032802f001c00b91990156007c0038040803f004c00b91bf0d4216a48db4017800e14fc2ca851d002206ac87f81588027004c0a0801700a6002c003801f0b2a06aa00fc0130016001c8d9401780a6002c0038016803b001c38985471da206da00bc28d0155004e0098bfd002e)) (q (ReplayFast.packedGroup 3 0x2606582d7000201cc003801b003a029430791b68007001c0018001004243e48df80090a3e00542ca8017005e006400785a080130044000839b21f2183c0398021029a000c05c80070026340c0aa80d5001600bc004401d802200748118023205900760158043204d006e06582d7012900660058098802f1d3c29f401580161652009c4e91ebe07cc7468d028023005c00c80030022004c35080070572006c87c91bf004213cc2d0874f001f1e6c004c0730172003c00a82a1034a185c03886e700110066008802f0032007415c80010022004c35084f30f1e2f1c00f89e918ea00c4534805d1fba05da00fc01d0026) (ReplayFast.packedGroup 2 0x15c8003010a436405c8007000214fc00580190f1e002400b8f270dea07cc006800321b2001c00080b90a7e002c00c878f0012005c37a80cb05ae01cc00281090c3e0812002c0010172000c00390d90a7e002c00c878f0012005c37a81f3000a1be417a82eb0c1e0214793802f00da164403e90e109bd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28262 : (runProg 6 (evenMask 217) (s28262,get4 s28262 0) p28262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h8 h12 h64 h72 h76 h79 h80 h84 h103 h112 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u112 (R u109 Z2411 109) 112) 127)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,Z7636,(R u1 Z3 1)⟩,⟨Z1193,(R Z5169 u103 103),Z1193,Z1193⟩,⟨Z1945,Z5732,Z1945,Z1945⟩,⟨Z2779,(R Z6858 u4 4),Z2779,Z2779⟩⟩,⟨⟨Z247,(R Z4231 u79 79),Z247,Z247⟩,⟨Z1390,(R Z5278 u79 79),Z1390,Z1390⟩,⟨Z2176,Z6105,Z2176,Z2176⟩,⟨(R Z3021 u63 63),Z6988,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u12 Z518 12),Z4474,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1500,(R Z5401 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z6474,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R (R (R Z3285 u48 48) u56 56) u63 63) 64),Z7152,(R u64 (R (R (R Z3285 u48 48) u56 56) u63 63) 64),(R u64 (R (R (R Z3285 u48 48) u56 56) u63 63) 64)⟩⟩,⟨⟨(R Z983 u84 84),Z4723,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1762,Z5553,Z1762,Z1762⟩,⟨(R u113 Z2550 113),(R Z6759 u4 4),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,Z7390,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4123 u79 79),Z7695,(R u65 Z34 65)⟩,⟨(R u8 Z1213 8),(R (R Z5206 u79 79) u84 84),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1971,Z5777,Z1971,Z1971⟩,⟨(R u120 Z2876 120),Z6887,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z298,Z4314,Z298,Z298⟩,⟨Z1414,(R Z5316 u84 84),Z1414,Z1414⟩,⟨Z2199,Z6178,Z2199,Z2199⟩,⟨Z3052,Z7042,Z3052,Z3052⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4519,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1533 93),Z5445,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u112 (R u109 Z2358 109) 112),Z6574,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨Z3394,Z7207,Z3394,Z3394⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5075 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z5605,Z1819,Z1819⟩,⟨(R u49 Z2589 49),(R Z6795 u4 4),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3652,Z7507,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4155,Z7748,(R u65 Z70 65)⟩,⟨Z1321,(R Z5228 u79 79),Z1321,Z1321⟩,⟨Z2031,(R Z5958 u4 4),Z2031,Z2031⟩,⟨(R Z2942 u125 125),Z6919,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u8 Z357 8),Z4374,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u12 Z1430 12),(R Z5341 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2235,Z6262,Z2235,Z2235⟩,⟨Z3080,Z7085,Z3080,Z3080⟩⟩,⟨⟨Z722,Z4563,Z722,Z722⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5475,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2490 49),(R Z6720 u4 4),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3463,Z7251,Z3463,Z3463⟩⟩,⟨⟨Z1133,Z5096,Z1133,Z1133⟩,⟨Z1849,Z5650,Z1849,Z1849⟩,⟨(R Z2650 u56 56),(R Z6815 u4 4),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3691,Z7529,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4202 u79 79),Z7821,(R u65 Z128 65)⟩,⟨Z1357,(R Z5255 u79 79),Z1357,Z1357⟩,⟨Z2150,Z6030,Z2150,Z2150⟩,⟨Z2986,Z6959,Z2986,Z2986⟩⟩,⟨⟨Z478,Z4416,Z478,Z478⟩,⟨(R u29 Z1473 29),(R Z5366 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u112 Z2269 112),Z6382,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7113,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z905,(R Z4627 u103 103),Z905,Z905⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5526,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6740 u4 4),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3540,Z7315,Z3540,Z3540⟩⟩,⟨⟨Z1158,Z5129,Z1158,Z1158⟩,⟨Z1866,(R Z5685 u103 103),Z1866,Z1866⟩,⟨(R Z2731 u125 125),(R Z6837 u4 4),(R Z2731 u125 125),(R Z2731 u125 125)⟩,⟨Z3756,Z7549,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,Z7645,(R u65 Z21 65)⟩,⟨Z1197,Z5181,Z1197,Z1197⟩,⟨Z1951,Z5741,Z1951,Z1951⟩,⟨(R Z2810 u56 56),(R Z6864 u4 4),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4247 u79 79),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1396,(R (R Z5285 u79 79) u103 103),Z1396,Z1396⟩,⟨Z2180,Z6122,Z2180,Z2180⟩,⟨Z3029,Z6996,Z3029,Z3029⟩⟩,⟨⟨Z531,Z4486,Z531,Z531⟩,⟨(R u29 Z1504 29),Z5419,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z6506,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,Z7174,Z3318,Z3318⟩⟩,⟨⟨Z988,(R Z5060 u79 79),Z988,Z988⟩,⟨Z1786,(R Z5560 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2554 113),(R Z6766 u4 4),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3619,Z7492,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4132,Z7706,(R u1 Z42 1)⟩,⟨(R u120 Z1236 120),(R Z5212 u79 79),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1976,(R Z5794 u103 103),Z1976,Z1976⟩,⟨(R u120 Z2885 120),Z6892,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u8 Z308 8),Z4330,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1418,(R Z5320 u84 84),Z1418,Z1418⟩,⟨Z2211,Z6194,Z2211,Z2211⟩,⟨(R u64 Z3058 64),Z7055,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4527,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5455,Z1553,Z1553⟩,⟨(R u109 Z2362 109),Z6610,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3433,Z7212,Z3433,Z3433⟩⟩,⟨⟨Z1091,(R Z5079 u84 84),Z1091,Z1091⟩,⟨Z1824,Z5610,Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z6800 u4 4),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3658,Z7513,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4162,Z7769,(R u1 Z100 1)⟩,⟨Z1330,(R Z5236 u79 79),Z1330,Z1330⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z5978 u4 4),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨Z2962,Z6946,Z2962,Z2962⟩⟩,⟨⟨(R (R u8 (R Z375 u4 4) 8) u16 16),Z4387,(R (R u8 (R Z375 u4 4) 8) u16 16),(R (R u8 (R Z375 u4 4) 8) u16 16)⟩,⟨Z1440,(R Z5349 u84 84),Z1440,Z1440⟩,⟨(R Z2240 u111 111),Z6274,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3087,Z7089,Z3087,Z3087⟩⟩,⟨⟨(R Z748 u16 16),Z4579,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1637,(R Z5485 u103 103),Z1637,Z1637⟩,⟨(R u49 Z2496 49),(R Z6724 u4 4),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3488,Z7266,Z3488,Z3488⟩⟩,⟨⟨Z1139,Z5104,Z1139,Z1139⟩,⟨Z1853,Z5656,Z1853,Z1853⟩,⟨(R Z2654 u56 56),(R Z6820 u4 4),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3715,Z7534,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4210 u79 79),Z7840,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1362,(R (R Z5260 u79 79) u103 103),Z1362,Z1362⟩,⟨Z2156,Z6050,Z2156,Z2156⟩,⟨Z2990,Z6964,Z2990,Z2990⟩⟩,⟨⟨Z503,Z4431,Z503,Z503⟩,⟨(R u29 Z1483 29),(R Z5375 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2276,Z6414,Z2276,Z2276⟩,⟨(R u64 Z3171 64),Z7121,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z926,(R Z4643 u103 103),Z926,Z926⟩,⟨Z1723,Z5533,Z1723,Z1723⟩,⟨(R u113 Z2521 113),(R Z6745 u4 4),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3564,Z7336,Z3564,Z3564⟩⟩,⟨⟨Z1169,(R Z5140 u103 103),Z1169,Z1169⟩,⟨Z1870,Z5708,Z1870,Z1870⟩,⟨(R Z2760 u56 56),(R Z6842 u4 4),(R Z2760 u56 56),(R Z2760 u56 56)⟩,⟨Z3794,Z7558,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,Z7667,(R u65 Z25 65)⟩,⟨Z1201,(R (R Z5196 u79 79) u84 84),Z1201,Z1201⟩,⟨Z1957,Z5758,Z1957,Z1957⟩,⟨(R u120 Z2820 120),(R Z6872 u4 4),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z290,(R Z4266 u84 84),Z290,Z290⟩,⟨Z1406,(R Z5292 u79 79),Z1406,Z1406⟩,⟨Z2185,Z6138,Z2185,Z2185⟩,⟨Z3034,Z7009,Z3034,Z3034⟩⟩,⟨⟨(R Z562 u76 76),Z4502,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1509 29),(R Z5423 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),Z6526,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3327,Z7180,Z3327,Z3327⟩⟩,⟨⟨Z994,(R Z5064 u79 79),Z994,Z994⟩,⟨Z1791,Z5574,Z1791,Z1791⟩,⟨(R u113 Z2558 113),(R Z6770 u4 4),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,Z7496,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4142,Z7733,(R u65 Z62 65)⟩,⟨(R u29 Z1255 29),(R Z5216 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1987,(R Z5820 u103 103),Z1987,Z1987⟩,⟨(R (R u120 Z2891 120) u128 128),Z6896,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z320,Z4336,Z320,Z320⟩,⟨Z1422,(R Z5328 u84 84),Z1422,Z1422⟩,⟨Z2217,Z6210,Z2217,Z2217⟩,⟨(R u64 Z3064 64),Z7059,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z671,Z4546,Z671,Z671⟩,⟨(R u29 Z1564 29),Z5464,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2393 45),Z6678,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3451,Z7227,Z3451,Z3451⟩⟩,⟨⟨Z1111,(R Z5086 u84 84),Z1111,Z1111⟩,⟨Z1832,Z5618,Z1832,Z1832⟩,⟨(R u113 Z2613 113),(R Z6806 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3675,Z7517,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4182,Z7777,(R u1 Z104 1)⟩,⟨Z1346,(R Z5244 u79 79),Z1346,Z1346⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z5994 u4 4),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨Z2975,Z6950,Z2975,Z2975⟩⟩,⟨⟨(R u1 Z408 1),(R Z4392 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5354 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u12 Z2246 12),Z6358,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3094,Z7093,Z3094,Z3094⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4591 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1646 80),Z5497,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2507 113),(R Z6731 u4 4),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,Z7307,Z3496,Z3496⟩⟩,⟨⟨Z1144,Z5109,Z1144,Z1144⟩,⟨Z1857,(R Z5664 u103 103),Z1857,Z1857⟩,⟨(R u120 Z2666 120),(R Z6824 u4 4),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3721,Z7540,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4216 u79 79),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1374,(R Z5266 u79 79),Z1374,Z1374⟩,⟨Z2160,Z6066,Z2160,Z2160⟩,⟨Z2994,Z6975,Z2994,Z2994⟩⟩,⟨⟨(R Z507 u76 76),Z4442,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5382 u84 84) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u112 Z2285 112),Z6430,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7128,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R Z932 u84 84),Z4663,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1736,Z5539,Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R Z6751 u4 4),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3574,Z7354,Z3574,Z3574⟩⟩,⟨⟨Z1175,Z5151,Z1175,Z1175⟩,⟨(R u109 Z1906 109),(R Z5717 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R Z6848 u4 4),Z2770,Z2770⟩,⟨Z3811,Z7571,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3888,Z7688,(R u65 Z29 65)⟩,⟨Z1206,(R (R (R Z5200 u79 79) u84 84) u103 103),Z1206,Z1206⟩,⟨Z1966,(R Z5766 u103 103),Z1966,Z1966⟩,⟨(R u120 Z2869 120),(R Z6879 u4 4),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4286 u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1410,(R Z5301 u79 79),Z1410,Z1410⟩,⟨Z2189,Z6154,Z2189,Z2189⟩,⟨(R u127 Z3042 127),Z7028,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u12 Z575 12),Z4514,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1529 93),Z5434,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),Z6546,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3337,Z7203,Z3337,Z3337⟩⟩,⟨⟨Z1002,(R Z5070 u79 79),Z1002,Z1002⟩,⟨(R Z1814 u103 103),Z5588,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2577 49),(R Z6774 u4 4),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3645,Z7503,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4150,Z7738,(R u65 Z66 65)⟩,⟨(R u93 Z1292 93),(R Z5224 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1999,Z5840,Z1999,Z1999⟩,⟨(R u113 Z2927 113),Z6906,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4347,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1426,(R (R Z5332 u84 84) u103 103),Z1426,Z1426⟩,⟨Z2224,Z6246,Z2224,Z2224⟩,⟨(R u64 Z3070 64),Z7065,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4558 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),Z5470,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u112 (R u80 Z2474 80) 112),(R Z6715 u4 4),(R u112 (R u80 Z2474 80) 112),(R u112 (R u80 Z2474 80) 112)⟩,⟨Z3456,Z7245,Z3456,Z3456⟩⟩,⟨⟨Z1122,Z5092,Z1122,Z1122⟩,⟨(R Z1844 u4 4),Z5632,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2617 113),(R Z6810 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3684,Z7524,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4195 u79 79),Z7797,(R u65 Z118 65)⟩,⟨Z1353,(R Z5249 u79 79),Z1353,Z1353⟩,⟨(R u109 Z2122 109),(R Z6010 u4 4),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,Z6954,Z2982,Z2982⟩⟩,⟨⟨Z459,Z4399,Z459,Z459⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5360 u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u12 Z2257 12),Z6370,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3101 u128 128),Z7108,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4611,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5518,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6736 u4 4),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3506,Z7311,Z3506,Z3506⟩⟩,⟨⟨Z1148,Z5118,Z1148,Z1148⟩,⟨Z1862,Z5670,Z1862,Z1862⟩,⟨(R u113 Z2713 113),(R Z6831 u4 4),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3735,Z7544,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4223 u79 79) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1383,(R Z5271 u79 79),Z1383,Z1383⟩,⟨Z2165,Z6081,Z2165,Z2165⟩,⟨Z2998,Z6984,Z2998,Z2998⟩⟩,⟨⟨(R Z511 u76 76),Z4458,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z5391 u84 84) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),Z6458,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7137,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z958,Z4683,Z958,Z958⟩,⟨Z1755,Z5545,Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z6755 u4 4),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3591,Z7363,Z3591,Z3591⟩⟩,⟨⟨Z1181,Z5158,Z1181,Z1181⟩,⟨Z1937,(R Z5725 u103 103),Z1937,Z1937⟩,⟨(R u120 Z2774 120),(R Z6853 u4 4),(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3847,Z7597,Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3856,Z7637,(R u1 Z18 1)⟩,⟨Z1194,Z5175,Z1194,Z1194⟩,⟨Z1946,Z5735,Z1946,Z1946⟩,⟨Z2780,(R Z6860 u4 4),Z2780,Z2780⟩⟩,⟨⟨Z255,(R Z4232 u79 79),Z255,Z255⟩,⟨Z1393,(R Z5279 u79 79),Z1393,Z1393⟩,⟨Z2177,Z6106,Z2177,Z2177⟩,⟨Z3023,Z6992,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z519 12),Z4479,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1501 29),(R Z5405 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z6482,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64),Z7155,(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5057 u79 79) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1763,Z5556,Z1763,Z1763⟩,⟨(R u113 Z2551 113),(R Z6761 u4 4),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,Z7489,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,(R Z4126 u84 84),Z7697,Z35⟩,⟨(R u8 Z1215 8),(R Z5208 u79 79),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1972,Z5786,Z1972,Z1972⟩,⟨(R u120 Z2878 120),Z6888,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z299 u72 72),Z4316,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1415,(R Z5317 u84 84),Z1415,Z1415⟩,⟨Z2206,Z6182,Z2206,Z2206⟩,⟨(R u64 Z3053 64),Z7046,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R Z4522 u103 103),(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u93 Z1534 93),Z5448,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u112 (R u109 Z2359 109) 112),Z6578,(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,⟨Z3395,Z7208,Z3395,Z3395⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5076 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,Z5606,Z1820,Z1820⟩,⟨(R u49 Z2590 49),(R Z6797 u4 4),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3653,Z7509,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4156,Z7752,(R u65 Z71 65)⟩,⟨Z1322,(R Z5229 u79 79),Z1322,Z1322⟩,⟨(R u8 Z2034 8),(R Z5962 u4 4),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2946,Z6920,Z2946,Z2946⟩⟩,⟨⟨(R u8 Z363 8),Z4378,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1431,(R Z5342 u84 84),Z1431,Z1431⟩,⟨(R Z2236 u111 111),Z6266,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3081,Z7086,Z3081,Z3081⟩⟩,⟨⟨(R Z745 u16 16),Z4564,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,Z5478,Z1606,Z1606⟩,⟨(R u49 Z2491 49),(R Z6721 u4 4),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3464,Z7255,Z3464,Z3464⟩⟩,⟨⟨Z1134,Z5099,Z1134,Z1134⟩,⟨Z1850,Z5653,Z1850,Z1850⟩,⟨(R Z2651 u56 56),(R Z6816 u4 4),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3708,Z7531,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4203 u79 79),Z7825,(R u65 Z129 65)⟩,⟨Z1358,(R Z5256 u79 79),Z1358,Z1358⟩,⟨Z2151,Z6034,Z2151,Z2151⟩,⟨Z2987,Z6960,Z2987,Z2987⟩⟩,⟨⟨Z491,Z4422,Z491,Z491⟩,⟨(R u29 Z1474 29),(R Z5367 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2271,Z6386,Z2271,Z2271⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7118,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z906,(R Z4628 u103 103),Z906,Z906⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5529,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6741 u4 4),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3542,Z7321,Z3542,Z3542⟩⟩,⟨⟨Z1160,Z5132,Z1160,Z1160⟩,⟨Z1867,Z5690,Z1867,Z1867⟩,⟨Z2734,(R Z6839 u4 4),Z2734,Z2734⟩,⟨Z3763,Z7550,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,Z7652,(R u65 Z22 65)⟩,⟨Z1198,Z5190,Z1198,Z1198⟩,⟨Z1953,Z5750,Z1953,Z1953⟩,⟨(R u127 (R u120 Z2815 120) 127),(R Z6866 u4 4),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4254 u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1400,(R (R Z5286 u79 79) u103 103),Z1400,Z1400⟩,⟨Z2182,Z6126,Z2182,Z2182⟩,⟨(R u127 Z3030 127),Z7001,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4487,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1506 29),Z5420,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6510,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3319,Z7175,Z3319,Z3319⟩⟩,⟨⟨Z990,(R Z5061 u79 79),Z990,Z990⟩,⟨Z1787,(R Z5563 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2555 113),(R Z6767 u4 4),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,Z7493,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4134,Z7707,(R u1 Z43 1)⟩,⟨(R u120 Z1242 120),(R Z5213 u79 79),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1978,Z5799,Z1978,Z1978⟩,⟨(R (R u120 Z2887 120) u128 128),Z6893,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u8 Z309 8),Z4331,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u12 Z1419 12),(R Z5321 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2212,Z6198,Z2212,Z2212⟩,⟨Z3060,Z7056,Z3060,Z3060⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4530,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5456 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),Z6634,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3434,Z7215,Z3434,Z3434⟩⟩,⟨⟨Z1095,(R (R Z5080 u84 84) u103 103),Z1095,Z1095⟩,⟨Z1826,Z5611,Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R Z6801 u4 4),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3660,Z7514,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4163,Z7770,(R u1 Z101 1)⟩,⟨Z1335,(R Z5237 u79 79),Z1335,Z1335⟩,⟨(R u112 Z2067 112),(R Z5982 u4 4),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,Z6947,Z2965,Z2965⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4388,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1443,(R Z5350 u84 84),Z1443,Z1443⟩,⟨(R Z2241 u111 111),Z6286,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3088,Z7090,Z3088,Z3088⟩⟩,⟨⟨Z750,Z4580,Z750,Z750⟩,⟨(R u80 Z1638 80),(R Z5486 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2503 49),(R Z6725 u4 4),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3489,Z7269,Z3489,Z3489⟩⟩,⟨⟨Z1140,Z5105,Z1140,Z1140⟩,⟨Z1854,Z5660,Z1854,Z1854⟩,⟨(R u120 Z2659 120),(R Z6821 u4 4),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3716,Z7536,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4211 u79 79),Z7844,(R (R Z189 u72 72) u76 76)⟩,⟨Z1368,(R Z5261 u79 79),Z1368,Z1368⟩,⟨Z2157,Z6054,Z2157,Z2157⟩,⟨Z2991,Z6966,Z2991,Z2991⟩⟩,⟨⟨Z504,Z4434,Z504,Z504⟩,⟨(R u93 Z1484 93),(R Z5376 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u112 Z2279 112),Z6418,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3183,Z7122,Z3183,Z3183⟩⟩,⟨⟨Z927,Z4650,Z927,Z927⟩,⟨Z1733,(R Z5534 u103 103),Z1733,Z1733⟩,⟨Z2522,(R Z6746 u4 4),Z2522,Z2522⟩,⟨Z3566,Z7340,Z3566,Z3566⟩⟩,⟨⟨Z1170,Z5148,Z1170,Z1170⟩,⟨Z1871,(R Z5709 u103 103),Z1871,Z1871⟩,⟨(R u120 Z2762 120),(R Z6843 u4 4),(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3795,Z7559,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,Z7670,(R u65 Z26 65)⟩,⟨Z1202,(R (R Z5197 u79 79) u84 84),Z1202,Z1202⟩,⟨Z1960,Z5759,Z1960,Z1960⟩,⟨(R u127 (R u120 Z2822 120) 127),(R Z6874 u4 4),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z291,(R Z4270 u84 84),Z291,Z291⟩,⟨Z1407,(R Z5295 u79 79),Z1407,Z1407⟩,⟨Z2186,Z6142,Z2186,Z2186⟩,⟨Z3035,Z7010,Z3035,Z3035⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4503,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1510 29),Z5424,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),Z6534,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3328,Z7181,Z3328,Z3328⟩⟩,⟨⟨Z996,(R (R Z5065 u79 79) u103 103),Z996,Z996⟩,⟨Z1800,Z5575,Z1800,Z1800⟩,⟨Z2574,(R Z6771 u4 4),Z2574,Z2574⟩,⟨Z3641,Z7499,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4143,Z7734,(R u65 Z63 65)⟩,⟨(R u93 Z1281 93),(R Z5219 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1990,(R Z5825 u103 103),Z1990,Z1990⟩,⟨(R (R u120 Z2892 120) u128 128),Z6898,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4338 u103 103),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u12 Z1423 12),(R Z5329 u84 84),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2218,Z6214,Z2218,Z2218⟩,⟨(R u64 Z3065 64),Z7060,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4547,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5465 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z6682,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3452,Z7231,Z3452,Z3452⟩⟩,⟨⟨Z1114,Z5088,Z1114,Z1114⟩,⟨Z1835,Z5619,Z1835,Z1835⟩,⟨(R u113 Z2614 113),(R Z6807 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3677,Z7519,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4183,Z7779,(R u65 Z115 65)⟩,⟨Z1347,(R Z5245 u79 79),Z1347,Z1347⟩,⟨(R u45 Z2084 45),(R Z5998 u4 4),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2976,Z6951,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z434 65),Z4394,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1462 u76 76),(R (R Z5355 u84 84) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2250,Z6362,Z2250,Z2250⟩,⟨Z3098,Z7095,Z3098,Z3098⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4594,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1649 80),Z5506,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2508 113),(R Z6732 u4 4),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,Z7308,Z3498,Z3498⟩⟩,⟨⟨Z1145,Z5112,Z1145,Z1145⟩,⟨Z1858,Z5665,Z1858,Z1858⟩,⟨(R u120 Z2671 120),(R Z6826 u4 4),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3724,Z7541,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4218 u79 79),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1380,(R Z5268 u79 79),Z1380,Z1380⟩,⟨Z2161,Z6070,Z2161,Z2161⟩,⟨Z2995,Z6979,Z2995,Z2995⟩⟩,⟨⟨(R Z508 u76 76),Z4444,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5384 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2292 u76 76),Z6434,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R Z3209 u125 125),Z7129,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z933 u84 84),Z4664,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1737,Z5542,Z1737,Z1737⟩,⟨(R u49 Z2526 49),(R Z6752 u4 4),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3575,Z7355,Z3575,Z3575⟩⟩,⟨⟨Z1177,Z5154,Z1177,Z1177⟩,⟨(R Z1920 u103 103),Z5718,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2771 120),(R Z6849 u4 4),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3821,Z7572,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3889,Z7689,(R u65 Z30 65)⟩,⟨(R u8 Z1207 8),(R (R Z5201 u79 79) u84 84),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1967,Z5768,Z1967,Z1967⟩,⟨(R u120 Z2870 120),(R Z6881 u4 4),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4302 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1411,(R Z5310 u79 79),Z1411,Z1411⟩,⟨Z2191,Z6158,Z2191,Z2191⟩,⟨(R u127 Z3043 127),Z7029,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u12 Z581 12),Z4515,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1530 93),Z5436,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2339 45),Z6550,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3339,Z7204,Z3339,Z3339⟩⟩,⟨⟨Z1004,(R Z5071 u79 79),Z1004,Z1004⟩,⟨Z1815,Z5592,Z1815,Z1815⟩,⟨(R u49 Z2578 49),(R Z6777 u4 4),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3647,Z7504,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4151,Z7739,(R u65 Z67 65)⟩,⟨(R u93 Z1293 93),(R Z5225 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2001,Z5850,Z2001,Z2001⟩,⟨(R u113 Z2928 113),Z6908,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4358,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u12 Z1427 12),(R Z5333 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2225,Z6250,Z2225,Z2225⟩,⟨(R u64 Z3071 64),Z7082,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z696,(R Z4559 u103 103),Z696,Z696⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5471,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u112 (R u80 Z2476 80) 112),(R Z6717 u4 4),(R u112 (R u80 Z2476 80) 112),(R u112 (R u80 Z2476 80) 112)⟩,⟨Z3458,Z7246,Z3458,Z3458⟩⟩,⟨⟨Z1124,Z5093,Z1124,Z1124⟩,⟨Z1845,Z5635,Z1845,Z1845⟩,⟨Z2628,(R Z6811 u4 4),Z2628,Z2628⟩,⟨Z3688,Z7525,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4196 u79 79),Z7806,(R u65 Z125 65)⟩,⟨Z1354,(R (R Z5250 u79 79) u103 103),Z1354,Z1354⟩,⟨Z2133,(R Z6014 u4 4),Z2133,Z2133⟩,⟨Z2983,Z6955,Z2983,Z2983⟩⟩,⟨⟨(R u12 Z471 12),Z4411,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1468 29),(R Z5363 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2258 12),Z6371,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z3103 u128 128),Z7109,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4615,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5521,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6737 u4 4),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3531,Z7312,Z3531,Z3531⟩⟩,⟨⟨Z1149,Z5124,Z1149,Z1149⟩,⟨Z1863,Z5674,Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R Z6832 u4 4),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3737,Z7546,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4226 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1384,(R Z5274 u79 79),Z1384,Z1384⟩,⟨Z2170,Z6082,Z2170,Z2170⟩,⟨Z2999,Z6985,Z2999,Z2999⟩⟩,⟨⟨Z512,Z4462,Z512,Z512⟩,⟨(R u93 Z1494 93),(R (R Z5394 u84 84) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2304 45),Z6462,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7138,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z959,Z4686,Z959,Z959⟩,⟨Z1759,Z5548,Z1759,Z1759⟩,⟨(R u49 Z2531 49),(R Z6756 u4 4),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3595,Z7364,Z3595,Z3595⟩⟩,⟨⟨Z1184,Z5159,Z1184,Z1184⟩,⟨Z1938,(R Z5726 u103 103),Z1938,Z1938⟩,⟨(R u120 Z2775 120),(R Z6854 u4 4),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3850,Z7612,Z3850,Z3850⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3857,Z7638,(R u65 Z19 65)⟩,⟨Z1195,Z5176,Z1195,Z1195⟩,⟨Z1948,Z5736,Z1948,Z1948⟩,⟨Z2785,(R Z6861 u4 4),Z2785,Z2785⟩⟩,⟨⟨(R u8 Z258 8),(R Z4243 u79 79),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1394,(R Z5282 u79 79),Z1394,Z1394⟩,⟨Z2178,Z6114,Z2178,Z2178⟩,⟨(R u127 Z3026 127),Z6993,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4482 u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1502 29),(R Z5406 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),Z6486,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64),Z7160,(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64),(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64)⟩⟩,⟨⟨(R Z985 u84 84),(R Z5058 u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1765,Z5557,Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R Z6762 u4 4),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3617,Z7490,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4130,Z7699,(R u1 Z40 1)⟩,⟨(R u8 Z1218 8),(R Z5209 u79 79),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1974,(R Z5790 u103 103),Z1974,Z1974⟩,⟨(R u120 Z2879 120),Z6890,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z300,Z4318,Z300,Z300⟩,⟨(R u12 Z1416 12),(R Z5318 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2209,Z6186,Z2209,Z2209⟩,⟨Z3054,Z7050,Z3054,Z3054⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R Z4523 u103 103),(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u93 Z1535 93),Z5451,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),Z6582,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3397,Z7209,Z3397,Z3397⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5077 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5608,Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R Z6798 u4 4),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3654,Z7510,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z88,(R Z4158 u103 103),Z7757,Z88⟩,⟨Z1327,(R Z5232 u79 79),Z1327,Z1327⟩,⟨(R u8 Z2037 8),(R Z5966 u4 4),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2958,Z6921,Z2958,Z2958⟩⟩,⟨⟨(R u8 Z369 8),Z4379,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u12 Z1432 12),(R Z5345 u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2237 u111 111),Z6267,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3082,Z7087,Z3082,Z3082⟩⟩,⟨⟨(R Z746 u16 16),Z4567,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 Z1624 64),Z5479,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2492 49),(R Z6722 u4 4),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3465,Z7257,Z3465,Z3465⟩⟩,⟨⟨Z1135,Z5100,Z1135,Z1135⟩,⟨Z1851,Z5654,Z1851,Z1851⟩,⟨Z2652,(R Z6818 u4 4),Z2652,Z2652⟩,⟨Z3710,Z7532,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4206 u79 79),Z7830,(R u65 Z130 65)⟩,⟨Z1359,(R Z5258 u79 79),Z1359,Z1359⟩,⟨Z2152,Z6038,Z2152,Z2152⟩,⟨Z2988,Z6962,Z2988,Z2988⟩⟩,⟨⟨Z492,Z4426,Z492,Z492⟩,⟨(R u29 Z1476 29),(R Z5370 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u112 Z2273 112),Z6402,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,Z7119,Z3158,Z3158⟩⟩,⟨⟨Z907,(R Z4639 u103 103),Z907,Z907⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5530,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6742 u4 4),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3543,Z7332,Z3543,Z3543⟩⟩,⟨⟨Z1161,Z5136,Z1161,Z1161⟩,⟨Z1868,Z5695,Z1868,Z1868⟩,⟨Z2754,(R Z6840 u4 4),Z2754,Z2754⟩,⟨Z3765,Z7552,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z7653,(R u65 Z23 65)⟩,⟨Z1199,(R (R Z5193 u79 79) u84 84),Z1199,Z1199⟩,⟨Z1954,(R Z5753 u103 103),Z1954,Z1954⟩,⟨(R u120 Z2817 120),(R Z6867 u4 4),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z267,(R Z4258 u84 84),Z267,Z267⟩,⟨Z1402,(R (R Z5289 u79 79) u103 103),Z1402,Z1402⟩,⟨Z2183,Z6130,Z2183,Z2183⟩,⟨(R u127 Z3031 127),Z7002,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4490,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1507 29),Z5421,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6514,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3320,Z7176,Z3320,Z3320⟩⟩,⟨⟨Z991,(R Z5062 u79 79),Z991,Z991⟩,⟨Z1788,(R Z5564 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2556 113),(R Z6768 u4 4),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,Z7494,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4135,Z7708,(R u1 Z44 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5214 u79 79) u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1983,Z5804,Z1983,Z1983⟩,⟨(R (R u120 Z2888 120) u128 128),Z6894,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u8 Z310 8),Z4334,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1420,(R Z5324 u84 84),Z1420,Z1420⟩,⟨Z2213,Z6202,Z2213,Z2213⟩,⟨Z3061,Z7057,Z3061,Z3061⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4531,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),Z5458,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),Z6638,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3437,Z7216,Z3437,Z3437⟩⟩,⟨⟨Z1107,(R Z5081 u84 84),Z1107,Z1107⟩,⟨Z1829,Z5614,Z1829,Z1829⟩,⟨(R u113 Z2605 113),(R Z6803 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3672,Z7515,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4167,Z7774,(R u1 Z102 1)⟩,⟨Z1344,(R Z5240 u79 79),Z1344,Z1344⟩,⟨(R u120 Z2068 120),(R Z5986 u4 4),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2970,Z6948,Z2970,Z2970⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),(R Z4390 u103 103),(R (R u8 (R Z378 u4 4) 8) u16 16),(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨Z1446,(R Z5352 u84 84),Z1446,Z1446⟩,⟨Z2242,Z6350,Z2242,Z2242⟩,⟨Z3092,Z7091,Z3092,Z3092⟩⟩,⟨⟨(R u112 (R u80 Z819 80) 112),Z4583,(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R u80 Z1640 80),Z5488,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2505 49),(R Z6726 u4 4),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3493,Z7285,Z3493,Z3493⟩⟩,⟨⟨Z1142,Z5106,Z1142,Z1142⟩,⟨Z1855,Z5661,Z1855,Z1855⟩,⟨(R u120 Z2660 120),(R Z6822 u4 4),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3718,Z7537,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4214 u79 79),Z7846,(R (R Z190 u72 72) u84 84)⟩,⟨Z1369,(R Z5262 u79 79),Z1369,Z1369⟩,⟨Z2158,Z6058,Z2158,Z2158⟩,⟨Z2992,Z6971,Z2992,Z2992⟩⟩,⟨⟨Z505,(R Z4438 u103 103),Z505,Z505⟩,⟨(R u93 Z1485 93),(R Z5379 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u112 Z2280 112),Z6422,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7124,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4651,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1734,Z5535,Z1734,Z1734⟩,⟨(R u49 Z2523 49),(R Z6748 u4 4),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3569,Z7345,Z3569,Z3569⟩⟩,⟨⟨Z1172,(R Z5149 u103 103),Z1172,Z1172⟩,⟨(R u45 Z1873 45),Z5711,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2763 120),(R Z6845 u4 4),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3799,Z7567,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,Z7671,(R u65 Z27 65)⟩,⟨Z1203,(R (R Z5198 u79 79) u84 84),Z1203,Z1203⟩,⟨Z1962,(R Z5761 u103 103),Z1962,Z1962⟩,⟨(R u127 Z2828 127),(R Z6875 u4 4),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z292,(R Z4274 u84 84),Z292,Z292⟩,⟨Z1408,(R Z5296 u79 79),Z1408,Z1408⟩,⟨Z2187,Z6146,Z2187,Z2187⟩,⟨(R u127 Z3037 127),Z7013,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u12 Z568 12),Z4506,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1527 93),Z5425,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2336 45),Z6538,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3333,Z7185,Z3333,Z3333⟩⟩,⟨⟨Z998,(R Z5066 u79 79),Z998,Z998⟩,⟨(R Z1812 u103 103),Z5584,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2575,(R Z6772 u4 4),Z2575,Z2575⟩,⟨Z3642,Z7501,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4146,Z7735,(R u65 Z64 65)⟩,⟨(R u93 Z1286 93),(R Z5220 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1995,(R Z5826 u103 103),Z1995,Z1995⟩,⟨(R u49 Z2895 49),Z6903,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4340 u103 103),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1424,(R Z5330 u84 84),Z1424,Z1424⟩,⟨Z2219,Z6238,Z2219,Z2219⟩,⟨Z3066,Z7061,Z3066,Z3066⟩⟩,⟨⟨(R Z693 u16 16),Z4555,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1567 29),Z5466,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2397 45),(R Z6713 u4 4),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3454,Z7235,Z3454,Z3454⟩⟩,⟨⟨Z1116,Z5090,Z1116,Z1116⟩,⟨(R Z1840 u4 4),(R Z5626 u103 103),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2615 113),(R Z6808 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3680,Z7522,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4190 u79 79) u84 84),Z7785,(R u65 Z116 65)⟩,⟨Z1348,(R Z5247 u79 79),Z1348,Z1348⟩,⟨(R u109 Z2110 109),(R Z6002 u4 4),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,Z6952,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),Z4395,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5356 u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u12 Z2251 12),Z6366,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3099 u128 128),Z7096,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4595,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u128 128),(R Z5513 u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2509 113),(R Z6734 u4 4),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3500,Z7309,Z3500,Z3500⟩⟩,⟨⟨Z1146,Z5113,Z1146,Z1146⟩,⟨Z1859,Z5666,Z1859,Z1859⟩,⟨(R Z2678 u84 84),(R Z6829 u4 4),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3729,Z7542,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4219 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1381,(R (R Z5269 u79 79) u103 103),Z1381,Z1381⟩,⟨Z2162,Z6074,Z2162,Z2162⟩,⟨Z2996,Z6982,Z2996,Z2996⟩⟩,⟨⟨(R Z509 u76 76),Z4446,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5387 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),Z6450,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7130,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z936,Z4666,Z936,Z936⟩,⟨Z1749,(R Z5543 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2528 49),(R Z6753 u4 4),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3579,Z7356,Z3579,Z3579⟩⟩,⟨⟨Z1179,Z5155,Z1179,Z1179⟩,⟨Z1924,Z5719,Z1924,Z1924⟩,⟨(R u120 Z2772 120),(R Z6850 u4 4),(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3823,Z7575,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,Z7691,(R u65 Z31 65)⟩,⟨(R u8 Z1209 8),(R (R Z5202 u79 79) u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1968,Z5772,Z1968,Z1968⟩,⟨(R u120 Z2872 120),Z6884,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4306 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1412,(R Z5313 u84 84),Z1412,Z1412⟩,⟨Z2197,Z6162,Z2197,Z2197⟩,⟨(R u127 Z3044 127),Z7037,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),Z4516,(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u93 Z1531 93),Z5443,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6569,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3392,Z7205,Z3392,Z3392⟩⟩,⟨⟨Z1007,(R Z5073 u84 84),Z1007,Z1007⟩,⟨(R Z1817 u103 103),Z5595,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),(R Z6793 u4 4),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3649,Z7505,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4152,Z7741,(R u65 Z68 65)⟩,⟨Z1304,(R Z5226 u79 79),Z1304,Z1304⟩,⟨Z2002,Z5860,Z2002,Z2002⟩,⟨(R u113 Z2933 113),Z6909,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4362,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1428,(R Z5337 u84 84),Z1428,Z1428⟩,⟨Z2229,Z6254,Z2229,Z2229⟩,⟨Z3072,Z7083,Z3072,Z3072⟩⟩,⟨⟨(R u80 Z708 80),(R Z4560 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1590 93),(R Z5473 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u112 (R u80 Z2479 80) 112),(R Z6718 u4 4),(R u112 (R u80 Z2479 80) 112),(R u112 (R u80 Z2479 80) 112)⟩,⟨Z3460,Z7248,Z3460,Z3460⟩⟩,⟨⟨Z1128,(R Z5094 u103 103),Z1128,Z1128⟩,⟨Z1846,Z5636,Z1846,Z1846⟩,⟨Z2648,(R Z6812 u4 4),Z2648,Z2648⟩,⟨Z3689,Z7526,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4198 u79 79),Z7810,(R u65 Z126 65)⟩,⟨Z1355,(R Z5251 u79 79),Z1355,Z1355⟩,⟨Z2136,(R Z6018 u4 4),Z2136,Z2136⟩,⟨Z2984,Z6956,Z2984,Z2984⟩⟩,⟨⟨(R u12 Z472 12),Z4414,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1469 29),(R Z5364 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2262 12),Z6374,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z3104 u128 128),Z7111,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z883,(R Z4623 u103 103),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5522,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6738 u4 4),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3533,Z7313,Z3533,Z3533⟩⟩,⟨⟨Z1154,Z5125,Z1154,Z1154⟩,⟨Z1864,(R Z5681 u103 103),Z1864,Z1864⟩,⟨(R u113 Z2720 113),(R Z6833 u4 4),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3738,Z7547,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4227 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1385,(R Z5275 u79 79),Z1385,Z1385⟩,⟨Z2171,Z6090,Z2171,Z2171⟩,⟨Z3009,Z6986,Z3009,Z3009⟩⟩,⟨⟨(R u12 Z513 12),Z4470,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1496 93),(R (R Z5395 u84 84) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2306 45),Z6466,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7139,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z960,Z4687,Z960,Z960⟩,⟨Z1760,Z5549,Z1760,Z1760⟩,⟨(R u49 Z2532 49),(R Z6757 u4 4),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,Z7371,Z3613,Z3613⟩⟩,⟨⟨Z1187,Z5162,Z1187,Z1187⟩,⟨Z1940,(R Z5729 u103 103),Z1940,Z1940⟩,⟨(R u120 Z2776 120),(R Z6856 u4 4),(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3852,Z7625,Z3852,Z3852⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3860,Z7640,(R u65 Z20 65)⟩,⟨Z1196,Z5180,Z1196,Z1196⟩,⟨Z1949,Z5740,Z1949,Z1949⟩,⟨Z2787,(R Z6863 u4 4),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z261 8),(R Z4246 u79 79),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1395,(R Z5283 u79 79),Z1395,Z1395⟩,⟨Z2179,Z6118,Z2179,Z2179⟩,⟨Z3028,Z6994,Z3028,Z3028⟩⟩,⟨⟨(R u12 Z522 12),(R Z4483 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1503 29),(R Z5415 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z6502,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,Z7165,Z3317,Z3317⟩⟩,⟨⟨(R Z986 u84 84),(R Z5059 u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1770,(R Z5559 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2553 113),(R Z6765 u4 4),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3618,Z7491,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4131,Z7701,(R u1 Z41 1)⟩,⟨Z1229,(R Z5210 u79 79),Z1229,Z1229⟩,⟨Z1975,(R Z5793 u103 103),Z1975,Z1975⟩,⟨(R u120 Z2882 120),Z6891,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u8 Z303 8),Z4326,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1417,(R (R Z5319 u84 84) u103 103),Z1417,Z1417⟩,⟨Z2210,Z6190,Z2210,Z2210⟩,⟨(R u64 Z3057 64),Z7054,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4526,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),Z5454,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2361 109),Z6606,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3432,Z7210,Z3432,Z3432⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5078 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,(R Z5609 u103 103),Z1823,Z1823⟩,⟨(R u113 Z2602 113),(R Z6799 u4 4),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3656,Z7512,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4159 u103 103),Z7761,(R u1 Z99 1)⟩,⟨Z1328,(R Z5233 u79 79),Z1328,Z1328⟩,⟨(R u8 Z2043 8),(R Z5974 u4 4),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2959,Z6924,Z2959,Z2959⟩⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),Z4383,(R (R u8 (R Z374 u4 4) 8) u16 16),(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨(R u12 Z1433 12),(R Z5346 u84 84),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R Z2238 u111 111),Z6270,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3086,Z7088,Z3086,Z3086⟩⟩,⟨⟨(R Z747 u16 16),Z4568,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1627 u16 16),(R Z5482 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2493 49),(R Z6723 u4 4),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3467,Z7259,Z3467,Z3467⟩⟩,⟨⟨Z1137,Z5102,Z1137,Z1137⟩,⟨Z1852,(R Z5655 u103 103),Z1852,Z1852⟩,⟨(R Z2653 u56 56),(R Z6819 u4 4),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3712,Z7533,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z139,(R Z4207 u79 79),Z7835,Z139⟩,⟨Z1360,(R Z5259 u79 79),Z1360,Z1360⟩,⟨Z2154,Z6046,Z2154,Z2154⟩,⟨Z2989,Z6963,Z2989,Z2989⟩⟩,⟨⟨Z502,Z4430,Z502,Z502⟩,⟨(R u29 Z1477 29),(R Z5371 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u112 Z2274 112),Z6406,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u64 Z3169 64),Z7120,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z908,(R Z4642 u103 103),Z908,Z908⟩,⟨Z1712,Z5532,Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R Z6743 u4 4),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3563,Z7335,Z3563,Z3563⟩⟩,⟨⟨Z1167,Z5138,Z1167,Z1167⟩,⟨Z1869,Z5696,Z1869,Z1869⟩,⟨(R Z2758 u56 56),(R Z6841 u4 4),(R Z2758 u56 56),(R Z2758 u56 56)⟩,⟨Z3793,Z7554,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,Z7660,(R u65 Z24 65)⟩,⟨Z1200,(R (R Z5194 u79 79) u84 84),Z1200,Z1200⟩,⟨Z1956,Z5754,Z1956,Z1956⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z6869 u4 4),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z281,(R Z4262 u84 84),Z281,Z281⟩,⟨Z1403,(R (R Z5290 u79 79) u103 103),Z1403,Z1403⟩,⟨Z2184,Z6134,Z2184,Z2184⟩,⟨(R u127 Z3032 127),Z7004,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4491,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1508 29),Z5422,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z6522,Z2329,Z2329⟩,⟨Z3325,Z7177,Z3325,Z3325⟩⟩,⟨⟨Z993,(R Z5063 u79 79),Z993,Z993⟩,⟨Z1789,Z5569,Z1789,Z1789⟩,⟨(R u113 Z2557 113),(R Z6769 u4 4),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3633,Z7495,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4138,Z7725,(R u1 Z45 1)⟩,⟨Z1254,(R Z5215 u79 79),Z1254,Z1254⟩,⟨Z1984,Z5805,Z1984,Z1984⟩,⟨(R (R u120 Z2890 120) u128 128),Z6895,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z316,Z4335,Z316,Z316⟩,⟨(R u12 Z1421 12),(R Z5325 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2215,Z6206,Z2215,Z2215⟩,⟨(R u64 Z3063 64),Z7058,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4542,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),Z5461,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2365 109),Z6654,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3439,Z7224,Z3439,Z3439⟩⟩,⟨⟨Z1108,(R Z5085 u84 84),Z1108,Z1108⟩,⟨Z1830,Z5615,Z1830,Z1830⟩,⟨(R u113 Z2612 113),(R Z6804 u4 4),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3674,Z7516,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4179,Z7776,(R u1 Z103 1)⟩,⟨Z1345,(R Z5241 u79 79),Z1345,Z1345⟩,⟨(R u120 (R u112 Z2070 112) 120),(R Z5990 u4 4),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨Z2973,Z6949,Z2973,Z2973⟩⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u16 16),(R Z4391 u103 103),(R (R u8 (R Z379 u4 4) 8) u16 16),(R (R u8 (R Z379 u4 4) 8) u16 16)⟩,⟨Z1452,(R Z5353 u84 84),Z1452,Z1452⟩,⟨Z2245,Z6354,Z2245,Z2245⟩,⟨Z3093,Z7092,Z3093,Z3093⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4584,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u80 Z1644 80),Z5496,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2506 113),(R Z6729 u4 4),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,Z7290,Z3495,Z3495⟩⟩,⟨⟨Z1143,(R Z5107 u103 103),Z1143,Z1143⟩,⟨Z1856,Z5663,Z1856,Z1856⟩,⟨(R u120 Z2665 120),(R Z6823 u4 4),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3719,Z7539,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4215 u79 79),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1370,(R Z5265 u79 79),Z1370,Z1370⟩,⟨Z2159,Z6062,Z2159,Z2159⟩,⟨Z2993,Z6973,Z2993,Z2993⟩⟩,⟨⟨(R Z506 u76 76),(R Z4440 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5380 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2282,Z6426,Z2282,Z2282⟩,⟨(R (R Z3207 u125 125) u128 128),Z7125,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4662,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1735,Z5536,Z1735,Z1735⟩,⟨(R u49 Z2524 49),(R Z6750 u4 4),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3572,Z7353,Z3572,Z3572⟩⟩,⟨⟨Z1173,Z5150,Z1173,Z1173⟩,⟨(R u109 Z1905 109),Z5714,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2764 120),(R Z6846 u4 4),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3800,Z7569,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,Z7680,(R u65 Z28 65)⟩,⟨(R u8 Z1204 8),(R (R Z5199 u79 79) u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1963,(R Z5765 u103 103),Z1963,Z1963⟩,⟨(R u120 Z2867 120),(R Z6876 u4 4),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z293,(R Z4280 u84 84),Z293,Z293⟩,⟨Z1409,(R Z5300 u79 79),Z1409,Z1409⟩,⟨Z2188,Z6150,Z2188,Z2188⟩,⟨(R u127 Z3038 127),Z7019,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u12 Z569 12),Z4507,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1528 93),Z5428,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),Z6542,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3335,Z7202,Z3335,Z3335⟩⟩,⟨⟨Z1000,(R Z5067 u79 79),Z1000,Z1000⟩,⟨(R Z1813 u103 103),Z5587,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2576 49),(R Z6773 u4 4),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3644,Z7502,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4147,Z7736,(R u65 Z65 65)⟩,⟨(R u93 Z1287 93),(R Z5223 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1996,(R Z5835 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2921 113),Z6905,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4342,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u12 Z1425 12),(R Z5331 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2223,Z6242,Z2223,Z2223⟩,⟨(R u64 Z3069 64),Z7062,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4556,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),Z5467,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u112 Z2472 112),(R Z6714 u4 4),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3455,Z7241,Z3455,Z3455⟩⟩,⟨⟨Z1119,Z5091,Z1119,Z1119⟩,⟨(R Z1842 u4 4),(R Z5629 u103 103),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R u113 Z2616 113),(R Z6809 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3683,Z7523,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4194 u79 79),Z7789,(R u65 Z117 65)⟩,⟨Z1349,(R Z5248 u79 79),Z1349,Z1349⟩,⟨(R u109 Z2121 109),(R Z6006 u4 4),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z6953,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z447 65),Z4398,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5357 u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u12 Z2252 12),Z6369,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3100 u128 128),Z7107,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4599,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5515,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),(R Z6735 u4 4),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3505,Z7310,Z3505,Z3505⟩⟩,⟨⟨Z1147,Z5117,Z1147,Z1147⟩,⟨Z1860,Z5669,Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R Z6830 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3733,Z7543,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4222 u79 79) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,(R Z5270 u79 79),Z1382,Z1382⟩,⟨Z2164,Z6078,Z2164,Z2164⟩,⟨Z2997,Z6983,Z2997,Z2997⟩⟩,⟨⟨Z510,Z4447,Z510,Z510⟩,⟨(R u93 Z1491 93),(R Z5388 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2298 45),Z6454,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7131,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z941,Z4667,Z941,Z941⟩,⟨Z1750,Z5544,Z1750,Z1750⟩,⟨(R u49 Z2529 49),(R Z6754 u4 4),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,Z7362,Z3589,Z3589⟩⟩,⟨⟨Z1180,(R Z5157 u103 103),Z1180,Z1180⟩,⟨Z1936,Z5722,Z1936,Z1936⟩,⟨(R u120 Z2773 120),(R Z6851 u4 4),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3830,Z7582,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4122 u79 79),Z7692,(R u65 Z32 65)⟩,⟨Z1212,(R (R Z5205 u79 79) u84 84),Z1212,Z1212⟩,⟨Z1969,Z5776,Z1969,Z1969⟩,⟨(R u120 Z2873 120),Z6885,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4307 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1413,(R Z5314 u84 84),Z1413,Z1413⟩,⟨Z2198,Z6170,Z2198,Z2198⟩,⟨Z3049,Z7039,Z3049,Z3049⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),Z4518,(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u93 Z1532 93),Z5444,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u112 (R u109 Z2357 109) 112),Z6570,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,⟨Z3393,Z7206,Z3393,Z3393⟩⟩,⟨⟨Z1042,(R Z5074 u84 84),Z1042,Z1042⟩,⟨Z1818,Z5601,Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R Z6794 u4 4),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3651,Z7506,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4154,Z7742,(R u65 Z69 65)⟩,⟨Z1307,(R (R Z5227 u79 79) u103 103),Z1307,Z1307⟩,⟨Z2030,(R Z5954 u4 4),Z2030,Z2030⟩,⟨(R u113 Z2934 113),Z6918,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4370,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u12 Z1429 12),(R Z5340 u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2230,Z6258,Z2230,Z2230⟩,⟨Z3076,Z7084,Z3076,Z3076⟩⟩,⟨⟨(R u80 Z712 80),Z4562,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5474,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z6719 u4 4),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R u112 (R Z2482 u111 111) 112) u128 128)⟩,⟨Z3462,Z7249,Z3462,Z3462⟩⟩,⟨⟨Z1132,Z5095,Z1132,Z1132⟩,⟨Z1848,Z5640,Z1848,Z1848⟩,⟨(R Z2649 u56 56),(R Z6813 u4 4),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3690,Z7527,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4199 u79 79),Z7820,(R u65 Z127 65)⟩,⟨Z1356,(R Z5252 u79 79),Z1356,Z1356⟩,⟨Z2145,(R Z6022 u4 4),Z2145,Z2145⟩,⟨Z2985,Z6957,Z2985,Z2985⟩⟩,⟨⟨(R u12 Z475 12),Z4415,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1470 29),(R (R Z5365 u84 84) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2263 u48 48),Z6378,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7112,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z894,(R Z4626 u103 103),Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5524 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6739 u4 4),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3536,Z7314,Z3536,Z3536⟩⟩,⟨⟨Z1155,Z5128,Z1155,Z1155⟩,⟨Z1865,(R Z5684 u103 103),Z1865,Z1865⟩,⟨(R u113 Z2726 113),(R Z6834 u4 4),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3741,Z7548,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4230 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1386,(R (R Z5277 u79 79) u103 103),Z1386,Z1386⟩,⟨Z2174,Z6102,Z2174,Z2174⟩,⟨(R Z3020 u63 63),Z6987,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨(R u12 Z516 12),Z4471,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5400 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2312 45),Z6470,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3277 64),Z7145,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z962,Z4722,Z962,Z962⟩,⟨Z1761,(R Z5551 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2549 113),(R Z6758 u4 4),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,Z7380,Z3614,Z3614⟩⟩,⟨⟨Z1192,(R Z5166 u103 103),Z1192,Z1192⟩,⟨Z1943,(R Z5730 u103 103),Z1943,Z1943⟩,⟨Z2777,(R Z6857 u4 4),Z2777,Z2777⟩,⟨Z3853,Z7634,Z3853,Z3853⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28262 ok28262)
