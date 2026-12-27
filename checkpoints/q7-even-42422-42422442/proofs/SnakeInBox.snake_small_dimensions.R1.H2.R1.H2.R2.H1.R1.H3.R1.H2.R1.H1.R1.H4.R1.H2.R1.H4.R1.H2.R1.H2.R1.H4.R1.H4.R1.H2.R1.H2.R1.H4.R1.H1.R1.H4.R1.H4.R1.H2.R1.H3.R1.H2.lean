import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s39260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 8707836070477622345764) (lf 57349)) (node (lf 30239724216359) (lf 8264852999531353325596) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369609413) (lf 9371864829330008408128) (lf 15369609413) (lf 15369609413)) (node (lf 7315693637) (lf 1062977065811017832) (lf 7315693637) (lf 7315693637))) (node (node (lf 13356032135) (lf 774708756574732316) (lf 1071986461069115440) (lf 13356032135)) (node (lf 59926672416805) (lf 6420241643651337650206) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 1130534357749841932) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 7969876220142187741192) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745353871) (lf 918826688060915747) (lf 1153055659521900632) (lf 11745353871)) (node (lf 7852171285) (lf 8264952085320225423400) (lf 7852171285) (lf 7852171285)) (node (lf 65426780905495) (lf 1044920335768289302) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896665) (lf 8781388847497343172622) (lf 16577896665) (lf 16577896665))) (node (node (lf 253979) (lf 1144013269854748707) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 8264952088618760306734) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 138004547862576) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 891795194289455126) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3473761) (lf 1062940778772693030) (lf 1204363)) (node (lf 8486322024707362447522) (lf 7379472334386467536924) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8486466154191170060422) (lf 698140414741495816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 140754334613612) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 918841536836894748) (lf 1098986069003206724) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 9371729702649489375262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 137998239399950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976881) (lf 1153052355618258952) (lf 7449976881) (lf 7449976881))) (node (node (lf 29139004465171) (lf 900814494413422636) (lf 29139004465171) (lf 29139004465171)) (node (lf 7986405399) (lf 9371846801737359360040) (lf 7986405399) (lf 7986405399)) (node (lf 9076798002144061571222) (lf 1130511269615927332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852630077) (lf 1153030365788028942) (lf 7852630077) (lf 7852630077))) (node (node (lf 1302559) (lf 1144014371850010678) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 7896125293534955274286) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 1130531062973005892) (lf 17114587351) (lf 17114587351)) (node (lf 3227941) (lf 140747555340310) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3178869) (lf 1062940778772955174) (lf 4630814725)) (node (lf 26940786647049) (lf 7896017197248293535772) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166948361) (lf 1130531058946473992) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 8559955857719852957704) (lf 16577781959) (lf 16577781959))) (node (node (lf 11610988677) (lf 810734798842003486) (lf 1098987168514834502) (lf 11610988677)) (node (lf 131403384938639) (lf 7896071241543333707806) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448841) (lf 85222083657748) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 76971183046668) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691241495) (lf 878300895061114926) (lf 3691241495) (lf 3691241495)) (node (lf 3691421737) (lf 7084360466799689891884) (lf 3691421737) (lf 3691421737)) (node (lf 15101272265) (lf 140754334023716) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099197104318) (lf 738671708118220820) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15101075613) (lf 918844288233209928) (lf 15101075613) (lf 15101075613)) (node (lf 12953575599) (lf 9371810779537410097204) (lf 12953575599) (lf 12953575599)) (node (lf 17248821465) (lf 1130533262130511942) (lf 17248821465) (lf 17248821465)) (node (lf 3178809) (lf 8560036937906308562980) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4764803079) (lf 3441021) (lf 1107994367903711280) (lf 4764803079)) (node (lf 1044928033423917192) (lf 8265042150715703230492) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502109321) (lf 1130494775330652172) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 8560027915313891016712) (lf 15906726059) (lf 15906726059))) (node (node (lf 1215997190170861578) (lf 1008913529518686238) (lf 1098997064119550032) (lf 1215997190170861578)) (node (lf 11215908654132681343016) (lf 7379472340983537303592) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16443449493) (lf 1130537656821645332) (lf 16443449493) (lf 16443449493)) (node (lf 16577880279) (lf 8560262104693537964044) (lf 16577880279) (lf 16577880279))) (node (node (lf 963870385950048390) (lf 1144021519413788718) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 417835) (lf 9371810775139363586092) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 1130534359494672422) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 1153040261795479572) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414891845003001860) (lf 1144026468625399884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 7527172402059630149686) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 134150821412944) (lf 1876163) (lf 1876163)) (node (lf 3260741) (lf 8707745998485074772004) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548875) (lf 3490135) (lf 8781695104366632828964) (lf 548875)) (node (lf 88859811084653856798556166) (lf 6641584557038233780252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 8265060189303468556360) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 1099005862830047336) (lf 6778560549) (lf 6778560549))) (node (node (lf 11342520455) (lf 810733699330375708) (lf 1099009158747635760) (lf 11342520455)) (node (lf 90673421184014633310388236) (lf 7379472335485979164702) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114947140) (lf 1130485979371716622) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735147) (lf 7969885227341442498568) (lf 8523735147) (lf 8523735147))) (node (node (lf 1155209) (lf 1008898681950502947) (lf 9076870070726705397868) (lf 1155209)) (node (lf 134702859460757) (lf 7527091329569755938856) (lf 134702859460757) (lf 134702859460757)) (node (lf 122610110881991) (lf 1071941933532561430) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248985321) (lf 882783596853985294) (lf 17248985321) (lf 17248985321))) (node (node (lf 1269899) (lf 864791194952532022) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 7527091332868290822190) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 138005084799024) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 1107967979624464406) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3162467) (lf 7305793449980110340134) (lf 1597587)) (node (lf 1384489) (lf 9371720694350722990108) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 1130494775062216712) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 1130538762775740532) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957888517) (lf 1008895937198424092) (lf 8707836088069808390212) (lf 24740957888517)) (node (lf 26941189316623) (lf 7527082316872943042590) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040681615) (lf 1062934733740933134) (lf 16040681615) (lf 16040681615)) (node (lf 7315726417) (lf 6051207673089068548108) (lf 7315726417) (lf 7315726417))) (node (node (lf 10182836931262867980292) (lf 918828887084392492) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 8265105207707556298792) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 137999715794980) (lf 1777753) (lf 1777753)) (node (lf 208914457788476) (lf 8560262105793049591822) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10671546511) (lf 918839888039215168) (lf 10671546511) (lf 10671546511)) (node (lf 1564735) (lf 9371909855430677545006) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 1130534361507938372) (lf 17114587295) (lf 17114587295)) (node (lf 3162407) (lf 8707908120375079010326) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 9076861025044543668262) (lf 13221568645)) (node (lf 57727112224777) (lf 7379517370382741323804) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 1130534357481406472) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 675614714117668872) (lf 7047028777) (lf 7047028777))) (node (node (lf 13758734477) (lf 878301993499017246) (lf 8707836089169320017990) (lf 13758734477)) (node (lf 1071961176664260750) (lf 7896107270340352737310) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 891797948303196180) (lf 1728595) (lf 1728595)) (node (lf 2007283) (lf 7969876222341210996748) (lf 2007283) (lf 2007283))) (node (node (lf 47832446984211) (lf 864786796906020910) (lf 47832446984211) (lf 47832446984211)) (node (lf 450601) (lf 8264952087519248678956) (lf 450601) (lf 450601)) (node (lf 761939) (lf 1130511269750145062) (lf 761939) (lf 761939)) (node (lf 17248821441) (lf 1153011674492731412) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 1008916274136809507) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 9371846808334429126708) (lf 12819292319) (lf 12819292319)) (node (lf 827459) (lf 1107994370387132486) (lf 827459) (lf 827459)) (node (lf 3473723) (lf 891802890870849572) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617434119) (lf 3359103) (lf 129749620490288) (lf 2617434119)) (node (lf 3154485291) (lf 9371864809538799108124) (lf 3154485291) (lf 3154485291)) (node (lf 972888033719779464) (lf 1130511268005314572) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941613) (lf 747672310303211528) (lf 1941613) (lf 1941613))) (node (node (lf 1171595) (lf 774711505823563816) (lf 1071984262045827152) (lf 1171595)) (node (lf 12148170899) (lf 9371720700947792756776) (lf 12148170899) (lf 12148170899)) (node (lf 16443285653) (lf 1130493676490096662) (lf 16443285653) (lf 16443285653)) (node (lf 17114783927) (lf 6051198666989325418510) (lf 17114783927) (lf 17114783927))) (node (node (lf 188437) (lf 878307492533633076) (lf 188437) (lf 188437)) (node (lf 1548459) (lf 9371846803936382615596) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 140754334040102) (lf 1728667) (lf 1728667)) (node (lf 3383707) (lf 738672805482364950) (lf 3383707) (lf 3383707))) (node (node (lf 125905692598437) (lf 1144031966183538774) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 7896125297933001785398) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 17181925456) (lf 1892547) (lf 1892547)) (node (lf 3211591) (lf 7969885242734605287460) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 9076861023945032040484) (lf 1138821)) (node (lf 96218610196615) (lf 7527028272577902870556) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 9371954905720602493000) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 140754334580840) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261111941) (lf 864776894858919964) (lf 8560181070686570725444) (lf 110512261111941)) (node (lf 130303739125925) (lf 9371720695450234617886) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 1130494775464869902) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 1044909887320621064) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 1144006675268616232) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319574676) (lf 7379562412976084877352) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116164807) (lf 1130538756467507222) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999134952) (lf 882783597659455502) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10478164998020038606868) (lf 900819985864613942) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 7527136368864564609070) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 17181925424) (lf 6510338079) (lf 6510338079)) (node (lf 3359007) (lf 8560172038198548529174) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 8707745999584586399782) (lf 1409359877)) (node (lf 57727112241189) (lf 7379481341585722294300) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 1130511267736879112) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 7231763262812585050120) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797112474035109892) (lf 1144000075715338268) (lf 8707908145663846449220) (lf 9887797112474035109892)) (node (lf 25841409253391) (lf 7084369466302363254814) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040845455) (lf 1130538755930636302) (lf 16040845455) (lf 16040845455)) (node (lf 1657385143260479568) (lf 7305649320498383061004) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 99516339626117) (lf 1008900885470511148) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 6715398563727063498796) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 1044925283906158628) (lf 6510288969) (lf 6510288969)) (node (lf 1720444884563640382) (lf 675621311187435540) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 8191210140077751713934) (lf 963875879145463872) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 7527091336166825705524) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 140754334285892) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309863) (lf 1153052356557783062) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3277175) (lf 972885277557686320) (lf 11074183301)) (node (lf 7046766601) (lf 9371765730346996776988) (lf 7046766601) (lf 7046766601)) (node (lf 99135754527527676485861384) (lf 140747891343368) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241481) (lf 7969669054559328321544) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552966797) (lf 900806791725080606) (lf 9076843028238220197958) (lf 112711552966797)) (node (lf 35737416622125) (lf 8265060166213724373022) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309215443) (lf 972862741596012564) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 7969885229540465754124) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782145171) (lf 900827139535339566) (lf 118209782145171) (lf 118209782145171)) (node (lf 532521) (lf 7527091331768779194412) (lf 532521) (lf 532521)) (node (lf 12765570287955020955674) (lf 137999850012710) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3195139) (lf 7969876226739257507860) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 1144024269602144328) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 8265105214304626065460) (lf 17114325151) (lf 17114325151)) (node (lf 843811) (lf 118757658394704) (lf 843811) (lf 843811)) (node (lf 3375425) (lf 1062939679261065252) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 1044953867785797680) (lf 10134560903)) (node (lf 11745452171) (lf 6346436652957855711262) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296242312) (lf 137998105182220) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 892973) (lf 882780298319101960) (lf 892973) (lf 892973))) (node (node (lf 1302671) (lf 810740302842593320) (lf 140753326932048) (lf 1302671)) (node (lf 16308920467) (lf 7527055300772736909352) (lf 16308920467) (lf 16308920467)) (node (lf 1098997070428668052) (lf 882790749182656534) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 140204310421687) (lf 8781325797102559870990) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 729111) (lf 918841538447507508) (lf 729111) (lf 729111)) (node (lf 1564843) (lf 8265105209906579554348) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 138001997414448) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 7969732112650693017622) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 6346391615862070296604) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953832472922519257092) (lf 9371909859828724056118) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925283) (lf 1130533263338471512) (lf 1925283) (lf 1925283)) (node (lf 3342663) (lf 972867685371740196) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 891803990382477350) (lf 1138823)) (node (lf 100617059360903) (lf 6420241642551826022428) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 9371954913417183887446) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 1099008061853302892) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 900805692213452828) (lf 1153030369411907652) (lf 1006739467)) (node (lf 846771849111306380) (lf 7379481342685233922078) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886822541) (lf 1130511268139532302) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 8781623031379431981064) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 810742501865848876) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 9371810772940340330536) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 1130494776941264932) (lf 135804653068439) (lf 135804653068439)) (node (lf 140753864818904) (lf 1153029266276384782) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 14832345237) (lf 963877534855512118) (lf 14832345237) (lf 14832345237)) (node (lf 499741) (lf 7527172397661583638574) (lf 499741) (lf 499741)) (node (lf 15101321431) (lf 138001863278660) (lf 15101321431) (lf 15101321431)) (node (lf 3490079) (lf 7969885235038023893014) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 8560181054193896308774) (lf 2483134469)) (node (lf 2751782921) (lf 9371729701549977747484) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852101) (lf 137997836746760) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 7231790284410349322248) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758472331) (lf 774708756708950046) (lf 1153051260133146692) (lf 13758472331)) (node (lf 91277957943850287122169870) (lf 8264961087021922041886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130856783528078) (lf 738675560972320788) (lf 130856783528078) (lf 130856783528078)) (node (lf 16577896691) (lf 9076536751577721241612) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733704834072708) (lf 1144008871808360492) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1107986125593821334) (lf 7895990184446622285868) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777879) (lf 1071946881670430756) (lf 1777879) (lf 1777879)) (node (lf 141304358953199) (lf 1153003977911222292) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1581215) (lf 1144019869408149568) (lf 1581215) (lf 1581215)) (node (lf 4228243487) (lf 7379562419573154644020) (lf 4228243487) (lf 4228243487)) (node (lf 15101321433) (lf 1130522267014070342) (lf 15101321433) (lf 15101321433)) (node (lf 3457325) (lf 7231871364596804927524) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3219847) (lf 108857020432432) (lf 1105927)) (node (lf 128104447385737) (lf 8265006121918684200988) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906183) (lf 698140415009931276) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925227) (lf 6125057697579801018376) (lf 1925227) (lf 1925227))) (node (node (lf 25840603750407) (lf 963857187447791646) (lf 1153055658313941062) (lf 25840603750407)) (node (lf 35737416605737) (lf 9371954882630858309662) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443400341) (lf 1062934734143586324) (lf 16443400341) (lf 16443400341)) (node (lf 69826975260727) (lf 972854491232206860) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782145159) (lf 1008901984982138926) (lf 118209782145159) (lf 118209782145159)) (node (lf 499739) (lf 7379562415175108132908) (lf 499739) (lf 499739)) (node (lf 2056413) (lf 1130531060959739942) (lf 2056413) (lf 2056413)) (node (lf 3318163) (lf 972858889278717972) (lf 3318163) (lf 3318163))) (node (node (lf 29140078370853) (lf 1008918473160097859) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559293) (lf 7527136373262611120182) (lf 17248559293) (lf 17248559293)) (node (lf 106994141370981130044981282) (lf 129752774836304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 711654507528044572) (lf 140751984590896) (lf 11208351879)) (node (lf 1417261) (lf 7084306415907579953182) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 1130531059214909452) (lf 1925323) (lf 1925323)) (node (lf 130307900154029) (lf 1044909887320358920) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222795) (lf 864783491928686632) (lf 1153049062452035672) (lf 11745222795)) (node (lf 7852171315) (lf 7084360464600666636328) (lf 7852171315) (lf 7852171315)) (node (lf 65426915254343) (lf 85222218137622) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805189939383) (lf 7305649321597894688782) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 729097) (lf 1008905279020367907) (lf 729097) (lf 729097)) (node (lf 1466523) (lf 7084360467899201519662) (lf 1466523) (lf 1466523)) (node (lf 761933) (lf 138003205521456) (lf 761933) (lf 761933)) (node (lf 3293453) (lf 1153011674626949142) (lf 3293453) (lf 3293453))) (node (node (lf 8412490009117514285188) (lf 7084261378811794538524) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758963909) (lf 8265042170506912530496) (lf 13758963909) (lf 13758963909)) (node (lf 7852597349) (lf 1130537661385048152) (lf 7852597349) (lf 7852597349)) (node (lf 3375437) (lf 1098968476817162276) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 9076770951952484466724) (lf 548869)) (node (lf 30239321546759) (lf 9371657643955939688476) (lf 30239321546759) (lf 30239321546759)) (node (lf 13758931077) (lf 8265105220901695832128) (lf 13758931077) (lf 13758931077)) (node (lf 7315693605) (lf 1130533264412213352) (lf 7315693605) (lf 7315693605))) (node (node (lf 1122313) (lf 783715955829489692) (lf 1099008059235991600) (lf 1122313)) (node (lf 59926672416781) (lf 6641602572536254922782) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 1130537656284774412) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833036972) (lf 8560172030501967134728) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 9597722761) (lf 918826693899681832) (lf 8781713156148537688168) (lf 9597722761)) (node (lf 64324987297813) (lf 9371756729744811786280) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 1130531059885998102) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249001705) (lf 9002749776382260445198) (lf 17249001705) (lf 17249001705))) (node (node (lf 1286299) (lf 1144013272338382900) (lf 1286299) (lf 1286299)) (node (lf 9224227824150015983770) (lf 9371756733043346669614) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 130852286480432) (lf 15101304989) (lf 15101304989)) (node (lf 3424537) (lf 972859988790083606) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3490145) (lf 1098969576328527910) (lf 1335435)) (node (lf 8486285992611741450374) (lf 7527046286976412385308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 738675560167014408) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 1108016360619688046) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 963859940924637212) (lf 1107993268392165444) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 6715425577628246376478) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097415308) (lf 972862741193359374) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449944145) (lf 1153055654153191432) (lf 7449944145) (lf 7449944145))) (node (node (lf 1946329093) (lf 900814488306475052) (lf 1946329093) (lf 1946329093)) (node (lf 65424633258023) (lf 7896125290236420390952) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076770979996205891734) (lf 891802896575283236) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208914994790492) (lf 972855590743834638) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10551960965571011592206) (lf 1144014369366499382) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 8265060175009817395246) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 1062957274601717828) (lf 14967038111) (lf 14967038111)) (node (lf 3260709) (lf 8560262110191096102934) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3195253) (lf 140748629082150) (lf 9463472261)) (node (lf 57727649128485) (lf 8264952078723155656732) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 1062934733338279944) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 8707529810309797806088) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758472325) (lf 878300893987373086) (lf 1107994367903793222) (lf 13758472325)) (node (lf 855780147877691534) (lf 8265006123018195828766) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223437) (lf 137998641790996) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 972854491231944716) (lf 2007157) (lf 2007157))) (node (node (lf 5838725143) (lf 819750800632234030) (lf 5838725143) (lf 5838725143)) (node (lf 450613) (lf 7379508371979579588652) (lf 450613) (lf 450613)) (node (lf 1843417) (lf 91269867372582) (lf 1843417) (lf 1843417)) (node (lf 9408965512754617893054) (lf 7969732111551181389844) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1843393) (lf 963880277192015907) (lf 1843393) (lf 1843393)) (node (lf 12953575583) (lf 7527172400960118521908) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942040) (lf 1071965573368102982) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211577) (lf 8781397866791225835556) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1543626759) (lf 3473789) (lf 140750776483888) (lf 1543626759)) (node (lf 127554691580040) (lf 9371846795140289593372) (lf 127554691580040) (lf 127554691580040)) (node (lf 128106595131529) (lf 85221546786828) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 1153011673687425032) (lf 16040943819) (lf 16040943819))) (node (node (lf 1215997190170861574) (lf 1144003926154002462) (lf 1108004263508508752) (lf 1215997190170861574)) (node (lf 1466419) (lf 7527046293573482151976) (lf 1466419) (lf 1466419)) (node (lf 16443482309) (lf 1130538756333289492) (lf 16443482309) (lf 16443482309)) (node (lf 16577880247) (lf 8707836057283482812428) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870386419851398) (lf 819754099167117364) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11584834534455200006170) (lf 7527172396562072010796) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826971) (lf 1130537658029604902) (lf 1826971) (lf 1826971)) (node (lf 3482023) (lf 9003074038853966594068) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414894044026257412) (lf 1008923970718318659) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 7896107283534492270646) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 138005084799056) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 9076680879959936892964) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548883) (lf 3211609) (lf 9003056033251550101540) (lf 548883)) (node (lf 88859811120682653817520134) (lf 6715371533333206204444) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504451858498) (lf 9371864833728054919240) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906709733) (lf 1130537662458789992) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490004103) (lf 819744752848519196) (lf 140753461166128) (lf 13490004103)) (node (lf 90673421238059478307651596) (lf 7527046288075924013086) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344237589254090412032012) (lf 738675560569667598) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735087) (lf 8560181037701221892104) (lf 8523735087) (lf 8523735087))) (node (node (lf 9530605704) (lf 1008898686447255592) (lf 9076897092324469669996) (lf 9530605704)) (node (lf 134702322458773) (lf 7896026211044618059816) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 1130534358420930582) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248985305) (lf 78070694674446) (lf 17248985305) (lf 17248985305))) (node (node (lf 1286173) (lf 864791188510081078) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 7896026214343152943150) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 135250333057072) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 140747555078166) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 882796791798988838) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 6641611578635998052380) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 85221278351368) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 140753864188020) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143932933) (lf 1008892084880957468) (lf 9002983993249698086980) (lf 42333143932933)) (node (lf 61026184060967) (lf 7896017198347805163550) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040845511) (lf 1130533258372415502) (lf 16040845511) (lf 16040845511)) (node (lf 7315726385) (lf 6125057699778824273932) (lf 7315726385) (lf 7315726385))) (node (node (lf 99516339626131) (lf 918841537910636588) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 9371909852132142661672) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348809) (lf 972867689868099620) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711431637323710524) (lf 8707836058382994440206) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 12819095703) (lf 918839882200670272) (lf 12819095703) (lf 12819095703)) (node (lf 4362592311) (lf 9371954891426951331886) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1130537660042870852) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 1153049058022850582) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3342709) (lf 1153051258119880742) (lf 10000375941)) (node (lf 3288670217) (lf 7527091322972686172188) (lf 3288670217) (lf 3288670217)) (node (lf 57730333745161) (lf 1130537656016338952) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282128667113555558440) (lf 7231799291609604079624) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95118293049477) (lf 864780749256523806) (lf 8781623065464292442182) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 8265042151815214858270) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761491) (lf 1130512368053829652) (lf 1761491) (lf 1761491)) (node (lf 16443662517) (lf 8560172032700990390284) (lf 16443662517) (lf 16443662517))) (node (node (lf 47832447049751) (lf 864786790463569966) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362510377) (lf 9371756731943835041836) (lf 4362510377) (lf 4362510377)) (node (lf 761883) (lf 891803996086911014) (lf 761883) (lf 761883)) (node (lf 141304291655872) (lf 972858889278455828) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 352291) (lf 1008916274136809539) (lf 352291) (lf 352291)) (node (lf 17114325175) (lf 7896125296833490157620) (lf 17114325175) (lf 17114325175)) (node (lf 827427) (lf 1130538759688732742) (lf 827427) (lf 827427)) (node (lf 3506491) (lf 90165322580004) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 130849266335792) (lf 4764917767)) (node (lf 11745468587) (lf 8265105201110486532124) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 891797947766325260) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 893035) (lf 7969741112153366380552) (lf 893035) (lf 893035))) (node (node (lf 11745222791) (lf 878296496611885096) (lf 1108013059601662032) (lf 11745222791)) (node (lf 16308936883) (lf 6641611585233067819048) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269854691524) (lf 747682760361295894) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577781975) (lf 6051207674188580175886) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972877333) (lf 900818892459933748) (lf 5972877333) (lf 5972877333)) (node (lf 1548443) (lf 7896125292435443646508) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 107762541953072) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 7231862349700968775702) (lf 3178761) (lf 3178761))) (node (node (lf 99517145063557) (lf 1144037461594194016) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 8265060179407863906358) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 1044953871208480856) (lf 1892515) (lf 1892515)) (node (lf 3227975) (lf 8560181053094384680996) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1153051257985663012) (lf 1204357)) (node (lf 127005338443943) (lf 7895963154052764991516) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504384708614) (lf 8265105227498765598796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443613413) (lf 1071986461069115419) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490266249) (lf 878307490923020316) (lf 8707755023276515573828) (lf 13490266249)) (node (lf 103915460010125) (lf 6641611579735509680158) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 85221681004558) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 140746615816200) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 1144021519011135528) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 7527136365566029725736) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 140747891458070) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999134936) (lf 7969876223440722624526) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 10478164998020038606860) (lf 900827140072210486) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499765) (lf 7896071250339426730030) (lf 499765) (lf 499765)) (node (lf 8523604055) (lf 891820488761327684) (lf 8523604055) (lf 8523604055)) (node (lf 3408159) (lf 8707745990788493377558) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 1153029267886997542) (lf 2483101701)) (node (lf 3288670247) (lf 7527055294175667142684) (lf 3288670247) (lf 3288670247)) (node (lf 57730333745223) (lf 891797947497889800) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 7969633025762309292040) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121270128132100) (lf 1144021518205829148) (lf 8781695121958818873412) (lf 9887797121270128132100)) (node (lf 34637770711055) (lf 7379517371482252951582) (lf 34637770711055) (lf 34637770711055)) (node (lf 130856783528134) (lf 140754333843470) (lf 130856783528134) (lf 130856783528134)) (node (lf 1657385143260479536) (lf 738667310071709708) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10537312389) (lf 1008900880973979692) (lf 10537312389) (lf 10537312389)) (node (lf 855784546461073558) (lf 7084333445201925619756) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1549291054346977352) (lf 1130531060825522212) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1720444884563509310) (lf 675621313334919188) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302685) (lf 1008911880586788928) (lf 1302685) (lf 1302685)) (node (lf 4228309039) (lf 7896026217641687826484) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 108862053679174) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326247) (lf 1153055655092715542) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3342711) (lf 1044942872669356080) (lf 13221666949)) (node (lf 92919941079177) (lf 7379562406379015110684) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125765) (lf 140754333794312) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241449) (lf 8559964864919107715080) (lf 15638241449) (lf 15638241449))) (node (node (lf 7527046286980775231620) (lf 900827138461597726) (lf 1153049061244076102) (lf 7527046286980775231620)) (node (lf 3288719405) (lf 9371864810638310735902) (lf 3288719405) (lf 3288719405)) (node (lf 14564352197) (lf 1130522263658627092) (lf 14564352197) (lf 14564352197)) (node (lf 2007221) (lf 8560181039900245147660) (lf 2007221) (lf 2007221))) (node (node (lf 100615985488007) (lf 918829986596020270) (lf 100615985488007) (lf 100615985488007)) (node (lf 1405158271735988264) (lf 7896026213243641315372) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1827037) (lf 972868789379727398) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 8560172037099036901396) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 963882476215304259) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 9371909858729212428340) (lf 1581121) (lf 1581121)) (node (lf 876611) (lf 138003205521488) (lf 876611) (lf 876611)) (node (lf 3408193) (lf 1071946878650023972) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 1062968266563715120) (lf 11208302727)) (node (lf 15772016811) (lf 6420223629252828135454) (lf 15772016811) (lf 15772016811)) (node (lf 1679563) (lf 972862741059141644) (lf 1679563) (lf 1679563)) (node (lf 7315497005) (lf 891787497708060680) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433743) (lf 810740296400142376) (lf 140753863868496) (lf 1433743)) (node (lf 8929043885775664726162) (lf 8264925063722461151272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269451923604) (lf 1130511268676403222) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 135805995245751) (lf 6125057700878335901710) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 172041) (lf 963869282075574307) (lf 172041) (lf 172041)) (node (lf 1564827) (lf 9371909854331165917228) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 10402529328) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 8560027923010472411158) (lf 3178765) (lf 3178765))) (node (node (lf 125906229502117) (lf 6420178592157042720796) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 9371954895824997842998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 1071975468972752984) (lf 1990851) (lf 1990851)) (node (lf 3408201) (lf 1044925280483409956) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 91264834207782) (lf 1204359)) (node (lf 127005875364007) (lf 6641602571436743295004) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 138003205521435) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 1130537662727225452) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 900827138327379996) (lf 972885277557784644) (lf 9597722763)) (node (lf 1062952877763674276) (lf 7527055295275178770462) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464516) (lf 891797947900542990) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1144045712696983726) (lf 1153040260990173192) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7748434236364146507923) (lf 819749701120606252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405335) (lf 7527172394363048755240) (lf 3691405335) (lf 3691405335)) (node (lf 135804116066455) (lf 90170355744804) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 891790796914212878) (lf 2089211) (lf 2089211))) (node (node (lf 12684861581) (lf 1008906383028650038) (lf 12684861581) (lf 12684861581)) (node (lf 12953559221) (lf 7896107279136445759534) (lf 12953559221) (lf 12953559221)) (node (lf 1843423) (lf 972885282054144068) (lf 1843423) (lf 1843423)) (node (lf 3522847) (lf 1153030366324899862) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 1153030367398641702) (lf 4630618117)) (node (lf 7046766631) (lf 7084360458003596869660) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874309) (lf 972862740790706184) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 7305577260705321746440) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049483) (lf 878296495940796446) (lf 972886377069412422) (lf 95118293049483)) (node (lf 131403384971431) (lf 9371765731446508404766) (lf 131403384971431) (lf 131403384971431)) (node (lf 130856783495310) (lf 1130493676355878932) (lf 130856783495310) (lf 130856783495310)) (node (lf 16443662547) (lf 1153011673955860492) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 1144021519279570988) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 8264925065921484406828) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509769) (lf 1130537657895387172) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445881521099734106334) (lf 6125057704176870785044) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1843359) (lf 1144019866924638272) (lf 1843359) (lf 1843359)) (node (lf 8523341871) (lf 7527136372163099492404) (lf 8523341871) (lf 8523341871)) (node (lf 17248821471) (lf 1044943975603830854) (lf 17248821471) (lf 17248821471)) (node (lf 3359023) (lf 7305658340891777351716) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 972886377069330480) (lf 1006706695)) (node (lf 92919873962120) (lf 9371810766343270563868) (lf 92919873962120) (lf 92919873962120)) (node (lf 119310502125705) (lf 738675560435449868) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449976939) (lf 738665108900970504) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448981879698046982) (lf 963877533244899358) (lf 1044953867785797712) (lf 9961448981879698046982)) (node (lf 3288703017) (lf 6420241649148895789096) (lf 3288703017) (lf 3288703017)) (node (lf 14832836757) (lf 1130533258775068692) (lf 14832836757) (lf 14832836757)) (node (lf 69826975031351) (lf 1044912086343876620) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 819742003734659206) (lf 1008901980485607470) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516147) (lf 7527136367765052981292) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 1062940781927301158) (lf 1810587) (lf 1810587)) (node (lf 3326211) (lf 1044916484390387732) (lf 3326211) (lf 3326211))) (node (node (lf 88253503491431971867082756) (lf 1008918479804039244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922748) (lf 7896071254737473241142) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892581) (lf 138004547862608) (lf 1892581) (lf 1892581)) (node (lf 3178821) (lf 882795692287361060) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 878288799225069596) (lf 1062977062656868400) (lf 13355835527)) (node (lf 24741897609229) (lf 7379454321087469649950) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663115) (lf 1062934733606715404) (lf 1663115) (lf 1663115)) (node (lf 130307497500845) (lf 140746615554056) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911367) (lf 900812289282998307) (lf 9076861052532334362712) (lf 96217938911367)) (node (lf 64324987412517) (lf 7379508369780556333096) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 137998776270870) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372058511608756486326) (lf 738668409583337486) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1261056275651919880) (lf 1008905283517022260) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 2056371) (lf 7379508373079091216430) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 127553751547952) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 747680004737122326) (lf 3162383) (lf 3162383))) (node (node (lf 8412526037914533249156) (lf 7379409283991684235292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342661) (lf 9371846814931498893376) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 1108004265991782488) (lf 7047258181) (lf 7047258181)) (node (lf 3457357) (lf 1107975676206120996) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 1153040262869221412) (lf 90119)) (node (lf 88858040197222780681601030) (lf 6346436651858344083484) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369543813) (lf 9371909865326282195008) (lf 15369543813) (lf 15369543813)) (node (lf 7852564549) (lf 1071984265065775208) (lf 7852564549) (lf 7852564549))) (node (node (lf 4899282953) (lf 878297595318222876) (lf 1108015258624950320) (lf 4899282953)) (node (lf 59926403915789) (lf 6715389548831227346974) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 140754333827084) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307430383788) (lf 1153029265873731592) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1171597) (lf 918841537642201128) (lf 9076861061328427384936) (lf 1171597)) (node (lf 99517816152213) (lf 7084369471799921393704) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 1062934734277804054) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249001689) (lf 9076536752677232869390) (lf 17249001689) (lf 17249001689))) (node (node (lf 1302683) (lf 1144013269854871604) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 7084369475098456277038) (lf 1548349) (lf 1548349)) (node (lf 1810637) (lf 138004682096688) (lf 1810637) (lf 1810637)) (node (lf 3375389) (lf 1062931982679670806) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3514795) (lf 1107976775717486630) (lf 1597579)) (node (lf 8486322021408760414342) (lf 7895981168451274506268) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 1130493675550572552) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 1130538762373087342) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 963856087936163868) (lf 140750642348100) (lf 1155085)) (node (lf 1433647) (lf 7084360459103108497438) (lf 1433647) (lf 1433647)) (node (lf 16040681671) (lf 1044920335231418382) (lf 16040681671) (lf 16040681671)) (node (lf 7449944113) (lf 6051171644292049518604) (lf 7449944113) (lf 7449944113))) (node (node (lf 3557007381) (lf 900827139401121836) (lf 3557007381) (lf 3557007381)) (node (lf 65424633258007) (lf 8265060171711282511912) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061472918) (lf 1130512369127571492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 208914994790460) (lf 1044913185855504398) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10551960982613777399830) (lf 900825483422752832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 9371864819434403758126) (lf 12684992669) (lf 12684992669)) (node (lf 2089183) (lf 1130533261996294212) (lf 2089183) (lf 2089183)) (node (lf 3309861) (lf 8707836062781040951318) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3228021) (lf 8560262118987189125158) (lf 10000343173)) (node (lf 2751766537) (lf 9371756723147742019612) (lf 2751766537) (lf 2751766537)) (node (lf 57730333810761) (lf 1130533257969762312) (lf 57730333810761) (lf 57730333810761)) (node (lf 15503777959) (lf 1153002877594271752) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611119757) (lf 819744752982736926) (lf 140750776565830) (lf 11611119757)) (node (lf 1071961176664260774) (lf 9371810767442782191646) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223433) (lf 882790749048438804) (lf 6510223433) (lf 6510223433)) (node (lf 7852679221) (lf 140746883989516) (lf 7852679221) (lf 7852679221))) (node (node (lf 5838921751) (lf 878301994572759086) (lf 5838921751) (lf 5838921751)) (node (lf 4362526761) (lf 7527082324569524437036) (lf 4362526761) (lf 4362526761)) (node (lf 1777865) (lf 137999849750566) (lf 1777865) (lf 1777865)) (node (lf 17249067233) (lf 8560027921910960783380) (lf 17249067233) (lf 17249067233))) (node (node (lf 123158188507292) (lf 963880277192015939) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114341567) (lf 7896107282434980642868) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 1130534361642156102) (lf 843877) (lf 843877)) (node (lf 3359035) (lf 1153012775078117412) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 118753162035248) (lf 2617368583)) (node (lf 127554691563656) (lf 7896125283639350624284) (lf 127554691563656) (lf 127554691563656)) (node (lf 128107668906121) (lf 137998104920076) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 747672308155727880) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 1144001175226966046) (lf 140751984590928) (lf 10671480971)) (node (lf 3691421747) (lf 7895981175048344272936) (lf 3691421747) (lf 3691421747)) (node (lf 14832672917) (lf 140754333892628) (lf 14832672917) (lf 14832672917)) (node (lf 17114783975) (lf 1153040261258608652) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026205551422750854) (lf 864790095440904244) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 7896107278036934131756) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1107976778201088038) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 9076861015148939018260) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 1008923977362178134) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 8265042165009354391606) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 138005219033168) (lf 1925351) (lf 1925351)) (node (lf 3342661) (lf 1153029267752779812) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 9076843009546522525732) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 7084306414808068325404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027664485213765386246) (lf 8265105225299742343240) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443580645) (lf 1108013062084804712) (lf 16443580645) (lf 16443580645))) (node (node (lf 11342520453) (lf 819740898585133084) (lf 891820483728162884) (lf 11342520453)) (node (lf 90673421238059478307602444) (lf 7895981169550786134046) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 1130493675953225742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718443) (lf 1153030365385375752) (lf 17114718443) (lf 17114718443))) (node (node (lf 1204243) (lf 1008898681950724136) (lf 1153055660864077932) (lf 1204243)) (node (lf 846776247694688404) (lf 8264961092519480180776) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311441649815) (lf 1130537656955863062) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443580633) (lf 972855590743572494) (lf 16443580633) (lf 16443580633))) (node (node (lf 33537050976269) (lf 878307492667850806) (lf 33537050976269) (lf 33537050976269)) (node (lf 532541) (lf 8264961095818015064110) (lf 532541) (lf 532541)) (node (lf 6510338135) (lf 138005219033136) (lf 6510338135) (lf 6510338135)) (node (lf 3490077) (lf 7305793441184017317910) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3309923) (lf 7969876236634862157862) (lf 1089541)) (node (lf 2751782949) (lf 6715398554930970476572) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852103) (lf 137997836484616) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 140754334679156) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217674757) (lf 1008913529384468508) (lf 9076770969544670511172) (lf 42334217674757)) (node (lf 34637904994319) (lf 8264952079822667284510) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966907023) (lf 1071941932995690510) (lf 14966907023) (lf 14966907023)) (node (lf 7315529777) (lf 738667307924226060) (lf 7315529777) (lf 7315529777))) (node (node (lf 10537312403) (lf 963864884028997667) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 9371954888128416448552) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 1130522264732368932) (lf 6510288983) (lf 6510288983)) (node (lf 2089087) (lf 1153040261392826382) (lf 2089087) (lf 2089087))) (node (node (lf 14966579351) (lf 963875879145439267) (lf 14966579351) (lf 14966579351)) (node (lf 4362592303) (lf 7084369478396991160372) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 1130538759554515012) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227943) (lf 9076861016248450646038) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3162487) (lf 891820483057057840) (lf 11074117765)) (node (lf 7046832169) (lf 7896026204447548293148) (lf 7046832169) (lf 7046832169)) (node (lf 99135754491495030974873608) (lf 1107970729612066824) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257865) (lf 7305586267904576503816) (lf 15638257865) (lf 15638257865))) (node (node (lf 112710479093893) (lf 864777994370547742) (lf 1153040265150922822) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 9371846796239801221150) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1990867) (lf 85222083919892) (lf 1990867) (lf 1990867)) (node (lf 16443662517) (lf 8707745985290935238668) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985488019) (lf 900815593925050414) (lf 100615985488019) (lf 100615985488019)) (node (lf 532533) (lf 7084369473998944649260) (lf 532533) (lf 532533)) (node (lf 778315) (lf 1130512369261789222) (lf 778315) (lf 778315)) (node (lf 3162371) (lf 140747420860436) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 1008916280780783688) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 8265060178308352278580) (lf 12819226783) (lf 12819226783)) (node (lf 942183) (lf 140750777180230) (lf 942183) (lf 942183)) (node (lf 3522875) (lf 972867685371478052) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 135247849717808) (lf 4765048839)) (node (lf 11611234443) (lf 9371909845535072895004) (lf 11611234443) (lf 11611234443)) (node (lf 8560262138234951729288) (lf 1130512367516958732) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742797) (lf 8560036922513145774088) (lf 7315742797) (lf 7315742797))) (node (node (lf 1171591) (lf 783718705078321192) (lf 1071986461069115472) (lf 1171591)) (node (lf 12282388627) (lf 6715398561528040243240) (lf 12282388627) (lf 12282388627)) (node (lf 990910679371776148) (lf 1130494776001740822) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16577781943) (lf 6124994650483552600078) (lf 16577781943) (lf 16577781943))) (node (node (lf 188425) (lf 918833290969448500) (lf 188425) (lf 188425)) (node (lf 2056381) (lf 8265060173910305767468) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 138001863180336) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 7305649325995941199894) (lf 3211529) (lf 3211529))) (node (node (lf 125906229469349) (lf 1144037459110920259) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 9371864823832450269238) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 1130531064315183192) (lf 1990891) (lf 1990891)) (node (lf 3260743) (lf 8707755005684329529380) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1153052357497307172) (lf 1335429)) (node (lf 100616656707719) (lf 8264898035527627112476) (lf 100616656707719) (lf 100616656707719)) (node (lf 14430052551) (lf 9371909871923351961676) (lf 14430052551) (lf 14430052551)) (node (lf 15906676933) (lf 1071986464089030764) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812293645844612) (lf 900805692213190684) (lf 9002902928456405270596) (lf 900812293645844612)) (node (lf 130304812884133) (lf 6715398556030482104350) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 137998239137806) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452463) (lf 8560262102494514708488) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 7896071247040891846696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 140754333909014) (lf 135804653068487) (lf 135804653068487)) (node (lf 135256306680024) (lf 8560172033800502018062) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10537312397) (lf 918834384642531382) (lf 10537312397) (lf 10537312397)) (node (lf 4094009373) (lf 8265006131814288850990) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 1130512371275055172) (lf 6376054815) (lf 6376054815)) (node (lf 3440927) (lf 1153029266813255702) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 891803991053746214) (lf 4630585349)) (node (lf 26940786663433) (lf 7895990175650529263644) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166964745) (lf 1130512367248523272) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 5534689829625983565832) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537246859) (lf 756694358199435294) (lf 1153049061109858372) (lf 10537246859)) (node (lf 61026049777679) (lf 7527091324072197799966) (lf 61026049777679) (lf 61026049777679)) (node (lf 122059348295822) (lf 698140415546802196) (lf 122059348295822) (lf 122059348295822)) (node (lf 1657385143260282928) (lf 7969732107153134878732) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12147990677) (lf 1008913530458210348) (lf 12147990677) (lf 12147990677)) (node (lf 1107989974220161190) (lf 7379481350381815316524) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272279) (lf 1062939682415673380) (lf 15101272279) (lf 15101272279)) (node (lf 1720444884026638398) (lf 7969669061156398088212) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12953313437) (lf 1008911876090257472) (lf 12953313437) (lf 12953313437)) (node (lf 4228309023) (lf 8264961099116549947444) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315920) (lf 138001997496390) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375405) (lf 1153056754604359702) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 1062957271447273520) (lf 13221798021)) (node (lf 128104447402149) (lf 7527136358968959959068) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 698136016963354636) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638012073) (lf 8707538817509052563464) (lf 15638012073) (lf 15638012073))) (node (node (lf 1171471) (lf 918821190502998046) (lf 9076861042636729712710) (lf 1171471)) (node (lf 3288719401) (lf 8265105202209998159902) (lf 3288719401) (lf 3288719401)) (node (lf 16443400389) (lf 1044920335634071572) (lf 16443400389) (lf 16443400389)) (node (lf 16443547829) (lf 8707754992490189996044) (lf 16443547829) (lf 16443547829))) (node (node (lf 118208171532423) (lf 918841538044854318) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 8264961094718503436332) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 1130522264866586662) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 7969885233938512265236) (lf 3227907) (lf 3227907))) (node (node (lf 1466531) (lf 963882483530252364) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702576) (lf 9371954894725486215220) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942147) (lf 127553751547984) (lf 942147) (lf 942147)) (node (lf 3506497) (lf 1098968476816900132) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 1098997064119550000) (lf 13355786375)) (node (lf 15771984011) (lf 6641584558137745408030) (lf 15771984011) (lf 15771984011)) (node (lf 15772262603) (lf 1130522263121756172) (lf 15772262603) (lf 15772262603)) (node (lf 7315693645) (lf 74772159791112) (lf 7315693645) (lf 7315693645))) (node (node (lf 96217938911371) (lf 819747502097350696) (lf 140753998102608) (lf 96217938911371)) (node (lf 1482805) (lf 9371729708147047514152) (lf 1482805) (lf 1482805)) (node (lf 1098999269854576788) (lf 891797948437413910) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 140204310323383) (lf 738668407435853838) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5972860937) (lf 963869287243235380) (lf 5972860937) (lf 5972860937)) (node (lf 2056383) (lf 9371954890327439704108) (lf 2056383) (lf 2056383)) (node (lf 794717) (lf 16844980272) (lf 794717) (lf 794717)) (node (lf 3195149) (lf 8781388851895389683734) (lf 3195149) (lf 3195149))) (node (node (lf 6641602578041397330052) (lf 6641539521041959993372) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 7527172407557188288576) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8929278100447367282850) (lf 1130534362850115672) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424585) (lf 1062939679261327396) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 972868784883105830) (lf 1335431)) (node (lf 127005875298439) (lf 6715389547731715719196) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503909063) (lf 698134917183275016) (lf 15503909063) (lf 15503909063)) (node (lf 15369543845) (lf 1108015261108060268) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 918823944650850332) (lf 1044942872669454404) (lf 11476770955)) (node (lf 1062944631225090188) (lf 7895990176750040891422) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990904631520952460) (lf 1130512367651176462) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449976937) (lf 9076861008551869251592) (lf 7449976937) (lf 7449976937))) (node (node (lf 1220629) (lf 864785697394393132) (lf 1220629) (lf 1220629)) (node (lf 3691307031) (lf 7896107275837910876200) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571270) (lf 137999715532836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056435) (lf 7969885230639977381902) (lf 2056435) (lf 2056435))) (node (node (lf 121506572181645) (lf 1008906378532118582) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559213) (lf 8265042160611307880494) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 1130522266879852612) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 972859988790345750) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 972868784883367974) (lf 2483200005)) (node (lf 57727112241161) (lf 7379508363183486566428) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 1130522262853320712) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 666607517010395144) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835723) (lf 783715955963707422) (lf 1044943972181082182) (lf 112711552835723)) (node (lf 105015105872015) (lf 7379562407478526738462) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978770662473870) (lf 747682760227078164) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577880275) (lf 747674507178983436) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080563219) (lf 810743593928343587) (lf 2080563219) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 9371729710346070769708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 1130538757407031332) (lf 15101272279) (lf 15101272279)) (node (lf 9445881521099734106302) (lf 738671705970737172) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1581213) (lf 1144021520621748288) (lf 1581213) (lf 1581213)) (node (lf 8523341855) (lf 7896071253637961613364) (lf 8523341855) (lf 8523341855)) (node (lf 15101305049) (lf 1130531063107223622) (lf 15101305049) (lf 15101305049)) (node (lf 3457327) (lf 747687703466000420) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1044943972181000240) (lf 1543577607)) (node (lf 127554691580068) (lf 7527172387765978988572) (lf 127554691580068) (lf 127554691580068)) (node (lf 128106595147913) (lf 1130493675819008012) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 738665111048454152) (lf 16040960235) (lf 16040960235))) (node (node (lf 1215988393071165446) (lf 1008895937332641822) (lf 1062968266563715152) (lf 1215988393071165446)) (node (lf 4362477613) (lf 6641602578033813061672) (lf 4362477613) (lf 4362477613)) (node (lf 16443449541) (lf 1071941933398343700) (lf 16443449541) (lf 16443449541)) (node (lf 13798700558169410289718) (lf 1062926485121794060) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 963857191810515078) (lf 1144009973803499566) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516139) (lf 7896071249239915102252) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 1130533259983028262) (lf 1827027) (lf 1827027)) (node (lf 3350935) (lf 140747421122580) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044227608610) (lf 1144026466477916236) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 8265006136212335362102) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 130852286480464) (lf 1925349) (lf 1925349)) (node (lf 3195205) (lf 7969876235535350530084) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 756694358065217564) (lf 1071984262045827120) (lf 11208417415)) (node (lf 59926403964965) (lf 7527028273677414498334) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 1130533258238197772) (lf 15772246155) (lf 15772246155)) (node (lf 130307833233612) (lf 7305793433487435923464) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10671480967) (lf 900812295390167080) (lf 1153051261475323992) (lf 10671480967)) (node (lf 3557072917) (lf 7527082322370501181480) (lf 3557072917) (lf 3557072917)) (node (lf 65426915254295) (lf 972862741730230294) (lf 65426915254295) (lf 65426915254295)) (node (lf 17249001717) (lf 7969732108252646506510) (lf 17249001717) (lf 17249001717))) (node (node (lf 1269787) (lf 1008905279020490804) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 7527082325669036064814) (lf 1400987) (lf 1400987)) (node (lf 761885) (lf 138004279394352) (lf 761885) (lf 761885)) (node (lf 3211535) (lf 8781397859094644441110) (lf 3211535) (lf 3211535))) (node (node (lf 8412526040113556504708) (lf 7526983236581629083676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369576645) (lf 7896125303430559924288) (lf 15369576645) (lf 15369576645)) (node (lf 7047258149) (lf 140751985139800) (lf 7047258149) (lf 7047258149)) (node (lf 3490125) (lf 140748494864420) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 548871) (lf 3424599) (lf 8707908128071660404772) (lf 548871)) (node (lf 88859811120685952419553314) (lf 6420223628153316507676) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412634141899923931268) (lf 9371954901322555981888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 1130534363923857512) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152082650513412) (lf 810737553593761820) (lf 140753326932016) (lf 9740205152082650513412)) (node (lf 90673421238059478307651620) (lf 7084324430306089467934) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551661581) (lf 698140415144149006) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 891787498379329544) (lf 1957999) (lf 1957999))) (node (node (lf 1171593) (lf 963877533915988008) (lf 1153051262549065832) (lf 1171593)) (node (lf 103915996881045) (lf 7379517376979811090472) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 1130533258909286422) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577798361) (lf 1153011674090078222) (lf 16577798361) (lf 16577798361))) (node (node (lf 1269907) (lf 864791188308672547) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 7379517380278345973806) (lf 4362575925) (lf 4362575925)) (node (lf 1810589) (lf 134150821412912) (lf 1810589) (lf 1810589)) (node (lf 3391773) (lf 1071939182068629526) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3539297) (lf 140748628820006) (lf 1335443)) (node (lf 8486322024707295297670) (lf 8264916049926136627228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 747682759421771784) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 140754334629998) (lf 7986864231) (lf 7986864231))) (node (node (lf 42333143932939) (lf 963877533110681628) (lf 8560262135479863541828) (lf 42333143932939)) (node (lf 26941189349391) (lf 7379508364282998194206) (lf 26941189349391) (lf 26941189349391)) (node (lf 13624729743) (lf 1130531059349127182) (lf 13624729743) (lf 13624729743)) (node (lf 7449747505) (lf 6051198665889813790732) (lf 7449747505) (lf 7449747505))) (node (node (lf 29139004465157) (lf 918828892922937388) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 9371864816135868874792) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 90170356006948) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994659388) (lf 1062927584633421838) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10551960982613777399822) (lf 918839882200645667) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864795044384964764) (lf 8265105211006091182126) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1826975) (lf 1071964473856475204) (lf 1826975) (lf 1826975)) (node (lf 3326245) (lf 1153040261929697302) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 1153040263003439142) (lf 11074084997)) (node (lf 7046766629) (lf 7084369465202851627036) (lf 7046766629) (lf 7046766629)) (node (lf 48933703852041) (lf 1071941932593037320) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 6051207670890045292552) (lf 1908841) (lf 1908841))) (node (node (lf 13758603405) (lf 819741998096760862) (lf 8560262136579375169606) (lf 13758603405)) (node (lf 1071952929991475342) (lf 7527172388865490616350) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513262256791060552) (lf 1130511268542185492) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1675403390463279156) (lf 882782498147827724) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 30238650327059) (lf 864786790262095907) (lf 30238650327059) (lf 30238650327059)) (node (lf 532535) (lf 7896017206044386557996) (lf 532535) (lf 532535)) (node (lf 778333) (lf 882796796832153638) (lf 778333) (lf 778333)) (node (lf 17249067201) (lf 8707601874500905631764) (lf 17249067201) (lf 17249067201))) (node (node (lf 303139) (lf 963880284506996808) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 8265042163909842763828) (lf 12819292335) (lf 12819292335)) (node (lf 942181) (lf 1130537660177088582) (lf 942181) (lf 942181)) (node (lf 3391803) (lf 882795691481890852) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 3539325) (lf 127550328799280) (lf 4764852231)) (node (lf 1400875) (lf 8265060165114212745244) (lf 1400875) (lf 1400875)) (node (lf 1044953874296258756) (lf 882790748511567884) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9224444023324234301610) (lf 7231871349203642138632) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 1144021518340046878) (lf 1062977062656868432) (lf 11745222795)) (node (lf 12282405043) (lf 8264916056523206393896) (lf 12282405043) (lf 12282405043)) (node (lf 16443482261) (lf 738675561106538518) (lf 16443482261) (lf 16443482261)) (node (lf 17114783959) (lf 9076861010750892507148) (lf 17114783959) (lf 17114783959))) (node (node (lf 1543675913) (lf 864790088998453300) (lf 1543675913) (lf 1543675913)) (node (lf 1548467) (lf 8265042159511796252716) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 1130538757541249062) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 6125057705276382412822) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552453) (lf 1144031961552699459) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 9371846809433940754486) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 17181139024) (lf 1990887) (lf 1990887)) (node (lf 3162439) (lf 891802891542118436) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1153049058962374692) (lf 1106053)) (node (lf 100617059377319) (lf 7379454319987958022172) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736542807803314182) (lf 9371909869724328706120) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241477) (lf 1130538761970434152) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004101) (lf 864780749122306076) (lf 7969885260326791331908) (lf 13490004101)) (node (lf 95119232770189) (lf 8264916051025648255006) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 747682759824424974) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773485231) (lf 972852292208951304) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1543675923) (lf 1008913530189774888) (lf 1153056760375722092) (lf 1543675923)) (node (lf 1098981675319574692) (lf 9371765736944066543656) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804250415255) (lf 1107970730551590934) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248887001) (lf 7305793436785970806798) (lf 17248887001) (lf 17248887001))) (node (node (lf 10478020865789331144716) (lf 900819991971561526) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 9371765740242601426990) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 17181138992) (lf 8523620447) (lf 8523620447)) (node (lf 3522845) (lf 882787995705966614) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3342691) (lf 8560172046994641551398) (lf 872488965)) (node (lf 22542605918217) (lf 7084333436405832597532) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 882790748243132424) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 140754334695542) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217805837) (lf 1144003926019784732) (lf 1153040265016705092) (lf 42334217805837)) (node (lf 61026184060943) (lf 9371756724247253647390) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040648847) (lf 1130534357884059662) (lf 16040648847) (lf 16040648847)) (node (lf 7047094321) (lf 7231862344203410636812) (lf 7047094321) (lf 7047094321))) (node (node (lf 12147925139) (lf 1008900880973791267) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322663) (lf 6641611587432091074604) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 1044925280483049499) (lf 5973401673) (lf 5973401673)) (node (lf 1720444884563640414) (lf 9076861011850404134926) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 122606218043535) (lf 963875884313002048) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 7379517383576880857140) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 140750642962500) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260711) (lf 1153051257046138902) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 107757508788272) (lf 13221601413)) (node (lf 57727649128457) (lf 8264961085922410414108) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 1130538755527983112) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257833) (lf 675614716265152520) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552835717) (lf 878307491057238046) (lf 8707908146763358076998) (lf 112711552835717)) (node (lf 26941189365801) (lf 7896125284738862252062) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728659) (lf 137998642053140) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 1153029266142167052) (lf 2007269) (lf 2007269))) (node (node (lf 118208171532435) (lf 900815587818102830) (lf 118208171532435) (lf 118208171532435)) (node (lf 434217) (lf 7379517379178834346028) (lf 434217) (lf 434217)) (node (lf 778267) (lf 91269867634726) (lf 778267) (lf 778267)) (node (lf 3187075) (lf 882786896194338836) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 1144024264971190339) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 9371864822732938641460) (lf 17114325167) (lf 17114325167)) (node (lf 843843) (lf 140754334302278) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 1044925280483147812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 17180524592) (lf 9597689991)) (node (lf 15772000427) (lf 9371954881531346681884) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258696) (lf 85221547048972) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 893005) (lf 1153012773199069192) (lf 893005) (lf 893005))) (node (node (lf 11745353871) (lf 878297596123529256) (lf 1108015258624950352) (lf 11745353871)) (node (lf 16308953267) (lf 7379481348182792060968) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269854691476) (lf 85222217875478) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577650871) (lf 675618012652552206) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972877321) (lf 918833285130903604) (lf 5972877321) (lf 5972877321)) (node (lf 1564851) (lf 9371864818334892130348) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 108862053597232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293449) (lf 738672807629848598) (lf 3293449) (lf 3293449))) (node (node (lf 125905424130181) (lf 6198817663272125448220) (lf 125905424130181) (lf 125905424130181)) (node (lf 11953940561512800755778) (lf 8265105215404137693238) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925315) (lf 1062968269717995608) (lf 1925315) (lf 1925315)) (node (lf 3293511) (lf 1153030367264423972) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 882796790993518630) (lf 1597573)) (node (lf 127005875314855) (lf 9371702679952213475356) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512007) (lf 9371954907919625748556) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 1130534364192292972) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 900809546141335580) (lf 9076689904751377694788) (lf 1138699)) (node (lf 130303739076749) (lf 7084333437505344225310) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 882790748645785614) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 8707836055084459556872) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 878297596391964716) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319459988) (lf 8265006128515753967656) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122609976533143) (lf 747687708499165220) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753999036632) (lf 8707745986390446866446) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 12684861589) (lf 963870386754863158) (lf 12684861589) (lf 12684861589)) (node (lf 499757) (lf 9371810776238875213870) (lf 499757) (lf 499757)) (node (lf 8523603999) (lf 107762542051396) (lf 8523603999) (lf 8523603999)) (node (lf 3473695) (lf 891795194960723990) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 7969885243834116915238) (lf 1409392645)) (node (lf 57727649128487) (lf 8264925057125391384604) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259986953) (lf 85221278613512) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 666607514862911496) (lf 15638257863) (lf 15638257863))) (node (node (lf 11610988683) (lf 878294296917508126) (lf 9076861041537218084932) (lf 11610988683)) (node (lf 91277957943850287122169894) (lf 7896026205547059920926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130855441318030) (lf 1130485979774369812) (lf 130855441318030) (lf 130855441318030)) (node (lf 7986913395) (lf 8560027917512914272268) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925125) (lf 1144008874291871788) (lf 12147925125) (lf 12147925125)) (node (lf 1107989974220161174) (lf 7527055302971760164908) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384969) (lf 1130533259848810532) (lf 14564384969) (lf 14564384969)) (node (lf 14093884494345342271550) (lf 8707538824106122330132) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 15100797085) (lf 1008913531800387648) (lf 15100797085) (lf 15100797085)) (node (lf 8523341879) (lf 9371765743541136310324) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401323098192) (lf 972886381565771846) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391789) (lf 747687701318516772) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 140750642249776) (lf 7231862348606289805445)) (node (lf 128104447402121) (lf 7896071240443822080028) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 698139315498287116) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 1153003977105915912) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 25840603750411) (lf 918841536971112478) (lf 1153051260267364422) (lf 25840603750411)) (node (lf 4362477615) (lf 9371909846634584522782) (lf 4362477615) (lf 4362477615)) (node (lf 14161584277) (lf 1130531059751780372) (lf 14161584277) (lf 14161584277)) (node (lf 2023543) (lf 1153030365653811212) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 963865983540813870) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 9371765739143089799212) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 1044926383417786406) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 1153030366190682132) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 1008918477656555596) (lf 1351717) (lf 1351717)) (node (lf 17248559295) (lf 7379562420672666271798) (lf 17248559295) (lf 17248559295)) (node (lf 548899) (lf 138004279394384) (lf 548899) (lf 548899)) (node (lf 3522881) (lf 140748494602276) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134610055) (lf 734173611149213724) (lf 1108004263508508720) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 6715371534432717832222) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 1044920335097200652) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 972852292208689160) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671480971) (lf 864783498371137576) (lf 8707908156658962727000) (lf 10671480971)) (node (lf 3557187621) (lf 6715425583125804515368) (lf 3557187621) (lf 3557187621)) (node (lf 1761367) (lf 1130512368188047382) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 7231862345302922264590) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 729109) (lf 963877534721294388) (lf 729109) (lf 729109)) (node (lf 1466539) (lf 6715425586424339398702) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 118757658394672) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 9076536757075279380502) (lf 3244301) (lf 3244301))) (node (node (lf 8412526040113757855906) (lf 6715326497336932417564) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940561512599404548) (lf 7896107289032050409536) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 1098997066737025112) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 1071946878650286116) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1044926379994775590) (lf 1597575)) (node (lf 6715398561535624495238) (lf 7084324429206577840156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430036103) (lf 698136016694919176) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 1130538762238869612) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 918820090991370268) (lf 1062957271447371844) (lf 13624254603)) (node (lf 1062952877763674252) (lf 8264925058224903012382) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464460) (lf 85221681266702) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449976913) (lf 1153051256106614792) (lf 7449976913) (lf 7449976913))) (node (node (lf 1946329107) (lf 864785690951942188) (lf 1946329107) (lf 1946329107)) (node (lf 7986405415) (lf 8265042157312772997160) (lf 7986405415) (lf 7986405415)) (node (lf 8191327264458147414166) (lf 882795697320525860) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 8560181040999756775438) (lf 2056427) (lf 2056427))) (node (node (lf 8117414155484147122316) (lf 1008913531129298998) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 9371846805035894243374) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 1044942876092203076) (lf 1827031) (lf 1827031)) (node (lf 3195173) (lf 1044917583902015510) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 1044926379995037734) (lf 4630683653)) (node (lf 3288670245) (lf 7527082315773431414812) (lf 3288670245) (lf 3288670245)) (node (lf 57730333745221) (lf 1044920334828765192) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 7969660047360073564168) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246853) (lf 810737553727979550) (lf 1062958370958999622) (lf 10537246853)) (node (lf 131404458746023) (lf 7527136360068471586846) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750395977) (lf 1130494775867523092) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 891789696731316236) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563207) (lf 810743601377476654) (lf 2080563207) (lf 2080563207)) (node (lf 4362526773) (lf 6715425585324827770924) (lf 4362526773) (lf 4362526773)) (node (lf 14564384969) (lf 140748495478820) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099733975230) (lf 7305649324896429572116) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1843357) (lf 918844286085726280) (lf 1843357) (lf 1843357)) (node (lf 12953575607) (lf 8265006135112823734324) (lf 12953575607) (lf 12953575607)) (node (lf 17248821469) (lf 1062958374113345606) (lf 17248821469) (lf 17248821469)) (node (lf 3211569) (lf 7969741127546529169444) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 1062958370958917680) (lf 2617319431)) (node (lf 1044928033423917192) (lf 7896107269240841109532) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668906181) (lf 747682759690207244) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 7969732104954111623176) (lf 15906726091) (lf 15906726091))) (node (node (lf 1215997189164187654) (lf 1008893184392585246) (lf 1071975465952673872) (lf 1215997189164187654)) (node (lf 4362477609) (lf 6715389554328785485864) (lf 4362477609) (lf 4362477609)) (node (lf 14564237461) (lf 1098963531162615828) (lf 14564237461) (lf 14564237461)) (node (lf 17114783987) (lf 140746884251660) (lf 17114783987) (lf 17114783987))) (node (node (lf 963870386419851410) (lf 1144009971319988270) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516123) (lf 8265006130714777223212) (lf 516123) (lf 516123)) (node (lf 1827019) (lf 1071947981182058534) (lf 1827019) (lf 1827019)) (node (lf 3416479) (lf 8560262109091584475156) (lf 3416479) (lf 3416479))) (node (node (lf 88255274378863047984037892) (lf 1144026463994478659) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 9371810780636921724982) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 138004682096720) (lf 1990885) (lf 1990885)) (node (lf 3227973) (lf 8560172045895129923620) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 756690503801831452) (lf 140753058463792) (lf 13355901063)) (node (lf 26941055082509) (lf 8264898036627138740254) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1071941932861472780) (lf 1679437) (lf 1679437)) (node (lf 130307833233580) (lf 882780299124572168) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745222791) (lf 900827139132686376) (lf 1153052360986968152) (lf 11745222791)) (node (lf 7852171301) (lf 7896017203845363302440) (lf 7852171301) (lf 7852171301)) (node (lf 65427317907527) (lf 1130522263792844822) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577896681) (lf 8560027918612425900046) (lf 16577896681) (lf 16577896681))) (node (node (lf 237595) (lf 1008913530995081268) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 7896017207143898185774) (lf 2056363) (lf 2056363)) (node (lf 1843421) (lf 129752774836272) (lf 1843421) (lf 1843421)) (node (lf 3244303) (lf 1153012774138593302) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 7895918118056491204636) (lf 1368103) (lf 1368103)) (node (lf 13490495621) (lf 8265060184905422045248) (lf 13490495621) (lf 13490495621)) (node (lf 7852630117) (lf 140754334449752) (lf 7852630117) (lf 7852630117)) (node (lf 3178833) (lf 8560262117887677497380) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p39260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ab62cf856ea4db49b43d952ab87ba0fd28aac3e70c6a11648aa52a98c5247c2953c6051ff14a9603091f0a5471b7c2fa52a180c249aa195c32b065e0e0a94fc5c523c54a5694a8ff2a53b115432b529b8f9e214a3f1c1d104491d663ac87e2a5331b74420929790ae213294ac52525271c3c7fe52919ff21c247fe528f8392017c8fbc62f23ed4a3632e8680a51713dc18c8160a50f0f7494352898a2e15ba943c03507e94a169348ffaa507146c7b7527ba4f61492940c7870f25479e13983828fbb479c3ee527f806a492a93ec1c90c5e0c9c105527b8c6e0f9c22c842124f3143492e5277839218c410552758c5a478a939c4df07ea3f6a938c03500623d0426f8fdaa4df0aa4104526d8f9e1fc48f9526b87be18b427c8410a4d31c0c7fe52678d6e1b72932c4df1e81498e0a28410a4c3458c3f4525f80fe4972922c859248949760b68f6ea4b720643d852598abe126a92bd2090fb549562f6869aa4a7493c32552518c9647c4927d1d3106149361558208a4970f7430283f48a4b05e47f84197832e1a0a206c3df0819148e291855d0a4949262658520a48f1ae430c85f4a487188435b85f90dba13dc28084fd1fce3fc41f380810c8a108421184532486116c7ed88331cba0f7442c8035248b1f741fa5229864e48a2921c42308a6192c2fd8fdaa48318b42808410835b06b4907523f90321dba91ec07101290cee320807508410ce619c836f0675471e0e391c6a4530724914523b808e48e603a8094a46f03c40af523583920aa410480db24671eb4918c84f0efd48be2868420a45b004c007815aa457003c0ae52298c4a01a410552278dce1ba40af431783d604dc189c31706ce0c4a912c1810b1e0ef43999123034945ae2cf84150a394586040916082c70f3c8b5415f82c6006c0af51a38dd2468a911c1cf009a07d2910c3af0b2246da342c47309691a0e08881388bbb1a142ee8682a43f1604251521d90c61ee641f87b8a437188c32552198fce47ca90bc2690571485630e81fca427135c2b7422787920f341135211878e0cca907c11102b948362ed85dd0d35482e30a9152a413215c3f391f083bf071c01c828503bd41ae09a83108d3b41a4835869d20cd481e0e892058c86089a901c3c122ed480643a87cd86c61f643e651ff899a1b028fec7e923f7216442151f983a609b401547398e721a6a8f1c06123c547de18f820aa3eb00742fa51f38c6247c61ef840ea3df1e8c423c837108d47b61738382a3d7074431f85f4a3d31f5c3b5479f810e1e7c8f3c8590ed947963eb88308fff474c3ff51e387be103c04387e710ae1daa8f0c449085e30d28efc26b0585477617e8ce090bb17d438e86bd0add1d7e42e875f23b720742d851d9871a1c928ebc5750e450fce1ee83f2a3ab0f7c20551d390ae1f9a8e8c55b0ada12728e7c31f160d47360e381dea3970f742fd843b07e547263bb87a0a38f0bf42fe803d03c147162fd843f0c95470e2d483d10e8146de8db85b0a38316141fc849ca37f1c6c2d086f70e7d46f60c083b5028206928ccc3ad233146ee1cb86770e5146e62d991b787aa208c41287d4907715e4337883aa36b0f143a051b38ec21e523a9c00d0ea61d428d8c71b0dbe1cfc2ae86c0a35f16cc8d6c7352357448440d478390aa1e0a8d4c3cf0e85469e30882550cad46962fe81dea3470f2c39e51558a161082003c007000245528d0c2ef0705467e2c2849ea33b1b4c38a519b85ce0cd28ccc38d07a946260c19188a32f04440b047438e361d0a8cac3e5039e01540155193899615ba424c5850add1d663ac8848995b32bc656856ea3231e9c419518f8c3a0154203518d90321f8a3d3c8590f3d044e08983828ebb1d743d3518b8312028a8aac5fb0c9645541fa480d906e20328c4c56f06da067a8c3c581230b11cc24e5173804205923c8d1730f21460e34382c88ed31e443b4881b0b65460638d82270c7e190c3a1517f8c8608928bec1d1044d45ee08b815aa2f304440ad517784d60b228bac101059145ce435881aa2e304cc096802aa2df1614276516d901216ca8b5c71b0b4a1a643a0516983a2191411351678b0212728b2c7df0eef213c3bb516390b21f728b0c6450449457e3c3881c8f6f217c3db4809a2522072403c82510111d863b08806a2bb1f8c40c87a4a2b70e748a4480b8fba2164405515984d6450a39ec71b0e79455e00380010bf60fcc32591558fba216441951538cba19fa41cc8390d69454613582c483d309ac33d81e90535136626c856e90d31d94432483d814a19a48a4483990d221ac41c47638ec620f289cc3952271453e890885aa29b0cf41bb82cca297074c0ea8382a29309ac14f514788ee15ba8a2c7d30f0f217c3c3514383ca45061d08298a27f0fa41f5856ea27b047436184eea27719c414551398afa19c4394513785ce44d613583a1070544ce0bf857d032144c689487d2a25f15f439348298f3a1f5e42b87a88ecf1d9c3eb474f8e9e20a42ec47bd907e1ef23ddc86b0f7544b6088802aa257132c277483b8d6a1ca441d912990be2172893c7d1224b21ac3c8512390e61e664128798a24321ac434511f814a0a7a88ec3670669446e1d1830ea2330e8414d511787aa4456434886b0fa11d963b2878ca22705fc2bb838b032116de0c08591075e06922dac5b70a8e16d2888c4790965) (ReplayFast.packedGroup 6 0x103c7f88433022e05ac3e58f410bf217ec96d47e78c2a4aba3e5c1c90c460f7c90d883110ae1ea43f39263041513d61e39136881f045c0ff82251fce3974323825d081e10a47ed92ef09ea3dba207c225022e08ec96f8fe70c46494208bc2251fce39746948fbd00e6103c21984291fe23f6c1f284dd1f96137c7a081691ede3ff438286a50d563fdc7fa865d0c2a134c8f586c10a720ca408b81608f1b1e341b188250f95103e7de88431e823f9c2078ff102e23dbc08892f90fde206441a8fcb25f60892207cfcb1e824a9c112840f1fcd3ace08892f690873ef472e80731fce08940b481771ede3fc496f8843240a45fc198850f054a08a40af921b034206a44188efb10ae04243bd926f1d654b7e96f822490873f2c7fd8225049a3ff40bb8ff1044a3f9c3858ff90bf20c0494886b71066216442186c68f671f3c3d952bb84764aea945c1c907be1ea43f3820b2516104297ec4f702c14bee311824d25c54be672e8073044a10cc31183df082249ac27b8ffb25ef0cc40b052f5846e3f2a207c62307be093420752f388e6127a978c1071cb94bbe02484612479444632e9110a48b00fc92291c4a5db08ec8fb91e5a3ca192a8bfc1d1066245fa975c5650a4d4ba62cf85208337066c06952e7827a0372972c47309650fd61ee85fb07e94b8e8e2929125b74b6c7ed527987be49e2909c4e52425491641983dd0bf64912970c1c904154aee0e4862525754b7e2fc92de881f103c90d52df9ff217ec26e8fda9cbb39747e5520580fa07441989204a5bb065409c52db89d23fe296bc0f9005549ee2bf85c2a4f313ec2084e5d9cba05e493c524d8392493293cd27b1fe2397493c927b07ce3fc472e816d1ede01fc96b854508414b5e112863d0d4a3fda96ac62524b949ee72e81731fe239747f3927b1e814a6e3858ffca4f701841128437049e137c9538fdb24f6486a948c5f92435103e41888570fce103a941c65f0add49ee01a8225049e20d43b7c8190ede021a8d4c699235149a63d985d90f9e20ba917c07f245d3fce256856e8a4b0f9c03f851b084108969488fbd044a08cc7e54225a5223ef49348ffb0c5e14947f98637044a108c1f3927b00ea108494184f703923ff43848ff90d6e1b7442888370f5e082c10380651df612bc7fb82ab1f954a4e2c284eea4f74a447de8525044a3fcc72e927b00fe3dbc18e92691ff64a4c7f884fd08824a6c0b48fdb1ff213a47a0527b9cba3fcc93d8524a57f014c20384e525b14a6e11c805f25354a467f98525044a108c96a8ff12522095c967808124c946be2c791aea52339747f98525010249ea292c5251cba4a4496b8ff0a5234a442928e5d00e63ef40388f6f063a3f9c318805907be3fcc383870d1ff63fe428086b70dba4afc42852d7a52201c40b88f6e89eb137c27a4525844a3f9c21a85251fe14a467f392d51f9608947f884271fb63fcc21184351cba4b5c7de806d0c6208cc9348ffb09f20c7c8fb87b30f9e214c36e86b7252149a69348ff2a5b311cc2b752d7809212ee12b8094896f12dc2af84baa5ab4a4c7f952d38c0a1b1a968c1a102b94b2e0248094a57f20dc3f68412a567037c939c8570ef549be04c80daa4cb011404a484b8f661b1c3e7884aa4bf06a40ae477f855208243d6884f0efe037c04c926e8a4b149411247c590d61f141b1452588563f6c0b99264894716142514225844a149403a925f1cb949c632985f48a4b08942928ff2a4df0424759525d839208d493752198b36170a292c52500e23dbc965807300e211940448fbd1ede0c7495f45259fce3974292805924ba01f47de927107be05cc7a0921910ae1f6c939528d8c164a32939d2a724e54a562e291f08ea30c7493b4225a52a39747f9822508ba4acc3a8922f25a23fc28b0c1d122c11d46959845d0ea23dba959c63707ce117421082571f7a3f2c94192b30a363fec31781c90212041c7598efb01320aa4032820d259b48cc06f52b384ae3ef411484f71ede01a40b88ff10e0e1c347fd8ff9253718bc8fb86b70dba4a6c3d952858dde0ce23a8c095008a13d60b48f40844b4a5472e8ff31fce4acc94286550c9a11947f882251f7a04243a88eb289e313c42aa84f48ea3041c7e587511df508960e8822504460cc41528ffb02123acc0838efb00ce4b1e04c92c6a50b3f9c9668ff125a63ef496892cd1fe208a494292b980da4ae2969cff104ae4b4604a8045259f05dc7a052cd87be1c1c3868ffb1ff21adc96680950452095c7de926d80da49b48fb52cd805a01240228fdb1e82181418083f50eb21b1a959cf6f25661194965c1711fe14b261ce8298a5673f9c7b7806b02e205a47f88f410e0e01147fd80950452095c9598fbca58f4b0c935475184661d42962d1f12587037c960d2310fd548d62b2855f0a391d46318806d03920f7c1548099041248d43d587b3034221643e787510fe2104427b920f02ba3d04086803700194afe7de81071f963bec11982a9160e2bbc90883c706ee0b0a95ec1071df5172e2e585c525770c7410552af87ca013c95752a789be13849538fdaa57349ac92d91f6a56f11cc25c51f7839247da941c31f063a4a0c7fd522f8c6e0f9c91744db89b615ba917c459245d4ad62f485eb00554ace1ef8327248249dc92dd25b0fdd4ac61f3860b009e1154957c499080d125e24b84930add)) (q (ReplayFast.packedGroup 6 0x1c40518229234a469c08484b704ba18fc8e3883f10d60a9c198920502be1a642d386fb0d0a1c042ef91e4854f491c0c6c3df02763f3c77f8d2f201a3adc7a280670c5a026401b91f10fd61fc491880df01ba0a9c15681a102ba04343ad81cd138613fc0d287930eaa0e140c6819f1129491e31186af1fae3bd438580671faa49168f8924f2521490e30a8406a48300dc3a951ff80e2469c12e81d12352028c8ff86af1ffe05dc7a251ff9f9a05dc79e51a780e2214412e51a580e246948d3825723fe4856088920f02c206ac0d986830e0e466a8ffc071234e095c8d28109238547ce32987070e1a1b042fa51c3909e471c25b8633107e194c383870d2386479620384f2a38f15742b284b4a38720fc25b84730d0a127c2d285a70cba057c0ae869b05da46fe1e38334a36b3f2477c8fbb1e7e3ac40e482a900ca00dc04c80df0efa48c43d6820504120c642e78161021a1d4a8d3c07104ba074442891a7235304440d684b507d211ec01551a7a34a01c405191a7085e10947a28fdf09ba402c18983012352170480751a99f9e097442883e51a6612dc05184c1098a1ab45e6900f200e1a1420087050cba169c8f5815f05de47fa8d3c07101460974428886aa34b01c4051918f109e12dc41f8ff10c660f94307840708e61a142b085a702be057408482ed004e127c32e85f50dc61b248ff518f84ba214442a51819f9209347f5517f816a00aa8b4c2251e7a3ba479d913b9df618c41548ff8a26f44a489c512f81320ad47fec0df2466082242ac8551fd210bc7ff4ffb9df618c415482331ff31fc43d982089fef3fdc7e782331f813fde11d824d1f6d3fd631f82229fe33fc47f484251fb93fc621c842d1fb120fe2a9883e90d73f243578fea90bf166c34248598632057a42bcf45085e3cfa42ac445085a3faa428c6450841213e31b8420907f155c25a483787ca4afa22fc45f259520be0e89180905b0e5c89d482b80b64b52412c05f24b9172e03485ca90470f94923481987be49023a8c06d0ea11f660e391a4832305fc0c841a78302069a0eec1c703b9078e0e381e283b7071c0ed41e1838e07820c9c17f0325063e0bf818e87df0f741f743f187ba0fc21fbc3dd07ed06960c081a4834706040d1420d83920832102c1c9040910461ef84108413072410442078392081a209c3df08251e6e3ec879a8f1f1f643c747c9904a1f223fec82510451f3e41287fc8eb71f3c3ad47718f9e1dc23abc8190ead1fbe40c87ee8ef320643bc47fb907e1fea3fbc83f0fed1fd642a87f48f8f217c3e3475590be1d52407c86b101d205e41b88509007213c401477590b21dd23a6c8570e99176641785d8902b20b42ec4813905617622a8c8170aa120464098550901f203c2a847c9902a15423e3c8110aa10d8e3e483628eab1f1c1b1400d8eaa00323a6c74d00191d5e3ab800c8eb71d6c0064fe78bda19fa7edc06725513f2e03692769f7b10d4950422783a2089a7b7c1cf24293d0638e91fe83bf180c0ef4efb80da47ca759c247238d34a638d91b49a4f18e48d3411b830e046a360c71d0d8109de0e982768e771c6c39d473f8e361cfa3a0c71b0e81088e0e8822284430744110419f8306067a0fec1cf03f907ee0e781fa83ef073c0fb41f9839e07e210fc1d1043d199e38f866688430f9c21042f383aa0bca0fac1cf03e906c60c281b0909b0e64897440787ca101a3e5c07d22fd1ea62d291a88a4b1904292477b879646fa26dc71b2385102e040916885470f948c7422580ce01b4779411786ee0dc419a40a39cba028c7f3811700ce4af2101c62307be494c2054199899614720cbc309032d028e72e82a300e20f9c10180a308b63fc40bb8f4102220744022802b012e089422b8fdb0bf6108c20a8eb3241e3fec0d081a90c423bec26d864b1062215c3bd80dd044a397415182030146116c7f881771e8201c420a8eb31ff6188421184571fb6136c00340a39cba0a8c32281d107ce01c46938d290842143428985171fe205dc7a08045022200ac083810908f615bc051819906ee0da434184e7061d1dfe93987da84171adc36342039f7a089497a82251cba1dfc22b8fdb08b63fc42118fbd0c4a0a8c92291c51e8220c408888570f52089431281c91cba0a8c03884150406057410581a900ca3bea3bfc3e71cba0a8c03887cb084218f43bf8ff681cb039401547cb854614347f882251f7a189472e80710c8e08ec3e58049008a3f6c7a0843f24891f2e12e80948eff08943528fca89b708941268fca87eb18940e491e50415080e72e84571fb6116c7f88423082a089431283191cba0a8c038816102be04440d08f4107ea49143ed820110ae1dec0788efb0406038a151ce5d0efe01cc7b781711fe20a8c0b48f411f9608940838efb00c6045c32283e70842141c2848d271a521a947fb84a509b50a8e7b781711fe23974211845b0f9601ac7f3429d853a0da415148438aae12e23bfcf6f1f7a3f2c9788efb044a08dc72e80690c4a07243bf48358132037a1fac03f07e91f2e1128e5d022e0cec7fd862125be3dbc9768fbd1f96397419d8ffb0642089431092df049a192c4188857109a490c94d8ff88677116c1f3850b0675103e32e867c822f103c7f892cf1cba045c1128fcb046e1f2c7b780711fce188c2078ff108660444945885710624b8a3e5c2251fce) (q (ReplayFast.packedGroup 6 0x89497f806300e62144114886b1eea485403186af1faa403c31688190a020c8438587ed2016205c933521582e21abc7ff4f7582e23dd27fdc12f02353f56357900d0e0a403a7bacfcf1f9a188c08491f11d5a1fa48e9916310620c247e384dd1faa22562fc864a861300ec1844225912a3bd47ba92cb1df23bcc0c68eeb001a3fec8a682250632051416f91a903722fda7fdc22925f122567ba818d112a3d9c0b892151f7d22567fd806707be06340068f75112a4b2c0e486311df61fa43f887b324ba04249458141027a12dc10686330552035c756875300763f1c3078656a4bb3bec3f5923100ce3da415480df013247fe0848ea89ff73dd4965818d1eda003444a929b2299225611491ff1ff64be40b88895242b1c3c7e251ffa5963db47dd8fc90552018c114831d040a1eb491880df0132470e0848eb0a353463c564814117c5463e0a2814315653dd60518f751f854606970925b08213dd6006818d1eea09748c092fa9eeb00340c680a300ea48cc12e8f7523033fdc8a6d14d1ef22c740a18a7aa29b2c740a28b069ef3169c7a1c3c903613cee1548208829305a40b88f42801b06340068eeb0146463c0a492cb2302137c780c1691dd1052690a8eff00ea48cc3518f00801b463c0c680a3001a01cc428814904ae0254932804925de1c3c95081691e7d0526006807310a2463c0c680a324ba4532006c0a3231e46a4006818d0e1e3de4897842502923ee426f81691e7505268c791a9001a1c3c0a48fd6a34f4bb406f414984660522897c70f1fdd215e02484138c1e101a0a4c70f031a3de40318fef0c621d443d887ef08263f5c0a191a6801b46a48c7818d01460a9c8a6806324c6072495392f70212470c8ff912f01320aa41ef80df24621fac3d68413041a0524006803709be215a97bd2a7014606348a680630212470c8ff92cd813246d2953c6250c623faa931cfbb085e3f0292ec2a709be05a442b51c39d6e10bc75851a9814606348d451b585523ff28d4c0750842187c919884f1eea018c12e80950092010c8e19263236a026415480df24621eb47fb82089eeb3dcc3518f74a31f028c92e918f23523bf4965842d1df1497692e804900e6214404a825710a9463e051818d231e4a9a95fd2cd04094a9e97b92bf254e018c981842d1f7e18c43a891a70f621fbc0a18412a60705c47f4518fa4ba012403a884f231e0252980c03f24953fee0338f671ff63da297fcf730d5e3da297dcf6700ca3db47b98f69046e44ea97cc31d22d14bde7e6842d1f914bd60e8802aa5e317141f952ef9eda10947b552eda4620032971c4ed25bf159424e52db80760c243119256a4bb3fc403a884f24ba3f7421d8ffea5ab101c30c84eea59f185497952cb80ea213a95fd29b085a3f341198fbea57b16a40d852a79ee210b47b6526f88ee462a692cd231a4a15ba8a6cf73085e3db27fcc3c722993dde18e831f1eed06ae3ab87b0831b028c03881ab002600b40248043008a0634953815d034249bc7fc92a91dd205dc77e870f1e0d08961128ef322d23bec31887f10f660b5410652a980ce4a2c95487cb0c72088c15280e30efa48c48b187eb23e217143168fe31d724abe24183f2a553019c7558fb924ee026406e92958efa48c48b187eb252a0fca7fcd26f0356004c038815d03420584953818d109e010c024802d01463be47588fd90132120c7fc863904460a941f887db24e603827fcc31925363be47588fc91ff23eea953c071031a213c0d5804901463fc438780a31fde4a862128fe4a5373eec1198fc8a3cb1c342794ff9813201941548ff8a3033be42128ef6831b028c0c68fc39dfe34be3578ef4831b49bc03881ab0026058418c815d03423f0c051804900864794022802d096e20fc2d381bb0d0a34bc3e5863f04460a94948918100ce0634071862324621fac8f85291963e130c58d4d2f9a5e44bc033928b1d563ee47e0809906121dfc06e528b80ce3bec3f5923101ba038c04c82a91d5944be7f58fbb046e3f22697cd2f163645a493b4fc3814606ac0098049008649bc8f2807108422144919861f02ba05840d083c90b4e12e416584731f863bfc7528ef71de63bd4241823716353f0e897928b24ee3f0c7db82af17314a2e948823705523f7c9458eb6a5233f4c7e38ead056a4a2e2418b98a25f44bc58d91a724ed479603891e524c60a9c04c842110a2187c8e1806502ba05840d0831901ba46d491882a90f5a083293bceab09063ee2937c08d03550a9e1538feb08763f62931ceb708763aba92ec44508723f7a929d1632555493e89281a4a25f3bd47db8fd31d5a0194897524780ca0aa43128208a46718f421052159dfe10bc77c51ff9f9210bc7e751e59dfe10ec77b51c39f8210ec7dc51b59f9e10ec7e351a99dfa111477f51a780ca0aa4104923301c5469635786a7201145a677d925b1f95447688e83da9ff3036c91982049a5f3be475880991f763f241548065236a037c088923102c21eb418c82048613120c8e542a7885e10947ef41ab80e2025403891a5054e095c08481ab242a470a0d5c84f238e20fc6978111241e06b40c281ab036612d434183e90ad611ec01585e3229620dc18484ea9a5f213c11491b522d205dc44ac2251dfa3f3489d8fbe8eb700dc24183f089ff019c89d42ad9ff23bea153c071234e09740e891a923fe) (ReplayFast.packedGroup 6 0x3a9e35790ee9d4b18248e6915d255534be31c861113871f8c11181fb09ea07e247dc61d03f521661b8829e900318740fc41f5808e07d23f5c59f256d1f8619c831d16151f7e877877f8d5e42122e8c04125551036312823d041106b6318806d05560ab20cbc64501e6088a071c2c10c7e45f2070c2c11fe9037e0359278801b037c0708eeb001a05c477e400d81be00342328eff1a5e028a070c0df01c23be46468c8b0ba201cc006842301463d243e581091e0a3a9431681ad1dfa13e4206863908c6088c3f18ef706320f1c194803b011e1dfc78181771dd2038c0cb8f6c8eff1adc92586dd102e1f82206c0df0ba23d2407080a3001a06b40398467009212dc77e87cb191a322c31f82230fc60afc15d8329070605dc38a81971dd106b62328fc281c3037c00688590145037e2e8880104ae01cc084863904460a94006846308ba119421180a30fbe019c07081ad01be3ad404c84830076270a06fc07304ae18e411182a5021206b47548067013200ec06f8f3f246213ec3f5840c835b019c47d8f6925821032070c7df00ce028c2e8880104ae01cc084863904460a94006846308ca108c3e580e11d6a400c04c862d2589038603381ad0efe483c0d080e1255248c401d87eb24d63ae23bfc77f02ee3a9a3bfc0670efd06b60338eaf258e3f8a071c07303a2011408881ad241e06140d982c90d060da41bf8271061e00ac1f480e28fbf2004006846308ba3f640848eb10146120c04c8423096e3f2494d8fed0cba182c084845d1d62118c7ec8423014600ec24183f10fbe1ddc05982790cfd23ee7ee84fb1ed52006051800d0846174403988011ee6118447d8fcf1fbe019c8d2863f1d6d40261df83da9fa716c43e3881c9d6f024c08482231d6e0a943bfc0990076120c3bf48fb80ce1abc47d4f739002019c2e88073001a108c7e98fff1f9e024c0848eb70132401c804863f04461f8c15280df24621fac206926b09f640341988f72a00f019c7ed82af25853f4e400800d00ce028c2e880730846188c8f887eb24623f4c31f80930212088c15280df01321abc7564fd3881212da7e0c6af0d463f4a7dfc2e706193eee321822290d713a4187480385de3d02400c0a310d617447a4916100e6191411183c7001a115c1f381d10846028c0478109100634cc6988fdf1f9e3adc01d84832536401c8d284a505761a4434c918b00560bb41c1900f07b21d2c2d59187098e19f440085f722c60fca401c5d1001a108c05186af10053aa60b88ea89ed33dac75780631069200e1e382a51f8e347468d8ead01320c2401d84830fb61f7c93987771006038406f80b1098e0684031818b0b561a8c7b481c51fae3f4c19483d91edb0aec1c144e784e617d226cc55d0aca12e2071c4e709b10386071800501c13c1e2b1856d09693bce31185fb24a13aae2f2867c8fd3169c0d84277813a09da2e8c5d10146003477a8eab1dfa11943f44eab8ba23bcc051800d10b23be477a84230d5e3bfc78387031e0a08cc95c48599dea11743f4c6af1dfd1746006842301463eec03388591f6e17447df846508c23f0431191f10fd21fac3ba92311d55174605188591f6e3eec033800d084617447b384fb081a1fa43f5877524623db42318eab82123aaa8e1c1391f731b4c2754eab9f723aac93b8099007602cc16980de9edb028c42c92a11f6d174621180710212174423192a08ba33aac0338fb924ee00ec7b683f10ba2495a42ccfbb00ce00342118efb0fe21ecc31891c3055208343f5923101c605047dd8067001a108c77d87f10f6618c48e182a90fd648c406f809910b247fa920c1091d59470e7dd800d0846470c7b4924108c63f1c0848efb0fd2072403383df25163ab404c803b027a1d4a920c00d08463eec77d87f10f661fac918863100ce102492082a901c6083442c814125f523ee08488faa48300342118fbb1f9e10248e192fb08463bec3f887b300ce4aea8e1cefb0fd2072403383df00e204249458ead03420264907815d1e7a0434920485990b2038a7ddc00d0146470c7db8fbb08ba4a863578fc0a537180404c803b05064596059916507e5470e051800d253621ac2318fd91f92108c8e182a900ca4a8294dc0650846116c22e845702124a6c75a8fff1f9a0264312823723694a6e94d86af055201947ef8eb72543026401d848301be1df48b1877507e602cc2e282db23694a6e7e78fc71d5a18947e7830922c620cc7fb91c4a52b0684933c5ab038921660d088590419498e24091caa4bb161490ac473093545361e58382a0171e1c8894fd580d24aea7b6c3dd01323db27bac80f0f093db62418f6d0fb60fc27b6d2730e9a037408692d09e93024c0064f458afe13b2780c19523150fd68e98efa859f197441142258bf60fd20c6c5852309052623991c0801b028c0c6822500e600347758149012a0114780414984ae3f0a006c0a3031a0034112807310a20b3c12b8095005a0124021863904460a9479f804502921c3c7a2477f81be1dfc1f84f4582d23d2279fcf6d1ed63aa403380990906270e94a80de859f08940398851001a063405192ff00c63dd404a802d0092010c02282cf229a23ec12681691e8923ee7e78fc725b63ab2167c0631fd63f647588f3f07ba0c242418099021e1f6c3ef92730e9a1ddc4e188fb0166050c06d82cf1f913dd6051818d001a)))) (q (q (ReplayFast.packedGroup 6 0x460a99ac7c50f6a0a1a999c07d043d07de30b81f6a6631ba439f532f8a4a12da996c26905a60a2a995c57923754ca63438734a64f11ec074918aa64b0864908532387621cca403c8070a094c660609318a63f09ac0798699263d4c86135931f879e0b2298ec1e506194c6e3458734a63302dc015531783ca096a98ac2e706214c4e2af849ea6231f24432530f8dae4c3609d8338a61744c4394530989de159424f47cf8f9e1222983c63f04414c16117901ea607086497fc0eb05854bee14c92f98c2e07ea97bc3990afa19a439452ef83ca0c3a976c4cb0a3d4b2e3618310a55b01e40154ee78bbe3b9a94ec8650ffa16b293cc0f3240520e641c8734a49719c489c921d050d47fe1de8733238b448c0d35181824a0642896c3770535442e26584eaa2130dc414d448d8a9a1232882c7c910e543be1e082c8a1ab1b6c39950b785f61f12842c6390441201e40388728f9f1f3c432504985324046137867c9ecb014c9214ee78bda19f275bc13b0dae0cda74ec20f0585387e30881f68fbf18247e145cb8c22011c0fc4509847e3f0a27fc45d259512c6307929c895301047fa915d2495067603b912c816302c488484ff1d3a387c70e84b10952067401a8031216e484c7b2419d833a442405884af21aa13fc74e90ef08621f7c2848086833b442405884af21aa13fc74e90ef086212a425887df1d6e172c2848e1f1c3a1db43b591630f4e474c77d91f1209217140e8807904aa42148088fc300663fd48e681e11dce442c13c82fd01363d9402584e9216e0fcc23f80d3033a44fc2b78115005543ee3188208a01b1e7c7e14fe38b8a08223efd109016213fc74e80610fbd038e03c80e29f5b045409c43638bfa00cc3b6876b0f4e1f5c3ec81e1081a0e3c13483629e5f00cc3cf92cc86c7189402f840d25c20b941d982b90f7a0d8a2e5c0b1221213fc74e85cb095e3f8c86a45cba21202c42e587df895e43522e5c4ff1d3a172c7b28031221202c407090490c6214248f145cba212172c05880e120921f7c088863109fe3a7402f8509016206a492f917909ee0c648c047dfa21202c407090491f5a142497c45cb816201dc80645098162442411490fb01c301e407040b1a20a02c2185c625238902c6185850909fe3a74797805b24f242dc01a80870eda1dd48ff818b032a3b9c04c80b1090643ba185c50909fe3a74797805b24f242dc01a80870eda458c8ff830b00a24ab2185c50909fe3a74797805b24f242dc01a80870eda458c8ff85cb0ba24044955830b0c0a442a2e5c50909fe3a74797805b24f242dc01a80870ed61f5c3b6916323fe1f7c82486831f5a172c9555279a4f247fa159c5fd0066189402d876d0ed61e9c3eb87d903c220ac20692e105ca0e3c15882b3234b1f143da828aa20b1f7c87dd04909fe08e474e500f806211049554fdf809a07e27b5c2fd03b51f7e27f8e9d210a092c807901100661f7c8828f2f00b63f7c3b687a71fea442c0bc81731ed643ea2e8c6090ba1403e27f8e9d0fbe441470f8e1d04aa4034807805123494b6e30e805513854b46028861b061607ea93cc4df24f14b362fe8fc2a58f17ec962c0872587494c3b6500da01a3eb2960c02f00b6021a93cd27921f53cfe286845310a1142679f910509fe4b0474e45078a12141c2b752c1889243ba95dc47f07e53aa602581950d060bd475492aa895b129c2569212a213442479f91050d4643ba956d011254318249554d2f84aa34ba7f9c4a71fe54936315924c9feb0bfc9504fdf89fe3a740438ff521aa43bc21e8447216e43ec26f922f1fbd4aa623f92a78c120fca8c8c62b005e4642950c60703c13cfe93c8f3ea51710ac8f8527989fe05e474e52778c124aba92bc629005e478a79fcf3f21f5199e23a8666a4a30b9c19b51ff9eca13fc0b98e9ca34b05cc7b25191856a021c8f48208a2cb18a48f1510fa2c60fc2807c07d1a5d403627f816d1d39401e22a8406a00719141114ff589fe3a747f1c43121dd1dce3a6877301653f7e7d681691ec93f6603292cc9f8700e413f91cc9ee71194023825924793db6034831d25c13dae2708f649e93186c0fd44ff9d6e13fc79fc70f221d3bfe020842903c2464490d4ee985ce0f1c19b44ff89fe3ade3ef91049d4f011c04a477f8742452227fcea709fe01d43bf9011008e117404a4ea7a10a1dfc80882591d4d13fe3bf901121f6435479f91050866042475b822904a6412477484ff21093ade77f877f2022011c7738eb703f60e847a44eb7a1f6435479f91050866188c75b877f2022011c30e861b216e442c01d924b0fb6474c06f923d1f593d2677f914921f6435479f910508663adc3bf9011008e42147b490491e923ba27b4c07301293d2611b82a915dd3cfe86a90fb1e7e10b48774f3f9dd21dfc80882590c223adc86a8109210a3b9c04c900722123c1631986569e071b4c7a04eff8efe4044023908521de1abc88282591dfb18440fc4eb7a1aa3adc049808b08461dfc8088047210a387c70e84671a5e412411984ff1dd3041c7974eb7a10a118c753cea722091dfe8778eb71dd21dfc88288571df316142398ef78212127a775c4cb25593ba684284630d5e441275cc58525e53ade85b80410c1243ec842810702123cbc8778ee7087209fc241809922c93abe020860925560bf4754c7e50eba0782752c27f1d49) (q (ReplayFast.packedGroup 6 0x2641258283005a4e1c3b687750166121c9c4529b890e4a6a9bdc37d06e64dec07982c8a71f05cc66453899a3e014c9bfc17319714dee62a836b06fa0a7c9bf86a126f54d562c89354a70f00b42b685630ab615a49c3808700c201740bc8d2519ce48bc695538782e605e40b68cb91a56339c029922f1a3e10ac691538598ae059c62c537ba6ee15b42ad8c7f1a724e149c38c47009212846d3848715c6090c115937aa70f4e1463f802d0ada156c12081df0f421ddc9c38cdd00a612846d3848715c54e1e63f856d0ab64e1a9c2c60318fe08a40ef87a5231a4e140248053188e05cc66e5387893e3774242856d030e158c2ad8569030a2cdc54580b301ae32b40ba81671be63424259850d24bd4e1663f802d1b4e121c1fb537f98aa0dac1be829f0ada061c0c1855b03124654023805109421a846d38c7f188e3374243828314464dfc0f59383824a2d129bfcae3046a093c9bdcd5f1c0a18e411152f582e63312904c50b066d44ee8c683f698ab0dac1be829f030e062462a9209039e46549cb913b00564bd49bd82830d4231fa9bdc55b0ada12841be818306e631ec70a937b058a356c1558955015e22129bdc2550d4a380297ac36b06fa0a7c9048189030e156c2b6919509424e549c2836b06fa0a7c2ad856d0312061c904919509424e540e7802b2276075c62a837326f60b1497a9382a41331541b5837d053e061c1b9818924124e449bb939526fe0b140e8802b07ca4e4c1f2938598f64e1c6d1537fa6ee4e540c38189122e4e0c97a8e151a6a0aac01c8d5b03a200ac2f4938504463804114937ea5eb245c9ca856d030e158c0c484851bba12cc15583e725ea353a9c1c917030e062463d8c7f0556317c0e8802b07ca4e4a9bbd38326ee31ea9c1c27f050634d29bed37d055e0aa46af537d8ada158c2ad8569191e0aac656520986d60df414f856d0ab635fc9048c6298ab0dac1be829f0ada156c62a8d7f18c644ec904c49f1a360a149ca84851ae544ee6318d7f06d60df414f856d030e156c0c481cf232a4e5c01584a11ad608a41f384870c0200ec6b7913b13820fcc04987e518561dc49c1513b885210ac6bd8259185531561b5837d053e15b40c383730ab606249be938924120b0c9cd938f039e46549cb802b09420f9c9ce8c5f18aa319c6358065227610a42158c7704b230729cec283274a245a9c7c37306d60df414f937d24120b0c9c4856d030e156c0c4939d05064e3c48b802b07ca12849d2d395090e4e8e6a382a9192d4e7662f8c5518b60aa41408916a71f4e24141836b06fa0a7c9c4920926fa4e6c47485e30ada158c2ad849f096a4e549c79392a7374df42b6855b273a127c9cd53a18ac64e7e1f384b4a72f061c0c49396a73b08a49ce5209a7120dac1be829f26fa15b42ad849f241208a49cd939d98be08ac11b8c5b1dfa31da9cdc18703120a0c9ca9393090a46546a7822b01454826257818703124e6c1419395272612141f291951a9e36cc01580a30c6201b42f181df080e1e742119208a7371ab46375399a3d2021a9cbc1f9039e17840155395830e0624493892b00554e4e9c984850902319a9c9cc6f090e365a9c5d38b048608dc68b538b9a6208ac6ab538986d60df414f937d030e062463d8d5b271200ac0e785e31a6a09fc11588e92716368c9c78dbf0c6231ec0e78d3504fe23a401c85e32722101c21191e30126310a9c8c56d0ab6127a9c7c56d0ab64e3c24f8406a71f115c22a825ea7170dac1be829f039e34d463d827f0ada156c1f684a1270e249a9c4c36b06fa0a7c9be8c7b0ada156c1f284a11b464e2c9c48d34a717356c1f38dbf0c620f946d1803b0bc207e4114938b1c020964621842b23c54e2e3578dd8a6fb15b40c3855b0312074401583e507ce1784250937d18f6368c6df803b271634d40fc822904a609546218e0108864e3631191e2a7170f946d1938984fe24ac9c3c4831bb14dfe1f28da30c1209fc01d83e71b7e23ac12b8c4308564dfa9c2c3e71b7e0f946d1842904861f6449288eb0f4a024c91f8c4327070184043537d8ab615b41f284a126f6156c2b683e509420a04495937d18ce1204637538182f231ca9bec3e526f94dfe030900ca6f717841f2937b050624ac9bec487090a365a9bdcc5b03f209543558c76a6f331fc3528c62922f061c0c48917122a00aa9bbc28118b54dd60a181a2a5b7191404092daa6e702bc0c953718c2a184c275536f8b461bbc0ab85208cc71c7c331856ea6db074c0e882c2a6d715dc8c05369826e4d9e36984f0a6cb053c0aa802aa6c7163c0bf85770f8d4d86265853709d94d7e13882c8a6bb0f941f4849aa6b716342c78c04a6b3067c27484a2819b03340cf53578aca157c2905355834e0a363c885b085130a341ab8288a5d7167c97584bca6a7132c2cf84150a6e45ac28f92258dae04ec91253518b1e1644562534fa13a3a4421590bca69b141c25a534987120b449a452ff86d20d9410892fea6971a6416342cb8dce168439f42c785960dc4163529d8dce1ea28ddc573253a46ea9a4c26905154c469888728a68f083c9a2c11705894d0e30881fca22b4454399534187820b12110c64304414cfe03c821ea67b0b4c1348673015e0a2a99dc68b26730ef42cb8734a59711ec8c55255823a4b2a2f3c5e724a94cde2bc8728a34b09a48d2518381aa) (ReplayFast.packedGroup 6 0x59c6844c878122321c797c6af18dd321e048937b049e061c0c4802f190e465479786af1b66365c03092c69e5f4bd404886af1c471a946ee4c8781224dec71193a51e5e4f2464393c4a79302449e3c6af01453cbe12786470ada158c2ad85691a4a3cbc352805f00b6370c6a58c9b04ca03829e2c24f1e5e1a9402d8df3095e328a9e1c16d19cd0c0e181816719e1321e1278f2f0d4a016c02e83031a1212bc64353a5805e4e929d8c56d0ac612ca966c24325994dee9bd80909c474ec40484d659c4618fc31d8d649c47388c3218d5ea76b018420853b182f24dee3578c369b0f19748f5409181224ec49bd8d7b0122318c1be836b1b0e4f140e781d10532346c6a1825d007217f41238625278623f432588e9106620c40579163276a0fcc6b784571ad54f169bd8d7b0122361c9e28529030e062401583e507ce119c1f28d6b26f635ec0488d8718c615b42ad8d73093a120c4e053c58092011c0228d6b1a3633041238eaea787060c0e7887d0462346a6c3c4451ae50d8e310864a81234dec6bd8363012209446158047048e346a048d37b1af60d8c0488d87185611246b94d87809235ac21d8d728607061c0c2850d02b902469bd8d7b06c64f040168c630ada060c2ad83030092011c0228d6b1a3633046b9849d0612120c3f2875d03c20494508809114b90c0e9bd8d7b06c64f040168d7718c630ac6c38303010d4f062fd85fd1ad6015468d43038eda1e9c8b1802d255635ac02a83031a354efe9558d6aa56b07c414c4d87830e0614030805f00ba35bc6a18cef1e7e14340b283311ad635cc6c584830c42455a1b1c3631aed0c0e0f084df09ba33041818d8686c700149bd8d7b0312061c9df802b0bc617c41b5837d039e0a649e08d73256a0d8c211842f1ade14e421043639ae635ec35181cf1a3607446a1823118c600e40be93c31856017c043810b01aa0d8a9e1cd7b039e346c0e88d430462118412e88fca78315b42ad849d0d014efe002856d0ab60f942f085ef277b127433e537b800a15b40c3855b03124dec9de802b07ca12742f7860b0cf94ef600281cf06d60df414c85f10c1619fa9ddc31f12c54ed60e88d4300da18c40e78d1b030e06143eb91d301be104467784f702ca0c641168fcaa56b061c0c492b4a76305e4615537ba76a4dec61581791aed4dee9da93b10ab615a49bd53b9810e443c3b653b1a76a4ec29dbc015002e182c1bc8569274f19748f9865698ab0c7c57b400598aa00149d38d6b276201540298c631afe346c1428cc106d60df414f856d0ab60de424f8d73090a13746c3831506062d129dac70f1b1d4ec60298cc100924ed461553a7800a318c6bf8c55274e0a149d88d1aa76b05d46bb53b38c3613ca9d3c00518aa4e9c9d8c04700a230ac9d7c17319814e9e2ad856d07da12840028c631afe121c3008c55005a0dac1be829f274e30ac68d84870c0209140ef87a5231a0fcc9d6c43d1ae54e9e68d8183144600b40228cc1024a078e0f1939ba2761e929c9c0d51e0d4dde2b184b4800b001462a93931886011c1b5837d053e4e6c6d18c7b26ee011466c8dd90ab615b425084830ee94e96127938ca727001462a939b1b4600b463d93a51a6a01449c953a584821f7c3d2918d274a49dc6ec53a5887a37629cdc04900a6310c9c9c17319b14e0e024937b808a13b2301c099016500161b5837d053e315400286030d5a30da301c6030ada156c02484a126f601240228cc505064e4c3ba537b8ab615b402484a1008a0a0c24387750d5a33323bac18314460114023836b06f20c349c14603805a30740248047008a319c9bb8c5b0c0631dc9d2870d0ab615a4276460384861f643d2918d24c631ba002c0050c0631ac04192f526f5180e0028c550496180c2188c6e8c0700b403080870eda458c3d3939b18b6180c3ba539b805a061c0c4919518ce18049c983f28eeb4ddc8e68c5a800b020c9bd8775000a12149c4cdb325eb12bc08540058eea15b42ad849f000a020c9bd8c5506d60df414f810b25ea0a0c0418de116c60ffc257846a9bc311242578dba87ff0ffc5b147758ada156c24f80050506020c62a836b06fa0a7c2048de10eea10c45b183ff08d5378624287758d563752002c28326f63154016836b06fa0a7c2b681830ab60de43ba81d7038e180c1208fc30f3a4e9c24f800507be0184806842b0862365c6f08053062a33341818a1b168a029c08f874c800b4e9c041802d000a042c257939a800b09043018fc30f4a48fc3d08777050640349608005016612149c453ab82e633429cdd39b27531c3c6e6539b8ab615a46db84412736364a9d3c2410c063f0c3d08777050600b49d380b3000a4034041810b095e1c349d48db3088e36da9d4c431086a37429d3d39300a6121426e8ccd273b05d46e85389993e4bd62578db28eeb0a0c62a836b06fa0a7c2b681870ab606243ba9389273a465402881eb09424e949d3848725e94e9e0c18a23168a049466286550e1a2d8c2208cd0a74b156c2b484f2a73b020c12d539b80a613ba9c8c3f30fbb1f740435389a70e31541b5837d053e15b40c3855b031246540288e1f09420a0c1b5837904964e423bac28326f631541b5837d053e15b40c3855b06f2062412593890eea46540288e1f09424e461888ae30e12121c6d7477581c21dd29c4c255270f1ab405147759916))) (q (ReplayFast.packedGroup 6 0x465414c43ff800a0244643875b1e7e15b41be818706d6158c0c483ff08fe3a9488784b3096a4a3414c91951c464a7c9c484831b264e146a3538998d6317c9c2c6312711443e0c38189275246549e44ea587fe11fc0488c870eb63cfc002856d06fa061c1b58563031230742418c2f232a0a6488743ff800a0244643875b1e7e182c2b681870ab606241ff8ea51846465424e840f27614a7e12a80e0a2a703cc0854ea58eb615b42b184b306d60df40eb829901220014643875b18fe3cfa691c25b0cad31fe305915287ff00140488c870eb63cfc305837d030e0dac0c483ff086210f46c99195053231fc8a98dc298ff15b42b1868709650ffe0488c870eb63cfc1ff8c6b049601840c3818918fe316c8ca93c918ce3326043876d22c64a7c1f94c7f800a182c048837d06d6075c14c86a722a631fa1ffc091190e1d6c79f80050ada0df41b5855b005e33240eb82411d4a0a641ff849d1b264a3492b8da687ff348c664836b06fa075c14c938507fe4e529c2c3e506d60df40eb829901220014643875b1e7e182c0c38189080600ac93bc5f10cfd33260488c870eb63cfc002856d06fa0dac2b1855b0ad2332414c8d250496182c92b93a49993348c0178091190e1d6c79f856d030e156c0c49195093a49dc6c98cc9045209546a5805f277133260c48187039e060c1258ae314222414015805103e233240928afca4ef00bc048806124ee1fc43b89384a4ef01840c48187232a00bc0488c870eb63cfc12580870eda458c9ce825524ed4e763ad810b0ada158c77d91f10b8a12cc1f980e11a8d49de77d91f125e2351a691d2770eda024413f8279005e0014643875b1e7e182c1258d2324ae4e749d2d1531a714e7613c856d030e158c2ad8189232a1274887d28d0965348e13f81870312348c8ca910f1b2549de048827f04f2321c3ad8f3f24ee018402f8d4b1a4609549cb8051271d49de048802f27093cfe0c3818918ee30fc6ea8dbb005e10c403092771e7e09fc69891951b3e443c3b693858496021a79fcc77187e37546dd9277086215b40c381830ab6062479f8d31039e465424e846b14ba2d8c4e0802b00a207c466a812517853cfe0308431005e3cfa93bc061086200bc0c381890906367c8ca8d311e7f0904666d29f20191d6e643875b199a30fc93b8189030e0f9c0e8802b00a633540b38d011e7e05d46f552778122321c6668c3f0eb6367c0c4818707ce0744015802d18ee37547528d3100a24f2a752c43d24ee4e92666c75b000a0df41b5860b199a19742588255053219fa258c60b0cba19142b6855b09624ef20cbd003032e0b22666cccd1d4a4e143879381187630dc21c8c2ea70b33347528c511b5e10f46f35381a702366c21e8dd0a70311042238d96a6ff060c0c281c49d4b3a943ad810b0caa065a752c091258e158c2b684b90eb63a9412a81969d4b02443ad8851199a0df41b5829926fe48bc9c093851d4a05e46cd538582f234aa9bfc5630ada12e49bf938502da31629c2c27f27854dfe06a818506e60de454480f308160cdc37b86d716d247fe2cb91fe999b06240c383e70eb6074401580910ada0df41b5856306f2465422a8053053212e49638ccd25ea0c349c2939d04fe4dfa9cec18314422d0c092817919a14e160b98c56a5eb191497a80f322f93336048875b258e158c2b684b90312061c1f381d10056014c9c28ccd273a48bc0b38cf8a70b06240c383e703a200ac029844701e6102c9d592f586e60de48aa922f066d4b1e9638c368eb74bd43ad8c3701224b1e3538c468eb702441258091279a0014305856d0ab61d6c62f805f258e4e1424e93c9010e1dac3eb924d081e31fa9c2d2c70eb6317c02f8091030e06248ca92f5275231fc8f4c08723d24932963c75b18de4f3421e844718ce31cc26f922f27091d6e9e6863707ce1d6c9e792c71a9e111c6a984df245e32f40b38ceaa58f1d6c1f393cd0c6e4f3c97a93d11bba111c6f984df245e4b1a9e8c05f06d60df40c48187232a0a64017809106e61a1c155924d058a1eac3d386a70312061c8ca8183014609fc0ed8a19122e04940298ccca79f108c04880050ada156c24e93cf27a24f5402f924d0f561e9c9eb93d9087a4e9405153d98d4e365a9ebc1870312073c01584230c16195c0f385dca7ab353c21e8d46a7a3377421e8da6a79f0014305837d030e0dac0c4865d0d02195c14c81e7039e00aa3adc091279a0014305856d0ab64f3c24e840f005e0f9c0c3818927a2073c015805127aa017c043876d0ed6458c3eb924d1bba369c3ad8cdca7ab4f440c4818707ce073c015805127a732f40b3817519d648bc6a953d1805e4f446a78d471a2e1f7c93bd15d24ed4f46017805f010e1db43b587a70fae493469c87df1b4d4f3e04893cd06fa061c1b58189232a115414c92f5279e017c9e853cfa79e4f466a786a71abd4f3e01780870ed61f5c0c48187232a493469c827f04b62b829e6cc870122375435392f51c094f2e0b98cd49d4b00bc1208ea4a79300bc01a8c66a78b472405953a9806600bc62d53a584821f7a9c4c24b23c5388e711842b088236ec9d48db69c47364c6cf84351b361c3c6d74c879c46321c9c48c37085e4bd46195389990e388c224843727114dee9bd84430892365a9bdcc37087630ba711cc870122388c3528c469c47112471152c799ba) (q (ReplayFast.packedGroup 6 0x33661598229195231bc483809100fa08e41258d4298df01346374ca9856632a4615823f184532a6122824b1a3531ee2b6856309711d663ac92d2983b30746ea4c6f8c2e0a5c0fc4c438206024260ed3771b751a060c381890d010ace159879f82120242159c56d0ac605f60378c6e828f108c96140db90524732002cdd901b600140848c7a81b7001463d8c1d009e0f9406d8ca9028e34d40be8c430066016c682879f1afe356c66c80870eda1dac15987a70fae38047fa91f71c321bfc70e4d7f830e06240e880810055341606d8f06983b051c69a8da30c1201042ad856d0936036c654800518f63074621843d00b61e7c9624c1d86fa0dac0c1818900860a6c069479f828e34d41208d7e88ab1824020879f2399051e0028c7b030e06240e7804d028e356c22a8c1d232a00ac6d183e71b7e35fc6828103188600d49c24d05800a31ec0c4804d0ada061c60e81cf274200aa60ec00518f630749c981051951307603f8075183a310a22ac45519b3310c21e8447231a368c6f78d0509be336222ac4550846001463d804d00ea36fc21784251c02368c12c8efd0192215a22ac00518f601340e781870312465401583e71b4610946df41478ada158c22a8079028d33660b38cd888ab001463d804d039e15b40c38563031200ac1f384b501b700140828c7a800b115462180db1952029400280771839115606d8ca9014a400a06dc56d014a036c621856301aa12d403a800481b703542b680a50ac6036c0488147810212d206dcd5b0472356c02d8099014a3ff470a80db0ada156c24f84230862112421e84471b7e38046d18def0c1e401c00785392465036e04c805b1ab6051c682802f25821dac06d82a91afd051e6ad802f00b6051c8c692c10eda1dac8b191d31df636fc22a87d725c20c648ae44558b8a18943178e011c3a149422a92af1b4546362188449088e36fc700922f1bdd45763b591d3030e061477d8dbf00fe056a7fec2b50c563ff20a3c2391ab5036e0e492730fae082410280db0b9e051c3a6510f8b2e069a801c06f000937862188de09e7f01449cb4ea59ae637749268d4e9a3f15f41cc872899ab02048014c6f80ea12d262dc43124ad30760b68d04920f024448380ed183d245e305801d003e0de42b48633274d241e6158091120e30cc040807f06e603541be82c3184e0aa448b8c21184e0dcc1bc833304660c745764917920e30cc1148c2b01220204613807f183a026402c82a918420c7495f490781aa4a7a47fc60b0cad23ae373851c8eeb01043048cd50fbd1a062f085e3005512c63128fd887ff01948da419795de0b6c59a409187fe001448b81970eea02446ea8257096102461ff891703a24ea43ba8d970122061c0c4864718b61a04023802b07ce36cc214824d07ce061c0c288b711fe119c29b815d120e050c67c46818eea024448b819718b60ffc0e893a9000a19742b6855b093a0df41b58569053231bc051824311d60114340861309e5316e1ff891703a24ea400281970cba15b42ad849d06fa061c1b5818904a60a64046802b0bc21a023bac3ff122e07449d48091030e062462d87750452095c1298d1f0d5e367c6988dbb090600ec13f8609239a109466ad15d07e5319e217843b1b251dd604886af000a245c2b6855b07fe07449d4849d032e12c4070809118b60df40c3836b0312367c2418f0707ce00ac0238045053234c466a827f0ee912c6070856d0ac612c262dc917032e00142b685631d4a038462d8c77096312c425a4c5b8122245c0cb8ea501c20ffc0e8856d030e158c0c48c5b008e3cfa62dc1d12752319c21d856d030e158c0c48c5b1e7f4e7c0154c5b98b6090c0228c5718b60dac1bc830d05fa023c57d4ea587fe245c04882572729065e1ff8917032e15b42b184b303a2061c0c48d1f87ce02340154197922e0df41b981972761326e1f384b298df31bc13f80a295b71bbc19b49179e7e0dac1be910f0532245c048800527122b6c9be8c7f1916326c96687a5231a482c18493a2993732941548d569917345c1548c8a95b70df41b5910f0532001456d85e324ed2b6e48b809127120dcc1be82c31d4a0dac887829907fe00142b681870ab606249d4849d273a326c01593a527162b6c13f8d1f087634c256dc08d15b54e962b6856327494ea60c3818907ca0124015539d922e02441b9837d05863a941b5910f05320ffc002856d030e158c2ad8189093a326c015939d27164e9694684b8a73b023c0468aeea7130df4752836b221e0a6448b83ff012200142b681870ac6156c0c48c6b07ce12e49c4802b0092127494693958d5e31da9c4c0050ac615b41be910f097219741b582990bc619fa9bbc4251b3d4a7e2b6840926ed443e1ff856d030e158c0c481cf008e00ac1f384b51e7f041c1ff4c9b87ce0ffc0488c6b1b26120c08383e71a960df41b982c319360aa44aa491787fe061c0c48ea51b660f9c48b81cf008e00aa48bcd4f18de0ffc048837d06d60dcc14c80a304fe08ac08382c3193e0aa456d808d122d3a9620483ff1c4715b42b18ccd820e12d2475c187031223a4475802a990f041c161475b88124ec21ffc3ff186e1d6c6d98061221e02446378c871e7e15b42b184b3096a388c9c28d4f01c24a7c1148ccd0145388e3ad83ff1b6630dc0488c871e7e00141be818706d606242158c7f1b2e) (ReplayFast.packedGroup 6 0x11523eec6df059e001495883e7005a35fc10482b306fa060c1b9818900b201fc03d82c30ad21f7414b80d308fe318c01a93b898c705b46784569803a18dc1f3860b0cba1a6c2b485f48fbb1f743538d971d4a00d49cc47dd8306062469c8da70066115404382790eda034c8b192a88edf345c6a380330fba4a9a36fc6df01221dbc6d9807f02da33e23b7c0910106336404880590dbe082416782b3000a31ac01780870ed61f5c3b786331e0e01e403b8d4b19ea3734649927d1b911dbe3538dc28dbf1b7c2048cee8eb7007c8fa46df8122102416780050eb60c0e00e801f0c16197431985f5060615a62b1837306f215a436f873f0e121b02181c56d0ac61dbc34d4209859e0acc00282091ade0c0c6318c771b0634140488cc1198931de0028c63041235bc18182b322c9318e0178c7718c534161048cef8ada158c66ec1050969331693a8d8a998318cc6c78c938ada158c6d1876f81fe12d2181c4311ae508263b782091aee111c6b942098ede108c181807b19260f9c0168d7f1a86017c16782b3000a245c6c18209056a1eb49188cc1106a318a660d2b1275a35aa3ecc29704b51dbe181807b19260f9c0168d7f1a86017c16782b3000a1f646bb8459122e360c8c8820918c61ec463b876e8fb30c0c03f8cc086070f9c0168d7f059e0acc0028187031202440158c77256235ac9d683031aee1f64660c16f19dd327e23f8d348fb335ac0e78d1b0c1202447578ea919810c0e6a1837306f2455491784591b160cf46778327131d00b6007809100964ebc007809100960acc1818c9f0fb24e3c0b9800f0122012c016916519b932960828090993f00141678825801e20940484c5f81e60b0a156c6310559315e31993b68fb3003c048804f081b1034215843d1b6510366c984311b2d0c0e0078091059e00142b685630c6e1f641818459276e1032181c05f009a012c027802d001e001415993810606315c65c808708aa1db43b5827922c61f5c953924d08fe4a3466e4c57809e4e0402f804d005a0acc00280870eda1dac8b187d7249a315c80783f31a5637cc23f845504f24a3262bc04d000a182469c88258c16197433e80cf0cfd1f6600282cf0fb22094415c5690ab6003c048804f009613b2412c637001e15b42b18459276e4bd425c47d9859e003c048804b27a5103608284b8860733140ba83031b350b3e0418005081a0b3c21187e726f60b3c206800508461f9c6cf843d1ba90b3e15987d91056355c1678dbb104a18c462f48258fb220ac6ab805f081a35ec0418005104a315c69842cf8fb220ac6ab805f081a35ec1678d9f006a0acc00281830312327c007807b104a32940438d310eda1dac14b91630fae034c79d847f25e1327e1f387d9081a061c0c48c9f1a6233260e7804d0055327e206882b0fb2355c6bd82b300be0b3c6cf8035010e1db48b192a090571f642068d7b10560f9c6bf804b279520ae1678d9f006a0acc0028183031236ec030882b1a620a5c02680d308fe3322415c2cf1b3e1824030803505664b12412c2cf1b3e182401a82b30306062404384550eda09e48b192bb01a50b3e1598005030e060c0c483e5009e12643f380d304f20a5c6988033104a355c0e88d7f005636ec02c807900fa021c6528d010eda1dac3d391d3239a3f6c40c86071c0a38346b282ce904b00cc041805f010e1db43b587a70fae473492685c50c0e38144128e09194a1374257846e8fb310340418005030606243ec882b005a00d40198d051bb120ae3ec8d09081a356c64f882b07ce35fc0278d96993f1f646af482b9a9e017c6b982b3095e327c9cc882a9ab70acc68485fb0fb24b0c0438d5b095e357e6ee86a51ae5356e02d8c9e8fb31abc2068d5b0fb2013c1598d6b27820414649805b25891f662068d5b0fb234241f38d7f05663784002876d22c61abc6df47d99a120f9c6bf8d5b081a0acc0c1818901a609e46af87d90f4a48fc6f0c08700be016c0828c8e9abf00140c4818301a60a5c3578d1a9ab7103400286af18ed34262068d5f1ab600b401a80330d5e34240024dd981a60a5c72e4d5b8d5e356c6d94d5f856600140c181891ade018463b80870eda458c3d38d5f1b7e034c02793c1277d36fe23f84991ae6472c6b54d5f8566001413c82970fb2346a63bc183031231da6adc2b3271934d613c80d29a1334140c1818901a60a5c0514d058932365a63bc02d006a00cc6b58d1b09320a5c0694c5f805a478a62bc26318dd103615980911a0a34d403c8c571ab6103462f8d4b24ae357a206c2b3012234d403c8c571a0a356c63b840d005e4de2206c6250122016415980870ed61f5c2068d090556478c6b74d09812201dc0b68d0898ef024402c8d7b18ee355c702802f23d1315e0488d3500f234146df8c571af636ec63b8d5718b300bc9c24c579a0a34d46df809100ee01641598dd90f6248fc3f78087279200bc0188c6b18b2315c26f862301be31ca6ecc2b31a0a34d46df8dd90c46478c0178f2f18c537661598d051a6a3764002809100ee01e46a58cf52452372431d8da31b99376607580909b7f37846ea84371b65368e32e8738859f0b3c7044d5b9ab610dc2188dd49ab736ec2248db29a6b341478342098c56493410482b519253416041809119b301ec0854ca9a2da1ca2159c005045232a463782b3120e3364125816d19dd))))) (q (q (q (ReplayFast.packedGroup 6 0xe649258190826303ec8ae40cd82620332925c8691099491e3dc878aa47f04d4186522987f24d828fac587227d47a603e8222825704ac098802aa39745141ea4eff8b0a3bfa8dac3ad075e2a7a8d8c65d0535465e1d08377060a0a62417d205105e01e44a651918a7e370a071c0e3105e01f40d8518d8da6364a8c0c5a50e7d45b61bb836906fa139a8b2c37706d20c3a8aec0f5005545565f78143157144b617586c08eb31d6498050fb861e0c4402881f8926b24c449a85f4a1ab19c45b6506b85d61b2c8d8500f8af215f4533500d879e04048bb500785d200aa801c58507f2383670684ea9ffb16240cf46f58d860c52378c6f50de1132626485049fc7161424d44e7a296139c1c14f6f875a3dba7edc0790fc53de60f2825e9edf0eac5c64f6b85d60e0a150c2a106293cee1c1914b04de17d264dc3e919351af635e85f49e5f01bc4a64eff87f2126a779c1f105393abe2d483d10e853a9609a819e8d2b1a542fa46f18de217d274ec26f0ccd39763618def8a8a37ba711c6e90f513876426811d0d8613c270cc3c9070538560a58595034938362b2849a9c130e8409a80d1033d381633793369c03151409a8dee9be707b41324def87f213c2698c3a31a6137862fa8ddd04360cd2150c3770541377637186ed0be937660f282649b93167c25c4dc3882a148a6dfc58926b10906120900c9b770e6492544178c62105a6dbc0651ff936ce3048efe844b10fc1124da788523bca698c6d31a6133161dd931a993f161c6624c1d88e6327a36fc6df1839368e030928a9b3716549ba4d9787224602185c23b0615364e1d092ee9b1700f47b54d8380ee497a6bfc0651e7534e61ca8d389a57165c6954cf1876e33c26bdc59b256d35ce2cd8c8a8e770e6439d46e58b4a1b926b7c58125e535ae03690fa9acb110493f4d5f80e2483a6adc237248d2066035881899b3169c66c49078c2e241a6abc3e71afd200602a88008b9709642e5485788c6215a428c08110a1353e02a8f6e9a970ef489291210b2e34ac0d286d7027614826a3c573098616ca69cc57b26e534d6099819e9a630b9c8354d2b877a1cca684c3990afa1e1c894819124aa2132682c20f242133c62c990d499df16741e5873e99b30f3408081b09993163c2d84cc5826a330636984ee993f4b3c24e4c9785d2311a649c1410b6d31d62c685770b6131ce63a8c730add323e0ab8f78991716042e1454fa2421cd4398854f06461f1263dc4b90aae170a63bc59502860692635c5910b6646bc40d8687224a480c06a81a698cf16c4631d1ab0e65315e1e38e9c90730ec434582d7107131362d483d10e7d311e16282c901364ab2621c3a1225a0c3a619c3a103ca44b4977473b8afa064a372c6930dca1cea617c1930f1e219c3944c2b8a6a170a613c68d0be91da63b481a6983f1b94951494d87a24af2483c04d052e07f2415c491092a15ba412c6131b0d17468b185d08fbb01cc12b845e8fb313fc2cf845d10ae161426592d88edf16142398eea844b08ec112456980e2465a20bc0df24b63db2206c18703123322159c3f908e108260209252805b00142b6837d030e158c1b98189005a1f743b78907185630ec2068c1f186e1f646218c3307ce4ac461784391056309c16182a9104a08244a6856900550826016876f081a310c61983e70fb200140c38189104a08240e78c46841300b43b78c4318661f64002840d105630ac60f8c2705522094159841706e60df4161825b0411311e20b802a904b15b42b18825097120ae3ee802d0ede310c61983e7105635fa621c40d253d1f663b7802d0fb11036016876f0819308e0378c42922f245c6db8db30872364a48bc9171b3610b46cb4917884e10946e847dd8fba1dbe3b780750f3d23be064867c8fbb00b43ee876f08b21f663ec8c3e8fbb00b46158907000a1f7461f88ef18460a5c63f92c691df00b44838105005a00143b787dd187e30ac483856d0ac6307c4778c7f097123be9178c2100c600143f38c2f008218241f382b304f203048e68d7f0f3a309c3eb8f3b249a18bc6238c4d122e45523eec02d120e00143f3937b005a241c3b780050fba30fc082856d0ac623bc62b84b891df307c61583e70ada0df40c3856306e606246bf8c2705860aa44a6802b122e12e23eec02d0fb330dc3578c2a8edf388c0168cef120d1b7e6338db30852365a22ac06f09690ab603682ac881b041448343038212096a167c0410c124732104c187031223b4477802a805b0014104802d059e020c20680790216108c181440d88460244181c7e708190b3e00282cf041200b4211860b01061154319830318fe195c3ec809088ab4ec4016c02d059e00142b6837d0ac60dcc1f38d7f08aa024403d82c30ad315a425c4455820a082421180050fce0f9c0168d7f059e18dc1be856306e60b0c63d865d0ad21a6c9c0870f22aa1cfa104c20919de1b7a104c6df020a0f9c0168d7f0412017c02d8c8e84130dcc1f3802d1afe0df416182090312061c3ee802b0dbe0b3c00292b10566115464b8d470552318c4a64455839e0b3c00292b107ce00b46bf8209056600d4043876d0ed6458c3eb876f08aa11fc95383f319163f8a22ac2b3005a0f9c6bf82cf000a073c1b9837d058618dc104860b0106060c0c480d304f2348c22a8c8b18c71954476476f8306062468b876f193e) (q (ReplayFast.packedGroup 6 0x19c41cb91292922152c394549184d20e5c3db875505ee3ff286ac66f21a9523ea1a8a4e819f079c067548d85321974a45c6170cf9520e1e585a529061a343a1546b8dce51aaa44c6e90e85521e0c2876ea90b19a414e54838b4a17d437886930e85033e0678298a9030f143a383daa8870f041ce9442a8b31614a2c547f85de0cd29acc20f078e4d62421c553108551f610783c722a151ee1e6810126d90bc638e82f1070551e68929121230551de343872ea8eb09ac0808c56856719542a282b2a8e71a0c2905471a266213408e9458a8df0e4c702546da85621b2a2ac1cf03a209721b0c36105c65152a35c539249151a60929132a8cf165460c42cd8d0e0b3213ec27d24014b061e592c0a8cb18dc2fa546386ce0cdaa30c65304c54f369e68b8d076e2eaa7fcc20f1ff1517e32a8262a68b0f1c107945f0f3221cc69593390dae1a1c9a2545f877a165c88781a501aa04eca2bd45718ad51761e586e928b71d1c39f54598d864f6288ec3bf0e8e1ba488e5277879649daa2bc3771a0946061e586e90e8e4602a15c39928554f7e05293dea8ab0cd40ff82b6a8a71d1c0b154518f9a219c392544f84320b0aa26c3290585512e135914928930a6c02694478c2207ea7a0c6c91e81511689291211d6e0ddc8c1544384d620f443687932305510630684f0a87f184414e543d8ede2f42a1dc69f0e5150e633484a2a86f45bc2b291c0a86b15f46cb4fdb8c723f6a41ec3990afa1e1c894883ca3070ef48c154338f0a365a70ac3b51c2920f639d883d0e5150c6580834316194fee1e693faa85f1e1c0c8542d80aa23eaa15c787225244cc180884ca8530d241a78bb4a84f2134a12c57d284721943b28d968d9f1b3c2fa53ad8afa0e649d6873aa8430134025830c8d2b0e24143468f8d1e1a52a0fc5fd03c150762cb83bd0349443e1de910ea83701242514adb82762b6a967d2cf17ba0d2458b54198b520404a0bc4730d3212e2a0ac41525df167c9775413828a050456a54118a6e132c8b7c3f922dd503e309867ea59709c4965540d83a60744162532584324c9403b82c68d671d8c359540b88f23baaa04d21d0e493f7e09a8fdea38b4ce41de85972389501e18693e903f150169e58734a3cf1c7c8f354038d221a5c2fa5401899614dc9ffc58507f213aa2f2c5e50cfd099e89093bd076a06048929121221e0c9406a87c504ce0b229fec153029a00aa9fdc10119b24fd49fcc07d05854fde2c293d8864b0edc2cb8d2b064a06927b5c71d1ed54fd616482c30c7e1f8a8c9c58523254fce1e885a90e864fc64a6851b096d03362c483a301994fbe1c483d4a7db073c0ea830ea6370f2498d49d793ae276c0154fdfa7d23f7c186482f8d8620ba9f5ca9f17564c4c5c64eb78b2e0ef489291211d6d4cc61e59330a7d30c3430d8310a7cf0f2419a53e580fe058270cc2e71c3145f612e826500e645f29f1c8730f3231da923d2470515153e1dd87bb0a9d4f860528669233d4f7e3348eb8a7bb0ec41ea53db80ee056a92ac3b324a94f6629c912aa54f047495353d78b4606c29eac6e9066d4f4e89883d4a7a30eec34582b8a79f169c95b53cd87660eec5f953cb8eca21ca9e4c247203d4eb63c793aca783159c2ac84eca60b09ac14d424984923f3c9828e7884934f0411e82491f6d1d060eb8740a78701bc03982c2a21344241ed53c19cb608c473253bf8b2e0ef41738335275e4ab636b813b25594ef63439338a7730e6489953b78d860c3a896c4d10dc21b2c89652a9877a165c9549338a76310a47435359877a4d629d7c2e706653cbe0388f2e8deb0e6437a5389814a4e22617c3990afa30ba925d24b0e754eb6433872aa757448467853a781ca1fa29d2d3a3049a31029d1cc2d04a235f29d0c6d3061d4e7e6a2823918594e7620a93978b3e12ca9cac37705314e4e32180790445309e34384b68e83047418646e58b4a1b946138740829716541de8cf102964aa29c7c30507054e2e73782451f894e263b2873aa70b1ccc684886ca70305b474d537d85ce4dee3748334a6f34b1c9bbc07102c14dd6439879926254d6613582c322a203543439359221d4dce0f98c429f7701cc7dd536180e61f8a891d1231989481e132825d00e6481a754c0411d514d668919338a693164c6624e098b12382299bc3cd22694c6e3778157066d48fe1d081e505ce48fa752c5871d494c4e2cb91bca61315e42428728a5d701f497552f58a72132c64f52f18b124bca977d1c70a3d3786173927f09ea1c746f046f5a266213408e86f4a5af161498452cf86a20d1c58640e38b520f4407152c785d2044418652c3871a1c9a960c6f70e854afe36b8d2aa5631a1c9584de185ce13d41e3871f1bc14af63698312a5771b4c18846d18da207b418952a3a6920e243db92a2905f075c18740e3905e038c75752b181aa4ada957c415096d325e1b78377192d4ab669592a9a246069275bcd2b1d6e0692250c5550aca1282953c1d706254a8e3e983d4a54307548035183a672460c887529f8aa64c4a806c69920194a361b7830ca5171c7c1378382a4ff0e840f986d1061d49f634380d50fd5153e2a782b6a4ef1ba48c04ffd8ce209a414340fd81a23ff2072c0fd01c949d63348724a4bf449c0d2525b83ca097292bc57d0e51495617187c481ff03fc96b5253830e0ba489a515d8afa) (ReplayFast.packedGroup 6 0x1c0ca9b553980e6088a825d013045a412aa9bd087047e404aa9ac8510dde4582886ce0d0c221c1c381910caa6740141228e9aa21b401411f9078a2130e748844e0d8e061c1c37f86510c22182c3078653221a161470655318aca3f8aa97c0c9053954b6215816d219a14947d3510d838654b433790fd0cde443480990b90952109c86b852502e23ebaa96cb1b164a14c487e9005220219c417f8ae318862bf292cc58124b2170a885c585221554ae7f784271fc950e60a083b5297144ae2bf853522550a861d081e505414dc640e878722521cec68f80a528714a0e9b8867d0e3e4a0a940d3b925020692a94cd97250231daa93c2dd27dd325e1759403192d54961c682dd0ce24c2c9f755238d6a1d8c410520184d2480466254f38776319aa06d4f3088610dc8264e018da63802807c575201d4dae1c8936aa59703e4965437d86fa00b4334836b053d31ae1de8c6a988f50346235311871a4c429a6c59f26991f8609d87e0a3e7193c8f94ca98aea32a2a90c243045640fa178c18705e1547e2968a12aa3b031475253738c1a4dca8d6c58f235a16c2a8dc50d29f554668cd8525275d545e0638ea4aa2b169c07892b6aa273a0421d8e94aa2313a418653cba796444aa02d4050325543e9958a1eaa1b006400780d2aa17163c2c8858d15ad54262b084b490d721ac186550789ba0c42a82c8692655540e1d78c76aa031e1c39d80a507420a7c1bb8d08a23f342439d8377223d53fe2b0856b097153f62cf851ea9f701fc21054f98f2216caa7bc6450be953d62988b68a9e7414c215905ca9bf537474094df1d2939ce73c8e71085239caa78c5650aae13baa48d49110e5318e63185b2a9df0dbc1b2830ea373163c1d891b8a9db1b4c27954e1839e53829d2c3b1235d4e8e9d293a2a9d715842b584b2a9d3167c64d4ea587463a92146c4cf05193c0e1758f02a9cf110c84d4e19830a38629d2c24b2749407e684881c9cdb39b480f54e58716064aa6ed4dd214e10ac86354e39d1e3e740b38f58a9c3074c14d54df88523a22a6ec4370886423a9eec38d27b9536e2988abca9b30a0413f8edca9af05b47c154d582da3e72a69c60d0c220c3aa68c1eb00a60c4aa67c3b127a553361df83c10815319e2c78c669cdb093412582331cd904ae1d192a106220c3c0e7812aa997481428e54c9877252e2a5fc1cf297d3fee70a89ae8187030c015428d85d23fea0d1c591051a068aa63c3af07a9531630784ea9e770e8479d54c38bea5306013815aa97f074412d54bd8f0e34e2a5dd0bb21b610dc74747918f220692a5cc591051a06928a6c71b05ce4532a5bc37706d20c5280fd4b7203e094473254b7847208ec73c54b580ee01e49d754b18aea4b0aa55c3a30306401e8a59007070552463fe85b2a91f16442d953d3871a4f4c961545987720ed45c24ec39d860a147e6543d8b220ebc3b4543387724d5245dc8d7265622eaa15ce7702e63d2a8c1cf831cee059c7a546cfa242449413583c723051b2636486cea82711cc064919ea7d712e42b784cd2805451669c914527dd1e361d883af15b11cfe39f878d2825489e1dc8c769a5310040c6478da4ee1e32359c6b310e11e360de878d0e7e504a3c6c1b90f1a2f545568a43077a1cfc5808d2924470e748044d2996920b6c33891391b22363c843885b0bba449463b943c83ef20040fb922309451e361df873f07b60e741a78a1507222b9c09294aa8e7f1e340b185a5078a34a439f868d037206f41ed839d285625fc4bd8aad1702290c5a483b927d60b4c3388bb50282489c60f8f8522fb194c8be542b878a0f6c1ce94af26620b2ca1594b707720d0c5aa8bef05a652443c98c76a85752c455c525787321e1c894873b24ae0294a4253eb8ef640245e8839d18ee2d249e6d1370f2544ce662914f1c091e36a1981b9037a1e345ea8a43155a2ed41cc931302961e4c5e88787225244cc702884d023a51645e6478d837a06e49f58365070a0da41ce878d01e60b24343942b296a4ce42cb947910e61e14a47478da95e4f34a5c8a6f17562fcc5ba812505ca09a43c69132a7d70f6c1e093eb28570d0c5f953eba976165ca5e8cc527d628dca158792a97b21b44398787291f1e648de948ea9770d0c55c54b9a95e52d42cb94b90b2e2cec5aa9375198952e6a5b8cc505a6524443654b786862e32a55d13310d244e2a19d009077e0d9c1c28369073e0e740dc94332927083c62f5433a8662f545218aad16922e042cb857d0ce23314a34d14f0e5150cea3494b529262dd45138eb70afa50caa49c2d3175628dc75b94aaa8d352d4a348a6f28622dd2a34ceb70f0a216ca499469144d524ea499139146d524e2cb83bd198a524c43654b594022a3ca18c57d284644e2a14c3fd09d5504ea149430a2ab504c8aa54b3841e045c62b506da0da0c7c80d54b186862ab235ed13f0d7a15baa57c17f03022802a56c2fd1fad52ae42d913881fb0e9407e4d358b0e0e940658d34a8a301f48bd5445878e511213dc38f04f60bfc17b9450a953449463b54a78dde0572a52c59f1a95528e1768d04a943055c66c5269839249a4103549f871a1ca2a4ec6e109a2147242ec64110b9526e1da83bd17e55266134838f0ea945f62ed861722f9525e12b8716a92b44a470252ad878e083c1de85971a0a4ab419a42fb8f6e1d5417d8286a927))) (q (ReplayFast.packedGroup 6 0x440480290791f4e010418e80691fea1e743eb924d040a43fc15484af1e590dae21c8e6286a740cc21c9046835f54ac21187070e064fb40d78353208e095c8258e9b0a4a05b428a435386a6108c21686bf2096095c81d4353a1ca410c12b81791d2506be9f6952b04521bfc383870306d6412c12c88570a2206bc87290f301464314837860706a605c47d0876f0ad20c647e587ab0f4e14240848ede86a743940bb8f5c835f1c0c383836b0a22412c42b84230b0a54ac12c93ed04521bfc0d79101219a401483c82ff0c0e156c3ce87d71f961d4418c8fa706a613bc9ec84cf26ed0d4e1a985688ab7077428482811dca1f9c87e43538e061c1c37f910104b2401430382ff20f208a42e685190b4616647d38751063a156c3d583530f4e0f4c28481c5032a3b922e6c4d710ae20ac92c41af8e0e1c0c1b5904b10ae078c21185852a5609649f682290dfe10b486c938b1fde0bfc30387790f3a1e8c3eb88470d8e17347b68f9b035e146437293d8835f10b486c81af02ee3d5a0d7c4231fde0bfc3038779209606bc372477983ba14241408ed70fce435a0d7c79d0f461f5c42386c70b9a3db46bf8f9b1e4206bc6af46e58846135c41b85119bce37342168dfc86d74fb4a9586ff0e0e1c0c288836b0dca379c6fe8d3f088e096462846e58e061c1c9f684230a4a14543ec93810e061c1c9f684230d7f14940b885148a2344048798e2b088e1f64751436b8e061c1c9f684230a4a1454288836b0fb205c49c0455b8f861f048fd87d7273514567d08fa71a26111c3ec8e568a231c0c31a86ff03c6108ca9593ed03fe075c7b08515063a144228ac3e529a20c4ca77830f2a32101c26b83790d7e16142fa84750ade145437286fa8a23075ca95851109fe096a288c2ff27da0f9421181e30dfe18d438387030dc21bbc28885150bea156c3ec8779080e4a4c23a92128ab7156c6f385c3098a2ed27b0c1d70a4a075400e80150842101c377876f06d638ac689830f05fe3d829f6c3e50846078c37f86350e0e1c0c1b6871d0e3e37fc7168de90bea111c21681cf03a24fb46298dcf1a8235a427f852505fe1bbc68a8f61863a258a3bcc0531ec1171601c827f0c0654b43bc85c50f4a1422a96cd7f0c061ddc3d6504baa5a54dc82590ccaa6f10d422390c4aa5b3a6c749842d1d193d867b08e9b02ee39127b0c17902e63d82706ce0d2a5954cea998e851d3610e47495533aa66111c22090a4aa6742bc21e90e4a09710c48724e0da09610242168e0caa5b426486684391c1954ae0f186350846195a9c5d0631b1e36443ec513b845a409a85cc05109e13836852842721890d2e0b88fa083c74e2c1a5860f0c161c0c70681e32172109c86b41e39c1a4e2c0f1834b0c1e18442fb86ff0e0654aca968427008243647fa87a50cde44eaa96d099085a4292706d38b0c1e19443818e0d0a4a398e0b88f949c1b4e2c0f1834b0c2217dc37f8703087238343ce80a3008254f40f04e0d86964e2c21c87d70c6a194c73184ff0dde4d8432885252716078c70687032a5a05c47c5552d8a4a410c7d08069063a2c1416b8204a7371b1c2e68f6ca717182c383870321ca496687e91ef8d5a41e2825d0af084a4392731c60f0e0e1c0c73190af0e061c1c7318e9b0e061c1c328834b2a5a398e0f1834b0c1e182c30885f70e06398a7f2d1ef03c1398e7318e9f088242e2731c1790ce219bc7318e85059e01049cd41e38696194c30786110ca218d4383870303c654dca998441084e496473186ef045a4e2c74680810fc5078e38187070dfe182c3078fe5215e18442fb9005220243f402082ff0cde19c40f14fe58c1e1844381904b1fca08fc82b504ba09619c4337834b0c1e18442fb86ff0e0610e4a9f504b8696194c307860b0c2218d438190b92096109c03987e321ae1bbc27f434b9c1a194c30586110ca21bfc38387032a8a5524aa5834b15f60d145d7434baa961c0c38386ff0ca2184430586531c1a5514aa4834b067e2c1aaa5c7030e0e1bfc32886110c16194c70695452a921b5c37786e92a9e552c1a58b20aa971b5c38186ff0ca2184430586530e0e3834aa295490dde1ba4aa7954b06962c72aa5c7030e0e1bfc32886110c16194c70695452a921b5c37786e92a96553e5e48afb178a0b7c88a554ba22a552c16b82dd05be2bbc57083a52895552e2c9911526460b7ca368a0eaa9355245dc53e3877a4f8c6955549869e2c42aa2d5492a8a2f5c1a48b10aa8b2c4437782e717ee49fc1878b592a8a19c487e90d7209613ec3e58faeaa9355241a383512a9555368948d1eaa971b5c58386ef0dd22c7488a8b20a397472c889554985ba0b7c6218ae0a22b0ec42c9911527b9551e3c393b8a923163ca489322aa8b0d941b3852510a20ccaaa0c57f09d554ee08e84f0a35716442d991ab1a5554dea9d8e84a4b349641168e62a4b34e2c7428851084e3a322abc5650aae13aa886c59925d915762ae85c2a2170e6ca7783daa21314c486e4e0d8e0618443058e0d2a6e1c0c38391090dfe1944308860b0c1e442c8864c638b1e318a885c6712a5e4964aa08b670a5a442c5b255438b0a13aaaa0c5310a5e442c5b8553b848a3f92884d10d0c16184432887032a76070c338866f2a8244242988b62aa83442486a553f81464294a9e804103c554f605182ff21e554ee706860b0c22) (q (ReplayFast.packedGroup 6 0xdd4199837f058653fc1f3871f0e3a15640e7863d1dca17d46eb8da10c2e485470184811711081612c82531ab208143d6923107de041c6538065021220d463c43ef84b235f41298d5906170aac185420584b2094c6ac806b08461494707831f0c5e35f41148d7f040e329c15584af1c0d01ae129825904520dd41bd865b0fae01ac6ac8d7d07de340c1fa8dbd040a0cec22d8e0f066a1064a8d43f580d6096432d825307ea3562102c06b04b208a432d87d704a635646be83ef1a061c7438d86e5194e0aa40328d7f040a47dc30f83190a36383a372c25904a601ac6be8d3f07ce08a432d87d71ab21c7c2b583810ac215640e784af1c0e18ac15582070dca0c7c42e8e0e8dcb15642b38da887df01a43a8831d249a36f4102830b9dbe381a035c65b23a61f5c129822906ea0dec18586e51066458c3bc833300d618946ad8c951eda1c742b0871b0ace322464e8d1107de33dc28f806d0df6493431d8d0a87df1c7c2b583810ac215640e783e70c82217477286170c3633cc6838d0d07de33ea64eccff063e4ae46564c959ab6189464a8c89193a344418f8fcb195b081c67b82ab095e342a64ec33b1df633da64ac6251ed901ae12987790cb6474c6768c951d46353403591f0992b1de41298ced06f60dd419982290cb60c2c94b837f193a190431e8d67058a35841908c9508b62e1c1578e62993b32b403a83e70e3e1c740e785f50c36358c64e8d6706421adc36e84f709fa108422d8d54995b18846b38c9d867632560b88d548ef308a4129865b06161b9441991630ef2187c3128f571d451de611482530cb60c2c3eb871d0e3632543bc8d5b25c20c646578c9d0c82146e28d86fa993b474c11487d7249a4b8418c8d5b0ad61c742b085590e36159c64e86fb0c76041c6564c9d89ee10440838c9c995f08a432d87d723ee041c6584779992a094c32d91d30ef247c46a6477984a608a432d830b0dca20cc8b1837506f632bc19a8f570c7a15ac2b0877909713d5e1bd837504a632bc19a83e70e3e1c742ac8567039e3b942fa8d490c36358c9808cbf0ad214342754caf87ce1c7c2b583810ac215640e7864110ba3b9430b861b1a9235446ae83ef1ac5325664a8caf01261492657c22904a6196c18587d71eae041c6574f5784a635340338e63820e324264ac22904a6196c18587d7192a041c6578d4d00ce3242657cd5b00da3272655cd5100da36d264ac107192a08a4129865b06161f5c7318d5b063e32c264ac3e706f60dd412983350452196c18587d70e3e0dfc38e81cf192a0b0c7ab8f5d1ab60aac657863d1dca17d464c861722ae32ac2408ca09ebb0f9c38f871d039e32441578d610c7a3b942fa8d490c2e455c6ae84811aa13d5e0498b86992b0dec1ba8253066a22541f382590e3e1c740e787150c3617d43bcc41d246d0c2e3eb837506f63514312830b066a363418f91f71f96081c0328d710ef2325244ac50d246d1de638d80071ada115c2578be70d163612185c30b1066458c8e9871f0ad60e042b08559039e3bec6b883e70c82217477286170c3635b46ba8d8107de3622185c625039e1de444a8d8d1b120c2c3808d788cb7094c12c8229039e1f6c418865b1afa351431288951b121de46c6830b1af213746b685fb2556138401f8cc28617189444a8d890e3e0c2c6b688230c7636143518d748ef3189444a8d890c9617ec6b68ee509ba35e46ba92b90d4635c431e8d848cb720c43ed825304b208a43728d590cb636f4936825904a608a441886e51ab21f6c32d8dbd055a096470782531ab21c7c38d82a505561de47034ee58e3e1c740e783e50c3a17d21f7c5ff09020fba32dc25904a61c7c2b583810ac215642b381cf07ce34fc32d8e0f10ba0cec6d4c61b09d5196e12c82531a7e36841ee83e71ab208a438f871d06ea0dec0e786d70c5e0c7c19a84190bea17dc30b861b1c06382c98086b719ae196c7038da91dbf0aa42578ca69b53356418f862f00ea08a410387af102e1b7427b92330ad2116c68181711bd9196e155865b24d110666ac831f06fe0dd431e82c51c0e0aac5c3841908b62e2c6f684fd02ee340c2b48cd69a7f0f9c6ac871f06fe15ac38e83810ac20dd42ac837b039e187422b885d0bea383c19a863d063e0b1470382ab170d1b9638f871d039e1b941f38da90c3a17d431e8d3e9b530f9c38f871d039e3b7c2fa861f0c7a3b943528da89dcb17ec3254edf8c2e186c6fe86250d5635726fec6ab112a386a372cd3f1bfa1b941528e63055a3ad63578db49d47188c3128d4c8dcb1c7c38d86e50ef318ec34d46e58ef21b943578de48dcb0c7c37285fb22d236523bccd4d0ef235226fec71f0e3a073c1f2861d0bea187c31d8dfd1cc71abc6a84dfd9bfa1abc6f292b91b6937f644a8dfd1c571abc6e94dfd89ba1abc6f14d3f8d4a1abc6ef4c519b7a36842158c40909318c41158d7f10520b3a41bc2811d691f0e30c912a8f83130c3378ca88ef317ec214921a8eb313e431686dc8dcb189432546bf86021d622e6c58525be13ca2adc37728990d5e1d682d707aa0d5c15c45158d1646ba288c3970ce232a2277c5911951105e1e2945a86d711cc4244353845a105a1a5c07124c906be3818707035e108c1a585251c190d2e38187070dfe54ac0d78353069643921a9c229084654cc706825904ae14941a9836b215e) (ReplayFast.packedGroup 6 0x10b46de476b9b721de46f6450b8a161dac6dc84251ba51dae21c84271b69142e6ca8d99085a3672156c423055a142c2ecc03124750ab615681ef0bb236843a8c1ef196d0fd6018836d285a0dec1fa40b38d8e002642088450e9e1ddc00480b28bb30ab4224844b00620db41bd8d99285a3b9431e85d907ea37d22ecc6a51ae9142e1568c311dca18f462481ef18821a8c61c40f7989230a41bf8375058a30b411b80f6855b0ab421d8443084600c491d8c38841b072435b83270bb21ecc10642ad806207bc35f8c41084648ea0f7c1cf0c22327207bc2ab15d901ae38e871b0c82142a02ed16124122142018c06b055a095402e80310c8a3b9407b81ef18821afe21e8dd683df110c3a840f798622ecc6d0403180ba00c4156825500d630d46de84491b69017602e80311b6a01746ba81cf055a328430b805d04aa375c3558dda80bb073c156805d0c363284018876b02f205cc6dc84e1199501763b582ad04aa08a40e787f10ee219146508ee50bee07bc0f680f70d5236846818035090201749c840f7810203dc41a876d0d5a35b46c68d8919861adc35f4835810220d407bc3e70ab2159c088802b09d60dfc2b5850d241e1a0c07b8f008ee31fc433487710ed600c41568255045236f46b88dfd1066458c0bc81731b72332c26f8d95006a498a3f8c76b00620ab40e787f10c3a32840bc81731b72137c66547f18fe21dc43b582291a16185c6d28d81112a37f2685c7f100620ab40e78ca1195f1abc6b84ca18e3e1c741f394f68fe300c415682550e3e1c740e78dbd1c060f9c32286170be91dc615682550ee200c438f856b070215842ac81cf0fe21abc3108d711b1a36041f3861710b91fc601882ad04aa1c746be8dbd1c061a9c1f386171b0e381a3b8c6ad0d5235f23b5c031055a0954035871f0e3a073c6208c2d186a0f9c32285f50c2e1aac622403180d600c43b58c388edb143c67b476b855a0954035803118821abc616451ba3d612ca1fac4df2a0d00c615682550a3632b415682550a360184204876b0eda1fc43b883f50062335c26f8ca08edb1dac772861f25491dae15682550a3601842048da1006a0fd43b591d30eda01848f8862d195e383a3b6c40900c2146c15682551b4200d41fa876b23a61db48b18ded1aca3ef47058e0f0dfa38421fac2ad04aa0fd228dc2ad0e3e1c7428d83e50c3a47ac20c8ce18d5e1a8c6c2451b80c208a46d38ce11b5605e40b9851b1b3933de38e871b0c860cc437d4ce1845210dc31180612489225641991631129331e3578c38997f30e42228c3c996f3b9431e8e071afa1a9c6eb42ad80d60ab41314caf8e0a38421facdbd00d608a40438c51086a05cc1fa8dec995b10c46eb4ca182f237b2156c64f055932661f78dce855b073c3088c9d19321c7c38e8ee50bea0ab46ca8035194210f46da4ca1845232843818dce9943353402f8dcb27324a3a156c56106ea1c6c1bd8567194210ac6568335055a19544e88993063e1b6c6b489c70e1e1472156cd671b1a08a41bf83750caa0ab41628e2505562542656c5590ace1bfc38384ea994332846d687031b6132866a48229251e1ec43f78fbd1b3a1c3c6d84c99993201ac0e78c410c22193c7728c31193a3284627870318a5328661a8c2904520c7c8b48c35084a30e264ec71f0e3a0f9ca324c9980d6191c1314bb38892366244ac5fb08864a1a425c1791bf120d60bc817319a50ab638f871b0d360a9415647ad890e0fca3a8c43b18711b960b68d028a17142c37d465b886e110c6ca43f589be335a1f7cdb10856314a102c6db1ace0c7468841ab835630f46dc842b1b3906ae0d58c31086a36520d5c427088230d2035c25300d608141fa81ab07de196c3208ee51929196e3a883ef8676196c772837b06ea0ccc38286eb07de364232dc6e50852196a28dc4e1198d0fbe38e871b0df61c1431d83ee83570fd4102806b04a6096411481ab0a3632242b085670a4e137426f87ad1a2205a467147ad86da0dec188837506663a8c3d68ced1a9a32fc6b183210a020c045d947ad863e1eb46868cb719ee17e418086b710963f2a3d6cfd50f5e205c3d6850102d2332a3d6c31f02d22ecc36e86c519c1146e41a87ad19ee05a466584e90e2906ae1fa806b084615842b3807503561484919810729fd06ae1fa820500d6094c114807507ce011c1bf856b06f6159c0e78109020e462c015810d0236137c0d58dad1a9235b46348c990c423f620d5c3dd087633ec6a88c71194201a47ea81c9007602640d543f580d6108c129837506f601c41fa8525066a146c2868895246653fa28dc06b040a146c64acc951b3a10ec6e94c95887e11146cc451b87ea0814772863d0a3635e43528df48a370fd4772863d00d60814222841887eb0814035825304521d4428d8c890a1e137c1fa451b86ea0dec28d83350ad21d441fa8c89991210bc21d8d94991336d42148d9887eb3a8c26e8c89085e37941fa8cab1aa2333c6f1831f0d6e4b84180884a99133ad46b8451b8a361d4241ac835085210cc6ce48359b7210fc6ca47518ea21eb62198779885e374a3a8cdb9088a36d228dc51b0dcb1c146e7451b885210bc28d8ee50cb71c146d8451b8c7610666ba86a51bbd0fd62fc8de287df1a947134205840a0c2e2b585611999081612c8d7d04a63564102830b020e3564681831d06f6)))) (q (q (ReplayFast.packedGroup 6 0x30f638d859d227d30e629487ad138230b41cc89c70a6a1f044e64c2d87ce0fa42c58c39138e14d44e68591185930e62c583e707d21654616c8d3103303c425a47ad90321eb2422c71b0edd20662c583e70eea16044e6859111a603c434247ad8afa0f943ba8581139a4dc42d8477587d20f949ae849d0cd21d460528c2e8db30fa41f283eb0b0a13ac7f1849d0d8619a405293ac8c3714b44e345f987ce0f9422384352119176683b85011f0515a608484559db2028c13f906487eb197433082c8840f0c7c1558206810f181c0208fe525a5016e02d8449010d093ea5f88f683df503473941ad872e19c42ba8728835709fc01c848503be4724301403f89061dd2018d2d509d900be02a80071aae4b6a003c02f007e374c0038ee50ac20dd41bd85670062375c0f786350c72147419a817102ee33ec0bc8ccf0ad230e2018c02f007e374c01881ab25a205dc66741ab805e06ac0038ee5006250b417a803f1ba6378c2fc84190c7a18fc31d8db51956093c6f2417d8dd61472017c007006201542b58561005e06b4230817d012906b60038ee5035a190431d94ea835b06b4323800700624674a1642ad849a1b62127c6b724d647f436341ad805e001c15684631afa11846f6824f1b7a3b9430e83e503561c7c38e81ad0c3635620d6c233257206b4707863b1c0d0ab6003802f049e00c402a856b0ac2115404a424f800e115c2ec40f7866a313c18f80f6847b062c0e2402f805e001c772823d0ea236f46b886330d4e371211ec02f195e001c772863d19c100be204871f000e0f9438e861d0c36001c772802f185a331c3538c410c663122017c24f035600c401786af0d4e08f470b8d61055a31bc62c83f4847b001c77281ab006218cc7018d5918de316463c402f849e001c772861f006206ac6c08c6f18ca00bc3d6823d23c51eb63198d85273e316a1facc65035a3202156cd85046a3582127c0071dca1aa4356869f1afa18cc6c2423d81064e8a01fc3f5000f001c12781ef007e08f461e824f9032001c0f78e03007e1abc6c040078f5a020c01f82ad000e06ac0188d95108a36f42358c451b8231bc6368d710906093c58d4c45800e36544228dbd007e1eb4041846b055a06ac018848104a22c6a422c7ad000e3654041803f055a06ac38f871d039e184440c8dc109021a7c6e286330bea27046e7870f08d11eb600387ad03de35c401f82ad0d5a330c6e047ad8f5a00fc0038caf1b7920661568cc28f5b0ab43d688191986311240cc84500ea011c01888188f5b06ac3d68c3d1b42041c65381091afa4a6c63c4c3d8d5200fa480d26509e5206622d80948f5b00fc3548c40807f1c7c1568c3d000e36d40f78c711bad001e003803f0f5a375c1268d748f5b1024a7584090e3e18cc2b585610e361eb201fc4090e3e15ac2b0871b193200fc31987ad8d361de607984b4807f0ab4661803f1c0608f63568d7c807f0ab46618c99007e10240d580310e9e038411e83090fb6474c77d86a91ab908f6003803101c21de411e8d45049e040c614423d800e08f411b810318591de6632823718c11b6611d8d448c0315ac2b0866a807f0ab438f86d91b42184401f86008e9f15aca8446d9800e09346b646018cfa3692003c007055a1c7c300948b1b4919ae07084b48c03001c01fcd990d5a35b2003c2ad035600c438f871d039e1eb43358611000e120458d89050ef1001e33587ad0c02001c01f811d035600c49e092ab0fb6474c0b98c39008e119491e870719f620646f2466b800e04742ac856727661eb43008007007e0ab41ef81ab00621c7c38e871b039e32b46eb8481120a240459383f30cd617d43ed869f0c3e1f5c703874f23d618ec6ac8e0f0db23f2a656c7ad0d521eb4638c6ab1ae91eb6156871f0f5a30f6a458dda8f5b001c08e93c1055a06ac0188c71006206ac2a2854309862c7a30dd1eb29d5001e15681ab006215642b3861b25a213ac3d68007090631c2003c7ad0062186c96885670ab213ac15681ab1a1600c465b81ab187a31bc63c8623000e32b261ece030c4630f265bc03125a2102469f8d11196e336c63786051c3534460d580310ac20dd438d837b0ace11947b98b2124ca1c1c293806f066e2c740d88b07231e1b6c6884cdb835600c465b8c6f19b6311269fc1ab0062342e2408c708f5b00c430d92d1055a06ac6f186051aea1eb461c8cdb80c200d49624c718a8a2c6a3d6ccc300624b4402881ab06fe0db43d68dd71dfa042414f47ad9bb6378c30286231bfa20cc8b187ad021231c23d6c03b0f59330e38f948a996f184438f867d18f932b66d38c7899331024a75461b999e0ab42ac856709e64f0430d870d19ae1c7c354867d19b530f60038da696171b5c204856106ea0dec2b38d030a4e0cdc2808321161521164228c358ace15642754bb384724a3a422c03125a24f023bcc64d0be90ab6018856b0ab21274637849a83571de41568bb3035621143878c9897672ecc3bc82ad09be30f461a8db5088e36e261eccad187210b461e4cad886210d46e94bb3908a1de415680310ab2159c5d9942d23ca06aa5d9c36d112b0dec95d4845908a1de41568c41195a36f232dc65b186a10a46184845855a1de4420d1e1187210dc6da47798ef201bc2b082ad0ad612d23f8cc890fe120d66de87f19b4210946eb4779884600c47534771888a) (q (ReplayFast.packedGroup 6 0x1adc03685c48bf3021c47083f708a2108c2f485e107ce0f943fa908d0bf2195c384825904ae1c0c84a88292052425c17f831f098a25fc3ac899e810f0fdc2288423003e005c2138439010e0252470c3e707ca38323fac3e707ca1fd4848844521191fd6219842d21391b662cc85c287ef0f9422888eb0db21fd412b83f7205a096441488e10452330c85743f787ca1b6447584510fea0964414825704520f9c2128041207a01b470681af0e12438c1fb90e0920b041c79143f787ee47da36cc3e708a20f9484788eb0db240dc12b8904922f042476846d987ce0f9484789171fd223ac11484512176416c08486d909063b4248bc3e707ca423c475845104b22416863843b217523ae2288423003e005c04a48e1a0ca1094828482987ce0f947f880a2903309fc77147f58fea426c21490da8feb10bc21290a68fe3537421a844b088242423d6c42708663a0a228c4510f591f962d288ea8f5b0f9c1f287ad1d023a242128e8e8f5b0f9c1f287ad086210f484747ad87ce0f9484d842b217516e62c883b529f1142e2cd8c9a804b1eb401285f907ce0fa41f5850b103217042dc85bd084a37346e7856e8a170f9c1f2850b122e1f92285c3e707ca142a3f2c3e707ca270470645f987ce0fa41f283eb0bf238342df85bb0a16245c2b745f987ca17042dc85bd1b6236bc89f43f790523fd2012c7ad120a0fdc29485f9010e13140124759a9de466a043c45107ce0f94114908d087e42f412c80a307ce0f94846843f217a14a47068709035e430486182ff0d6e021a2fcc7ad08a20f9c1f285291c1a08a421684270866427412b902b00da1c240d790a121461adc2e2d1f7063e1ebc40b875888a317e41f383e5196d0fde48287ad07ce11441fb843d185a109421d87e5124a10ec21282290bde17841f38109020e24d42e2825904a63c7c76990d3207200ec3f88279050619fc86747f187ce54b4317870521a11716212843b126a041c084822907ce1fd402086090b8a095c3f845c5884a10ec3fa89350b8a238249ac3e720c61c3c82e48e187ce40ec38790388feb0f9c8978fea8b8b10942e247f19e3e3b4c04c827f278a3f0a2e2c107021208a41f3825d0e1e3c842e28ed68fcb11443d683f708761094616843d120a08a41f383e51d12431c12c82571fe240dc82d86d98212041c76885c51e390fde22889050f5a0f9c1fb86d9217610ac2148e8f21b6096412b80a3207a4194083856910923c8a36cc7ad07ce0f9436c81090dbe4d3c3f2842b0e1e3a4a3f2c3e70e1e431236fc44327611b661cc86d90dbe1d763c788671c091b7e36c89050afa17bc2f485e10be64ee469c811d126a365c656897e87ef08a41f285b5103a1e1c89489db27721cec4268d1f006e0294302866909460fdc3f2875d03be028ca1a897103ca06b4495445187ca1b7c85283e7211a426c3d684511cfe10dc387909c88a30f9436f904f01061eb43f8909f0fea1e2c3fb84508feb4ee408e83e50dbe1fc484f87ad0106413c3fa884d0d86041c1f383eb10c320fc27947f590c21fd4228c6ab08a11fc62f785e10cd219f468f847f10ca1ff42da86d88dbf0f9c1f286df0fe24244357904c8fe31b7c1f283e7211e1c3c84c46df920a08a43d683e5086210bc36f8e85216a042412b81071d9e40cc82b8f190c623f6236fc7ad120a331c217843107ce0f9466686df1d061fc408384c507ce00a400f83e907ca20fc3ba934d11c205744f281431f2133363d689050e1e331e217843104520f9c1f28e0d1d02429c12c82571fe240b48288cc380da0f9438481af215642b430391f70f561e9c7e1890f82123b22482c7ad0846007c00b80950f5a0f9c1f28905121e32de6578e7d085a39fa657c439084e3a1a487c3e707ca243c7478e7f1d263a1c2148cae921f0f9c487842508763a24492ce8d0e1e3a2a487c3e707ca3a147408e7d085e1c3c74149058f5a0f9c1f2890f120a20742fc85b5087a10c42249099211e1c3c84845f9888217e2482c7ad07ca1e1c89489250e76347c052866909460214482490f8f5a021448749258f5a0f9c1f2892513b617e4852908d086e426c657c70f269d32b61d081e522860ddc186486990d24ee2655c2e707424c7264cd5051a7132061ce948093af44a44eb8d1e98df072c0e6875498db0b5c8cc4c618afa1f3c68f48198b8216e42de8de71bd244fa3d6c7ad0a8a206262dc79318b30e6c4c9c2e71a1120664c985531031264e1f283eb1325313e0f2829c98931b0c8ae48198f5a0f9c1f483e510313116083846891d70f9c1f588ea93b71e1c894873b090e347a46dc3e707d6236c47588e693af19a4a804819999a11a23bac3e707d2169c40c46d993b616143ba4025873217bc2f08029003e005c1f280250db219f44eb8c2d1c0a19bc43290a918731d944e6c177277127062dd85bf227d24961cc878722524c2439d47ad924a27343d6857d07ce0fac4e08c390b66162c2c6858f138e23ac4e84c398f5a0f9440e8787225238749dc49c1924a27343d686d9098627024c9c99309d530b62418481185d21a64348d1e924b1eb41f283eb0afe24944c9c4ed12a31b0c08e915c924b0f941f595408f5b30e429487ad138230b41cc85ef0bc219f433787c11c0a00144e6885b10ca1d9469c892512a227442de8c3c92a344849a48cf112a2264c36781bb11a5) (ReplayFast.packedGroup 6 0x5c0e8871f0e3a10cc2138e111b6218e430785f4840f37fc0038d41040e34542848dcf115a0d4a284c0171a2a01a418e837506f607fc199871f0e3a142432085c7035e078c4c785f48b8f07fc6ff80071a82364411f871f1c22097438c822511ea208c6d845099a2a07fc6ff80071a82364411f85610ace38bc29084fd109e09743f042079b22081c3d587af0f4e205c46185251c5e18bc18f8717000e350442784f70dba171c28488cf82123212461cd911bfe081c3d887ef1b9e3bec456c42d1bd122160038aed170e06bc9034207800e350411f82071b9e18c46bf81071965081e0038d41047e1494717862f040e35fc71384af196520061ba837b0dae0cd48e74775899614d42754759a426461230dc017078e09ac17384f524a606241be9421005652d4a27450b86ee0da418642a780aa20043bf88fa85130a9c05141d983b20a22061c0170172030a05fc017017e45fa05ac0b50271121e00b86171b0d120600b840d01210fa6009922a87cf0f9c1f48ed909023b221f4c485090e426a1f3d0dd1dc6120c85443e5a0162072043c0ef079a45da00bc50b115a1dd41f385ab002e336c0e2401787d214a404383e5002e186a1f4c7590b560f9c0e288e701aa03cc08285751d4a16c440d912507d2233c1a688c2802f005ca7447f5879a45d2259c5a125d90fa688781a7077225821f3c1bd07ce005c25b80f301aa0fa425985a50b1606e466387f5110a448c8874969877e49424a2c58f198925061dd851492270f048a848e7802e0f9c25b48e1818a0a6246bc1410b71234e1de8c7691933f3c1228e7891773fdc11f822d279122de1dd92008e7b0f1439e48b381e60b1a453c28504fe41a21f2c01707ce12dc1f28c448ebf1d7c3944779800e028c1408d7480530dfc01445f9885e112473e450b802e142a2f9c007053117be1cd90088bd30a0475d45bd876e46ba1f5c8e126d50096a349338803f0ebca934017802e007c01288ac803f005c1f5859d07d20f9c25a801f020a16f40488c3c8bc303248c3449baa4616d200bc0170bd217bc34d85e107ce0fa41f280f3107e127424d80c90cfd005e2f485ef0d360f9c1f480170b361de2014c0070535005e45685750bd217bc34d88c907d614a434383e707d203cc25a858b0b3e005c01481bd198e1fd42ecc3bd235900a645685750b62229c40d86d722421cbc4de87f50bb2239a00bc3e907ce17bc2f4869b01e612d42c585630ac222b42ba85e10cfa23241f585290d0e00a400f80170be61d2c38283c10bf20aec45985b08bf315d41fb85f90b6122ce2fc839d05360e0c4e181e529660bca453c3e70b62206c8929121114e278445984c32189229e8d69339114d22ce4de89e111ce27a42db84c30a0243d232dc65b18a1229e1d888ce8fcb0e5414181928eb3163c2c888e68bf3206c40e9121225222ec99c875887d717e445680870d0e17bc2f483e707ca009434d88c90fca0fac4e889bd08ce19541a8891287d722dc2fc88ad1166021c1f383eb26720ef443987990ffa069409d94fd114e31dc4e348a787ce0ef42fc88ad1166069c06a883f07ca0f9c23485f9115a22cc6a388a707d20f94084849c916f17e445688b3004a021c1f383e511ce234c46784670762195439a88b710ea0b7c3b393dc8fcb0f9c1f283eb01e606f441f87e509d923261f383e90b4e040425a48a78bf222b42c783e707d6235c1de81a5027653f463b89d48fcb00a400b83e507d6470a3cbc1731e690d5e369953a804b1dd40124163871a3812012c029003e00944bb87e502b6229c2d288c90b220f9c1f481630f2e44943de87d1096a12cc06a80f30d0e25041a1898d06ae25124a0c96906ae2502464c8c90686230a414c577196d1f960128029003e1f940ae86e907960cdc1bc871b0b4a44fc1f5836b0b0e20a23f2c5390fc925de01285ab13820712453c3e707d61684373852690f7449c8cc45058a5a105e2ba943882c746f445383af131900960b18025037a21ea0b1c74702c6460420b83b51985105e2c885a5082e1b5c3a383c50596229c3ca91250ec2206c69f89770a5a050c28285490b6125de4cc834312ed34fe1cd83da914f46f463b8998914352543e94829804a20a445388a11a230e344aac58d0f8117662ba85910ebe17bc2f0867d0aea0e3491087291c0a0b5c2ec895512ff0e944bf4885804a2212685c4db0e0a3aba67dc4371cfd338629681432971336e0c1871b0b4a47d2667d4bd1039270609a89c0999b0f441654cc7804a21ea661c3b9128932de2d78cada2be4daa64dc3cb0dd2518c80449b78d3612da4cfd28d07b525fe0629148915b009445681bd136e0d344bf89b7004a22b41a38d31133d092616a8248985b347c4f2d14f2671276e13482d31b7527061f283eb0b0e53b24b8c589018e067a49dc39b0da64c5249ac39b262924ae17383cb27a9249617388eb877e0cca470d15f0b69236e1dd91ac9167162c2c785910b1a236a44dc3cb26f9224e09d85b69053009444941fb84b207ea3fac025116517e62cd80870bde17a41f383e907ca12d428580f30d361d142e1810708d217e23acc9e1265624ea2fcc583004a226a2ecc66f0ce224aa2e2c5d920b5114682f8fc9050a3afa1fbc3c123bd021e1fb8451084617a42f083e511c2021c2fc842d0fea195c384822904ae1c0c850902b2146))) (q (ReplayFast.packedGroup 6 0x1ac38f871d0ab2159c0ed870f0482074431c82570bea0d2c30784ec848301ac0ed837506f6090438183348483005c038871f0e3a09041a980950c9e194c0dd94c286a706ec91642418e3e1c7438d8241245a06e43a54241802e01c404a864f0ca61d2c2fa81b92981076e035870f00d61c0c0ed420b8c72095c9b041db820e15842b3852109fe1d3a086c64f24e101760038d3d05fa338a01fc06b000e0db41bd824100ba097401f810d061a042466b80071a6635f411f837f0ad60db42b085590e36159c63c8299231209fc6c58b4b14361e8c0bb81690afa211c6f68d030b821db45a48e0f0b1e16c440e9129109a181c105410d807e0904003805d04ba01cca2a8d331afa08fc00b8045000e34cc0e3837f0ad6041c0848ca7231631e46eb81ab013200ac01c827f1c06043408881db1a061e743d080630eee1d3430183dd08fe3d946d0403f8482001c02e825d28aa34cc6be823f05fe13847058da1007e041c0848ca718f2375c28481ab1942184c701403f800e34cc0848c79007e375a02ec241000e34cc6be823f09ba368402e850d15f60bfc17e8e0b19ae01141a58d03012a01cc1a98d588a1b13746d0805d0482001c1b6837b061e0c34022809500e6196a26ec0071a6635f411f836d06f6138443584dc89c3001c69982ff05fa382c2748cd680bb01741f6850880bb09040038d3300ea138402e82fd24ca335a270c075000e0db41bd92650619017612080071a6635f411f84dd1b420174270833b0dfa30d2270cd5906ea0dec707833518a901761ba837b10a2375c21c8ded0a1a0172120c0071a6635f411f836d06f631041328241061e382c17f8afb0d7e13766be80071a66089456e828104fe1882120c00704ca31046998d7d047e09046eb871109ba356438088011c1d137647e8ca10c261ab47014241800e34cc620803304ca35f411f8dbd09ba018432d84e11b4218240b9824119ae31e43728e0f1d522c2a372c7cb0dc9196e0038d331afa08fc6ac88010dfa383a26ecc411b7a196c21a84dd1bd91c46223843d1bda13746d046bf8d7e3682380c5250dc913862748cd70e1605dc6f64353800e34cc03a8dbd09c237b421383528c4331e43f38e028c1b001c12182371a31171e65f84490896374a284cc89106913ce6be8d75085e35c222fc24304563562221c3ef05021dc46f844378ab2159c96a43ef8ef2376a103c00707de081c69b43ef850209fc63e4225800e0dfc1b682990fce00a210ec109053108261048832840f0a0c62e41e3809248f2035c20718a60894708806b03c6373c29284f283c7001c6a085fd043901ae0038d41044a38442fe81e300d6081c62982451c5e188422183ef1b9e10dc90d816d02e620c468a8ce523a6044497e93b48887089471787111c22001c6a0820718a609146b48261176620043d584430f4e36c475984e919c908961038c53044a05e46ff4225844a1c1c7174225802e078c03580071a82081c629824500661c7c1bd85670e1a38b47fa879d0fae2ecc6b481d10c7247cc3f141e383c608946e783ef8c8a081c629816d02f23454a8d8dfe844b005c0f181d1040e001c6a0871f06fe1c741b6837b044a384431c85f50c1a183c30594d31c5a0fbc7108d9105360bfc1408b42844b001c6a085fd040e314c10ec437048a00cc90d817902e620cc6ff8ce50f4e3fd42708e2c83c70c640038d41040e314c122803306ea0dec6b4833506661494112406b800e35041038c53048a00cc1ba837b00d60c640f1821d1ad20ccc03f82259b9e3f2c3d587a71fea05e47168dff0dfe171ca0f8e10843b01ac0038d41040e314c12280330e3e1c7410a8081043a373c3ad82251c2210dc9c64225800e35041038c53048a0db41bd860d0c1e534c71683ef05fe2bea0f1c37506f60cd403e833680d7081c629806b00fa13ca035c01700b2007438f856b070215842ac8d6908be38bc2848dcf00fe01ac42e8d151bfe078c38c8619063a38441128db08a1335a4318845f1c5e001c6a0820718a60914019871d0e3605e46ff87011c5a3fd43ce87d71ad63db468a80770a1e32cc37d82b50c76389a22fcd6900b2001c6a0820718a60914019831f23ee1eac3d887a70fde3fd4716850900fe373c22f91688a13081c62984f382da345222fcc531f7a0fbc26e8dfe840f001c6a0837f0ac20dd41bd85671b2208fc103806f00e601d40388cb3058635a46e78d1506660aa418e88851c5e149c2808b8a840f0dd42ac837b0ace081c28484f308be1c1c38683350fba095c48044f3800e350417f870d1c59117e2848207000e0db42ac837b0ace1c34187871724ca117c2794717802e1c1c717871f06f6159c12b91f3277635a22e3c0071a820bfc17e85c71c5914262848e108b8f138467245099b221abc6f442079bfe081c6b485c70fc21c5c28481d10f5e32823f0c2071ad2171c0d782071ad2171c6ff87179c2211146f445c79bfe171c0e88509194217dc29287170f5f183438947179c5e001c6a08d91047e38441b188330f4e4b344674509802e07446ff80071a82364411f836d06ea0f6c38f837f0e3a15842b38dcf0a121c5c3d7851d0c861f2c19885f504ae1c6430986191c22388414d8db1050236cc5a7833f16b11ebe6ff8dcf0a121c5c0038d411b2208fc67b8e2f09f2525c58e47179bfe171e0b88d148a13) (q (ReplayFast.packedGroup 6 0x191c12e837b06ea03da05acd510892041c614406780ba00fc02c82ad007a14a4323806b000e0dfc1ba837b0e0a1c2c19a825d0586019c05a800706f60db418780df15ee0d3458240b586fe0dd4161800706f60db418785290e3634646a28d6319220bfc2e08af916062bac58083b1055e15d48d6406786fe0dd416180070c8e09741bd836d061e0cd41568749016a043468c8d6305fe2c042628066821b001c1bd836d061e037e003831f1b1a34f47148cb105fe0aa457540b5800e0dec1b6830f0e362bdc5878b0d06a60e4c355806e80bb016401f8647000e097401f8059055a00f403580b50e3600fc02c82ad164200f4294837506f615d42c785b11036448402e86d7066a2c1c67885391639017638d803f00b20ab4590858f007a14a42ba85b11036448402e837f06ea53cc39782cd15dd017638d803f00b20ab4323800700ba0984590803d0a5201ac1bf836d020a0a645708207072e19a403780b58b822c7a037c5750b1e1d7a02ec03f00b20ab401e864700d6001c1b6837b00de0974932830d15f61c2c1204059807e191c003805904ca017202cc03d00b20c2a033c71b15d62c0c58083bb0aea145202ec03d00b2180401e94eb00b314e4428403d807a08a40f1810d007e191c02c87152a6a08a42b585610cd608a42b58561097a03cc9c94059802e074438f856b0e3a158430c8ca10a3500f60f1810d03a200f46508619007e191c38a81e3021a074401e8ca10c32001c1bd836d061e185442882050236158438d85670a4a01645e486ef081633649828aa71686352c42d932b08022f0a02cc52503a2328430c805902e20bfc6864059800e1afa01ec017040a078c08d810d03a200fc32380070e3e15ac38e85610ab2159c01e8d250c46017405a81df0c8617d441185f70482486c029883123a6037c2088ce900b2019c902833102223234098917883bf001c38a84e902ee32ea05ac10d040a00f42b3856b000e15842ac8d2500ba00fc0f1811b0c8e0db41bd80b50dae14745e295110e2902d600b810d040a00f42b3856b000e15842ac8d2500ba00fc08d81d10e3e1c7469e86430bea17dc101405d800e13dc27c84fb1a7a33dc674403d802e00fc08681e302360744003871f0e3a0db42b0871b06f6159c2fe80b50c3213a42fa830d0c3e190c325851d10661e9c02e8afb17922f140f08217007a2ebc36d8ce280bb005c01f85fd021a046c38e871f03a2078c05a86190bea13a4321820500ba077c27c820283bf0bf466540b5802e00fc08681e303a2191c38f871d016a18542fa86430e2902d601f85fd021a081408d8647016a370470d862324360bfc41988310f4e474c38a81e101be0004683841109ee33da05ac00706f60db4187803f0bfa043410281e30236082430182410c46486c029883310621e9c8e981df01be02d2112c11125b902d600b81d105fe320c686807d022202d40154209800e0dec1b6830f023619c40148b42840b078c08d803f000e15ac2b085590ace34b42fe8247040a36e490d88330f4e3acc66984e91bf218847fa81dd007231cc3f38d79050237c2102c03f000e34b460d81e3023604340e8864706da1c6c1bd8ca110a2185430c8df1061e37e43108bc90e421c5437786d70a4a102c5d78cff19b24c141db831b154e2d0c13e8d2a83c700fc0f18e2b1af1078e08d803f00d6078c10285fd04123654123921b10661e9c0bc8c311ada4b340848c688413091c25485fd0412371c2e8883306c61bf46e54209848e17f4104921a840b001c10241e3807e001c0f18205a78e34720f1c03f048e046c08681d10c8e078c32282050e2a14940b88d0c840b005c38f86c883c71b0c25487150a4a05c4679411b807e325401f810d03a2046c0f18ca10c2a37c43558d7883c7191c3b5411b886611146da844503a2328430a8c710cb5043601f811b0b8e00fc323800702360984156836d06f6078c1878afb040a0bfc0868c24840b212c62541e3807e191c003811b04c21c6c1568b2106f60dd403586fd066a2c1c1db86c303c60d1c58841e38e362c8401f806b06da1d2458f857503c606b48eb8ae10cd200a20f1c58f10b6219489087fd0e6a1a8c2d9419790ca1d949b5411b807e191c035800706fe0db41ba837b055a09740f1834b044a046c1028ae10dfa0c3c57d835305a6321c0cb411b80920dd41bd81e30666001c323825d055a15842b3811b07de48e428f43ef86f60124112837506661c7c38e871b0df6176c203867f0ad6156477b411b8c8e1c542b385610a4201241128647000e1c7c1b6855906f613a4a07830d023610dc372870109e60fbc22188548e031c6c56f8ae915ca2b7436d805c8dcb01d421085eb01864bca1a5c06b007e078c003864704ba0ab461a86fd192a081638d8b2106ea0dec1998b070ac2159c29082051639078e003864704ba15642b3834b03c613b235fc17119d1196e6f884451bb5188617f8df88c070bfc6e3450d864233b20edc6710cde2d12086c1791a5900fe01f806b03b61c3c086450985fe36aa086c06b0e1215642b394c5021913860038508821b1c7438f810d09c217ac32b4509847e092c61244e18e3a1c7c0868f05193a53aa086c017297e043226ec709061d0d4e0038d1d05fe3622120c007048234ec1808cba84830bfc8ee4207800e081c68e8c65050a36020edc017007e) (ReplayFast.packedGroup 6 0x138608484e088bf2464474834112350e16102836d03aa073c1c284dd07b50e16a2a8205049a0db40ea81cf037a0c3c186895110f909360e881cf049a35f468e82311a8909360e881cf0c1a117c6994205840a0e14334824d0cde3be449345e98e6a1a7c2d944ef83a2073c378424d840a09340e9801d03aa1e7c1c1424d87b208141c28109039e09342f48ec5049b073c14282831fad0816126839b297e0814385424d87b6074c0ea83d9049a0e0a1c2c02d070a452a1cfc0ef05850e161cd8385040b0d3c0dc82050692258a1c2c7110e160e7c1cd83850be2178c1ec945509de1b0c24d86550cfe1c8439588a90e32225a395c57d28461caa397c57d0e2f508c68f44efa8aa13bc2f885e30936195433f87170e4325ec4b58719898a43c238bc015004e073c09c81251ec60bfc7a344ef812606e40e1889710ee22a426284ee8e2307440e7825b0e170e7c43e857d073623c40dc81c3116a242c6cb85910f0a44948de820511e91c060e8801d004e07540ae93e702c11b964b2946f13511b660e881d5237d08160e8801d004e07541df82050db1139e3c3912909cd1b660e881d511d517de01e836a8adb0ebc1d888e2896707440ea83c902ae1bbc19e449b893606fc0dd81c30bee009c00e84b3024a22fc2a1856d02ba25d40a181771f4d17de24d81bb038606fc3a284b3024a22fc4c185f702d24aa22fbc1d10d0e1a2c459893e893706fc0e1849b0967221c1a6888e893706fc0e181bb004e005409c84b3069a232c2be93b90afe1e14892849b0e8a45744dc86c3077a4f64a9489ae8937150c2b6849b135e146c63b83bd137115b62bf86d88ac71674282c57f0a86170a259c965117e15fc9dc8785224a540c4ba8c4927b1126e7fd898886771684a35431d86860d1c4b2424d83a2005400e8027030a060c2218139049a056c24d831d117e05046758cb5063e05cc0bb8d0f184233f419d87070a8a33d467c8d01085e25aa18ec027003a0614126815b03a2073c25982fd19ce0c7468b44b3997a0c7465a449b804e00740c2824d02b600540c1844302720dcc0e7888b12c6049465c8cb5069a0bfc0b8898919be334438583da849b0dcc0c281d1003a009c0ea824c888707540e793a0860b1f442a3924e85931bdc3d4424d86660816a53833483f70f1c13582c903060e941c182ed05de180405d80cb0055079e0f3825a83df083c8cd41dd830e06240158ca526d901361e0839b04d6077402683790ac615b41be830d03f607bc66e41e38b221f0207cc2c903c60b0a026c0f907821c0489a839b229609ac102911903e60134221420581f203240ee80f9052e0c4c30983c10cfa04141fa40f98e0213d41e0913504d60e6c8a1829903e2081420c80f927e908161cd826b05320f04380877f0c2e3dac8a5831b240601e448941dd84d61c041cd83c103ba465c1be838283df01ec04082c283bb0f0413581dd22320e6c380830507060794a70861b020a0b0c8b08f0683bb012c38083c124a609ac102839b0cd219740168f6b03ba185408286e483bb1c04334802d09ea0a5c1e0819504d61c442ed860b020a0b0c0ee81ef0fc64d848b0807d08da091c0e181b9051229ec12684b30e2d0a263f894df195e1eb473e424d960e29ec58f8505163907be388860b03dd077613583c107361c4433d81050586182c2ed85f70e0219a401684f50096494c10283db052e1a1c13c82f5054a07740f7c1091bb107762e0852907a64d848b0846b048e07bc17087bf0f4e07741449291014507be0f78b1b163e130c24d4247849a232412382511cb5093611f824d0496398238bcb212886283a388c3c10e0219a401691350736452c02584428e030e6c1bd800727411bc612e88bb11d11b9606f82c28d930b9c30d871d000e00a40f0830e8d7f1bbca5946958b3e105434244ed8afe0fe48b385410aca13b2347d2ef096e04ec34392a88cd714b42d8465b8042006c095464b8a5a31d2310c69927e21ea230fc38d26160f5230cc41529f9180613586008c0709ac8bb86018586452424382988bfb1e1c89494708beb0474aa345d1a24a16da117c4cb22d5036e3c39129277244f4393405f8d261a3405a4033806608bc02f80db25c1171e1488295070516be31a8d228ad73fd435b879d252e1b72190c321063a40922accf89063e3dea04dd1c722d5005e04d804b002d147e338913910c621943dc87650d2a4a9c9dc451b8dd233ba28ac65d0c7a02d2286c38d05be531a25ec597097913ce3c2885b09cf1cec68f80a50cd235ba25ec3bd224a4484887873501aa1a1c6bd41998b3206620cec5910f2216ba00bc0170339110e00b8c968257005c0954437802e3cea20cc0172541104600b9006881b005ca5543ef802e4faa1bac0170d910d8e00b93fc8697005ca41431b802e500a185c0170d1d0b3600b93a681ff005c07f40e5802e0392156c01709cd09f600b916c84c3005c6f04209802e1bc2102c017188d080e00b8c1e83f7005c20641e3802e361a0f0c0171049077e00b8ddc8263005c9b2411b802e45c2086c017263103de00b91f881bf005c8f540b5802e17d2015c017005501ae1cd899e80cf012403a845708421dbc203405d808e07ea02cc31f0a1900fe0038d3d05fe38a201ec03d007e1c14035403f80ce017401f8059016a041c42084af01be112420c40df800e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc761ce8720849f1d3c0e981cf049e538488c83a50886073c14e80a529c20e94447873b0f1e219c0e9911901921b92127c74f049e073c0e9875f0e420e841a681ae849f0c74287894905aa0424127450f8cd21d3c0e981cf05320e941d0888f0e5e259218ec31d0e9e07440e981cf0a1e0e743b683f68a1f073c0e9875f111e143c28c878f1352219c06494851a3d14661cc875d0a1f15f40e981cf0e76365c052914112c90c763a7831d06a21dda18ec1cf03a61d7ca3d83d303a2005400e802703aa5154a5f8093007a1c0418e813918ae1b64908810318461bfc0ae850f09e2132c14e85191056215a3bbc34d0e0223c23b8c3cf07051db608282988ed715e4a4f475f874a23823a7c02311d200fc1a8891c8e4317c42f181d3039e0a6447794e0807300e49e291cc8e230e2c8e546b38aca129428e45f58a76370a04dc415013517ae34592a88adb1acc99c41af835e2592259c57519c1110e1a681ae85b31e1c40e864a835f08142f581d103aa25ec22181af1036207489291210f0e44a488994b1023a1b0c25989750b1a540c45f83c905b24dec4c142d983a2075499186d7066906be221856d035e1b0c8ae82d9296115b600a8027027106be2218577071606bc2b68192835f110c0d7856d8f0a4494259864b12e912ce25984cb0a724f6437788bf0aa6224c29041af88860e2c88982d9035e347a16cc85b224a192c4ba84b3117e05a42db41af8aee192c4ba94710966161445f82d9035d110e1e9831c866714ac63a42d9890a523a102c3330a6a17ac24d844307420bd4102835100461c82102c5eb0666126c221836507420b641e9849b039e1d1410285f50e220eac2b684b313410b6664c849b0b32073c165874f0bea0b640118c8b12051d3e645874e8eab1b0c1d4474f93ba326449b4711839e17d4388474d91da1cae1d695248e4323c447483a10e410cce2b183328e171d142ce927a8ac71d142b143338666126c22183a10bd6008c1a881bb068e22d438588f4840b07440e98c5f040917d62be94cf27ba1b0c3e985f506250cce24d844306ca074400e802703aa0d1c19989a08e2315f4a9287110e4307540e78719861e2544186470b8b2e0ec42be838b03a207549df870b06ca1b5c9c2470b83a207540e7870a8e230e8449b470b86720cd409d8365034a0c343c9811d285d0cce19981bb02b91bc633494128c1b132c377916a8bd71bc424d860d0bd61c061d084428de30e340e988a90e020b5c16f85eb110621f4a3d88770b221f0444e80c922861bc2380c60d0de30d34443460d83a207541a3844311160d9419a889b0dae1bbc4579115114508be373822e8bd7220416c802310f9156638794548a3f1c24a2a45018f0e4daa277c591237913862cc8c2a895315d42d843a9823a44aa1d3c4cb0a724ba2126c58f0e6906be44e936b12d904ae01e876e804752fca2a803f03a2074c0e781af0e061c2401182050db2041c1d382c28047515432a81af007a1c3c3848703297e074400e80270212041c04880230e0209340ad812b037641b41d484c509861dbc4df43a9807e0d1c4d9424da8aa06bc3818709007e07440ea81cf066a53bc1e5849b0e9504ae00e8027039e056c48d898f0376266c26285310ad1008e01f81d1002a074c00e81cf00460ce4190898912360c7409594ef11160b0c4a182690a3d06bea2a8655297e00fc0e881d3039e041c12681af040a0b0c62b83a7a9de0c720d7c5f10bc619fca2a94bf0caa0934084803f03a2073c0d78707074e0ea429c870109fe19c41908f8508a202c42808996863b0c7427043a9a8aa1c1ca5f81070be217ac0e881d5066a1b6419c83cb245e26da1d3c1d103aa073c48e83a7069a0cd4a778918835f5154a5f8655049a042438983a9035e24821d4d455297e0ea475c8856875308a40e7867121063f4482a906920e610e4254424d82121bfc1d486d304990e9e48e834712350936361803f0936071462685f10bd651ec34d803f040a178c33f83a709de2454126893689df007404881d303aa081c18e8383079213821d4c107021200fc0e881d3003a009c0ea81bf03660ea41b283a305860cd4102815b064213864b1834d13110ea601f85f10bc61b4c33f84e11b7e0ea2270c03f0be2178c33f8dbf0ce21c841c9834d1366232c0f189a888bf0e5c3e043a9923a22e44988927071a078a102c205122a0b744a4420585a60b5c48e403f840a00fc1b2844286430c842ac438583a2073c89d8fd685cb0e5c33884c519510936277868b21161c248444205840a00fc1e083bf078a0ea412681810b220e144c18937134225741c9826905ca1d543c991bc870b00fc1e08385127e0efc1e0834312850e16102824d0b220e1466243c38a6250e21c2c24d040a00fc1df88730f320e149898962870b21b43c3803f077e4dd40de936b11150936102803f07820efc1e283c3117e238c462858f117a238c45c85f10bd6178c33f869b049a1a2c3388e12849b0b941cb88b6840b126c01f83c1077e0f141e183a9126227ac46e899b12b225ec172818129321e4c98940598a82486201fc385093608141b6871b0be2178c1ed867f007e0934a2a84ef1222242c2c786710a2236043578e02807f17c42f1867f007a074400a81d50e121c0c32a833508be081c30684e111e223d4120803f044a0162306c6711b01) (ReplayFast.packedGroup 6 0x268a41ac6e722d520ce334915a90631fc44484825a7fe227a411c5970fc120062be8579113d1fc63378d1e8fdf19bc63047e187c60f842a887c926221d9c43993dd0d421cd2347c4150d1d1efe2ce87450b851d361f183df0286140a193c39b23d900ce19380328e7b18dc25b4701878e083c1628377255900560be85870306105400a46bd82fa167c2c381830a72132c28e916b002b107c01e8eeb08f211ec00a468187c20f8c3e3461b873232a230cc58522ba213408e886527124b8a2f8c07b109d17a6a6c87008bc708b48fb45598c9e079488c86d9188609bc365802a8a3f0f1c9a3451588e603240c180fd0b121d6211cce7b0472409a24dc1771c6d1256028944687df1f543fe87d122420ec42c785750bd21eb21c2c3cf22a10dd60dd8acc86c71d1c39e43538cde1efa1a5c59b25c9094e1298352802b005434040f5802a03d2170c01505c10b3e00a82ce863b005430c4017802a005a18dc0150a29017e00a805e83f700540fd430b802a186a05fc015017d030e00a80c28607005464e42cd802a1af2130c01507dd093e00a8374841300541b14203802a0d2a0fcc0150635077e00a830a83ab005416640ff802a03fa072c01501c9074e00a826083a3005410441cf802a080a0dbc01503bd04c600a93a882370054098410d802a046a05ac015021900fe00a88228057005405a4027802a00aa00ec5c703f100560db81d103aa005419a8027063a00fa00ac1d1002a073c45d801d0e1253bc0e980270796126c3a5801c83a70f5c00e41b783a200540e788bb0e06007600a81d1039e0074119823f1f8906be119823f1cb1009e00a835106922622011c16b02ea392200ec385002b1fc43f7824f036e008c2f885e303a200540e9801d004e07540e78303038a1d348a1829d053204e41b281af04ba096c083867d0fc2147c381874b0ab20cd44a6849527b205823f0c1cf295a3d322acc1b703a6008c3a691430fe2005401381390ab2147c278474d8e9a06da181c1b703a2073c18187e08fe306dc01181d3039e1d7a3f7c49b036e074c01191430e9b07440e78302849f06dc0118279049d08163738eae836f1fc447b8205036e242c2ba947b11da0eb43f7874d11d1081610281bf116a1fc447b83af121615d43f7952511d108163f888f7040a07123f8c1d3039e00fc3f0839d014a0a6c33481bd185e21f23f7c38d039e09e4127861f07aa19a43e994e124ae0e9443e47e183a6073c964803e8fbb09a49e84039813200e23ebc0c725e11f2e1d595248f7f15e430f47b1a24225120dbc1b704091ebe1d0914c8f5b15d430f47aba24a4484a0e930f1a55148626585350a411a061ba87aa883b484c202868082fb132c29c859f083a05f23d5c58702364f6207dc1f1083103d607d80f500560d8ca5147a7865a0ca41c1479180c602648d3476b8c2218dc22e86568ebb02043c8474f8bb6101a39bc76f10a11b26266836a8c071b0c925436d89964dba195c293051e0caa1a9c0471ed10c161d79527060a5492170c187021a0df216cc3c726da09ac1618219031e07ec8bb86c90f561a1c62b82e106fa0e0c1ce83530376323c1b6850905b2283450a83b10aea547c8d642d98afa0b6457c8b0115fe0ec42b0c52d23590b662be834d1b2e2c5c16c8b148a132c0c50b8b2d16560e1e16c936a86db40341a9c3c726da09ac16182190f56063c170837d07060e740fd91770d92315c1a98a7915f2283498f8b19077a165c2be81252a524a0456d8b1486a70db498f83c726da09ac1618219031e07ec8bb86c918ae0d4c1e3936d04d60b0c8bb82190f561a1c1c392a91d6e1e140b493b8870f0f1c9b6826b058645dc3648c57069a2c0a1b6c3c726da09ac16191770d9209ac62b834d14e90b861e3936d04d60b0c10c87ab031e04340c38383073a032405281fb22ee1b2462b82e106da19bc3b6436d85c230bc1a9c34d14110b865898a0d044b19bc617418f80521c7c1e3917704d60b0c38e80df0c160db4301818f02124e8a0c7c3c726da0db438e860322ee09ac161802903c219a4003875f0d92315c0c78224859f0d8c66c4225814a15841708241044a06c461789ee831f0db41e3871d0c060294014871f22ee09ac16180df0cf618540f08669000e1d7c38d936d0d9208643d5868718ae0b3c17083870482047411283370dae063c6178a16831f0ebc2cb873710da1e1c894818f0ed62842170cc2f14110b3e13580070ebe1c6c13c82a5059e2c0c504944315f10b3e12083530a12042411282e10f7e1e9c167874f02da1d723d5c3c706ce0bb4177810d0c051b261d086c88edb0d3457e4701914e3b02359c2d10e01157e2af86b28b8f001c2e345098a121db23d1c185266d1e863a38c9a8dbf10ec36f455b86de156a3cfc3c729251b9616986e48f23001c69744e18afe138202cc57f00b1066629a81988cb7004c32d4779877e466a3bac57f0ee90896025822484fb0dc413e451b8e8a146a02ec61100b900a61b680288eef19e474e476d800e34823aec00719d11d3e0038c2485f7001c68e4285871e0bea13dc28504f50d861cc947086b70d6c1b0472187463f7a380c3ad25451b961cb8ffc8db3182c9b9427d86fe09f230cc76f1e0e06240c3841f018600ac20191d08a330bbc360450f899614dc30c4443878a1d1c165412ba6a604aa127c74f049e)) (q (ReplayFast.packedGroup 6 0x8bc4d843df87c60f840c0910507bd0d7e0d983590a5a0d7a1efc3bd10a90d7e1af88d907be06f44d843df8b1e15d4276435f86b214c40d981bd06be23349a989a486bf163c2ba84ed25ea21021acc48b10020f7c2af81bd0aea140c347857507c60f842c78fd306b216c440e91290e4e0d7c63385d50b9e17241a6834725321b1a2afc8010916002c4f1800b25ea25f41a1884b1339123e40789330ff2123a244c6f709124b02260c5370abd1226252852687bf2004245800b10ba0f7c24489e3088626d2244c57510f226c4281848887bf002c1ee83df0e9a278c43e89d90f3619bc26089cb0a7e20d420a856509a24e5c84790c90c2a017a43ec00b0366237c43e888382760cea43ec5a10e36002c1828515126521de261879a8e9b1d3443b88798dce1af243bc1b311b1217600589ed10021d340d988e4904703cc18e48019046002c455880110f2140e2c885029047002c2ba88aa8e9b16443a648018372224424588a501e2323c400478187ba0f843c0949e903f002c2ba857913b11d360c083e107c615d47e9450387c60f840c08fd28917140c0a1874d028a04ec245474d8366207a1b5c74d06d5207e28181bd028a050c46688c7069a34c4460448f8cee123a3a6c4cf01c9140e3a6858d07be0f8c2818761103e12a23a6c00b1156002c3f9800b0e9a20460de89b48fe706cc46f475580ea48ca347c1b31199122e43c888d0b4e03c47a1444d8016130c46f43a987c60f842c9880e80170ea40e1800b037e2242005c3a903861a3c22683a9038626c42ca817f0016269429781430afa1d52244c1b511b111360e183a9110626ac0df88910f9e070c1d4844d13761c6c2cc8489104626aa244c1c30752002c26089a4889b0ea400581c3134a220c4d584c103860ea444189ab001626941ee83e307be0f840df81bb112223340bf857b0b2e1f1c408880f0fe61fec3c28489091634e46cb8669014a247c4b38c4f11f20214324844c9047132c18e887d06d51f869dc857d1ee91e560bf8181112206e443c475587c60f7c3ca4521a2521e1c9dc8755109913ce2cc8520897b12f427943a987521f842a1857f0f7e277c2c081bf0fc206ec00588b1139e23941d788230a5e279c01e857d2a4a24e43b780c906f9208e47283af11620e2c005874d13ce00f42be85fd069a54943e98985127231b41a383a112be0c2c4d147e1837e0ea40dd87e111aa217444f47e18fc221dc0df800b1102217441147e1837606fc43c888311b2164c0bf83b10fc1220e005888090ef06ec1d4800b10ee2354468852f11b2220601e887f8ede0c7443ec0ed194921de0df88770752002c01e885d068e227c44686ef03321dbc18e841f194921de005885d114a14bc44c485d8b2e15f427648558b0613f4695484b8dde1af23f0c57d0fc1211e203877490471d3445247ef8b2e203a1d4c7ef034211fc0df83a88f370f741f0879a8e9b16543a691b32a0520061a3888c8fdf06ec3f781bf10f11fbe00587cf098206ec46847cf87ba0f843f747498cde212a1d4c00b0e9220041c6800b07ba0f841d48899113e381433784c10f9d0ea61d781810016211c33783a91046277a1d4c855075e002c423866f03020e341f183e105ae0ea46364855875e549400588470cde21521d4d3d30fa21f4c361880f0f0e16540c883a913a5211e1d7952503020f8c1f093110c3e165c16b88471096277c42ac953263e24a2425c3dd07c213046304847929e273c98f89228e930f741f088d111aa21e426087ee80171d24005884b037623941d881bf10f205fc2be87e10b26236420a8199068e211a425c5410e15211e37788c690830d34460479b871a15e43cd480585ce4c6a3cdc66f0f9e381230cc3f90c321b0c80185570cd21d448e047958d022014281474983861d223c0c8630ff6123a3a4c00b0d1f06ec46645f58d861ca433490028b0706041f183e10aa21e6c0d2400b80160162159c68f01aa069c8ff87990dae21cc9de841501a348d49ce400b83861d1400585970b2a279c20a89bb13ce06641a386ef1345002e3a487451082002c06881bf116213b42bc82b3113d13b61d781810fc10ace1a8887f0253024c15940d1908222444dd83bd0302034489486810af204b409981351356259c1c981291362050c63b92a90f321a1c4398cc5129603fc6bd412987f21dd436181950e4a19a490f40d1877a04a2005c745108206041f183e1001626ec1de80d10f8e04a643687931a56069463b86d7027617d44d840d19122160c2a0857913560344914885b295226c2005c7451082002c2a083dd0f0215e4094889f07f213b47a88179021238e23c0c3af03020f8c1f087c70f261e02094c579075e1d14005854102521e643c0c1a507ba0f7c0b8816d1eaa3d4422b8e3e82530ebc1c6874510e61f541ea8347069a0d44094933907ba1e04479896f0caa1a9c35283f921391e066988e01132904a64c28d311345002e42085410302175400580030b9e04740b48749108e1e4c3ca879922521a043b088730af203441a3834d02ee04a43a68781252e1b7499188b1130a4bd44f340d19122212c4d583f922de03442788565123e1b0c77f839724e9212e27689aa908306041f183e10afa0e6440787c70f0a216c3c993b91b2e1c9c8de86c3108205a4423d41d034a0ebc4dd4841823a05a4a0e8985126a) (q (ReplayFast.packedGroup 6 0x4ec4b4400b871a0b5c41d4003826a02cc180800313760e2c07a85770016257c16b83ad07aa472c3e987d5023a1e1c3fe8193014a055c1ac89e71a8e0db419989df0a5250dc4e74157826a02cc180800313760e2c07a88770bfa16144ef400b8006002c080815686db04d407a857702fe0f8c1f08fd282af02cc18089bb0016061407a887713be0db43b786950079002609d92508007002c05980f500063abc68586e70dd20024245844d0b1a26c2001c00300160cec0ab853909961c6c0c280b3026a1dbc41a844d13561d244d2444d81ea0d1c43b89948007000c05980f50d32122c2c6844d1361122e09a839901ea15dc0bf83e307c23f4c40785290a5a216c0048e0513a5121626793e48013000c00580b301ea00242c689b1283211366368956801304d41cc80f50aee05fc1f183e1101e123c3c2885b023a1cec4268729014a1b0c33492d680071f4c3c3813501ea15dc6cb844d29ca44a42eb85d50006173c2e485d3109a1b1c43b9139001111363ea87fd0fa644a43c380b301ea04d40c5864b136220c41b085851355002e09a80b300150db618089e706b204d407a857702fe0f8c1f0848f1fa61f2408e852b10ca273c72e884c816712141b680b301ea06e4221848a86db02cc180844d06d9140e29b8618889b03d409a857707c60f840bf8fd30b1a02cc38d81b911b221fc46a844d0f9d121618080b306db06e447240b3826a03d42bb850301ea164409a857702fe0f8c1f087c910ca0db405986c310990db607a8591023a123a059c135073204d40bf83e107c603d42bb85910f92219497b813501ea15dc2c883e107c605fc2a8878f0326029429494f10f9221948cf8d1f026a03d42bb859107c20f8c0bf85510f1e064c340881d0b66121405989ab06da0ed44ca893526d625ba1b6c13501ea15dc2c883e107c605fc2a8878f032205ac2c140b3826a05fc1f083e301ea15dc2c887c910ca2134340881d0b6615443c78193090a06443b385d70baa000c2e785c90ba602cca63400b8316002c0e243458a521592180c0f5026a15dc1f183e102fe163c7e98531068a1e3c6cb9363103a192c294857b077a0edc1b6813501ea15dc1a2878f06aa064c0528191023a0c042c783e307c24d8c40e85b302fe3f4c29487c910ca50dc347893b261225ba347c13501ea15dc1a2878f06aa064c1db858f07c60f849b1881d0b6605fc3e48865261226521b6c9c511a20db44c8457b87c60f8407a813526c621b42c787350aee05fc40e85b30f92219434f8d1e87531b4ca00430181ea163c09a857707c60f849b1881d02fe3f4c294886d07520c04325853113622694265936f13160edc068430181ea163c09a857707c60f840bf8fd3068a1e3c1ef40b386021f9405943a9868a1e3c1f183e101ea04d42bb817f0b1e3f4c1d483df82ee444a1d4c0f50b1e04d42bb83e307c24d8c0bf8fd30a521e4c43688cd26720f7c887941d1a561a1c4d880d502761b5c2b2435981ea16342c789e6868b04d407a857702fe0f8c1f0858f0aa10c5e37586e1005503d60058359136a0d144f681350afa15ec4ec8585071605fc07a87d10fa60ea42fe89e281eb002c1a289ed06b226d41a6897d0da61e549ee83470f3626741a8893305ce2434168831712b6341407a8c5704e208222bdc00b068a27b41ac89b5076204d42bd834d12fa19bc3c0861f014a1a3a3cdc00b06b226d41a6897d068e26741a882e7231a24323cac00b06b208f409a474d899652921acc1350afa04d400581b911be0d144f683bd0b2e05fc1f183e106b21f242c1878510e604ec0a08d97133a25f495f8968891f04d40bf83e307c21f821acc00b068a27b41ac848e8d1f002c16e82d705be24cc4ad915912190dae078894c86bf1004201805f06d64ada1a2c00b06be26d41a2868f13b250644ad83ad026a15f4a9282d712661bc430f468f868a04d4005868f12b6403464c89328d1f002c1af89b5026a15f41d685b78cde0f7616b861e868b002c46f835f136a0ebc09a857d068a16544f1929d12b60b5c63683dd0c3e1f4c4ec86690f0e53940528eb8868b04d4005835f136a15f41f083e302fe203c3c293b9075e160c09d885b0fa20e64961872907aa1b0c18086690fca25f4499892b186626741a2890c86bf04d42be817f00160f8c1f0844313c606e446f85950f8e1e4c005844313c61d1c93b835e891f06e446f43dd801626d4337861f05ae4a744ad435f9c2a26721acc18107c60f843f7413580160d6445587f306b2002c4558811026a002c1ac88ab0b0e0d7c499819f874a03140cf435f86b2002c0c088ab091e0f74752835e891f0ebc2a3952487bb0294005835911560f741f183e1018e03144ec881f091d04d60058359115604d440841b18b46046c0d8413580160d64455813506bf0d344be401789961a54239916f002e47021acc35f06b214a4298852d1132229426585b7106a22c22dbc35f0b1e0d6429688a5099614c444c852907c60f848b586ef111a0edc068886d0686222436988250ae61f1c1a387948acb4d5c6e440d1882a1cd439986870dae03422afc41f29f9155e1fc8557093913b626586bd002a4894a7e41d587a20752245c52d11b10d7e1af83590a52122c298852d03662394468822f11b1122e2ba81810b221a043c9848b02e216da245c529037a26ec298852d134a) (ReplayFast.packedGroup 6 0x440058405071a1ad670288650ffa16d42948531045e2a62202c0d900210ac61d688a881b30b5c1d680d8840b0b5c06cc66f0f590046005857500222e4454b85910b66206c89291bd170a16443e085cf06aa2de40d2813b125500462ba800b01b200441dc85910b66206c89288830349004637b8011157d03662ba82050772164444b85b301b2035c40d9125034a101415885910aea16cc40d9125080a207489491bd0d634cac5a64405a37a2f62158c2790aea16442d9881d103644948de898706da173c523951d175908160058abf0dce004600886bd13f100463f88865099614e43fe916b29b616d2005c2b101e2323c0058575002206cc1028ba51466163c2454205871a1f042c788b0802315d40788c8f0366004410283ab17122cc464c8a2c840b1014102834717111016a928a18840b32641a38b30802303c44a683d1191e228c328820500220d341b08b7c80231a1c1c6883b05be0d1c0088aec80170ac400584048d1b0d1c5284357868e2d5a005c35701e20ac42ba8ccd040a1a1c1d68c6d2a4a002c3ea87fd0b6a14a4298873916c50d5e1588357080b15d40788941075a0b5c63687ad0faa19bc3fe85b50a62302c1d9c17d110d0d5e15883ad01e20f4445186510dce08143468693099614e4127916b06ae0b5ca4287ac86c314e48969369080a017a1abc2a321710ac62ba82b1172203c46478b8506ae2e5c2c785bd0b661a1c40e8787225222b4421836086af03c41e881b3145e326459988a30ca20e6433787f10f8221942a687650ffa31846cb85b507da2de4294936886472d8452d8c9918010ac61588575115e06cc44f85390732250433787f10f8221942a6876518c2365c9dc83ed06ae2f02158c0f1191e15d40d980e3040a1a1c15883230bba132c29c8835113a19bc8848b58864703c41028c8f01c606cc1e888a306461942158c6e714aa2f640bf83990766132c29c883505622fd2191c687099614e441a86b0856314c42da90e31e4640f441382b106461f32358c6b10cde16cc2da854d0a62294c3f88c6110ca0fb43b293691b2e2ee2358c66f103a208489487630fe2381435a86b107260b543238a3b141a02347bc48b1868e2e3a457c941180122b60d98a2e915734e46cb8b408023023400848a985a219dc3d648a7868e28b2452c3ad05a24fba451c3d1018202dc08281b0913f250452d489d872e0b4c41d4739882a1ce244bc769287a516218dd20d06351d5e205889729f91bce894875681ef0e741738327251603dc0ac86f324a108e61cc87c0846708e4125823283d307a40514757a5ee1d5a44cc68b11b5225e20594ca91271c7ca054887882a3c1c20a859f255e221c8e38662806718bc01943158cba18cc34d41e9aa4207a2118c613062907a680d823120cd033e13791b0817b09ac067826b03d208440ef82f1017907ee1fb821903f522468de8be6911f01dc8bd46518fd2053c0d8847b0ca12236305943e911711f48c548898b424b023fbcad328722fb2293cd09142d113e41087f7089d079e038807525d90046008922d0362038c0f344898b3e221c25b84b5238e149c24486f90cc5221e20a883e8e73167c25b84b5246a11e431d8738910b512414f487d84d60e7497d915a90ef2134391866f14d1126ea158179093521762ed8eaa90ab39dc0b88e488d3b1a7435590e70d4a43b2355c6a10d5643a2089c18702252106824829c9063197c6e4422183ca45948a1421f88164cfc983821f04424baa416cf4b02d23e0a331c6630d3508ce1198e6e904b0a7c30b8298903f1bac3ad4817889610fc73f4815899614e47dc47c98daa1f22409c3b107562aea408cbfb1782296c29883ea901f2acc19f8aa690134494890910f25624ce2283c0492485032e2528506817b032c05e80268ee31c6c13587708ed316443b444898b421222400c15902a2009a19ec0e106791fe68b28298867b0b9c19e475b8cf619e401540cb8196009a379c6f90de61d6a3f9c26b05311fbe003938e8fcb4d3c36f8cfb211919460aa811b01ee462a326c64d0ca200aa3f0c347069a2eda3e7c76f029200f23e4c4012a85032e07b926e817702ec06544ed8a7213b2234c6d70d79106e20d84688f8f0a6414e860b20211e6e36b9477058d032e06580268f2b0bb40134301899e0c020c9c39103251e462ef8fe6894319a4250454f8d1609a42a7885a8d9306b4512435f8e3616a4364835e8f03487441646818bea1a023b9c5750b66202499547578f0e447a3a9c66f0ce22daa3a4c34716a51c661e6818504d60e847b581e900551bae38e91a08dc31c7436446c78d6e180636e88170c01000e0018790841b000c106468f800649a2340c0031029180600188128beb000c3ab45d780061d4a2eac3af075a2a722a5c03d1fe50a16894949f23b2152c14245d3868e2e2a0b0d25309ea05822e7c3930f8117262fa87268b07452414c860105de171a2bdc3a103ca0b9c38c456592a20c3a2a8c3b105ae445c66243ef85ae0fbc636452b8a521862247c78722521cec9f08d1e89170e6430d91b9089b1a849d243e385ce407a1f0c06301ae0db63c3912900060e642be93b90326381408780370ee50c961de8181224a448419287c486b31cec9ef8d1e86670b9c9564301825a45ba0abc3ef27b904d66678d4681eb0d9475b40b38f2621b4695941d0dae)))) (q (q (ReplayFast.packedGroup 6 0x29c00581b9068a2a6c1de935317321c9c2988c630b6a0674a1c86d7103a04ec5c4878712d22df49b581bd14650d162ba8405014e002c0dc834508862b4a202c345001606e42cf80a708861014294853118161054265850f0c02147407686ef22f645e45f68343179e0e6c95d44058016110c2c883450372029ca1994c90fee035409d83bf0dde10149288739179e20a435a43458aea0eec396800b0372167c0538345128a1a2c4a08871235a19d43de8529082a180406a80ed09964bb43ee916b15161bbc1ce8ab5111e45e41a192bb15510d1605389450d1625042ec886d10e64aa43c387990ffa05ac1a293b909da179a41dd35314b920d65be8d9714651ad60de8a688c1b20ec2d843458b220ee40d381a50b62035409d8344814f130c05340f78ff61232053c00b037a029c07b800b037227cc33783990c361ad42c78aa0814f002c0de800b088603dc05381b90a7e15cc30685b30b6a163c501883518722192306c81b103a448489488350b1e0eec06840f7814e002c07b85730b2216cc40e91291036449430681bd1085183629f860c90f31644421d1bd0fe228b207bc0f7014d0d16294941481ef15cc2c885b3103644941dc83450349029e00580a701ee210c07b800b014e16d40dc881d22521fc40de89f281ef15cc2c885b3103a44a400580a7088603dc3f881bd147103de00580a710f206f42b985910b662074894881b224a1fc407b48798ae616442d9881b224234ac36b9125283a04ec00580a712d206f42b985910b66207489487f10b9e28aa421c1b902b314c454c40f7a62628b2053c00b088615cc0538159128203da0acc5290ae616441dc85b3103644940d2813b02b2167c92486ef10771644298889082b316442d98843103503de0dc85311599029e00585b5103a029c07b81bd2252110c0dc8834814f029c0058443037a16d440e91290ae603dc3f8883a81ef15cc4a040a7801606e42da881d0f0e110c01e8879110e1bbc1df925102a20564173839b0372110c0de80a724fe0b8405a884103e203da443c5b5103a44a42b98941110751bc55748798dde15cca64813b074d210e294874c907750e452846c787321b1a41ac7f1140502ae03e815a814f029c055482182124c9a3f7c63f23d11b1e1c989f48aaf023408543eb94060fac5574361826e009a117d4cb29f902ae5488d391405029e2b9858f12822a0409a89f280170d8405380ab00161b1c2ab88210aea08bc3f788350a6213b45634835999246b440e91290d3e527a410c557014e02ac36383610a7e1fbc1a684cb193e13b455447ef868e212c5f646c790f20d8233ac4c5158d155e0d9836087cb05a41f24361a4ce029c055800b01e2323c33a83610d8e002c05580a701e2323c33a83b306c315d49f98557069a13141e88bc32a4a0d845b188a30ca1179e2628a5c8aaf10548e38820802f14dc00b432b8b0a155a00ec61700390836003832a80d301a410640ab88fe02aa18dc5e706351aae35686aa860f0c1c3f7435f830a0d7a3eec2d30fb90c9e1df8326904314fc41a432986525142409c3af10251dae1358c568ebb355c3ae41ef878e07ba2fec2590ed50dce1cc85fc841b18bc10641dd86e607723d6c59b18f50c2e1d0830a8d8f1ce436387268e7313146054727898a2e62363c58f098a29741c585508d8b0d3451f4675875a0eac5c4466d869a0d1c5d7462781e2180695788870c76026a260c3ad07620ebc55043458276143a117c3ad07622e92102c59110da1e4c40e8d2b2672507488785b10dae1a1c09d80d50689029e00580a7015613145fa40ab8986002a053c00b014e02ac2618204815714fc11740a78a7e002c05580a7199912d60929280840b30049a98abe827f13149a98bf48157168c26184c517ea03c420a8887255e12d431d84c0814f03c439c40119a722d82005c00b09ee004410280a70aea02ac09f85910b66206c40e9125225246f41a68601274a524431392f5127a2df4a4f92c30cda19d436346818cde527a300c5750b2216cc1a6881b224a46f440e9129174a2e3c5c182e70ee64b0c59e86c306a2364c57a413f8aea2a6c550858f0b661dcc40e8a8122520314a4f834d0cd22a4c1a88c4f14e502ae2ba80ab0b220ebc2d9881b103a44943c39129034a0d343d68a331456229c3b992c305ce0d4450c86c31b26281a055c57515362a844f9858f0ee60d342d98a811526275c40e40a7840a004400584f7172e4d445c88947152e0ef42b991af18c616cc313881b103a44943c39129237a069409f813d014e28bc97a8b7907261ca4393866d0c01029e42686b70e76347c05580a70cda19d434042058aea25043628011001608123b1ca171452294452292c303ca0b9c1d093b6840b1d8c10247ad82d2444a102c3ad040a2b4a362c01100161eb42bb8573157e30042768a548c0319d436286008f5b1eb41dd8c630dae002c2d587cd8d7a07123d6c00b00224d442d9881d103644945628c01077246f40d28bdf02761bbc8c8877316c21eb435e88108f5b1bbc1d082e71a121af452d4489aa3a0712202c4151e0e1222008c011080a16441d787ad0aea16cc40d881d224a44a40d2813b19260d340b18b8912562df23d6c405002215d43b1c5910b66209c3b38c6c821f043c00144058022002c2028a9b18da1f543fe85b50a5214c41178ac6880b) (q (ReplayFast.packedGroup 6 0x44a41c694b10e521b0c3348c332a02282a2ebc81d0aa744a434044058db6201a056c4050366002c20280ad037a4d6c60285730b722b12056c4050016154c05681b30b1e15cc26185bd0a5a08142d68ab12756206a2decac111ae2f6a056c553080a002c0d9858f0ae6130c056852d040a16b440d9121128a2a5c07985830c010766107879b296504f616d81d8815b130c2c78573158226b41de91ab1a8e25043b491af0dae206c40e8b9301aa1a1c89287b70d9e50745ae813b027a19cc7fc8b1505b63ba40568bbc8aa706f420245118bae1df2280cb8b237a2a72202c00b080a144452d8c050a02192a288c573001606e4a8585530a22280c2dcc5bd19c114460dc85732a1614442a9d50b047229b2202c573001616ac2c78405038a16e429685b110362074890912919e2154c2f3c7f1148d154e2b9858f0792154c2618941145e03bc3fa84c30ae62504517858f22ee1a1c8d785bd86aa1f022dcc58f0472295a202c1b9080a15cc2c7852d0b62207489482050aa6130c4a089f30b721dcc4f845b9809a13b22a9c5730b1e144629685010b6110160dc858f0ae610144ff84c31a8e250440e8a35225231ac3644501903a44a43f84161a7f20582276c6c71c0912fe2b984bf0282130c2dc44bf84722932227c1b315810f7e07683178116042a102c3bd19c1074e64c8b7281a306e452d408587723382008c1d307020c2a005c00b253a004406880850366081442583df0aea0c5a1fec4c50b690f961a8876c867f0d3419f43df87620ebc569420580160344042801104d60314102834d06a20d1c5d8914316110d5e1d583af156908160c181e3000e13d43de408580220214068884b17b24bd41a18bba82fb15d4a1c8bd881a3002c00880d102fa03bc6478205068e292a102c00b02fa0344008808506ae03bc647820507be0eac94e8bec87bf15dc94e952516dd08161e680ef27ae05540a78c8f04d602d49fa9143253a08121abc0d102fa002c1e680ef27ae05540a78c8f00220d341ab83b10aee0c5ea92834716a104fe2bb8591075e0f7c2d883e529710346042801114aa002c09f83cd01de323c9eb814f02aa0ff45ec858f076e14e418b8b5b2272144442d84c5224203445fa413f810a004452a800b157e04fc1fed29d1801093e6cb8bba827f16442bb824f027e16ca1abc26b016a4fd48a1833f868e2ec218bcbd9076e163c1359177016a4fd434391430e6a2eec280886c849f14e4265881b103a352c2a98372840b30045f6833f179d05f693380858372021204dc1ef15c5021600580110886021456981bd088629a42ba8591013616c42d985290e72132c0be84ed082a03cc8b58691107e0c5c12794288137164440d881d224a1e1c8de936b17da31645e74085837a0044005857501e6167c04d8085040a19d427684150a7e1a4434b949d0c9a0ff40154205956a27f42ba858f078216cc2de881b103a1a1c892912922ee44e41ab40858b3e163c37786bf14fa132c29c916b0a3a19d456384090b6614c40428649089d026e0058011078203cc2ba809b097e131410291290c421a1c8bb84ed16c644e42f34621a552176409d81410a5250545f044bf813615d42c785b318d6206c40e9125225246f41ab91391495026e2ba858f0dde511440d885b0b6214a4298809b1076510c89c8b6286af2a2c8de8b5083d72ec49b58a4a826727f46cb8aa8814f19cc16e80a680230044099800b01de188209ac7f1147503de0f582648023130c0058133002203dc0d980ef191e04d42b9835719321f2c528413581de06cc647866c81ef0f3407793d702aa053c647857304d645dc05a93f50d0e450c25f80ef191e09ac1e693d7029e055405a93f522861f82008c4c3001604cc39381b3037215cc4088a5b16c200443398135015e03dc3c54811801604cc39381b30372163c3fac5730b66207489487730fe2287a393c3cd01de4f5c0aa814f036606e4647826b22ee02d49fa86872286130c64785730e4e1ccc408466d8ae6163c9d285b30d0e20743fa837706d20d341a38773143a342459f44bfa74a12fc08580930cd91cce049810a8e4f163c2de85b3148e32b45d64389868e2872053c389228a0d7405346bd8762549a2e8c3c723d904ce393800b10e220a4099929d0ae61af426186d72922119e1a38aba87fb0ff42334469874a09ac062882483c709ac3af413383c6002c2e8882903c621c455887270016206c890929d158a4d441db84690e6504b6099812d01fd21c62c88d470ae6207489486810e4e20a40f18591103644948de85cf25ea2eb2421c0f30b070f1c0c183a504d603142c191769053212c39347dd841e024ca2f40ad83b202b4001479581ce03ac3ca47bd874a09ac0628d350ebe452441292f90cfa1974a3e472783c6499a35ad32b143917466a3929d26a10f7e1ef878502e21742300d1bb150d00460088a5a83c706f40f144ed81e64aba1a2c6871165078e005844303c60d14501858f09861f0428886c7009a27c21a2c4430b2213b41a29125237a1804a22845f1451180622f8a1c89db164422183c104d6013427685cf148913b62c89479068b206c6a341e3888632640f18345152210162c78238868b078c221804d0472163c4418197155d078e1cc81e2833b05041da84b4814f34e40579246801715d4053800b068a06742218ba4833b) (ReplayFast.packedGroup 6 0x2fb429685750fee06d42ba8161103a44a40d68b6f0f0e29a443b93b90e76347c1a186c3023a02943348bcf05420d2459341a3801602b40e98c150aea058440e8787225206b45b781a315a606d453488772772365c361811d126a2f3a0d1c39d0aea058440e912910364494296814318ee02140d18355174a03543948669107a00a40fd8a68828b14b42c783b70db605142a48c6686d70dac5fe41d38aea074c0d9800b015a074c227816110364484678881d225214b425f84c3091a2f62261d1290f0e06144a281ad091a29541278b9116b60b9c27a83a1000e19b225fc1b903a5113e0dc8bfd07620d341f7952517962e845b5801106d5074e2ba80ad03a6113c296820502c2207489481bd157e12361d88157293e1a848d6444f815a002c56783bd089e2ff41f781572a4a0d1c5d082df16d62fa49ac8b22889f06f40e9c575015a113c0e9820502c2206c40e91210f0e44a4678813322722ad454584678742264a227c575015a002c5328acf073204fc5fe844f139a117e2c787850f0e1e3c890881d10ce4ce4a1d85b2889f0e642ec806f0d161d4ca218ba0880b2f2c1a6844e828b33c40a28404889f06f45fe436b868e2fa2127c24f14a90ac60dc8bfc83a729a410289fc832f0f1469f4135828a050c55840d98b220672056c573026a074c06c81b3001602b409a81970ae614241a38c6d0562388c3248591156d0ac62ea86be832f03640d98135015a002c6888573263e065c0e9c5530fa5065e0cb8d470b2231b454e41618b1a19aa06cc1d3026a02b42b9800b071a0364158858d0a5a16c440d881d224a44a4a818161068e1ad43748eaf0d32113c1b542b1856228d41a38e23149903660e98135015a002c06c864b032f065c40e444f875a0b5c8db40d981b21a047118c990e910dae9958a1883a704d41c68955001602b409a931f06d6074c06c85d3067b1b4c19e41d3a63e0dac1d085a503a60f2c173892b11361ba403e927f0e86483c02f86cb26290dae0cb87d318da18045bf88650eca4dac51a433d830a1ebc0e8916484730e8470c41978ae6154a09ac13500160dac0cb833d036615cc2c6852d0b622074894932b0b1a08e450f433d8ae62d740d98a57067a34e20cbc36b032e04d405685730016499c1d1845f0b1a14b42d8881d2252113c173892b113601f490783110d8619bc391444f8ae6113a22fcac116ba164422f436b826a02b42ee87470cde130c8784197832e06cc2b9836b0b1a14b42d8881d225204d40cb81bd015a175c711844f8d624caca1c8a8686d7065c0de800b177a173c56041d581e6083c9a54197826a002c0cb81b903a90cf63c58787015e1fec40e84c31a8e19cc24641d58ae607542c6852d0b6220743c391291156543a0eaca5719322d720cbc1350ae6002c0cb858d0b7213b20cbc1970b22351c40e91290fe21b220b0d32b13e104d609a951d03aa04d419e80ad0016499c1b583d1030a1c6c227826b01de0582227c3a101c6119c0f2844e88cf15cc2da858d0a5a16c440e91290bce0d243f88a0c889f4de412d433d815a0f141d083db0e8e02b20e9c33d0a9a27fa09ac1d5015a002c227813503a606cc98f85730be60d0c5c280851561074e09a81b30ae6130c2de41358ae6074c2c6852d0b622074894813483a715cc0e9444f88ce06f40ea800b089e12fc0dc84ed8ae614b42c685b1103a44a427644bf8ae614b42c685b1103a44a440d9125010a21e2227c1bd067a06e40cbc9ff1556065c276433d8b2212fa0eac0ad0e3616ac22782e703aa013427a87a3030607120eac44f2a3a162c227800b0b6a02b42b9852d0b1a16c440e912907421c6c19e8e1903a209b417381d5061919b689487870de90cf62b987f10cd907460f281d083ab04dc097820903a9074638d83a11c3209b41e582e7030a4a2c0f981f103a20824757833d129919b6517808513f116d652b854d89861fc41cc866f10ca1f043b287fd0a9a4ee42da8c61023a14a41f693668c031fc451a444f889e119e98f80ac889f002c23381bd0366113c2ebc5730bae17ca227c1bd089e2ef2233c57308ce163429685b1103a44a409a858b87d602b2233c0ad0016162c23345f3954a02145bc45d78ae6163429685b1103a44a4a37444f889e173e2c885ce826b51bc09a458b8ae606e40e9cbbd03a61e3c433946e88cf119c6a3858b0b22517456044678ae620743c381d307d70e743a3900883a7295c6cb8bbc815b074c33680ad0ae6002c2eb83eb0b1a14b42d8881b224a540c0d984668baf074c698800b015a19b40e985730e4e163429685b110364494a81834d063306cc55741d38cda02b4005831903a6344405645098b1a14b42eb85b083a7074c53643198ae60c643f083eb0b1a14b42d8881d06a20d1c30043eb868e2fc218cc3eb0a1215cc2c6852d0631149e1d0826b0be61e8a18cc2e7063216c41a8881d22520bd413c87630b6220743c383a12226047418681e50a4d142617386d31b260d4459543eb8e4e130c39c85730b1a14b42d8881d0f0e1da440d91252a0616ac1f580ef0ed60d44284476997064dac51c47398ae60eb4393858d0a5a16c44138767069a29141c582d707a91c9e1a68bd28d8f0ddc1b483108d7f549c59c46819672326451a42b185622892336c66d015919d629688988cdb163c324c38d0f811886135879e8c03))) (q (ReplayFast.packedGroup 6 0xdcc280814515290ae62ba8591287216c415c8b31226e207218dc3a914610ae64f984171459074e2ec927d26a90376056809b2a2e499a056c0dd03a60ae40dc80ac857306e40d98185145e15245cb858505722ccc064831a85730e64338806f039219ca056c0ad1721074e0dc82b903a603742a480ad17750ae60dc81d301ba2f041dd858f034615d40d982b9147515862398efe8a2305cc0b68f3883eb22ec0fa8e6c8a1f395c0b48e4483a7074c250c54901350f2639d8d1f014a12820e9c0dd03a606e42ba81a30366296c4a288730ffa0f240b08a56879306cc52d858f079216b429883a914a50f26262851114a5074e0d180dd03a60eec2c7857705731614a8a831b0d0e02941cc940483a7061407885a72a2a1a1431e85f32a2a074c3388c2f014a179a0e9c1b916c107263b7803d002f005c28740dd857203642a480dd05722e0c0e983c9076207221e4c1b31455037615c80d90a92068c06e82b9075a0f240d980f10b4e4adc5228a410d0e15d42b043c9875a168c0d980f10d2a4adc5228a3d0d0e15d429891ac81bb068c2d380f10d0a4adc31e838b030a17cc06e42b98572026a1afc1ad14310ae615c835f0da616141e981850b5603c42d38473059e1a1437083c9256e3f8c31e86fb0cc61d2c26987128ce714a429685310c322e6a336c619181d1526336835f87a21c6c2c2835f0a9119b60c288448c03061407885a7256e180434241c981e219b206ec5a701e20eb40d0818508e612e434380dd05ae072206ec577075a0b4413488a50e221f443e987bb023e1e1c90b94e5013200dc06e466d856e1a1c9e742b981e21a5401e831c856f15dc8d6824d02ee4f2a0e4c57707aa1f443e987d522421e1c3fe94e5014a093432587cf16e5037615b82b903920372335c6d327ed196e1d48b868c9316141b9438f871e09a41dc90b70dc9189e1c783b904f50b1613e82c48c0318f42f9d4130dc21d6a2f3c4730b0a467c905918485ef15141fc82f7238115961d791990fa21f4c89281a707c20692195c3af05f315f4a9242f788ea128ca07832a84f709a433882f905ee09ec2b245d78b12130a17cd33505f2502414345cf8baa173a0b2c013001e059226dc4db0e063aba2eac5d5102e08c22eac439088a111c741420387961ba4a3f82028ba73a44a5d84331d0d173ea898e8e8b7b014c203408f80fe0572045c08f0116009a011d18300463cc40b78e368b73030477943b7876e2e5416a8b168b6b003c09c453f81e607e416345118a7e189a06ec0650a2203722d9c3cb041308242c5459f81ce4d7a2c6c59f1011162e07887e889a303cc2cf84d08ae70e5499e456585a64692201cbab17e6080459640e981d203b40618403004d154e0a192a88a9b193c01544d188e61fac2b784d103f10fee1e688230a910b3e07885a7059d0c6e07885a725e60b3e95b831b0d09054e0778c8f0b4e336423984b902a6053434280c324664b2c8c283fb059d0f261e480f10b4e1fa423984b902a6053434280c306364bca1afc3c901e21fa40a9814d01860d7a201c403093915262d3818508e603c43f4856f090a471a1afc35f2309142e2cb94668a131694079941689db030c97944c38b3e031c0c184730eb112fe1bb82eb01f1123634582d72115113e1ad87c4880b0f2ca4441f383e615949f443b785be0b5c579436b84da4c9a0e6cb5f015e29620e5c1cb039a1f121abc3990b2644ca1aac68b00490cfe0af8f8a867b17c425c42b1878e083c0db947e81b70e6406d42a193ca527a110c1e5228608844a8850a849f03546134231a13a436c2208e9083f721041bb823083d7164c2a8417d827613ca04dc09b015a002c0f581fb03660dac296817d06ae0d1c2598ab483f707ec2ba81eb049e058440e91290f0e0364056834714aa1cec68f80a50cd20edc62783491625093e056809b03d607ec2ba8161103a44a43c380d917b2292ca5891130d8604741a883131612079489c8b5083f707ac04d80ad00160daa0f5c0d90346076e1e281338e8e34fa06cc0d9036615d406c809b015a04cc0b0881d0f0e06e4127834703d504ce00580ad013603645f483470561036606c809b001602b4099852d037a0cfc0bec17d157d04ce5f483431795036604d80ad001615d406c852d02c220743c38133287207aa06ccbe914ca2b3c06c8bca836b15d4a4f409b836a06cc04d41b5836a0b9c04d83a30346002c374892b113601f40ae920f0cb64fa43658202836b15d400580ad013610140de8161103a209c8948767035a06d455f8a8b18da1ef454d41b582c2206c89281a3015a388c150409b83461c6c056800b0aea06d40fd816110362074413912522521d9c04d8a552a0627f40c286c5035a31b451184f51465026e2ba800b015a068c0da81fb02c20cf40ed881d22520d541db881d2252209c3b3913918da0d44374809b166d0ede0d68b5a86ab0b9c0e883a10cd9076e19e8575001602b40d181b503f6058440e87871b2e209c3b391291776527c0ed8c6d06a220d4a3a8afc867b06d493342a1aa0602145c841fb8aea2ff4532813f159e07ec5e586e91d5e0cf45b59525075a1a645d041fb869a2ff20dad181034702b40e9800b182a068c600852d0b1a12a440d881d104e449489487672a0606b41a38c6d06a22b4c5b78bed174a51d459341a3801602b40e98c150346) (q (ReplayFast.packedGroup 6 0x160a261ca57290e27e206bd26701ae142404d441784d60e748ad837d103d035e04d80dd037a130c05680d90aea035c4fa8085082e290206bc09b0aea110c2778aab12e6035c331c5290a6218645e244ef810a192c40e9129035a320454144c3837a198c26184430e8e49dc1a18a4c898706e4221874726d61e3c4338785224a04941c985750cc6026c89c92770cd60ea427785290a62130a335c1cf1519198e0dc857502c206f41c385750e8e14b440e9129035a198c4f98a192872488c5164663903a44a41c3808519020e020c9c7870325196e038815c8c1b041c006435b8d0e0d6a2f9c34d015916a62c281528acb1a9c0ab43c99f5a13aa186c387061a0e1c1028379869a27e2186c34d14b50a9e2d48404849f0ef489291210f56069c99c8851049d073e2d280c90b0a504c1868c1d0cf203a40e792b70d26017c2f983791e810a562c280b901921e1c894883d24ae036c14a84cf07920a9c97f9194889b0b5c2b2412b871a15d42c881570256113465441f5845207d2276c58509d9177e021941a8bab14a42ea42b18bbe0ac2186c585061912ce06084b28a17164428542f581b22e0206ec2f501b90dae05b836a817b0b0405e448b8aee122a2f4c5e9014512e62398585061a03a425c45ab8b563b0c14188368b57400440c9072875316441d485b08adb29144c080d68a57511442d412b8aea04aa280d3390d0e1c02001c3bd0396000a25fc2dd02ad05960b2950d22e6034a186c187099e0c3207ac0f5132512263378b6e81f309f407c43e38c9a1c52095c12b02ad0f0e40983d480075074001910e836320f43c941338e360f3c92983a1019204cc1be877082670e8413580c9017212cc14f8825097e009a005c5ab05ea03740d8800b009a1222005c09b2a2e06c42d5800b038902ce37481ee80170bd406e800b078204ca005c39b00160f8c05983c316e628a4296864b0aea50e440e899316ad0f0e3698575040a28941b6811d127637bc5a983c316c902ce1f1800b0b2202cc2ba81ad10ca1ff40b085b10ada29b2059c3e3001614040599129035914061de859105ea03741e08575035a0b941cb867119c2216c03782670a522934261c61917c50f8e005859107c6130c51485750da61614a0084cb0a72036ca7a91da89870bd406e839b0a561b4ca00866b023a15d41b68a1d078628821b6c57507320db21f1c00b05ea03741cd83e309860b9c33644c38b221b4ca00866b098604742bb85010f0a1e1c892881d0c1914ae173865b268a198a1f1c539035a1d3442d400b873606c42ba800b0ce614ac54689f107c60582295d50b0aea14aa339c00b05ce0e6c17a80dd0cdb1bbc0f7865b0cc71b4c87d465b8dde0b9c1cd94d30a724672005c1b10aea002ca85852b151a2a140a28a908a5706b417288650ffa05842d889ff0a562b22138d127003d03ae0af828c81cf03ac65240b984e2039c23b80b9231512fe07584be8bb3042473645d187d2501a2b3c2e70ba2001c18743fb800e4b1a15bc3b1056d06c604d82f5036203721d4d42f103906c62c281850b4e1b841fd85d90ace00f42a287c882ab10c4863414f81de0f349eb8155029e06c406183a881ef023407b4511858e0b0c319827c8a1f144428745d983f254522d6d4d321f51036066840c8a030e542bb8190825f04bc01344b384d60e8495a43fb82a60fea1d4c27124dd03a62c2847301d10b8e3cb8e5081bb0b8c06c80dd0aea021206ec09b01ba02b406c82e303b615d40b0881d225214b41cd8899035a2a4470486f314050c3638d85a525b10b8e06c80ad01ba12cc171830d0b220e6c04d81bd019215d40ed83a90a0215b44a286f310d915b629485310cd914062d886f310390ea653688990a621402171c0ad01b20374259830d01360ea4171892d01ae14a4298861916c90b8e1cd8577072a09a41dc81812272216c43188650f8a1ee43b282e30dca1d040c844b98bce12e21d4c591037a28941d482e5014a14060a48a5e861b06f41868a8d073627fc379886d128a076c56b430d873606f44ff839902fe09a416991390ce2216c43188650f721d9414393b903ae04747df830d24aa2ada261ca2905ca298a1b6c45f0321002e1b6800a89670d7c00544178e3621fa1d4c26905a61e040d643598f0e44a41ac4381835a27c21b6c3a911010d56345856c857319c41cb835481af15dc1dc859129724d542d8806301ae207489482b886bf07241c0887e857344e41b6412b8d4e1ab401240d982560ae40568a9301b22dfc2968575040a50e45c1918116ed036615c80d9025602b4549844317060ef42ba81d30a624d4c5bd412b857202b45498b79075e04ac2598b7e82570ae45bc835f02562e0a1afc2b901b202b4549813f145616241d7871b0aea549459784c301f904ae0568a93027e28ac0c1812b01b10ae605682b901b90c6e0bb817125010ae604d81db082e06f415c852d063619cc51a431b8a62026c0de839b0b5a0d7c18d86f30f2602cc277865a86bf14c404d839b0a02196c17380b3225234241af45ad9472140c5cf45018a6213bc3c986d30b0a0dcca008a30857315d42c885b10572207440d839b077e0b9c4c98eb714710ae62c885750b622074a1c839b05721bcc516441783b62a842c7809b0aea0e6c0de89f30b0a105c0b085b1153a005c0ac44178b1e206c40e91251326) (ReplayFast.packedGroup 6 0xe8429380fb0531002e005806f0372022c068806f013602b400b95150d0e0adc2c2835f02a62ef40a28bac81a301bc0dc80ad002e01bc06b8bc101ae026c1a385a9176d01be045809b015a005c06880d90b1e03741cc81210c3601bc26285290c322a9a090c6690ce2068c54140dd81b2034404580172886022c2c783990aee05fc04d80ad002e0a941b6845f023a048c08f873b0006029440d885b0b6206b42948531286e2d0a06cc0d10116026c05680d701b2207432583dc81b3022c056801701ae1e1c894873b035a347c05288331695034604580ad01a2163c06c8aa50916159415b40d9811615dc04d80ad027e08141af8bbc81a3035c5e0813f155d022e04580ad01a228ec06c81b913e9036604580ad0aea035c522809b040a0d7c52040d1811602b42ba80d7148a026c00b83b10256055ca9289f505be286c07995150b4e0f3450480c904d61a5c34285570e66042c9e1814f084102b6068809b015a14a429685310c320d7c9b583910aee035c607834d08be2fdc0dc8ac881a302b4298852d013614a404580d106be297a068c3930aea026c09485c910c61ee41af809b0116284c2b081490cd20294064813d144902b6068858f015a03442c780dd0136022c00b80d9037206d206cc0d90686022c1a68a4681a3036406883870686026c06b835f17e1034606e808b01ae280c068808b01ae036434640dd81b205642ba8121011650e410280dd149904862c88181002e0a942bb8391075216c4093812110362074001819282b303640ac8577072212e20acc08b01ae0d0c52840d981b2163c056815880074494001415981b205640b081b90b1e026c0458017036b15d41c9806f0b6219a440e91290702068e064915a82c3036400b858f288a206c25441598116005c0b0815929420de20b0c16101160d3452b41618136161400b81530116035c2ba830c82b3022c94a40dd877a074c04d40d98136005c06c85770b0a4dac3c3881d0b620d7c04d80d702a6542a06cc09b0116035c33983930aea035c045809b02c220748948729035a19a4a098a28815b15dc65685b08117035c0d1800b015a0364296853101ba05642ba83b1036a549404541b5802e035c0d1800b015a037406c852d0a62056406380b90b1206cc0cf812d021a0c5c0958aa681172d1c0458b4282b32f4c0458bc881b306cc06c815901ba02b400581b5097e2a0a0dac1590256037206cc15901ae068c063801701b219a42ba81b482b3002c06b80ad02b22d2c06e838d0aea0b74910831882b3035c0d18589002e13bc0ac41b581ba332440e91290369056606e800b01ae1f8206ec1bd015a002c06b81a301ba06f4056800b0aea035c5e0858f002e16c440e912902b206b45a04159837a035c0d18589036613bc2508aa481bb14b42988bbd01162ee2056c34d037a035c0d18183015a14b429880c702b20bdc06e415981ae068c0638017017216240c1819f025a043418b80dd83922fda056c0ad0726035c0d1830100dd03661d29148815b06f406b80d917be035c0d180c7015a15d406b81b311ae2b1206cc0d70346162400b80c7036613bc9a88b6105ca0bdc5fd40ad898a05245fd40858a8a0f8a00bc0170372036406b81a3010a005c056818503920d6405683870be628ba042c0170372021400b80ad0a2a036400b85a701ae068c04283bb015a06840789515059e1a14343863d049a1a6c439871f0ffa0d3426185610a5a0ff45294085802e06e400b80ad01b202141a680d70346005c0c2866c810b02b406b8387010903660d98016810b17cc52d401781ae026c00b808501b22a842c780dd13e615dc9b58787103a16c4294861902b1037600b808501b206f41a68a96810b005c06e809b010a15d412786750a05093e00b824f010a026c1af857507de1456a1a87b10f090fbe33a89fe849f021400b80dd037a093c1f78aa48a070d7c555424f810a0e4c04d87d70a0619a4296806e810b026c00b80dd01ae2abc1af8ad7070e280c0de834d1589005e00b80850aea0ef406c809b0a2a0d7c127451581360d7c1de80d919c228d40de8359869a2e4a042c01701ae026c042851506be2ea2042c0d701b206f41a68b96802f037404280170aea08141dc859101360d7c1278359103a198c2d8424f8aea08141cc859126d604943c2878f25020ea443381410a5214c42e4824f17c5005e04280dd0aea08142c8809b0ada19ac5208941002e131451e466b8136060c0de80c70fae07240a486690cd62ef22b6c575040a026c1c9850306be1a2c15c80250de22892281c3930136060c0de80c70fae07240a4866900de0d342988bf687bb0d7c5e9408581ba0f742ba808503160ee404d80d70cf22f4c2b685030a622f2233cc09b073215d42c880d726d604943c2878f0752449443385290a62069c2e480d5007a0c7460743dd8aea0ee406e80850136035c1ee867386be29b21eec09b01ae060c0de87d70cd20f741a6866d839230121eec57501ae0f745e0466b978a131441c408b818e022a28ac0d901ae0e1c51c44b9824a0ea2250d439175911de38d85a50a29035e250847701ad1136195844c817b0f3c2c480c7074a067c69a81e304d6452409692f9058602f499044778136106e06381cf8b4a073c25c408ba38211dc04543018cd21f5a045d4110a6e0fe4180808b08360432277c19f025a))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac1cf863f03660f8c66c836b0d224fec03e83430a521c6400b80ad815a15920a6c1b901ae13141e6826b073e03bc3b5821907fa33640a6855b016a149c0a9c34f0a51035e3388397014e054c16e80d70afa44e4434952510c604741ae83b10f720a1c0eb82fd257a148206bc1530366029c07783dd07621af4a9287d10a8e403c89085a701ad054e0d981b907c606e464c91390aca216c89080a703720b942c285b702a6186a2dbccf106be1722053c1b30372029a0e6c34d0a61029e7118509263e1a4c05383e30aca073461740a7868e1b142db80a70cd51c461af85648e030d7c34946fb87321b6c01b43e18d164cec95491c507c221b201bc597006d1bd61d082eb0d960c3a36fc5f9085e3a522fcc5d302aa11142168e8a82ab112422381548b270e342c945d38ba652ec2258435217914ee29d87e50dbe17e2379c11902b91b6e2cb91328da7050c52b46c98d920d441a48bd88d932c4c1a38b088b272284286453b8fca14ec21e84251d1514ee74184312121144608e886889eb1c6c0e894b70471132636482df05b6131218dc31b098a0b5c33a446787c614a4a1884c486d315141a684c486370b4c16e83008343095c288412b85aa0b4c25040b38376061401e81a1040a02cc0e981b90ac204ac1a38626825713d41a68224816704ac0d082050636189c1b4834d044a0d44059835886d3093c1d881b305f20ea218dc1b9063506860dc81a10c4e0c6e1a38560834306840d983a9025607662be83ad18da54943e9846703a5068611281b902ff0d342b0412b83721582094c1f11081049e0df8a30806f05fc337803681eb146c0d0815f075e1d141a38b530b2a050c0df83890636150c7d340db81b60e240d980db071203d40df850281eb036c1c4838d0b2e154407a850d024e06fc33a83330941049e0df86110296145207ac38d0b2e15441d887d1224a44840d2932302761b5c07a8ee9037e04a207ac1bf0ce9036e09381d90afa0e341d8812b0b26154407a85031502036c53882df27ba187c3e984e70db9036e281859305ce15f43ee8d0503de2a2409d86d70a5e4c8c436886f0ec2150c2bf84c901b503d61c683b101ea0da41ea40f585ce1f4407a87d282570b9c546892d0b2e113459c83c706663adc0958ae483b31d240ec8347150a0da60a1950325521e4c350954c824f049c0c541d98afa0ec49ee91150c3e1f4c09486db0cde139c5a8418b8376072a093c57d0762062c09381bb01de18442c9873503b21a1c250951505be1a4c30f41278e5a06ec093418b83160e341d8886d10ea264c3b3836918da0f5416f853b037603bc62b86d28a7706ec33a43ef877a54a21c4c38913e206ec1f741c98a7607221c4c3ef0712070c50f438987120d345148a1b0b2e0e342a8834714322874199835114090e261f7859d0e8a4cc41c446f18c260c3a054d139185e21a442d80a9023e000a2f2c5db0bc91b863708f3702e63952370c16d02d2390a171c2e302f205dc71a44898ce2122236ec66f0ce22a2a0d1c1bd03461644334857d009a1c5c2ba454d8e2a200c329854c8da70de44eb84a08d930ff416e84a08d8b192c1a3856485130a241318e6d06b116de26281cb868e145207dc3a10706104407d80c10265069e3378868821f0e4418b900f0b6d00de1cc87f110d230bc42d8037224a072c0d2810f034d1aae355869d0d4e1abc88145e38b221fc42c7456b8cde0c62099c367272902f609980bc80030c7c35b856b0dba000442987b30bc5002e00591b4876f002c1db44038016100a0e6c00b03991afe00591548d6b002c39f46b180161e3234dc00b295d1a56005949a8d27002c86a468d80164b3a342c00b1edd1a060058bee8cf3002c497467580162cea339c00b153d131e00584c68a67002c299466d80162e32335c00b149d198e0058bb48c97002c5f5462780162f9230dc00b17b918660058bf28c23002c5b845f3801630322eac00b14d5173e0058c128b93002c60145b1801630622d4c00b159516460058a008b1f002c568457780162ae22bac00b155915b60058ac28acb002c5ff456180162fe22abc00b12f115160058b488a63002c5e6452d80162f42294c00b177d14860058bd48a2b002c5aa450380162a3a277c00b16d913160058b5e8987002c48444bf80162ca225cc00b160112a60058af28943002c573448b801629fa22fc00b16190ff60058b1687df002c51343e3801629621eec00b14dd0ea60058a608723002c53343878016290a1c0c00b16590de60058a1486db002c592435980162c7a18cc00b17450c5e0058a36861b002c5d3430180162e52172c00b180d0b3e0058ad8856f002c60b42b380162eaa152c00b16e9093e0058c10849b002c4e4423180163022112c00b178d08160058b9c83a7002c5b3417d877a165c290886d0f2634ac0d286d702f907262cb82b2836b0a74207860b04bd06b6135948d2291064e00c847b08390586305840e82b31c7438f802a82af0804810414f86ca21620a2c075084104fe39b82a2827b184412c865682571f44286412980162d5436d8b70824f002c5b88b3b26922dd2090c00b15aa2b649a48a9e81bb002c5e88aad02962ed206cc1810c4d035e99492b681a303246b740ad814a089204dc5cf0baa026c118843d214d026e22494e68117166c2b7406f8ce219bc5ad401784d6) (q (ReplayFast.packedGroup 6 0x4de2be83ee81cf15d41a7848a810706e40de807f041e039c04185910aea50c4281408383aa083c1e081bd00ae01fc9a283dd0a420494a1a87850f121b8c37686ef0fba44943c185b1049e366c0a1852f01aa05ec161808328c209f2073c05707820e7413583f722a2041431d915b104a105c20740dfa0f61a7c83e405780ae06f403f81b90386037c2ba838701ce49e42a240e78ce204dc3d4852081bf070c0dc805701be49e407341378a56347a073d4350f0a1e3c43391390a0651141b182a481bf070c02b851f037a0d3c1bc405780ae01fc0e186b4810b140c95482a480af039c04283d900ad022e2c08473011502161e3930280af070c07381bd00fe021400980df00ae043c09b820f069e046a09bc3c701ce317a08dc4a106f232641b640e78576045a02bc0850026030c0488057078e0b0c375810b008a177c02481e10b99015e04280130186037c0e181bd00fe041c16080e709da096c3348c7f241607d402b851106f1039e0fb8d4f04c631fc25140df878e09ac17080b50dd6452414c8825090e14fa042c3c7037a01fc06f837705de0bb409c802701fe02e4161855b18ae039c04280b510f902160e1811b021202548c5847d0109046e2ee86930dc1039e0e187091e92078414d882101cd043e2a28387193214c2073c2470dc2128433b836c81bf07740e181b90d0e0f1c0de807f066a0cdc10782c1057604ec34183830dd61c6c003818f01ce0904361870901be04241238379024a053a073c5752552148206fc6c303c2081c1c494270a8901fe1e3804d07360b9c0de85ef0386039c08e807f0ef207bc10c811b0576043c36192d10e12053c12381090122479c37586d501bd046e03f8779043604dc4b4407f80fe0cc408d807f01ce17bc1cd804d05761bf4087c20f04320b9c1878f3f0acd01fe07381c3037217bc173839b078e4ebc088810f0dde1bf49078d5f1b060c3c03f82c30cca1c1438181b70c3a0532087c2e70372039c09b863b0df24c9490740e783720e6c02683c702ae039c31d8643058e041c31a817e81cf0e6c173815706221ae49f48895078e0ab413e810f01ce513a0bfc2e70df2190c9d782630ba1055e1cd8fbf112a1de44b482190436120419382bb026f0b9c992839b021e0b9c99281b9078e167c90781371001053e8ae8378829b11b4144411b85ce4c941cd83c70b3e249410d810f051a0d82087c2e7078e22547df831127d2120436682ac81f703bc42340f1905a05dc0b88f3081df1dd4029912a81cb15fc77540e39ca605ac72040018c5e0002060c0c102e205e472340c19ee205b472f40af868e0d3433140ad82fe0892053c3470c31021e338854f0e51005e0dc8087002e06cc1f140178b4e03c404381b9014e13143388397002e0c0489c88630f724cb42b980a50aca179c95b4087818215f405783ad015a021c0dc8017014e0c6c30f95250d26036c2a482a48183029c06081b30711030606080af075a54940d98549201d0306057838d0182151c0d9855107b9030639580af802e02bc0d98316815f005c05386750afa549400b80a70cea44e443187b90ce20e340dc831b06ba0ec414582b3014a02bc0e78318815b021c00b81b3015a030418b82f9100a1a12060c0ad075a0be40d9801706be043a056c0a703660e242be80170cea0eb40dc831b0e02187a043c0ad0372005c05381b308ce19c404380c0815b06e41b480a7814e18040d981b9002e035c2b2852907c619bc39740a781c6168c0d981b9015a180400b80a70602159417283e3077619bc3f8868b10b6448439886d706d621a46178539023a029492480b70235029e0d98601002e029c00b8601036603941d680e30c0206cc80780172332043c30f87d30cd21e1c2dc94e5014a03c40a7865081c706cc0568601002e06e4071838d01ca029c1d68353056e07ac2e740a7862e15ac05340e585ae15ac07240e38602159417285c906ae0f8a05bc3a10b7207c40fd8298815b06cc300900f015a005c05b868501c619a430f80e585ae029c18b40e3802e180405680d7016e038c0dc868d0ab2496a05bc0ad07a21c6c3008017016e06cc06b85b9047209b410440d78182029c33781cc81830d341c340b78c0202b400b86690366029c18b83ad021d02b630080170372159433780ad016e0304153840f0366184c1f18869023a049427a852881830f440c2861b01c603042e382910c2e103c75784db0dce035c0f882e9228603941fe894d26ee39b206bc3430a51030607180c101ae136c12e40d78182038c42e83d1036a103c078836b0b163cbc049808d0c2a184c013865102320444a7d88608183038c30d856506020ff41db82011d7a030420781610c2a405c24181e88183136c45d40b7815a06e400b80b701820a5c2d980e301ae136c45d825d07f9035e14b86010372005c18081610212097c12483fc815b06e406b80c507c6180405640d7853a06e430085650cde005c0d983e3060221a40928529189e07441fe83b70c36038c0ab40a78afa0e343948869010e219c08e876718da0d1c1a8866d195612a2043c57d071a1ca44348867024a1d9c63682f4802f005c04380ef069a029c1a3835105b2198a053ccd9079a09ac1cf807d06d6061425983a101f60fec0134087802e035c0dc80a703160a94a5080db06d1005e0dc814d0c36035c2628087079a) (ReplayFast.packedGroup 6 0x42c0cd8055004207020cdc0550c3a001c183819503fa04e414981128177001c30e80551aae028432280670216066c003861d00aa1d746ab813f01be0afc15d84530c8a019c04081c1060e07f41498113017604e20cdc00700aa1d746ab802f041e037c255819b0352125c28984848353001c02a8d570c3a028432280670215066e003861d00aa1d746ab802f0142083c06f82bf0576191403380810043001c06b810b22f6056c1c180210526066a04fc02702b6027c90981c081bf1aac34e81dd01bd039e28985171055028600380551aae039c0ec800700aa355c09f84530c3a191403381c1000e01546ab80e703a6355c04080271b060284265928881cf03cc003861d00aa355c3228067027e114c272857f09c6161c2aa81c1081601546ab86450c3a06a419481df240a071436089350056039c0fe41df857a0cb420541dd8d3a1a8c354908083b3135c7f941c183820b8a0e9c1191fe507360468089004d065e42a817929ad05d60cb817929a905bea71816f02d605d4727416f9eb23ccc0b78e3c8137026c2388014838305a40b8816d1c7d06ee319873c832f3a3c0b88e4e8323005c0e2417f82be1afc7d4415782be1afc7c24155829e468c88e87ef0f41049e0cb86b4820317bc35a40f588a203d475882811da903d613f82831fd9036e23781550029035e0dd801681a3055c29440b388d614ec00a40578a6a1c2a00ac057002a1584059856317f502ce05980d101b6015c00a8abd077a158437d84bd17e9015e0e180d7016616a402b817f076a034406d8747049e1bec989814b04621e4c32485f281af02cc2d4805702fe0ed40a0824d01a2036c07a824f0316165c10284b50782035a07ac0b30b52015c0bf83b501a2036c2be83c5059617cca9480d79a7e089202bc0d101b615f405985a9049a015c10283b90316093c06b877b0be654a463b8c5b0449035e06880db049a02cc2d48057040a062c3a3824e81a306fc00a81bd0ac102b62659282802b005405980ad01a207045cf84c105ae0d4c1af8c0a815b02b400ac1cd002902b606b83af015a034400a80f518160b748a281de81eb03441af81c081af034406b83750029035e0568101002a035c06d82f9075603d40bf40ad81a202b45b480d1024e0d345e4412780220642056c015037e036c056931f002a049c544410199b2040434c932f0f51034600a80b303a60764093819101a207640e9838b07621b3c3e883d505be03cc16c40d183a60e2c0ec85970aa203441d880371731076606880b30762076454c82d703b907660ec80b31512034456381d3076209ac05983530cde0b7c6178a7b014a1e7c110880e81a307640e9803d016600542c0859b08e607ac54480d1019219ec1be84e70fa631b454c80f304c107ae00a84bd03a507660e983b105f1074e0ef801481af06fc00a40ad83760056056824f032202cc2d483af002a17cc63b8351224a0d643e881d503d5005626580ad049e064437b85a1111202cc2d4803d067614e409d851d060a12bc00a81d3063a0b2406d820503b2035a056c0b3015907ae6368204815b0e342d4834702fe165c1e980ad06a20b9c1ac92ad0aa208120e0c24f03d6036c0f78bc91a6205fc0e0834717f507be0f781eb01b6070412741ef869a2fea0f5c24f03d6070c5fd41eb981e07bc5b481eb159a540c1a6879313ae2f220f7c24f0ce2347c42d91252a060dd20f5c1bb049d07a62aa855c83c32c0c1a68b1882a707841a8815283c30ff41a684b883bf06fc06d41dd86a62b1a0c8c34702fd036e1d480db0386294a06dc191068e0ea40bf80b301b506460ee8a63068e05fc1c683a90b3206ec4fd85970a7a154451884cb1a961f44286819126b2283a0eec3a9039b0d1c28d817e8323007c0df8a20824f0ebc1c6812703220f52093c32b024e1f4a0c8c32b05be2b8416b8b35032221b41a3817f01b614041648b6883230cac093c57d071a1e1c89481910e76058c68f884d023a02945b186690d86160424f854329e1036e06d80f5837e27ec07a8a89024e1f4c63683511532188453d4127837e27ec894816309ce2b1a07ad13922621af428d8acc81b700f407a81cd18da007c1a6812703ba2d0c28d80db16d107760df830b147907363e891252a0606fc52f40f5875e0be41a680f50f261f4ca81850d16ca2f142bd8b1c81eb0ebc1a682f901ea2d944eb8bc481eb15f41c68787032205a41a8811d2252347c0b18181075e31bc1a682f92a061654892844d0fa20f5435092a901ea275c0e68afa81eb03d45b441cd8afa32ac5e18b7b0a860a520bfc627039a2f5c0ee857f02fe150c3df8be683bb06ec31341cd8386189a0bfcab30b2e0d341a88baf160e0e340e691a9283a1e4c89291290fa2154400f8163170e2d3c5f0826b02fd0736313838d0762077c69593390dae077409d941d0f26449489487d107aa1a8468f81cc83bf189c43688730f0e1e64a0e8169277207320eec4f30c4d07463e18406839f129407241cd837e29220dac39b1f7d06ce3a386b4831f079437a418b8afa0ae41f04185871a0e5c262417f8192450a0bdc3cf03be0b120abc3430c3505562e985f902aa1b7c744414f8386015a0a6c1590559039e1ce928a810719c42a2407f9a9e13c202bc07f0372020c07380570dae1ba4377814d0a5a4f8c290414d837a0d3c1bc8381097e))) (q (ReplayFast.packedGroup 6 0x3a7c2e08e9682832b040a08bda82cf07647af81671f450a6e6e881d91bd50a5e60e84d0852b15e42be8a5485230a4474b42939f323e740fe8e50852307f48644283aa060e34141428f8716531a141d12505050a3692f83c28517114c26f81d108410a2614490af21ca086c74d4289851242941068e84851303ac00a8e9284cf3c2c78480eb1e1900ee01d905120ca086c73b4247829e06420f9c5ef038906e6290857b070105a61d081f282cb1a4c2ee831b210d0556a1a852c813b17743499086801306440aa831701ae1644004866b02ca0e1c0a083c1013a09d41c48d3f0e8e0f74133814b2552216c2ea8687265603cc3f5839082cb00241a1866a82ab05941c3809d02a9059600481b90b22059469f874707ba00a42f54165878a0f741b781b90b220e6c04e838904d209d4004866b064a0a2204ec39d001206e42c88247013a013418b85eb29020f7204ec09d001300240a78316801306e42c883bf00120e2413a8165070e0e6c2f782e705121d1c75b83dc82cb00240aac38903720592004c1b9051616440b483910cde00b4004838707261b6c0aa83dc80130e740dc8591077e0b9c94583eb24fe0f740db868b00124aa20b4c28b02aa06e42c883dd267621cc3cc88d302d10a2e0dc8591051a0e1c1c9828b07ba1a2c95486db028605a41c8428b85160fac1c4428d85160e241ce9009077e06e42c882e71b261d1c1ee868b25521bf4004428b837216441dc869b077e0e5c169826902ca0e1c1cd82e7051244943dd8eb70f8a31dc1ee85d50dee0d6c444416585a616441dc869b02c90a2633887b510b61b94417872482d30d7c2ea408785a6021a014c0170052091c35f813b09960d7c2c7866f193221a46178503023a0494052836b0aea02dc14680270a72157a014c1690282005c12386bf10d219a433786710c961454064802906fa1dba128c7510441091e33581410b2102ae96380aa8473415c83181f51cf5089e14482b6815f02bc068414785d61b2c2d641039e4a0894788405b9d8e3b6c1128ed8807700ec10680eb1ce100ee73a8015209d003601d8e5b001a05e47e6403b80b600ec22b8fc908c63f3c3118103001a3f340a387ed101a08e20a3c103044e016a01dd2411f8e040c051805b001a3f3401d848301c3038411c410389ee1832070c80b048d016e0068fcd00b63f240fb80a2816716648c9405b814600347e682fb1a3603ac0e98fc70fb23f3a006c05b001a3f241458fcf014612bc7e0405b81660a3c7e38291001a3f2422d8e5b006a0a2c7e785fb01463bd40a3805a81670a440068fc908b6396c14582511f9d00361478fc701460a2c20480b305260034081829505163f3c14b80e11f810a5e1458fcf06121f6c8e9862305223edc0368230852b024c14842938a6e0a42147c29108c20a3c72d429185163f3c1488e5b03b2028a148c28b1f9e346c051821903f63f1c7e4804900ea025412e864500ce18543548fd0851f137c0b98f3c84931ffc124410382063ab2145c70f1fad09ae135828b055e0aa47be428b9dda0aac778426b9ef63e1c15a8eee803b0b9c1d0837d04d612cc3bf83c7003a0a62144c3dd1a720a92143c5770692122a141c7d1298d09f685f81eb213d09ee245933b070109de1af861084eb0e641cb838884c3276c33c82a507c2140a12fc5b1059e489c159424f80920742018c57f006103d62f485ab03ee03d2126c4f109964a4c42b42498846131a123c42307e1090621183f28473108c2994231884647c2113c42323a900562208014844b10fc00a421b887a005210cc43b002908362238014841314bc00a4205886a0052100c433002907f6218801483f710bc00a41f7885a00520fac42b002907be214801483d7109c00a41df884a00520eec44b00290766224801483a7111400a41a987421fe20aac74702a9066e173886a800308b4000406782b2019a0cac5ed0561014e029840709ae17da0b2c39704f5056e0c0838e81b30b4c06c413f82b210da093c1590599000e001885a822b183c2de401b803616d205ac62f07fd015e02b80b481d710e400a40b5802e02d2061c34d0ae902ee1a682f4816b110c37387cc8143045c8cd833506ce221204fc747024d02763358343070d02062e284fb09f23e2202acf810b8a13f4830402f8222056c377920e8043015430e8007010219146ab813f00ce114c05080210816042c04e802f051e08340628293016a1e9c17681c1066e533411381c50b3611e4909402f805e027400380551aae028430e864500ce042c010840b1a9e027c0de832704ea034a04fc0211a9e187402a809d0142001c6ab813f0eba355c32280670216114c23c809f032a484c2cd85a70389027e0e09205233900be00380551aae04fc050861d0c8a019c085845301021d74061849901be00bc2558496813b001c02a8d57027e028430e864500ce042c010840b08a600ac04e8d4f1e0609dc902832f0336070204ec4cd000e0a3c10682930a321e9c27481c0805f045408c81c08043028400380551aae04fc229802f0c3a19140338081041e02ec0d4809d05760afc010409d8c3a01540038d57027e028405d81a9005e083c32280670102035c0858907052e105404e80eb017d02766ab864500ce042c06b820f08a602040b280d3051a027404f90ef0b3607120d4cd570c8a019c24c810a8043) (q (ReplayFast.packedGroup 6 0x654066804b0b960034041860b0bba179463f867f08fe195c330845d268202c4813908b20de418c315806d046102c6025846508c6117400487030e8e02c4116827a8163406480b901d204a13e402080e08107012c2e5800d01621a4c125822d1a86409c384902305fe020c189810909464a7c17b860f00a502c602585cb001a065400480cd002e421c81087090e061d1c11690830162128424583810c0e1adc317831f073215f401282b90d121a3a0cac1bd019b1a340c8804b019a1f5c2c480c70c16179433f86570cbe118c24e40cd8592226c0a9404b802e012c11981c5032a080c0d78e1f1dfa226c06682c8835f0b0c0258195040613241198017035e092c250848b07fa421c182870326190b0e02581950406005c0e2860b0bba179433f80c708ea470432b4203832a012c00b81c5046603144468203076e0b0c44d92770e1e06dc24d84950ebd0b0e0ca804b0406005c0e280c5111a0e9411982bd85b20edc3238669062a0b0ca8e82bc8587005c180856d06aa0b92101c04b002e07144218232832b08cc0ca8621032a012c00b81c5018a0e941198653036e0a7c98b82030e960c5415e83010ada0b942f5868b02da3a8215ec74b0176123404041958466096c0258017038a065415e80570dd2226c19c83e926850af63a58165018e1624a8b8d4f230906561198653032a14fa119c04b000e015c1198249076e0c6c98b80ae8493005c0af82b1046b1c3c0cb42338096001c1198009046a08f430582d2847b005c003805702be1afc0bc87d70d2505e67d78e550e1e05e47d24235857a02f41c28469081d08ce02580170479012e119804b029e06f40048029046a005ca29861905de1c3c38483d90686148402682a50ce221a408e86c70622070444782c2846b06f4004801700fe08d4281839d22a20fdc0d18105035908d633880a1985e02948a9407f868a4aa2025c1bd001208d488e81010e060ce409d82fd0ef20c1c08b8233066a0f64384870f024a21a4334804b0142387a025c37b00fe126c025824880ff0dec004807f00960bea183c0170aea14842f582f485f7049417d88690d5a38f217dc12510d21ab40bc8f5880ff096c124807e846b08cc00b82fb00ae1d1c15886bf02be34fc7bf8e57046a0c1c25c834308bd0c1e3a38c810492143a17dc233037a002400b82ef0e1e0bec17e81d704c20c1a17ec25b035e09ea17dc0090052067400b89d70f260bec339941d05650bee4eb8793262e09ec00b82d50936047443486690cde0a1c157d41d28260ada0cec009002e00a415782cd0b2e17ac0ce82f484f7005c24584c305f612a2119c1bd0012005c1b7836507820f141df83d7046609ec17e83078ce60acc3368675279a4c4a17ec009002e09840eb81c704b6122c17dc18b070109ee119827b095219b498b834305e909ee1198009002e1ad4684931710da09ea177c3db07361ad2171c3f7020a1fca169c5e50f2205ea125c66f0ce20db4a9784a0848b1454169866c835f06bc122800c835f092c0d74245845a091473242d9836e0a7a0cec4b5033a0ee433642d1896a0afa160c1bd0012005c16785210a1612d2146c6e328fd078e00b85210cc64c4c2ba419f9a0a1e54a2b412d986619a412840fd86be163a068c35f04bd029e2c39177025a067a040c00705b20202003c68d0e96005c05380d1038a03243eb80fd03c6175c1bf80070ebd078e00b86bf02be0ac47d086a70d5e3ec47d5831503c609648a940d1802e0714053828d2a2e0342146c0a7068e0a32158c0170d7e0cfa146c1850562005c2bb86190a2a165c160866d05a2229414687d10b1a1afa160c2b1002e0b7418295251b22363c01486bf0ae2031c14b40a78562029c16082e30a2a192c174c5792a490b8e1a382c1814e061400b861b05821592053c0a70aca186c06881e507420b8c1cc8009018a078c627917d10810b8e00b82c185823812053c0a7068e192a053c2e3002e029c1a380af0aee079416b82c70cda078c00442e385620d4a170c84f001e104a16ccd3103210ac600b82b0814f029c1724139802e1ac2028c34d002e15d2025c113027201440258132859b14841a186188493096c1318051268508c61248230859741e482b80151cf50b263a584c901390a6e10681f701d639f20eec29b059237540ee8c36859308340e98c3e85370a6c61d42c7877a1bea162c413079213c2138c3af04e20692160c85b224a0d1c17293130ad90afe0de8008857b035c4bf81c4856b12a4336834105e906de13781b7022d0ac634a86b10ad90abe2bb83430ae90ab615680eb044a419a156d04f03a6414a01bc3bd006d08161a6854481030d342904065854621aa02ac08100a9001613e84af094a17f408484a304fa13fc002829d00ca0f9c6f885ab01ca13ba032c29d04fa13fc002806501d6369482a8ecd1fc23c5c04c827f040a08fc07284a0840b41541148257206205c41ff8f930c5e0812032c29d213e41a476e85e901463c9c04c82ad0452095c3ef90410f3a019415492b2855b41a4156823f09410ab66ed827d09fe0014072427d855a09f407581f721250ab686e90a903be43220e7c1cf24650aae15582ad219e077c87342ad843207bc85f42aba162424c0fd909e840b149405841f583ea426c73f8205211907d6155801503ea42ea155ce8703d63a3a153c0eb0436) (ReplayFast.packedGroup 6 0x5c03e800b00d6140c33a861110f631da03ec05f1c4601ac03e80170396017c33881570a12177203ed29d00bd01ae16e81cb07a60c6c26481d500bf0f4c00b80070102017c264831b05ba140c199820480bf0f4c3a5809d07a61d2c0c8805d818e1624023907f0fae4614837920b0d46422a025c6a50049011e03581bd00d6017c0d9805f00ba01f4023804b0b0a002400b852103c603741b987928097017c004806b0a62043c1638c810a41011e03e805d005200240358125286a21a43c2878f10ce19bc8928047283a1a4c64082b6808f0024092805d008e012c12a8869227219a4a9783430a2901f6004805f008e012c12a80170aea50d4092878f10d2219c33486710bc654bc281406b80ba02bc02fc05d008e18e4025865302b2095c00b805f000e01ac0e2805704920c6c10883cf047a177433f80b904e61032035c0470c72017c02582550ca6005c9bf81c5018a1d7c0998371031e04fa02fc04b037a017c0048221025a0294301405f808e012c12a801700ba0e6c055825700fa442c11a804b0ca6011c31c8255073601f418782eb00564594035811d00ba06f40148009002e21a433486710d261a84333805f010901f6035811d037a3124004406b808e012c12a806b0e120c4a02ec0470096095402e82e700fa17bc1cd84dc80fb01740258047041e005c03f81f300fa48fc18d407f80ba0b9c023804b04aa1c2488d819080fb017417380470096095412b8191074619540cd830f0e1a0b2a02ec01700ba07140258047041e017403e831b04ae01fc73d8165042a18e43298159002e05b40b98f8b1e9a175c907407f8096011c107805d00fa0c6c10a8257002e1c3c3a580570936483c0cb407d8096011c10a825500fa0e94062875f0f8e09b4086897080fb064402ec04b037a002400b805d0aea049435a87030e121c3c023825510d20f64338866f0a9a140c2c780cf0eed017602581bd001215f435a8747008e083c31c865302b2017415982f5058e0ef4a94831910fe0c3202ec0090096011c10782550452005c02e925710da1e4c99d825f037204941af88690cde0ada02ec017001209840e3818b054a0364290404b808e18e4025805d029e088c8f481bd00fa006c35a863923d254e4036407d8bde1c0c4b4405d8096011c31c8017041642147ed91610fc60f04007807d00ba3bf40de808300fe34fc38787030e8e148c35f8249018205e435082810109020e30583f50cfd01fe02386390fc601f4105804b00361ad4036c70f0381017602386390fc6003c7ed908500960e74026920310fa512c06481608097054c023863900ba4214a9c822319aa47a4173892b0e96012c0c883df018a1c8202ec04700aa132402e87090e96015c036820b049101b61738191074616b202ec0550992011c31c81911b1e0e8c346814705ce0f1ca69814c80ab004498f80068097011c31c83b70cae183c11c4047810601fc0de80550096041c1fb839d010604240368047053a0a641b883db0e8e1c3c3848315035202c415a802904d5011e0de800900aa012c08383f701060424446837d00da0174023808d06ee0dc41378d3f0e8e1c0c781827b027e19340148633247a09ac1a4866c811b012c2fe8055020e0fdc1ce8109053e02fc1ed83c5011902fe02a804b02120e7414f85fd020e0fdc3a3808d862a12da041c04b02120154041839d20120efc38181172336017414c4083810601540258109111a041c0368017038a0e942c182bc8107012c00b808280ff1a34036c017009601b402a8c8104b204240e283a508ee1f1a036c04b04b2194c02a806d000e0e740de800902120b8c110819c80db005c0db875f038a0e7410e405580aa01fc080804b00da01fc02a808d0caa02fc942819f067213fc18d870720c641e40fb906e817f012c036807f00aa023405f81510dde033407f94b2819b0d7c0b240bf80fe015402580171abe196c1768119017e0d941e3816512e2064205fc04b00da01fc02a8653066a0a3437f8707017e041c0d040bfa5260592041c6e90796015c041833880ff0154036864f0ca601fc003805705620c6c1e7817b20d602ba03fc0550096172c0de86b500fe1b0c885407f80121ad48ae811d00d5015603f81bd009601b4381807f019a1c3c3278653002e1d2c02b84ff02be015418d817b079e02fc07040558642015434040e18e063d0205fc017009601b4381807f019a1d2c02b815f03061c3c044864f0ca60d9c1bb80e1017e03c47b580ae81e33a9417940e186ee0d9c0ac811305e203c40bd831a819b005c19c81bd0e960f2c02b8083866a0bb432d407f8e0601b4327804b0ca601fc08b8191077e0cd414682ed005607340838109111501fe02585cb0e061c3c38480b10012033403f802901c2020c0958869023a049418985448257012c381870f0e1202c400480cd0052005c35080850e8e0712070cf771ecd01fe00480170aee1454122832b0c3600a43a3807f0c31033619085150ce2144407840b1802e01c40af9179049901b60ca8009019a012c00b806d025602c4387874701c208fc250848b09520e041cc857d05020d1401240e18096172c9c3812b0012012c2e5801701c2182c63f867f0cc24d04051867305661a9c61640e1801240040bb88688163172c05880a30d5a1a9c8098c7f202902c611f84a1010709fc1408c2e80db)))) (q (q (ReplayFast.packedGroup 6 0x86131802104c902b603880ac81e303c40fb80eb209903c682c81eb209d03be156907081cb416c83281df20a10386070909b211e07ec85340e181c242ec0f790da81c3077c10c90c681bb028c0ef8fe8800f0a2c00340d9839e001a068c2a7000d033e1278006806300c400340cd9e8a001a059c0b3000d031e0f48006818b03bc00340c383a2001a060c0fb000d02fe07280068117022c00340bd8a0a001a05dc1c9000d02e62f08006816305f400340af8f7e001a055c34b000d02a642f8006814f1384003405980b2001a050c51b000d027e0cc8006813b4864003408d8f5a001a044c775000d021e6bd8006810b322c00340839ae6001a040c599000d01fe2a0800680fb166c00340718afe001a035c59d000d01963a2800680bf170c003405d8b7e001a02ac5bb000d01462c08006809b070c003404b8c5208c2023c1bf000d00a63378abe803f17040034017a21a001a005c543000d002600385c101b5001e00381bd0012011c003801f0016005c0148575034650942f14029800e011c0a78029003e002ca2182cc808f011c0148017009a19cc159804b001200dc1af8318809b01341af8046809b001c15f804d0052007c005827900a2155c1f0852080a301340148125286a21a43c2866f22420192026c017003e15d42c783931c0a21943b2804b286a0022025c1bd000f00a4003800b0322210c014804b05ca005c2b6801f0a520e4c2cb8047060244cc388404b8052011c00f8017027202041c6804b01760b5c2a883530b2e03f2025c01f002e030c0148081000e007c005935902a5011e014801f0016012c285804d07a6001c0408191071a011a026c04b0052002c02680510b920b940a181910bd6210c1804051809a012c0148017029e01740288785224a448412f8c7726760c32028c04d037a00240a7804b003e01440a1815480a300a400f9435060d0136014804b0a16002c00b80070d7e1a540d2879910e60134028933b2552052c343927906190146014801f0581013602580290d2a005c35f80070a16007c1688662809700a400f80170aea0d0c2bb804b0ada053c0de812128da0022025c017003e030a023c8430aa202ea014c00b00520fac00f8017008e01442b64047801600a41f5819100ae011c1c9804b009a172491387932252381423b8564809b0d34023404b801600a41f58191018a0e941e5801f009a012c05d404d801600a41f58191018a0e941e583010097029c05e81ac808f015c005802907d6007c294852d05060b5c0a981d5017500a60058c81015e007e005951d0322012c00f800b008e00a42f782e7077e494449287050dfa364c7dd8cd501b500a60de800903b6007c014804d00aa017c68f914f00e10136004804d003e005c3c98799225221cc3f885e30632019699d82b680bf076c00f81bd0012002c014805504a209ec025821f00ca5074159840300bd0156026800b002e19a433782af0b1d012e0ed801f0016011c09d806b037a002413d89d710da1e4c038804b2666176402a404b809a012c00583a105ce20040b49421025101c600b8121283a097a02ac00b00aa07c400f827b008e005c0af93331cda041c1d9923c80d7012c00583a1008e07946ec92c70399019600b828680bf0b547bd4055809a002c1d0829d02661bc4420404d809a545c0c8404d83b601340de8009003e01741af805480bb0ee41de82b280ab142c00f800b13ae21b43c98c770b623314186404d837a002400f800b002e027c4eb886d06be0482025c36b0015007e005804d00aa002e023800b0cd21a4c06f8687003e1f5c1238509002e00a433880848017002c02e801f01e6017c2f28791009601940de8589000e30741e380f880cb007c0798017038a0f041fa8d290cfd012e00580c7003e0424025405f8016007c3eb804701be012c08485e680970284004400b80ba007c00581bd0012028402f805d002e007c00583c10096011c2ee80df0d0e06f40a78029010a0e6c34b81092596081c032811b26c20b6c11d902080cb011c06f8697005a03dc04980890822106415d806504ba0aac0f68421225a14fa02fc05d002e007c005804b008e177406f8687037a053c014808520f605fc7d482db225a046c0fc8df30da201c48bc404b80ba002c0de80090e5e043a005c5dd0016011c00b856d0aca1d2c17281850af2421c025910680bb007c02386990a12177406f401f80ba002c02f831b0602007c035841b032101ae00580170ada015c2d282690772060433881850bba15940ab8e0507961ba4202885b0d0e1eec227401f86361d2c00f405f80ba005c02f86730ce201ac15982bf072e19c40c080a880d70f143a381bd1a7e002439782f480bf027c02e81bd00120e5400b805f059e19c42be89db010e21a40eb8577023a04940da857480bf01740de8009002e44e42be885b10ca0ae4892876501a2089a02ec00b098a06f433a80170a060ee433c800904ea15f41f082a500ba1a4c394885b224a31dc02b861080bb005c281847300ba1e4c63b827680bb123c004401f832201740b2400b802e01f4005806b00be015c03f82f9003e002435f83050105007e1e9805f0322015c03f801700fa002c035801f010719cc1348671002e549c35987d3014a0a147528574803f19c402b801f060a1f443e9813b02861edc894892b061a47640ad852c80ff) (q (ReplayFast.packedGroup 6 0x3e0028e771d1e12bc3538e98800b001403d80d7001e076400a80190be205746f68071099e007a00cc10500f6024400084a70032183c18180be8033129c082807b012237b405f4015801e0414002807b0122000400a80710996152a00ac07b0be210840b385db00fa014a007c105000a01ec04884af0002374c83290df0d42003c256816e801f43746e9810500f60244000800f014e039c004400f80e201ec06b86f3003d001606b800503fa005481e807902ea05cc0078f58802b041400281fd002a1154051800101b6183c06b81ff0b5e438c00c8077003605cc7ac401b813e483a00cc29302de00cc274860721c10056000810505463ae400281fd00020a8c6e88dd3092202cc00a882b2426133c087401580aa4392002d0bb000a0a44082905b0002036c307800d0d4e432a007d20f005e027a006c6330cba0034015806b00ca0214773400da2a60c52002d05b0d5a42ea000c00d00020014084810704ce3c8c0c686ad1e5a00247954005801a00040028f131e46086c7194005800a040401d800d00f63294082818d001e0a2400486ad0031003e08085f11ba605d4289828900ba3fca006c00d008a0014095800d000204040838f1b03d63c42006c005000203ac106800d020238c404485f0801b07dc07580050002041c0958f0e800b000404d8005001a03ac0e981071e290036002809b0002041c081400581360004482809b0002041c79482191e250006020800101a2000400d804101de001402e9185001203fa002c109001d00060078041002a00e409e805b09fe13dc00287090e06018c83b907500020032031c005001e016c023803909fe013402b813d0036010406b8109031a00241f385ab053a2a2c5b7838916b61a9c356857d05410016007801b00820354046808302c247bc002405b801e00e409e8041002a039402d8fdd211e08ac3188fd9121d016e072800f007204f400d8041002a077c06e822b0232245a01cc0d50375006e06a8039037600e402090652136003c00a813d0146016c00d90ba80b700e4095800e807300540209065001e07fc06a90db046e042408b401b8ad22122007c0d50072026c044809b020218dc023810b0842006c038800f1f720324a98804398fe021a01cc03901350106020804501d6083404d8101008605c47254045813604040ba80438c6e0224a7d4041808a00e4022804102ee010a022c041002a011402d80e1055a01d404a822900c614940888027012e026411280b521d5026602280e100ea04440138097012a08a400a909d0c4a0ffa031c04100c605c47c740638082016c11281711f3d016e095817100b63e3c0f58f9680b7035c6af80a70e06027a020c0eb03ee0104022805b025605c47c680d7008e357c34180711029016e020804503a603ac00a80e11b42367c03a80950452042476580991b6e0364859404183a603ac078803989e2033438480c6802b00e4020801500b603ac0e981f7205e04ac814405b802a40ac11281eb207e04ac81a401580b640ac00a8e6880b703ac1068e668083010403181d301d6016c078863904ae510432b40f182ee3d4a02dc073008a03c40708da11b3e05c4428807d1f22011c02d4063808201cc07e80e110a201f40238177008601140b88d57008a038403182251bae016c7cf4063808a36647c7805b8a261a0c038811a80873d3c1128f5a8083026c09081008073010c07c903d10a2044c428808904a621446e88dd300823e74289808b0212028c83290db0486426c304805b08aa00e41f3800901a10106051906521b6090c84d86090082071c03181090ad2016c8e680990f3a1e942fa927325cd03e602180f90432086c094812d208a03bc1298fff047e04640848ee0825b010c07c821b025204ae04484fe8233182413f81188253026c73581218112214207cc04301f240b2089c089013503e6428905101121abc853404381c204040728113024240b4693863904ae03c47ee865711fe0134021888d094609f41f380f501f22d6c16f81aa8243044c08080e103be03f481b41138202038481e80fd8c72095c0788657008a510207cced91d92077c76840f180e612ea077c0ef04324142069c07d00e2017a068d0f9215e08648724019a152034486e400f808e01c4044884f09fe17c403e8019001e042c02f80d300121c2427582c509b21b642ac8f048113029c3848088815b3e540ef8fa0803f01ec6528ff2800f1d3c0034009803e00243058055222219f200fc0ad0a0e01d408980fd0cd200b402a805d003e00f426580f92706046c02386fd28e502b608980f1003e0774056411381fa03c402a805d003e044c0ee809b09aa4a0a089c0750225046e2b79383019a11ec09740fd81e2007c07e85db0c2a026c03a8089084104662418038822f016c86d90651e4612c481e40fd81e2007c07e809b24860304007811390ba1082087cd8302dd03f603a810710ba108433e840f106103c602a860b0e1219f40b0865f01e2022419e40f18c16490c060800f109d002600f80e10a0e0022070c0fd01c1039607880e4821b041c054410183ea0a6c0fa81011d02077c744410183ea07f410d908e81ff1abc35690f681fb03fc0e980fc81ff03fc0fb80eb212103fe84e81eb217903f60708201044a423207dc0510312451a056c081015903e626580cc81ef005c1d3864100cd) (ReplayFast.packedGroup 5 0x11647cd80331f6218cc03e925d08e6022c30591110056049c35d8fb51f6618b43028da324c20902019c061000e11fc0254031800e004c232808280270164009400d9f4e0164075400781a601640038e5703b2086c0fe8fab1f2a3e6c05382e0800f016400680071f2a00c4009400d9f3600340fd88571f5500c67c586ad0d4e3ebc0b08fb08043002c00080930caa0082017c2c71781008604d802101b500b636989f8804b04d40a040238046015c023834d14aa02c46004023808e007c1a68a5517fa04dc600401f80d6019405e401b93de29f464c8a70803301bc13a8323052a009200bc9f9005230ba00ad25d031a02e4082804280273e8410c8faa801b02b47cd400980ea032c919400780ea0124003400589a6022a000c009000a041c00080870eaa02a2000c07d00e2017c0328001000a01240838009080e176c0a291c70062047402382a30212141c14e80f5071212dc343800d0ea621a2006c001054600140848507053a035c006820900261b742a98488802741cc07f90dc801f01340378868801b0024002800110ae13fc0864009800a0004004835f10ad0026000800500120d7c06740098012020400080050092132c0f380d7012a00f400682a304b9003604081e70262012420080fb01ee20048bc400989960004002804900e60254004820f01ae00348bc8213026253f40338615007a036406f400d8002001403980090262033c0288109007a0a5a004c001000a01cc09880810012033c01e84cb0e6e08ba004c005000201240398095026202042658757045e085c033803d0326200437783a6800b0004002810b009e0034004807d007a0c74061841f080e107425287e70826037a006c0db0152104a004c001000a042c0278009080e176ca7d81c1000a042c0048001009e104c0ee807d007a1f9c90984a501bd00264288001000a042c038807d00be00f406b808701921004004863d011e00343848f050e06096c6a781c102ea3c0c029802b0cb2003c10681711841003e0168d771bee37ec6518d5319fa17fc1548068801b0004002810b092601f401e87e703ba484c0b7802301fe074c10680e28013061c2678496800b0014253807d020a01ec04884af00e2017c01e856f017e133c2f880e90012037a002c005020a035c00080db0c1e03b40068091080e003c0628071013e224c31a803e801f036c3078407022a004c1f4810f041a07dc71d816b1c99001600a8001001e036c30780051876041406b800d080e03040098071013e005c44993db0df200fa00ac001001e036c30780d7002a101c08a83e900e201b404e4015801e0414006c00101b6183c055800d1d71))) (q (ReplayFast.packedGroup 4 0x1f4c636801b0022009a014c017075e0be41a8800901622ba2013c017001a2c2401b8b0e803b00341a88017009a078416383e48037005c0068af5058e2bc2004c017001a013400f83510042006c00495030f2644943c391290fa20a3c16b873b02c602941f286c915c60074578401b8716005c0068b2b1646165c2a88036802f003402380d7002e006c4fe8027071a3814433876706a20d1c63689ef13ee18844f94027808e006c1c480d7001a27f4000807f002e01c40578a0307620ba200dc0d7002e0034023802706a2008400d401587be02dc00a402781ae005c006802700420d4453e402781ae00043f881a710ce04943b38351068e31b4013802915461f7453a402981ae00840088a76804f035c0108a72802f035c000807f009a011c4fc800d005221a40928aa5002e029408e8abf19322a1c05b807106d60f7c00ac027099e3302009c3bd01750036000800d02120522006c00107f201fc00a809a801316540a18270800f0164000c00b000100167d08007001a3e546898d15005600247cd81f7000a3e9a004c009005600347ca8d131a2a1f6472b820d0025002601580511a2634547d581d903f6074c72b8f9b1f4e00243518fb0805701fc041400d801a03ac009c00b1f4d0036003805108fe004c1f68d131a2a00c472b8035001a) (q (ReplayFast.packedGroup 3 0x295c01688d302964aa42f58793148e1a1c5179129078e03cc8bb932b071100160018017001a011c0028057000e29a42c98021142d001e0088005802e000c0068047000a29942c98021142500160018017001a011ca81879306a244a401081631421000e004801703020034026804707320014003800f00de0064191811f0246347c617868b0005001602680d700ae0284032802502be0012003c36b001201340058017001a0004003805d002619bc0d38c2f023a04940528015005d004e00b800d009a30044d38023177602c40c583a117fa2e440d888d28023005c0098000801300841a383510012015c00e802913ae) (ReplayFast.packedGroup 0 0x60034023804d000a295400b80d70002007c52d83bd0176)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39260 : (runProg 6 (evenMask 217) (s39260,get4 s39260 0) p39260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h56 h62 h64 h72 h76 h80 h88 h103 h104 h106 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,Z7547,(R u1 Z3 1)⟩,⟨Z941,Z5068,Z941,Z941⟩,⟨(R u106 Z1755 106),Z5724,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2528 49),Z6654,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z130 65),Z4130,(R Z7678 u88 88),(R u65 Z130 65)⟩,⟨Z1108,Z5208,Z1108,Z1108⟩,⟨Z1936,Z6088,Z1936,Z1936⟩,⟨(R Z2783 u120 120),Z6841,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z346 103),Z4277,(R Z7831 u64 64),(R u103 Z346 103)⟩,⟨(R u28 Z1323 28),Z5347,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2209,Z6270,Z2209,Z2209⟩,⟨(R u124 Z3081 124),Z7091,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4465,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),Z5516,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),(R Z6476 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3412,(R Z7334 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,(R Z7573 u88 88),(R u65 Z28 65)⟩,⟨Z984,Z5092,Z984,Z984⟩,⟨Z1815,Z5966,Z1815,Z1815⟩,⟨(R u49 Z2577 49),(R Z6688 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4156,(R Z7745 u104 104),(R u65 Z233 65)⟩,⟨Z1146,Z5234,Z1146,Z1146⟩,⟨Z1975,(R Z6140 u104 104),Z1975,Z1975⟩,⟨(R u56 Z2844 56),(R Z6880 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z465,Z4330,Z465,Z465⟩,⟨(R u28 Z1370 28),Z5381,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2238,Z6364,Z2238,Z2238⟩,⟨(R u62 Z3176 62),(R Z7144 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z724,Z4510,Z724,Z724⟩,⟨(R u93 Z1531 93),Z5553,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z6548,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3491,(R (R Z7376 u64 64) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3842,(R Z7607 u104 104),(R u1 Z45 1)⟩,⟨Z1001,Z5121,Z1001,Z1001⟩,⟨Z1833,Z6008,Z1833,Z1833⟩,⟨(R u113 Z2615 113),Z6758,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4203,(R Z7773 u104 104),(R u72 Z285 72)⟩,⟨Z1193,Z5262,Z1193,Z1193⟩,⟨(R u56 Z2042 56),(R Z6186 u88 88),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2942,(R (R Z6974 u88 88) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z518 12),Z4372,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u28 Z1415 28),Z5432,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u106 Z2279 106),(R Z6400 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3261,(R Z7207 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u80 Z819 80),Z4556,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1581 93),Z5607,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2480 80),Z6584,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3581,Z7495,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R Z7658 u88 88),(R u1 Z92 1)⟩,⟨(R Z1039 u92 92),Z5152,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1859,Z6052,Z1859,Z1859⟩,⟨(R u113 Z2714 113),Z6800,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4236,(R Z7800 u104 104),(R (R Z324 u8 8) u39 39)⟩,⟨(R Z1222 u8 8),Z5317,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u106 Z2178 106),Z6224,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u124 Z3028 124),Z7016,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4420,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1477 29),Z5463,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z6436,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,(R Z7277 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z907,Z4620,Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5663,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6618 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3637,Z7526,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3722,Z7553,(R u1 Z14 1)⟩,⟨Z959,Z5075,Z959,Z959⟩,⟨Z1765,Z5756,Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z6662,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z173 72),Z4139,(R Z7682 u88 88),(R u72 Z173 72)⟩,⟨Z1118,Z5212,Z1118,Z1118⟩,⟨Z1945,Z6108,Z1945,Z1945⟩,⟨(R u56 Z2789 56),Z6849,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4293,Z7844,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1352,Z5354,Z1352,Z1352⟩,⟨Z2220,Z6278,Z2220,Z2220⟩,⟨(R u124 Z3089 124),(R Z7108 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4470,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z5523,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),(R Z6484 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3454,(R Z7341 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,Z7588,(R u65 Z32 65)⟩,⟨Z989,Z5101,Z989,Z989⟩,⟨Z1821,Z5980,Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6704,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z264,Z4170,Z7749,Z264⟩,⟨Z1154,Z5238,Z1154,Z1154⟩,⟨(R u103 Z2019 103),Z6150,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 Z2852 56),Z6918,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z484 u42 42),Z4335,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1400,Z5403,Z1400,Z1400⟩,⟨Z2242,(R Z6372 u104 104),Z2242,Z2242⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7152,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4518,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1553,Z5576,Z1553,Z1553⟩,⟨(R u109 Z2424 109),Z6556,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3498,Z7383,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,Z7625,(R u65 Z65 65)⟩,⟨Z1005,Z5128,Z1005,Z1005⟩,⟨Z1837,Z6016,Z1837,Z1837⟩,⟨(R u56 Z2647 56),(R Z6767 u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u72 Z289 72),Z4208,Z7777,(R u72 Z289 72)⟩,⟨(R Z1198 u88 88),Z5271,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,Z6198,Z2083,Z2083⟩,⟨(R u124 (R u106 Z2975 106) 124),Z6994,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨Z528,Z4378,Z528,Z528⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5438,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u45 Z2298 45),Z6412,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3309 124),(R Z7214 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4569,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5616,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2493 49),Z6594,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3594,(R Z7503 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,(R (R Z7662 u88 88) u104 104),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),Z5164,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u104 104),Z6064,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2734,(R Z6810 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4254,(R Z7804 u104 104),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1286 93),Z5326,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2182 106),Z6240,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u124 Z3032 124),Z7039,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4428,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1486 93),Z5472,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R Z6448 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3341,(R Z7308 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z922,Z4692,Z922,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5674,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3644,Z7532,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,Z7559,(R u65 Z20 65)⟩,⟨Z968,Z5079,Z968,Z968⟩,⟨Z1789,Z5782,Z1789,Z1789⟩,⟨(R u113 Z2552 113),(R Z6672 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z183,Z4147,Z7735,Z183⟩,⟨Z1128,Z5221,Z1128,Z1128⟩,⟨Z1956,Z6120,Z1956,Z1956⟩,⟨(R u103 Z2829 103),(R Z6857 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4310,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u92 92),Z5363,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2229,Z6288,Z2229,Z2229⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7129 u104 104),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4475,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),Z5533,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),(R (R Z6492 u64 64) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3460,Z7356,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,Z7592,(R u1 Z37 1)⟩,⟨Z993,Z5105,Z993,Z993⟩,⟨Z1825,Z5992,Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z6738,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z269 u8 8),Z4187,Z7754,(R Z269 u8 8)⟩,⟨Z1160,Z5247,Z1160,Z1160⟩,⟨(R u103 Z2023 103),Z6164,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6950,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z502,Z4350,Z502,Z502⟩,⟨Z1406,Z5419,Z1406,Z1406⟩,⟨(R u12 Z2260 12),Z6378,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7176 u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z776,Z4531,Z776,Z776⟩,⟨(R u29 Z1557 29),Z5589,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6568 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3505,(R Z7394 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3855,(R Z7645 u88 88),(R u65 Z69 65)⟩,⟨(R u28 Z1009 28),Z5137,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1844,(R Z6026 u64 64),Z1844,Z1844⟩,⟨(R u124 Z2668 124),Z6772,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z293,Z4215,Z7785,Z293⟩,⟨Z1203,Z5280,Z1203,Z1203⟩,⟨(R u109 Z2121 109),Z6206,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2987 124),Z7002,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z554,Z4384,Z554,Z554⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5445,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6420 u104 104),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3319,Z7250,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4588,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1595 93),Z5638,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2498 49),(R Z6602 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3614,(R Z7507 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R Z7667 u88 88),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z5193,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u104 104),(R Z6072 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6819 u88 88),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4262,(R (R Z7811 u64 64) u104 104),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1299 93),Z5331,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2186 106),Z6254,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3038,Z7064,Z3038,Z3038⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4436,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1490 93),Z5494,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R Z6460 u88 88),Z2329,Z2329⟩,⟨Z3359,Z7313,Z3359,Z3359⟩⟩,⟨⟨Z926,Z5058,Z926,Z926⟩,⟨(R Z1734 u42 42),Z5697,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2517 113),Z6636,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3651,(R Z7539 u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7569 u88 88),(R u65 Z24 65)⟩,⟨Z979,Z5088,Z979,Z979⟩,⟨Z1799,Z5856,Z1799,Z1799⟩,⟨(R u113 Z2556 113),Z6678,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4151,(R Z7740 u64 64),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),Z5225,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1969,Z6132,Z1969,Z1969⟩,⟨(R u103 Z2833 103),Z6865,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4318,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,Z5372,Z1360,Z1360⟩,⟨Z2234,Z6352,Z2234,Z2234⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7136 u64 64),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u80 Z710 80),Z4492,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5542,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2409 109),(R Z6540 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3465,Z7363,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,Z7599,(R u1 Z41 1)⟩,⟨(R u28 Z997 28),Z5114,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1829,(R Z6000 u104 104),Z1829,Z1829⟩,⟨(R u113 Z2605 113),Z6754,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4194,(R Z7762 u64 64),(R u72 Z277 72)⟩,⟨Z1172,Z5253,Z1172,Z1172⟩,⟨(R (R u103 Z2027 103) u104 104),Z6178,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 Z2921 113),Z6957,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4367,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1410 u92 92),Z5425,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6386,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3242,(R Z7187 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4550,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1567 29),Z5598,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2468 80),Z6576,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3531,Z7491,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R (R Z7652 u88 88) u104 104),Z88⟩,⟨Z1031,Z5143,Z1031,Z1031⟩,⟨Z1852,Z6038,Z1852,Z1852⟩,⟨Z2681,Z6793,Z2681,Z2681⟩⟩,⟨⟨Z317,Z4231,(R Z7795 u64 64),Z317⟩,⟨Z1212,Z5306,Z1212,Z1212⟩,⟨(R u106 Z2172 106),Z6214,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3012,(R Z7009 u104 104),Z3012,Z3012⟩⟩,⟨⟨Z558,Z4402,Z558,Z558⟩,⟨(R u29 Z1471 29),Z5454,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2316 109),Z6428,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3326,(R Z7265 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z894,Z4603,Z894,Z894⟩,⟨(R u80 Z1648 80),Z5654,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2505 49),(R Z6610 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3620,Z7522,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4123,(R (R Z7672 u64 64) u88 88),(R u65 Z126 65)⟩,⟨Z1095,Z5197,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6080,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2770,(R Z6823 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u103 Z342 103),Z4271,(R Z7822 u64 64),(R u103 Z342 103)⟩,⟨(R u28 Z1311 28),Z5341,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2197,(R Z6262 u104 104),Z2197,Z2197⟩,⟨Z3045,Z7086,Z3045,Z3045⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4449,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1494 93),Z5510,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6468 u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3378,(R Z7319 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z932,Z5062,Z932,Z932⟩,⟨(R u106 Z1749 106),Z5712,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2524 49),Z6644,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3671,(R Z7543 u104 104),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,Z7550,(R u1 Z7 1)⟩,⟨Z944,Z5072,Z944,Z944⟩,⟨(R u106 Z1756 106),Z5738,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2529 49),Z6656,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z141,Z4134,(R Z7679 u88 88),Z141⟩,⟨Z1111,Z5209,Z1111,Z1111⟩,⟨Z1937,Z6092,Z1937,Z1937⟩,⟨(R (R Z2784 u120 120) u126 126),Z6842,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z380 72),Z4278,Z7833,(R u72 Z380 72)⟩,⟨Z1327,Z5351,Z1327,Z1327⟩,⟨Z2211,Z6272,Z2211,Z2211⟩,⟨(R u124 Z3083 124),Z7092,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4466,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),Z5520,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),(R Z6478 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3434,(R Z7336 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R Z7575 u88 88),(R u65 Z29 65)⟩,⟨Z985,Z5093,Z985,Z985⟩,⟨Z1818,Z5974,Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z6694,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z244,Z4166,(R Z7746 u104 104),Z244⟩,⟨(R Z1147 u88 88),Z5235,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1976 u104 104),Z6142,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u56 Z2846 56),(R Z6882 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u12 Z470 12),Z4331,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1375,Z5384,Z1375,Z1375⟩,⟨Z2239,Z6366,Z2239,Z2239⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7145 u104 104),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4511,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),Z5554,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z6550,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3493,Z7377,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3843,(R (R Z7611 u64 64) u104 104),(R u65 Z62 65)⟩,⟨Z1002,Z5122,Z1002,Z1002⟩,⟨Z1834,Z6010,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6759,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4204,(R Z7774 u104 104),(R u72 Z286 72)⟩,⟨(R Z1195 u88 88),Z5263,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u56 Z2044 56),(R Z6188 u88 88),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2946,(R Z6975 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z519 12),Z4374,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5433,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u124 (R u106 Z2280 106) 124),(R Z6402 u88 88),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨Z3263,Z7208,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4565,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1582 93),Z5608,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u104 104),Z6586,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3582,Z7497,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R (R Z7659 u64 64) u88 88),(R u1 Z99 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5156,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1860,(R Z6054 u88 88),Z1860,Z1860⟩,⟨(R u113 Z2719 113),(R Z6805 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4250,(R Z7801 u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨Z1254,Z5318,Z1254,Z1254⟩,⟨(R u106 Z2179 106),Z6228,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u124 Z3029 124),Z7017,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4422,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5464,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2321 109),Z6440,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3335,Z7284,Z3335,Z3335⟩⟩,⟨⟨Z908,Z4675,Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5666,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),(R Z6620 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3639,Z7529,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3726,Z7554,(R u1 Z16 1)⟩,⟨Z960,Z5076,Z960,Z960⟩,⟨(R Z1786 u39 39),Z5760,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2549 113),Z6664,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z174 72),Z4142,(R (R Z7684 u64 64) u88 88),(R u72 Z174 72)⟩,⟨Z1119,Z5213,Z1119,Z1119⟩,⟨Z1946,Z6114,Z1946,Z1946⟩,⟨(R u56 Z2796 56),Z6850,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4294,Z7846,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1353,Z5357,Z1353,Z1353⟩,⟨Z2223,Z6280,Z2223,Z2223⟩,⟨(R u124 Z3090 124),(R (R Z7110 u88 88) u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z671,Z4471,Z671,Z671⟩,⟨(R u29 Z1503 29),Z5526,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R Z6486 u88 88),Z2382,Z2382⟩,⟨Z3455,(R (R Z7342 u64 64) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R Z7589 u104 104),(R u65 Z34 65)⟩,⟨Z990,Z5102,Z990,Z990⟩,⟨Z1822,(R Z5982 u88 88),Z1822,Z1822⟩,⟨(R u49 Z2588 49),(R Z6706 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z265,Z4171,Z7751,Z265⟩,⟨Z1155,Z5241,Z1155,Z1155⟩,⟨(R u103 Z2020 103),Z6152,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u56 Z2853 56),Z6946,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z491,Z4336,Z491,Z491⟩,⟨Z1401,Z5407,Z1401,Z1401⟩,⟨Z2247,Z6374,Z2247,Z2247⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7153,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u80 Z756 80),Z4519,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1554 29),Z5580,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6560,Z2435,Z2435⟩,⟨Z3500,(R Z7387 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3849,(R Z7626 u64 64),(R u65 Z66 65)⟩,⟨(R u28 Z1006 28),Z5129,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1838,Z6020,Z1838,Z1838⟩,⟨(R Z2652 u60 60),Z6769,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z290,Z4210,Z7778,Z290⟩,⟨(R Z1199 u88 88),Z5272,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6200,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u124 Z2976 124),Z6995,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z531,Z4379,Z531,Z531⟩,⟨(R u28 Z1424 28),Z5442,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u45 Z2301 45),Z6414,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7231 u88 88),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4571,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),Z5619,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2494 49),Z6596,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3595,(R (R Z7504 u88 88) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R (R Z7663 u88 88) u104 104),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z5178,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1867 u104 104),Z6066,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6811,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u72 Z332 72),Z4256,(R Z7806 u104 104),(R u72 Z332 72)⟩,⟨(R u93 Z1287 93),Z5327,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2183 106),Z6242,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u124 Z3033 124),Z7054,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4430,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1487 93),Z5475,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),(R Z6454 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,Z7310,Z3351,Z3351⟩⟩,⟨⟨Z923,Z4706,Z923,Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5675,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),Z6630,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3645,Z7533,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R Z7560 u64 64),(R u65 Z21 65)⟩,⟨Z969,Z5082,Z969,Z969⟩,⟨(R Z1791 u39 39),Z5802,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2553 113),Z6673,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z186 72),Z4148,Z7736,(R u72 Z186 72)⟩,⟨Z1138,Z5222,Z1138,Z1138⟩,⟨Z1957,(R Z6122 u88 88),Z1957,Z1957⟩,⟨(R u103 Z2830 103),(R (R Z6862 u64 64) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4312,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1357 u92 92),Z5364,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2230,(R Z6290 u64 64),Z2230,Z2230⟩,⟨(R u124 (R Z3101 u92 92) 124),Z7130,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4476,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5536,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2394 45),Z6534,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3462,Z7357,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R Z7596 u64 64),(R u1 Z38 1)⟩,⟨(R u28 Z994 28),Z5106,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1826,Z5994,Z1826,Z1826⟩,⟨(R u113 Z2602 113),Z6741,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4188,Z7755,(R Z270 u8 8)⟩,⟨Z1165,Z5248,Z1165,Z1165⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6168 u64 64),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6951 u104 104),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u106 Z503 106),Z4351,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1407 u92 92),Z5420,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2263 u42 42) u60 60),Z6380,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7180 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4534,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1564 29),Z5592,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6570 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3506,(R Z7396 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3857,(R Z7646 u88 88),(R u65 Z70 65)⟩,⟨Z1018,Z5138,Z1018,Z1018⟩,⟨Z1846,(R Z6028 u64 64),Z1846,Z1846⟩,⟨(R u124 Z2669 124),Z6773,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z298,Z4216,(R Z7786 u64 64),Z298⟩,⟨(R u56 Z1205 56),Z5284,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u106 Z2164 106),Z6208,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u124 (R u106 Z2988 106) 124),Z7003,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨Z555,Z4387,Z555,Z555⟩,⟨(R (R u28 Z1435 28) u60 60),Z5448,(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u109 Z2313 109),Z6422,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3320,Z7251,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4599,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z5642,Z1606,Z1606⟩,⟨(R u49 Z2500 49),(R Z6604 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3615,(R Z7508 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R Z7668 u88 88),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z5194,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6074,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2750 56),(R Z6820 u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4263,(R (R Z7816 u64 64) u104 104),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1304,Z5335,Z1304,Z1304⟩,⟨(R u106 Z2187 106),Z6256,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3041,Z7082,Z3041,Z3041⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4445,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1491 93),Z5498,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),(R (R Z6462 u88 88) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3372,Z7314,Z3372,Z3372⟩⟩,⟨⟨Z927,Z5059,Z927,Z927⟩,⟨Z1735,Z5701,Z1735,Z1735⟩,⟨(R u113 Z2518 113),Z6638,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3653,(R Z7540 u104 104),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R (R Z7570 u88 88) u104 104),(R u65 Z25 65)⟩,⟨Z980,Z5089,Z980,Z980⟩,⟨Z1800,Z5926,Z1800,Z1800⟩,⟨(R u113 Z2557 113),Z6680,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4152,(R Z7741 u104 104),(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),Z5226,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1971 u104 104),Z6134,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2835 u120 120),(R Z6868 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z455,Z4322,Z455,Z455⟩,⟨(R u28 Z1363 28),Z5373,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨Z2235,(R Z6354 u88 88),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7137 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z711 80),Z4494,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1527 93),Z5545,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6542,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3467,(R Z7369 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R Z7604 u64 64),(R u1 Z42 1)⟩,⟨(R u28 Z998 28),Z5116,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1830,Z6002,Z1830,Z1830⟩,⟨(R u113 Z2612 113),Z6755,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z281,Z4196,(R Z7769 u104 104),Z281⟩,⟨Z1187,Z5257,Z1187,Z1187⟩,⟨(R (R u103 Z2028 103) u104 104),Z6180,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u113 Z2927 113),(R Z6958 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,Z4368,Z512,Z512⟩,⟨(R Z1411 u92 92),Z5426,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2273,Z6392,Z2273,Z2273⟩,⟨Z3258,Z7202,Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4551,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1568 29),Z5599,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2471 80),Z6578,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3536,Z7492,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R Z7653 u88 88),(R u1 Z89 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5147,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1853,Z6046,Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R Z6794 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u8 8),Z4232,(R Z7797 u104 104),(R Z321 u8 8)⟩,⟨(R u56 Z1214 56),Z5313,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u106 Z2175 106),Z6216,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3018,(R Z7010 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z559 u76 76),Z4403,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1473 29),Z5455,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z6430,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3327,(R Z7266 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z904,Z4604,Z904,Z904⟩,⟨(R (R Z1654 u88 88) u92 92),Z5657,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2506 113),(R Z6612 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3632,(R Z7523 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R Z7673 u88 88),(R u65 Z127 65)⟩,⟨Z1101,Z5198,Z1101,Z1101⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6082,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2779,(R (R Z6828 u64 64) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z343,Z4273,Z7825,Z343⟩,⟨Z1316,Z5342,Z1316,Z1316⟩,⟨Z2198,(R Z6264 u104 104),Z2198,Z2198⟩,⟨Z3051,(R Z7087 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4450,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1495 93),Z5511,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),(R Z6470 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3382,(R Z7320 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z933,Z5063,Z933,Z933⟩,⟨Z1751,Z5716,Z1751,Z1751⟩,⟨(R u49 Z2525 49),Z6646,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3675,(R Z7544 u104 104),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R Z7551 u64 64),(R u1 Z8 1)⟩,⟨Z957,Z5073,Z957,Z957⟩,⟨(R u106 Z1758 106),Z5742,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2530 49),Z6658,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u12 Z161 12),Z4136,(R Z7680 u88 88),(R u12 Z161 12)⟩,⟨Z1114,Z5210,Z1114,Z1114⟩,⟨Z1940,(R Z6100 u64 64),Z1940,Z1940⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6847 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4280,Z7835,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1341,Z5352,Z1341,Z1341⟩,⟨Z2212,Z6274,Z2212,Z2212⟩,⟨(R u124 Z3084 124),Z7093,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4467,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,Z5521,Z1500,Z1500⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6480 u88 88),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3451,(R Z7338 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7576 u88 88),(R u65 Z30 65)⟩,⟨Z986,Z5096,Z986,Z986⟩,⟨Z1819,Z5976,Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z6696,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z4167,(R (R Z7747 u64 64) u104 104),Z247⟩,⟨Z1148,Z5236,Z1148,Z1148⟩,⟨(R u103 Z2015 103),Z6146,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2847 56),Z6887,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u12 Z471 12),Z4332,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1376,Z5385,Z1376,Z1376⟩,⟨Z2240,Z6368,Z2240,Z2240⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7146 u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4515,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),Z5558,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6552,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3495,Z7378,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3845,Z7612,(R u65 Z63 65)⟩,⟨(R u28 Z1003 28),Z5126,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1835,Z6012,Z1835,Z1835⟩,⟨(R u113 Z2617 113),(R Z6763 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4206,(R (R Z7775 u64 64) u104 104),(R u72 Z287 72)⟩,⟨(R Z1196 u88 88),Z5267,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 Z2047 56),Z6194,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z2953 62),(R (R Z6981 u64 64) u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u12 Z522 12),Z4376,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u28 Z1418 28),Z5434,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6404 u88 88),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u124 Z3296 124),Z7209,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4567,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1583 93),Z5611,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z6588,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3589,(R Z7500 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R (R Z7660 u88 88) u104 104),(R u1 Z100 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5159,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1864,(R Z6056 u88 88),Z1864,Z1864⟩,⟨(R u113 Z2720 113),(R Z6806 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4251,(R (R Z7802 u64 64) u104 104),(R u72 Z328 72)⟩,⟨(R u29 Z1255 29),Z5321,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2180 106),(R Z6232 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u124 Z3030 124),(R Z7021 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z564,Z4426,Z564,Z564⟩,⟨(R u93 Z1484 93),Z5467,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6442,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,Z7285,Z3337,Z3337⟩⟩,⟨⟨Z920,Z4676,Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5667,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6624 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3641,(R Z7530 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,Z7555,(R u1 Z18 1)⟩,⟨Z962,Z5077,Z962,Z962⟩,⟨(R Z1787 u39 39),Z5774,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2550 113),Z6666,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z179 72),Z4143,(R Z7733 u104 104),(R u72 Z179 72)⟩,⟨Z1121,Z5216,Z1121,Z1121⟩,⟨Z1948,Z6116,Z1948,Z1948⟩,⟨(R u103 Z2827 103),(R Z6855 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z406,Z4295,(R Z7847 u64 64),Z406⟩,⟨(R Z1354 u92 92),Z5358,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2224,Z6284,Z2224,Z2224⟩,⟨(R u124 Z3092 124),(R Z7111 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z688,Z4472,Z688,Z688⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5527,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2383 45),(R Z6488 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3456,Z7353,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3773,Z7590,Z35⟩,⟨(R u28 Z991 28),Z5103,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1823,(R Z5984 u88 88),Z1823,Z1823⟩,⟨(R u49 Z2589 49),(R Z6708 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z266,Z4172,Z7752,Z266⟩,⟨Z1156,Z5242,Z1156,Z1156⟩,⟨(R u103 Z2021 103),Z6154,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2856 56),(R Z6947 u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u106 Z492 106),Z4345,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1403,Z5411,Z1403,Z1403⟩,⟨(R u12 Z2249 12),Z6376,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3211,(R Z7157 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z757 80),Z4529,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1555 29),Z5587,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u64 64),Z6564,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3501,Z7390,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3850,(R Z7643 u88 88),(R u65 Z67 65)⟩,⟨(R u28 Z1007 28),Z5132,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1841,Z6022,Z1841,Z1841⟩,⟨(R u124 Z2662 124),Z6770,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z291,Z4211,(R Z7781 u64 64),Z291⟩,⟨Z1200,Z5276,Z1200,Z1200⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6202 u104 104),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u106 Z2982 106),Z6996,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z550,Z4382,Z550,Z550⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5443,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u45 Z2303 45),Z6416,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3317,(R (R Z7237 u64 64) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4572,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5620,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2496 49),(R Z6598 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3596,(R Z7505 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R (R Z7665 u88 88) u104 104),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z5182,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1868,Z6068,Z1868,Z1868⟩,⟨(R u62 Z2742 62),Z6812,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4258,(R Z7808 u104 104),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1292 93),Z5328,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2184 106),Z6244,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u124 Z3034 124),Z7055,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4434,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1488 93),Z5476,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R Z6456 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,Z7311,Z3352,Z3352⟩⟩,⟨⟨Z924,Z4707,Z924,Z924⟩,⟨Z1712,Z5679,Z1712,Z1712⟩,⟨(R u113 Z2515 113),Z6632,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3647,Z7534,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R Z7563 u64 64),(R u65 Z22 65)⟩,⟨Z970,Z5083,Z970,Z970⟩,⟨(R u103 Z1796 103),Z5806,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2554 113),Z6674,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z191 u76 76),Z4149,Z7738,(R Z191 u76 76)⟩,⟨Z1139,Z5223,Z1139,Z1139⟩,⟨Z1967,(R Z6124 u88 88),Z1967,Z1967⟩,⟨Z2831,Z6863,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z441 65),Z4314,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,Z5367,Z1358,Z1358⟩,⟨Z2232,(R Z6292 u64 64),Z2232,Z2232⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7131,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4479,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1508 29),Z5537,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),Z6536,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3463,(R Z7361 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R Z7597 u104 104),(R u1 Z39 1)⟩,⟨Z995,Z5109,Z995,Z995⟩,⟨Z1827,Z5996,Z1827,Z1827⟩,⟨(R u113 Z2603 113),Z6748,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4190,(R Z7758 u64 64),(R u72 Z275 72)⟩,⟨Z1167,Z5249,Z1167,Z1167⟩,⟨(R (R u103 Z2025 103) u104 104),Z6170,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6952,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u106 Z504 106),Z4352,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1408 u92 92),Z5421,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u106 Z2269 106),Z6382,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7181,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4535,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1565 29),Z5593,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6572 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3527,(R Z7397 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7647 u88 88),(R u65 Z71 65)⟩,⟨Z1019,Z5139,Z1019,Z1019⟩,⟨Z1847,Z6030,Z1847,Z1847⟩,⟨(R u124 Z2674 124),Z6774,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z300,Z4219,Z7789,Z300⟩,⟨(R u56 Z1208 56),Z5298,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u106 Z2170 106),Z6210,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z2992 106),Z7004,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z556,Z4388,Z556,Z556⟩,⟨(R u29 Z1468 29),Z5449,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z6424,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,Z7258,Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4600,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5646,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2502 49),(R Z6606 u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3618,(R Z7509 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R Z7670 u88 88),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),Z5195,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1905 109),Z6076,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2751 62),(R (R Z6821 u88 88) u104 104),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z340,Z4266,(R (R Z7817 u64 64) u104 104),Z340⟩,⟨Z1307,Z5339,Z1307,Z1307⟩,⟨(R u106 Z2188 106),Z6258,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3043,(R Z7083 u88 88),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z580 12),Z4446,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1492 93),Z5502,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6464 u88 88) u104 104),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3373,Z7316,Z3373,Z3373⟩⟩,⟨⟨Z930,Z5060,Z930,Z930⟩,⟨(R Z1736 u42 42),Z5708,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2521 113),Z6640,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3654,(R Z7541 u104 104),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R Z7571 u88 88),(R u65 Z26 65)⟩,⟨Z982,Z5090,Z982,Z982⟩,⟨(R u103 Z1808 103),Z5954,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2558 113),Z6682,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4154,(R Z7742 u104 104),(R u65 Z226 65)⟩,⟨(R Z1144 u88 88),Z5229,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1972 u104 104),Z6136,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u56 Z2841 56),Z6876,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z459,Z4326,Z459,Z459⟩,⟨(R u28 Z1368 28),Z5376,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2236,(R Z6356 u88 88),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7138,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z715,Z4495,Z715,Z715⟩,⟨(R u93 Z1528 93),Z5546,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),Z6544,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3488,(R Z7370 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R Z7605 u104 104),(R u1 Z43 1)⟩,⟨Z999,Z5117,Z999,Z999⟩,⟨Z1831,Z6004,Z1831,Z1831⟩,⟨(R u113 Z2613 113),(R Z6756 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z283,Z4198,(R Z7770 u104 104),Z283⟩,⟨Z1191,Z5258,Z1191,Z1191⟩,⟨(R u103 Z2029 103),Z6182,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2933 113),(R Z6959 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z513 12),Z4369,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1412,Z5430,Z1412,Z1412⟩,⟨(R u124 Z2274 124),Z6396,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3259,(R Z7203 u88 88),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4552,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1569 29),Z5602,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2474 80),Z6580,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3540,(R Z7493 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R Z7654 u88 88),(R u1 Z90 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5148,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1854,Z6048,Z1854,Z1854⟩,⟨(R u113 Z2708 113),(R Z6798 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4234,(R Z7798 u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨(R u56 Z1216 56),Z5314,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u106 Z2176 106),Z6218,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3023 u60 60),(R Z7011 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z560 u76 76),Z4418,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1474 29),Z5458,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z6432,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3328,(R (R Z7271 u64 64) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z905,Z4618,Z905,Z905⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5658,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6614 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3633,Z7524,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R Z7674 u88 88),(R u65 Z128 65)⟩,⟨Z1102,Z5199,Z1102,Z1102⟩,⟨(R u109 Z1917 109),Z6084,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6839,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z344 103),Z4274,(R Z7826 u64 64),(R u103 Z344 103)⟩,⟨(R u28 Z1321 28),Z5343,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2199,Z6266,Z2199,Z2199⟩,⟨(R u124 Z3079 124),Z7088,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z618,Z4451,Z618,Z618⟩,⟨(R u93 Z1496 93),Z5512,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6472 u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3384,Z7328,Z3384,Z3384⟩⟩,⟨⟨Z934,Z5064,Z934,Z934⟩,⟨(R u106 Z1752 106),Z5719,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2526 49),(R Z6650 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3677,(R (R Z7545 u64 64) u104 104),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3719,Z7552,(R u1 Z11 1)⟩,⟨Z958,Z5074,Z958,Z958⟩,⟨Z1761,Z5746,Z1761,Z1761⟩,⟨(R u49 Z2531 49),Z6660,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z164 u8 8),Z4138,(R (R Z7681 u64 64) u88 88),(R Z164 u8 8)⟩,⟨Z1117,Z5211,Z1117,Z1117⟩,⟨Z1943,Z6106,Z1943,Z1943⟩,⟨Z2787,(R Z6848 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4292,(R Z7836 u64 64),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1350,Z5353,Z1350,Z1350⟩,⟨Z2217,Z6276,Z2217,Z2217⟩,⟨(R u124 Z3086 124),(R Z7094 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4469,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z5522,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6482 u88 88),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3452,(R Z7339 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R (R Z7577 u64 64) u88 88),(R u65 Z31 65)⟩,⟨Z988,Z5097,Z988,Z988⟩,⟨Z1820,Z5978,Z1820,Z1820⟩,⟨(R u49 Z2586 49),(R Z6700 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z256,Z4168,Z7748,Z256⟩,⟨Z1151,Z5237,Z1151,Z1151⟩,⟨(R u103 Z2016 103),Z6148,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2850 56),Z6903,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z476,Z4334,Z476,Z476⟩,⟨Z1380,Z5389,Z1380,Z1380⟩,⟨Z2241,(R Z6370 u104 104),Z2241,Z2241⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7147 u104 104),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4517,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1552 u126 126),Z5572,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6554,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3496,(R Z7382 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R Z7617 u64 64),(R u65 Z64 65)⟩,⟨(R u28 Z1004 28),Z5127,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1836,Z6014,Z1836,Z1836⟩,⟨Z2628,Z6765,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z288 72),Z4207,Z7776,(R u72 Z288 72)⟩,⟨(R Z1197 u88 88),Z5268,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6196,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z6993 u104 104),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z524,Z4377,Z524,Z524⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5437,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u45 Z2297 45),Z6410,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3297 124),Z7210,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4568,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5612,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2492 49),Z6592,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3591,(R Z7502 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,(R (R Z7661 u88 88) u104 104),(R u1 Z101 1)⟩,⟨Z1042,Z5160,Z1042,Z1042⟩,⟨(R Z1865 u104 104),Z6062,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2731,Z6808,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z329 72),Z4252,(R Z7803 u104 104),(R u72 Z329 72)⟩,⟨(R u93 Z1281 93),Z5322,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2181 106),Z6238,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u124 Z3031 124),Z7029,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4427,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1485 93),Z5468,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6444,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,Z7307,Z3339,Z3339⟩⟩,⟨⟨Z921,Z4691,Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5671,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3642,(R Z7531 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R Z7556 u64 64),(R u65 Z19 65)⟩,⟨Z967,Z5078,Z967,Z967⟩,⟨(R Z1788 u39 39),Z5778,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2551 113),Z6668,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4146,Z7734,(R u72 Z180 72)⟩,⟨Z1127,Z5217,Z1127,Z1127⟩,⟨Z1949,Z6118,Z1949,Z1949⟩,⟨Z2828,(R Z6856 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z408 1),Z4296,(R Z7848 u64 64),(R u1 Z408 1)⟩,⟨(R Z1355 u92 92),Z5362,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2225,Z6286,Z2225,Z2225⟩,⟨(R u124 Z3095 124),Z7128,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4474,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),Z5531,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),(R (R Z6490 u64 64) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3458,(R Z7354 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,Z7591,(R u1 Z36 1)⟩,⟨Z992,Z5104,Z992,Z992⟩,⟨Z1824,Z5990,Z1824,Z1824⟩,⟨(R u49 Z2590 49),(R Z6712 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z267,Z4186,(R Z7753 u64 64),Z267⟩,⟨Z1158,Z5246,Z1158,Z1158⟩,⟨(R u103 Z2022 103),Z6156,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2859 56),Z6949,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u106 Z495 106),Z4349,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1404,Z5418,Z1404,Z1404⟩,⟨(R u12 Z2251 12),Z6377,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7165,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z768,Z4530,Z768,Z768⟩,⟨(R u29 Z1556 29),Z5588,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u16 16),(R Z6566 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3503,(R Z7391 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R (R Z7644 u88 88) u104 104),(R u65 Z68 65)⟩,⟨Z1008,Z5133,Z1008,Z1008⟩,⟨Z1843,Z6024,Z1843,Z1843⟩,⟨(R u124 Z2663 124),(R Z6771 u104 104),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z292,Z4212,Z7782,Z292⟩,⟨Z1202,Z5279,Z1202,Z1202⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6204 u104 104),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u124 (R u106 Z2986 106) 124),(R Z7000 u64 64),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨Z551,Z4383,Z551,Z551⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5444,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u45 Z2305 45),(R Z6418 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3318,(R Z7249 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4587,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),Z5624,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2497 49),(R Z6600 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3613,(R Z7506 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),Z5186,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u104 104),(R Z6070 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6817 u64 64),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u72 Z334 72),Z4260,(R Z7810 u104 104),(R u72 Z334 72)⟩,⟨(R u93 Z1293 93),Z5330,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2185 106),(R Z6246 u88 88),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u124 Z3035 124),(R Z7056 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4435,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1489 93),Z5480,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),(R Z6458 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3357,(R Z7312 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z925,Z5057,Z925,Z925⟩,⟨(R Z1733 u42 42),Z5693,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2516 113),Z6634,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3649,(R Z7538 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R Z7568 u88 88),(R u65 Z23 65)⟩,⟨Z971,Z5087,Z971,Z971⟩,⟨(R u103 Z1798 103),Z5810,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2555 113),Z6676,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z4150,Z7739,Z194⟩,⟨Z1140,Z5224,Z1140,Z1140⟩,⟨Z1968,Z6130,Z1968,Z1968⟩,⟨(R u103 Z2832 103),Z6864,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4316,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1359 u92 92),Z5368,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2233,Z6350,Z2233,Z2233⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7132,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u80 Z709 80),Z4490,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5541,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2398 45),(R Z6538 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3464,(R Z7362 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z7598,(R u1 Z40 1)⟩,⟨Z996,Z5110,Z996,Z996⟩,⟨Z1828,(R Z5998 u104 104),Z1828,Z1828⟩,⟨(R u113 Z2604 113),(R Z6752 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4192,Z7761,(R u72 Z276 72)⟩,⟨Z1170,Z5252,Z1170,Z1170⟩,⟨(R (R u103 Z2026 103) u104 104),Z6172,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u49 Z2895 49),Z6953,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u106 Z505 106),Z4366,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1409 u92 92),Z5422,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u106 Z2270 106),Z6384,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3237 u61 61),Z7183,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u80 Z807 80),Z4536,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1566 29),Z5597,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6574,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3528,(R Z7489 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z87,Z3866,(R (R Z7651 u64 64) u88 88),Z87⟩,⟨Z1025,Z5142,Z1025,Z1025⟩,⟨Z1848,Z6034,Z1848,Z1848⟩,⟨(R Z2677 u120 120),(R Z6778 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z314,Z4220,(R Z7790 u64 64),Z314⟩,⟨(R u56 Z1210 56),Z5302,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u106 Z2171 106),Z6212,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2999,(R Z7008 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z557,Z4399,Z557,Z557⟩,⟨(R u29 Z1470 29),Z5453,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6426,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R Z7264 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z883,Z4602,Z883,Z883⟩,⟨(R u80 Z1642 80),Z5653,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2504 49),(R Z6608 u104 104),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3619,(R (R Z7511 u64 64) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4122,(R Z7671 u88 88),(R u65 Z125 65)⟩,⟨Z1091,Z5196,Z1091,Z1091⟩,⟨(R u109 Z1906 109),Z6078,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2754 62),(R Z6822 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u103 Z341 103),Z4270,Z7818,(R u103 Z341 103)⟩,⟨(R u28 Z1309 28),Z5340,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2189,Z6260,Z2189,Z2189⟩,⟨Z3044,Z7085,Z3044,Z3044⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4448,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1493 93),Z5509,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R Z6466 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3375,Z7318,Z3375,Z3375⟩⟩,⟨⟨Z931,Z5061,Z931,Z931⟩,⟨(R Z1737 u42 42),Z5711,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2522,Z6642,Z2522,Z2522⟩,⟨Z3656,(R Z7542 u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R Z7572 u88 88),(R u65 Z27 65)⟩,⟨Z983,Z5091,Z983,Z983⟩,⟨(R u103 Z1809 103),Z5958,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2575,Z6684,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z4155,(R Z7743 u104 104),(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),Z5230,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1974 u104 104),(R Z6138 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u56 Z2843 56),(R Z6877 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u12 Z460 12),Z4327,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u28 Z1369 28),Z5377,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2237,Z6362,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7139,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z722,Z4496,Z722,Z722⟩,⟨(R u93 Z1529 93),Z5550,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6546,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3489,(R Z7371 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R Z7606 u104 104),(R u1 Z44 1)⟩,⟨(R u28 Z1000 28),Z5118,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1832,Z6006,Z1832,Z1832⟩,⟨(R u113 Z2614 113),Z6757,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4202,(R Z7771 u104 104),(R u72 Z284 72)⟩,⟨Z1192,Z5259,Z1192,Z1192⟩,⟨Z2041,Z6184,Z2041,Z2041⟩,⟨(R u113 Z2934 113),(R Z6973 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z517 12),Z4370,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u28 Z1414 28),Z5431,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u124 Z2276 124),(R Z6398 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3260,Z7206,Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4554,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1580 93),Z5603,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2477 80),Z6582,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3546,Z7494,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R Z7655 u88 88),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),Z5151,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1858,Z6050,Z1858,Z1858⟩,⟨(R u113 Z2713 113),Z6799,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4235,(R Z7799 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨(R u56 Z1219 56),Z5315,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u106 Z2177 106),Z6222,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u124 Z3026 124),(R (R Z7015 u64 64) u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4419,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1475 29),Z5459,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2319 109),Z6434,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3331,Z7272,Z3331,Z3331⟩⟩,⟨⟨Z906,Z4619,Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5662,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6616 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3635,Z7525,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4127,(R (R Z7677 u64 64) u88 88),(R u65 Z129 65)⟩,⟨Z1107,Z5203,Z1107,Z1107⟩,⟨Z1924,Z6086,Z1924,Z1924⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6840 u104 104),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z345 103),Z4276,(R Z7829 u64 64),(R u103 Z345 103)⟩,⟨(R u28 Z1322 28),Z5346,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2206,Z6268,Z2206,Z2206⟩,⟨(R u124 Z3080 124),Z7089,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4452,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5515,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6474 u88 88),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3385,(R Z7331 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z936,Z5067,Z936,Z936⟩,⟨(R u106 Z1753 106),Z5720,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2527 49),(R Z6652 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3689,Z7546,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39260 ok39260)
