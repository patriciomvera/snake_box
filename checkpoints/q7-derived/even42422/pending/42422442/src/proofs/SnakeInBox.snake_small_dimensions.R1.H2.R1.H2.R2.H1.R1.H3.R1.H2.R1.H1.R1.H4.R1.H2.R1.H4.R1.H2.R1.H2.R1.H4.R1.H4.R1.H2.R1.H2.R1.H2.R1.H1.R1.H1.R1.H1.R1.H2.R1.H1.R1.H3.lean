import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s40169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 57349) (lf 57349)) (node (lf 10478164998020038557708) (lf 702640710331105296) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17248542905) (lf 92364077449256) (lf 17248542905) (lf 17248542905)) (node (lf 140752589652184) (lf 130851414065166) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 40134926016521) (lf 3260771) (lf 40134926016521) (lf 40134926016521)) (node (lf 2751782949) (lf 6641530511643681980440) (lf 2751782949) (lf 2751782949)) (node (lf 119310502125705) (lf 131952938975276) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282160193960349040712) (lf 108862657576996) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 87420906365067) (lf 783712100156727324) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062952877763674276) (lf 9371909843336049639448) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121510330671253) (lf 15033172022) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211049) (lf 8560118002699601379364) (lf 7584211049) (lf 7584211049))) (node (node (lf 7822122132367603810436) (lf 131948912074806) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702859460757) (lf 9371702681051725103134) (lf 134702859460757) (lf 134702859460757)) (node (lf 1008925627905638600) (lf 101164197019656) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2105473) (lf 127557845188696) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 122056462221454) (lf 756683907336044560) (lf 122056462221454) (lf 122056462221454)) (node (lf 1728707) (lf 7896161319033439420456) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 140747421515796) (lf 1990819) (lf 1990819))) (node (node (lf 110512261111941) (lf 3252619) (lf 110512261111941) (lf 110512261111941)) (node (lf 3825541129) (lf 86871619387416) (lf 3825541129) (lf 3825541129)) (node (lf 1663115) (lf 109962840309806) (lf 1663115) (lf 1663115)) (node (lf 1080992018976014504) (lf 108863999754296) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1187857) (lf 774706001822973982) (lf 1187857) (lf 1187857)) (node (lf 131403384971407) (lf 86871887822876) (lf 131403384971407) (lf 131403384971407)) (node (lf 52232641372183) (lf 1080981565829988428) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577896691) (lf 8560181054193896308774) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517546404981246148614) (lf 116553870311491) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104703966975552176150) (lf 810734799445983262) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728715) (lf 134149546344456) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 140753461313646) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 11074117765) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 8855220860888101011472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736550504451858498) (lf 7895990184446622285868) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241477) (lf 91269531746326) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 1044936279962468516) (lf 7379481339386699038744) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130856783528078) (lf 139649654702126) (lf 130856783528078) (lf 130856783528078)) (node (lf 7315497005) (lf 127556637229126) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 963862690173468712) (lf 12013707411) (lf 12013707411)) (node (lf 7583637521) (lf 810733699934355484) (lf 7583637521) (lf 7583637521)) (node (lf 118211661586583) (lf 139652339056726) (lf 118211661586583) (lf 118211661586583)) (node (lf 1103514964915290292) (lf 140749837434936) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759301653) (lf 14362632278) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548467) (lf 963857187447865374) (lf 1548467) (lf 1548467)) (node (lf 123160135106716) (lf 127552744914956) (lf 123160135106716) (lf 123160135106716)) (lf 3277079))) (node (node (node (lf 4765048839) (lf 3359067) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 954842291477512208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 8265042159511796252716) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 108861718052886) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321394720901) (lf 711652308504789016) (lf 86321394720901) (lf 86321394720901)) (node (lf 8633859947400709554314) (lf 7822320290746845429784) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327403610133) (lf 123157382692916) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194343) (lf 134155988795496) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516071190675) (lf 810743601377476654) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 8855392004271011168284) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332377) (lf 107761266884616) (lf 53332287332377) (lf 53332287332377)) (node (lf 139654554501334) (lf 9445705851019532632132) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 101715094462601) (lf 5756068777307456864272) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 6641602578033813061672) (lf 12685058221) (lf 12685058221)) (node (lf 1826975) (lf 82472901722126) (lf 1826975) (lf 1826975)) (lf 3522847)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 120956816359564) (lf 9371648630159615164432) (lf 120956816359564) (lf 120956816359564)) (node (lf 140750240579768) (lf 11274731560) (lf 140750240579768) (lf 140750240579768)) (node (lf 1925349) (lf 9002686729286012026900) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869319544422404) (lf 3211625) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3825541159) (lf 8264843990133075312664) (lf 3825541159) (lf 3825541159)) (node (lf 128106595131529) (lf 7896017207143898185774) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 129753378816036) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956871) (lf 900805692213452828) (lf 9731956871) (lf 9731956871)) (node (lf 1062952877763625100) (lf 131951596797976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117540287063797563540) (lf 1080973869248512072) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8657969261) (lf 8707908128071660404772) (lf 8657969261) (lf 8657969261))) (node (node (lf 7822230220957885309060) (lf 139646432993334) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 7895981169550786134046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008925627771322520) (lf 107761266884616) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 8657969249) (lf 135254426697816) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 9371702673355143708688) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 8855401018067335692328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 101165002326036) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826474012186542088) (lf 8855193843688383250456) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12249124496039062568972) (lf 1144009971320061998) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726059) (lf 129754720993336) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140957193) (lf 86866519416862) (lf 1140957193) (lf 1140957193)) (node (lf 1071952929991475342) (lf 92369446043676) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038939215151126) (lf 15033172044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 130853024677926) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171548823) (lf 1335372) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 98966650126366) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321741) (lf 8707836055084459556872) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 9076897081329353392216) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 8264952072126085890064) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504384708614) (lf 810742496027377708) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 118757322850326) (lf 15906676901) (lf 15906676901))) (node (node (lf 15944059559947) (lf 702640711203520528) (lf 15944059559947) (lf 15944059559947)) (node (lf 1044936279962452104) (lf 8855220865286147522584) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5839167571) (lf 1144013269854765108) (lf 5839167571) (lf 5839167571)) (node (lf 131957302051044) (lf 1769560) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14161436819) (lf 1144006675268616232) (lf 14161436819) (lf 14161436819)) (node (lf 1369155862459121680) (lf 85767007682588) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 9076798002144061571222) (lf 139654083887216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 108864805060676) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 48932092846103) (lf 1144031966183538774) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466539) (lf 116558836432926) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 91268860657676) (lf 6510338079) (lf 6510338079)) (lf 3424537))) (node (node (node (lf 13355786375) (lf 3490139) (lf 13355786375) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 8265096187314162008080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 1008900880974053420) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 129752439291926) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 83567984271384) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7315234859) (lf 963853888912982040) (lf 7315234859) (lf 7315234859)) (node (lf 102762974726248130400632852) (lf 1008916274136809526) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194287) (lf 140753327095916) (lf 16175194287) (lf 16175194287))) (node (node (lf 117110136283283) (lf 11678277678) (lf 117110136283283) (lf 117110136283283)) (node (lf 93089501971846011145191444) (lf 9371909845535072895004) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12691792317210438467608) (lf 129751499767816) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1711438234930348092) (lf 127556637229126) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 119307280490633) (lf 6420151563962208682000) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309039) (lf 8855211866882985787432) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 107761669537806) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260709)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 6641539514444890226704) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 8855337967672552390696) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 107762072190996) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325703) (lf 3211631) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999399) (lf 6346391613663047041048) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044945627757707400) (lf 9371756733043346669614) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388457) (lf 1359910) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 96217938911371) (lf 1080949679992627228) (lf 96217938911371) (lf 96217938911371)) (node (lf 7449468971) (lf 6346391615862070296604) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 123158724870216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303419363565) (lf 9076897052742051069988) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 30238650343447) (lf 963880277192015939) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 6641611579735509680158) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 108860778528776) (lf 778315) (lf 778315)) (node (lf 17248952545) (lf 134155988795496) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 7822194185559232315408) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 9371954888128416448552) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 108861583835156) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 774702702415675416) (lf 101716168335497) (lf 101716168335497)) (node (lf 13624729743) (lf 8855401021365870575662) (lf 13624729743) (lf 13624729743)) (node (lf 1941613) (lf 1605700) (lf 1941613) (lf 1941613))) (node (node (lf 79724123619464) (lf 10940039198) (lf 79724123619464) (lf 79724123619464)) (node (lf 3154485265) (lf 8855211860285916020764) (lf 3154485265) (lf 3154485265)) (node (lf 119311441748167) (lf 117661971955796) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 8707908129171172032550) (lf 7852564533) (lf 7852564533))) (node (node (lf 711652314142883974) (lf 963886874261880899) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416622745) (lf 1008893184392478750) (lf 12416622745) (lf 12416622745)) (node (lf 761941) (lf 81373255860236) (lf 761941) (lf 761941)) (lf 3211529))) (node (node (node (lf 1543577607) (lf 3359063) (lf 1543577607) (lf 1543577607)) (node (lf 99517145063557) (lf 79169937915920) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023060679) (lf 8855247897879028072492) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041038983332) (lf 134150485868566) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217707533) (lf 79169333936144) (lf 42334217707533) (lf 42334217707533)) (node (lf 7181017131) (lf 8264952076524132401176) (lf 7181017131) (lf 7181017131)) (node (lf 14295916691) (lf 9371846808334429126708) (lf 14295916691) (lf 14295916691)) (node (lf 130307833233580) (lf 1998964) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29139004465171) (lf 107213927055404) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 1144000075715231772) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 81372987424776) (lf 1777753) (lf 1777753)) (node (lf 69826975031351) (lf 118760409858116) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48932092846089) (lf 15033983072) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074909) (lf 117658348077086) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 118756651761676) (lf 15101321431) (lf 15101321431)) (lf 3473693))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 127004935774343) (lf 123154966773776) (lf 127004935774343) (lf 127004935774343)) (node (lf 57730333745161) (lf 116559775957036) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 140747555733526) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907278172292) (lf 10200834072) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90673421238057828838834188) (lf 1143997876692156440) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311307530389) (lf 1080980466318344246) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114718439) (lf 140753998184566) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516071190661) (lf 12080930868) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740197) (lf 139648446742556) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441764505) (lf 7969732104954111623176) (lf 119311441764505) (lf 119311441764505)) (node (lf 14093889002893308837950) (lf 135253218738246) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 972861642219094152) (lf 7822104113566684741648) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8523341871) (lf 783718699239850024) (lf 8523341871) (lf 8523341871)) (node (lf 1585337444088905816) (lf 129751902421006) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3260711)))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 1288081174635470862) (lf 8855148803294062952464) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 680003) (lf 1008898681950797864) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 127553281785876) (lf 1990891) (lf 1990891))) (node (node (lf 92918464454789) (lf 3457393) (lf 92918464454789) (lf 92918464454789)) (node (lf 7046766629) (lf 711652309108768792) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 1008901980485500974) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461608) (lf 130853024677926) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10671480967) (lf 10469531676) (lf 10671480967) (lf 10671480967)) (node (lf 7449468943) (lf 7379409283991684235292) (lf 7449468943) (lf 7449468943)) (node (lf 48934106488855) (lf 963886874261880908) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753663541484) (lf 107763280150566) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 30238650327059) (lf 13423108168) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 7895990176750040891422) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 118756383326216) (lf 1810643) (lf 1810643)) (node (lf 3195139) (lf 134156257230956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3293515) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 783705503623921680) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 783720896786710572) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564517) (lf 140747421515796) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033287691) (lf 3539325) (lf 5033287691) (lf 5033287691)) (node (lf 128105521160357) (lf 8855211858086892765208) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040845455) (lf 123156980039726) (lf 16040845455) (lf 16040845455)) (node (lf 7584194605) (lf 134153572876356) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731932296) (lf 878296496611885096) (lf 9731932296) (lf 9731932296)) (node (lf 7583686673) (lf 8264925057125391384604) (lf 7583686673) (lf 7583686673)) (node (lf 135804250415303) (lf 139652204838996) (lf 135804250415303) (lf 135804250415303)) (node (lf 134705544077493) (lf 127555697705016) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 963857191877664902) (lf 14227767363) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 516157) (lf 7822320294045380313118) (lf 516157) (lf 516157)) (node (lf 761885) (lf 101164465455116) (lf 761885) (lf 761885)) (lf 3244303))) (node (node (node (lf 2617368583) (lf 3539287) (lf 2617368583) (lf 2617368583)) (node (lf 6641602578041397330052) (lf 1143993478645465104) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 963864884029079596) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 7969732112650693017622) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 9664225296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234443) (lf 954846689523843096) (lf 11611234443) (lf 11611234443)) (node (lf 8929188018558074372242) (lf 12080218164) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826438324271) (lf 129756868477016) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004465157) (lf 11544059948) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308920467) (lf 1008892084881031196) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348809) (lf 9076473698983914684424) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280365782) (lf 134153572876356) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10330573028832560971784) (lf 1144046259834699888) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499741) (lf 9371954882630858309662) (lf 499741) (lf 499741)) (node (lf 1827031) (lf 135249326424076) (lf 1827031) (lf 1827031)) (lf 3408159))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 5829873772398985314328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119310502125765) (lf 9371909854331165917228) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 9076843001849941131286) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 1143997876692082712) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915460010125) (lf 9371900836136794882072) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510599237781) (lf 1080981565829988406) (lf 121510599237781) (lf 121510599237781)) (node (lf 9372026984762366017710) (lf 8560036937906308562980) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108525670533) (lf 109955995164726) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447573) (lf 7895963155152276619294) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622493385) (lf 91268592222216) (lf 123709622493385) (lf 123709622493385)) (node (lf 1153061708850118846) (lf 8781623065464292442182) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1286173) (lf 5829873768000938803216) (lf 1286173) (lf 1286173)) (node (lf 2089151) (lf 9371729708147047514152) (lf 2089151) (lf 2089151)) (node (lf 123709958095064) (lf 107761669537806) (lf 123709958095064) (lf 123709958095064)) (lf 3457325))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 702640711807500304) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248526521) (lf 963862685005824040) (lf 17248526521) (lf 17248526521)) (node (lf 843877) (lf 140747018862606) (lf 843877) (lf 843877))) (node (node (lf 40134926082057) (lf 3309923) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 702645108377616408) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 9372026947921477763116) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040680) (lf 1343524) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 96216999387275) (lf 783712101566103580) (lf 96216999387275) (lf 96216999387275)) (node (lf 1062944631225090188) (lf 8855446045267516456984) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134705007206549) (lf 1144037459110920246) (lf 134705007206549) (lf 134705007206549)) (node (lf 8657969263) (lf 8707691955289546227748) (lf 8657969263) (lf 8657969263))) (node (node (lf 7822230220957885309074) (lf 1335350) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322458773) (lf 6641602572536254922782) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905638552) (lf 7969822176946659196936) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 8658083953) (lf 129756868477016) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 122058542669974) (lf 8264898028930557345808) (lf 122058542669974) (lf 122058542669974)) (node (lf 1613893) (lf 8265096200508301541416) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 7305658332095684329492) (lf 1597603) (lf 1597603))) (node (node (lf 92919001391241) (lf 3309943) (lf 92919001391241) (lf 92919001391241)) (node (lf 7046897705) (lf 9371657641756916432920) (lf 7046897705) (lf 7046897705)) (node (lf 59928551661581) (lf 954858784151928878) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 1507384) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 810734798842003486) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384938639) (lf 9371657643955939688476) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 14362001484) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 118758396592166) (lf 16443662547) (lf 16443662547))) (node (node (lf 87421443301523) (lf 117653516156995) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407757334) (lf 7896017198347805163550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122060556353738) (lf 135249057988616) (lf 122060556353738) (lf 122060556353738)) (node (lf 3326211) (lf 135256305746036) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044227608610) (lf 95667175669776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027664485213765386246) (lf 8264925065921484406828) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241445) (lf 101165136543766) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 1044928033423917192) (lf 783709903146827800) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130856783495310) (lf 98961147215924) (lf 130856783495310) (lf 130856783495310)) (node (lf 110016382146554406048989228) (lf 129755660517446) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161191059) (lf 963862685005930536) (lf 14161191059) (lf 14161191059)) (node (lf 1369119578441187344) (lf 8264952078723155656732) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 135804116066455) (lf 131956428636256) (lf 135804116066455) (lf 135804116066455)) (node (lf 1103514964915290292) (lf 8560262128882793775160) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48929945346069) (lf 14362001475) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548459) (lf 1080950779504328734) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 129751768203276) (lf 1826911) (lf 1826911)) (lf 3326231))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 1080943082922934288) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 109962706092076) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 8560181045397803286550) (lf 7986798631) (lf 7986798631))) (node (node (lf 95117487743109) (lf 878294296514854936) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 8855337958876459368472) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 9371954894725486215220) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 140753058660456) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235091) (lf 95661135872035) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864357) (lf 116558702215196) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972287513) (lf 1114120) (lf 48933972287513) (lf 48933972287513)) (node (lf 8658002029) (lf 9076843027138708570180) (lf 8658002029) (lf 8658002029))) (node (node (lf 119307280507017) (lf 5829855753602429288464) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058205) (lf 774711499985092648) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 9076473702282449567758) (lf 17114587295) (lf 17114587295)) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 120958896808084) (lf 6198817656675055681552) (lf 120958896808084) (lf 120958896808084)) (node (lf 17181425852) (lf 7822320299542938452008) (lf 17181425852) (lf 17181425852)) (node (lf 1990885) (lf 90169885884436) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432583) (lf 3309929) (lf 84122371432583) (lf 84122371432583)) (node (lf 2751782921) (lf 85772107743256) (lf 2751782921) (lf 2751782921)) (node (lf 128107668906121) (lf 8264952088618760306734) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404841) (lf 140748495257636) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96217938927759) (lf 85767007789084) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433647) (lf 9372026936926361485336) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 13422395464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8657969257) (lf 9003056033251550101540) (lf 8657969257) (lf 8657969257))) (node (node (lf 1237015) (lf 109956263641155) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 8855211861385427648542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778333) (lf 8707745983091911983112) (lf 778333) (lf 778333)) (node (lf 141304358904033) (lf 140751984918616) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 6641602564839673528336) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 117659019165736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 8707691946493453205524) (lf 7852597349) (lf 7852597349))) (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 92369177608216) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285601153036) (lf 7896161322331974303790) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943819) (lf 130854232637496) (lf 16040943819) (lf 16040943819))) (node (node (lf 1224988445433233416) (lf 954849988058832926) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1071961176664260750) (lf 6641602571436743295004) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511405016791359471638) (lf 16107044940) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1108019665060905138) (lf 135251071254566) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118207768879239) (lf 622659) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772715033) (lf 9371756724247253647390) (lf 31339772715033) (lf 31339772715033)) (node (lf 794717) (lf 8781623031379431981064) (lf 794717) (lf 794717)) (node (lf 3514795) (lf 9445840970003470270552) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413531813) (lf 8855247882485865283600) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430052551) (lf 7822230229749414133804) (lf 14430052551) (lf 14430052551)) (node (lf 16443547845) (lf 127553416003606) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143932939) (lf 878287698908119056) (lf 42333143932939) (lf 42333143932939)) (node (lf 1400875) (lf 95667712540696) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 8265042163909842763828) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1080994218402152620) (lf 1900648) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 945853788350218387) (lf 783720904101576748) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1369155862324903952) (lf 963856087936057372) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 9076770979996205891734) (lf 76974940848136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260727) (lf 8707755023276515573828) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 31337759285257) (lf 15033172003) (lf 31337759285257) (lf 31337759285257)) (node (lf 104466222563498) (lf 9371900839435329765406) (lf 104466222563498) (lf 104466222563498)) (node (lf 8523604055) (lf 101164465455116) (lf 8523604055) (lf 8523604055)) (lf 3375389))) (node (node (node (lf 10134610055) (lf 3539291) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120682653817520134) (lf 116557896908816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745221) (lf 11543347244) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 130851950936086) (lf 15638257863) (lf 15638257863))) (node (node (lf 702640716170477700) (lf 83567984533528) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3020201997) (lf 1008889885857775640) (lf 3020201997) (lf 3020201997)) (node (lf 102762974726248130400518164) (lf 13422362678) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114718443) (lf 134156391448686) (lf 17114718443) (lf 17114718443))) (node (node (lf 86321931657349) (lf 13087653934) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 8855446047466539712540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691792317210304249880) (lf 130851011411976) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1711438234393477180) (lf 129755660517446) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 119309428007061) (lf 6641512492847125954576) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309023) (lf 94569274638376) (lf 4228309023) (lf 4228309023)) (node (lf 12987084341976450695256) (lf 1163278) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 1335431) (lf 1335431)) (node (lf 1288063580368977934) (lf 711647909585862672) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 565315) (lf 109962437656616) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 108861583835156) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370119) (lf 3244399) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241161) (lf 6420178589958019465240) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 95662612332590) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474212521) (lf 118758396592166) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671480971) (lf 1080971123422527516) (lf 10671480971) (lf 10671480971)) (node (lf 4228243495) (lf 6420178592157042720796) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 9371954905720602493000) (lf 1761367) (lf 1761367)) (node (lf 141303419363561) (lf 8560118003799113007142) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 47830836387863) (lf 963880284506996808) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 783713200205316126) (lf 65424767508519) (lf 65424767508519)) (node (lf 680011) (lf 8707754990291166740488) (lf 680011) (lf 680011)) (node (lf 141304291786976) (lf 135255500439656) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 8855211853688846254096) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 131952670539816) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 129752305074196) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399558) (lf 3441021) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160359) (lf 774702703892070424) (lf 128105521160359) (lf 128105521160359)) (node (lf 16040681615) (lf 117659421818926) (lf 16040681615) (lf 16040681615)) (node (lf 7315742797) (lf 118760409858116) (lf 7315742797) (lf 7315742797))) (node (node (lf 79724123619464) (lf 10603749406) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583686701) (lf 94568469331996) (lf 7583686701) (lf 7583686701)) (node (lf 119311441748119) (lf 9371909876321398472788) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 9003056034351061729318) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 963886881576763476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973658265) (lf 1080950779504148510) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241820701) (lf 82472767504396) (lf 6241820701) (lf 6241820701)) (lf 3293449))) (node (node (node (lf 2617319431) (lf 3408215) (lf 2617319431) (lf 2617319431)) (node (lf 125906229469349) (lf 1008885487811084304) (lf 125906229469349) (lf 125906229469349)) (node (lf 118210990497927) (lf 98967589650476) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 135249997512726) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888517) (lf 1080943082922860560) (lf 24740957888517) (lf 24740957888517)) (node (lf 3154468875) (lf 98966247473176) (lf 3154468875) (lf 3154468875)) (node (lf 16309215443) (lf 954862082686812212) (lf 16309215443) (lf 16309215443)) (node (lf 131957302001836) (lf 2015350) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 29139004497941) (lf 1080958479508570156) (lf 29139004497941) (lf 29139004497941)) (node (lf 7717953587) (lf 109961632350236) (lf 7717953587) (lf 7717953587)) (node (lf 53332287348821) (lf 82472499068936) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798700558169410289718) (lf 127556503011396) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10330428896601853558792) (lf 16107044931) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499765) (lf 9371909846634584522782) (lf 499765) (lf 499765)) (node (lf 1843423) (lf 127552744914956) (lf 1843423) (lf 1843423)) (lf 3490077))) (node (node (node (lf 13355901063) (lf 3440993) (lf 13355901063) (lf 13355901063)) (node (lf 127005338427527) (lf 131951059927056) (lf 127005338427527) (lf 127005338427527)) (node (lf 12101532535098123534404) (lf 9371900847131911159852) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040911015) (lf 8560262110191096102934) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907479523460) (lf 10939990040) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 95119232770189) (lf 8265096191712208519192) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 14227767350) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773452463) (lf 6789149506826970382372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108257235077) (lf 12080144436) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740181) (lf 6420223629252828135454) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509769) (lf 9002749773083725561864) (lf 123709622509769) (lf 123709622509769)) (node (lf 14093889002892771967038) (lf 140750776959046) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 972878684850667668) (lf 8855121781696298680336) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8523341855) (lf 7895990182247599030312) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490649) (lf 130851414065166) (lf 141302345490649) (lf 141302345490649)) (lf 3309863)))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 10551960982613777367054) (lf 86871082516496) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 1080956277062467624) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 129752305074196) (lf 1925315) (lf 1925315))) (node (node (lf 110510650499205) (lf 3482023) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833158153) (lf 7895918115857467949080) (lf 31338833158153) (lf 31338833158153)) (node (lf 5167996939) (lf 1080959575597170734) (lf 5167996939) (lf 5167996939)) (node (lf 8855486620552901755048) (lf 134151559610406) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11745222791) (lf 13087506460) (lf 11745222791) (lf 11745222791)) (node (lf 25841409253391) (lf 711654508132024348) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254295) (lf 1080980466318344268) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753663541480) (lf 7969876236634862157862) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 30238650327047) (lf 13422362691) (lf 30238650327047) (lf 30238650327047)) (node (lf 93694038668630720082395158) (lf 8855220868584682405918) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 127552476479496) (lf 1810635) (lf 1810635)) (node (lf 3219847) (lf 140753327095916) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3375437) (lf 11074084997) (lf 11074084997)) (node (lf 29140078370853) (lf 783705505100316688) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 7379481350381815316524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 9003056024455457079316) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 128104447385737) (lf 94568200896536) (lf 128104447385737) (lf 128104447385737)) (node (lf 130856783528134) (lf 9371954891426951331886) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129722466349) (lf 140750642741316) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1204243) (lf 92369915920424) (lf 1204243) (lf 1204243)) (node (lf 3020234769) (lf 95667980976156) (lf 3020234769) (lf 3020234769)) (node (lf 119311441649815) (lf 123159664394326) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706416615636) (lf 129754720993336) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 963857191810515078) (lf 14228676692) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516147) (lf 8265042151815214858270) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 107761535320076) (lf 15101305045) (lf 15101305045)) (lf 3326223))) (node (node (node (lf 4764852231) (lf 3211609) (lf 4764852231) (lf 4764852231)) (node (lf 8412526040113757855906) (lf 7822320286348798918672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466154191170060422) (lf 1008900880973873196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 91269531746326) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321394720907) (lf 13087408144) (lf 86321394720907) (lf 86321394720907)) (node (lf 15772000427) (lf 1008889885857595416) (lf 15772000427) (lf 15772000427)) (node (lf 1744981) (lf 8265096207105371308084) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 130856380121176) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801187861) (lf 11543273516) (lf 46732801187861) (lf 46732801187861)) (node (lf 1089970077883973778) (lf 10469605404) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53332287348761) (lf 90169080578056) (lf 53332287348761) (lf 53332287348761)) (node (lf 139654554599654) (lf 135253084520516) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 84122774184073) (lf 17046986878) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548469) (lf 131951999451166) (lf 1548469) (lf 1548469)) (node (lf 17114587351) (lf 140746884644876) (lf 17114587351) (lf 17114587351)) (lf 3440927))) (node (node (node (lf 40133852209159) (lf 3539297) (lf 40133852209159) (lf 40133852209159)) (node (lf 1035920284480454790) (lf 6198808653873847435288) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595147973) (lf 8855446056262632734764) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 9076897045045469675542) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 25840603750411) (lf 711654507528044572) (lf 25840603750411) (lf 25840603750411)) (node (lf 130303739076749) (lf 8265105198911463276568) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771141) (lf 14362001462) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 9002758795676143108132) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 5100716067) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 8264898036627138740254) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622493337) (lf 7969741112153366380552) (lf 123709622493337) (lf 123709622493337)) (node (lf 1153061708849987774) (lf 9445705852119044259910) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1279055281468375052) (lf 6198808649475800924176) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12819226783) (lf 7896017203845363302440) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 108861181181966) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178801))))) (node (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 121506572181645) (lf 7822122127965194256400) (lf 121506572181645) (lf 121506572181645)) (node (lf 12752224440) (lf 1008898681950617640) (lf 12752224440) (lf 12752224440)) (node (lf 106994141370981130044981282) (lf 82473304375316) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79790579942186610048679940) (lf 3342691) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 702645109854011416) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 139649520484396) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807456308923179341512744) (lf 118758262374436) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956875) (lf 878297595318222876) (lf 9731956875) (lf 9731956875)) (node (lf 1062952877763674252) (lf 123155503644696) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704470204565) (lf 16107044918) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084186217) (lf 9445561718239270469668) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7822230218758660702340) (lf 548918) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 774706000950558750) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 977398781112287384) (lf 8707691939896383438856) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 8658083937) (lf 130856380121176) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 122058542669966) (lf 8855193839290336739344) (lf 122058542669966) (lf 122058542669966)) (node (lf 46734412161093) (lf 8855392010868080934952) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 91269397528596) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187435657) (lf 3342711) (lf 110511187435657) (lf 110511187435657)) (node (lf 7046766601) (lf 6420223625954293252120) (lf 7046766601) (lf 7046766601)) (node (lf 12249124504285601153092) (lf 963865983540887598) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040960235) (lf 118759604551736) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973581) (lf 86865915330590) (lf 1140973581) (lf 1140973581)) (node (lf 855780147877691534) (lf 6346436651858344083484) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151174) (lf 1144031961552699468) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880275) (lf 127554489745446) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879251) (lf 131954482479180) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 8264952079822667284510) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 140746616209416) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 140753863966836) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 3162451) (lf 11074183301) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 9371729694952907980816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736542807803314182) (lf 8855220876281263800364) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443613413) (lf 108861718052886) (lf 16443613413) (lf 16443613413))) (node (node (lf 909820592747806859) (lf 3539327) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8560118005452542083208) (lf 7822203197156533583896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1071978770662473870) (lf 954862082686631988) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057873069) (lf 135253218738246) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013723795) (lf 11275624488) (lf 12013723795) (lf 12013723795)) (node (lf 1369155862459154472) (lf 8855247889082935050268) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 9076798002144061571270) (lf 9372026976508780085344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134705476960436) (lf 8707836081472738623544) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 31337759301641) (lf 14362894422) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 10603823134) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 130851279847436) (lf 6510338135) (lf 6510338135)) (lf 3375385))) (node (node (node (lf 10134560903) (lf 3440987) (lf 10134560903) (lf 10134560903)) (node (lf 30239724216359) (lf 9664299024) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 954857684640301100) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 118757322850326) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293082253) (lf 783709901133471768) (lf 95118293082253) (lf 95118293082253)) (node (lf 3020251173) (lf 109961363914776) (lf 3020251173) (lf 3020251173)) (node (lf 102762974726248130400632900) (lf 131953475846196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114734831) (lf 134156257230956) (lf 17114734831) (lf 17114734831))) (node (node (lf 99516339626131) (lf 107214061092910) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864341) (lf 8855401011470265925660) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287234073) (lf 118756383326216) (lf 53332287234073) (lf 53332287234073)) (node (lf 1711438234930479196) (lf 9076870048736472842308) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 119309428007063) (lf 6198790635077291409424) (lf 119309428007063) (lf 119309428007063)) (node (lf 12684992669) (lf 7895981175048344272936) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 91268994875406) (lf 1843297) (lf 1843297)) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 120958896808076) (lf 6346391609265000529936) (lf 120958896808076) (lf 120958896808076)) (node (lf 17181425848) (lf 7896107275837910876200) (lf 17181425848) (lf 17181425848)) (node (lf 1876163) (lf 91269397528596) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454791) (lf 3342697) (lf 92918464454791) (lf 92918464454791)) (node (lf 7046766631) (lf 9371648634557661675544) (lf 7046766631) (lf 7046766631)) (node (lf 1044953874296258756) (lf 8855247898978539700270) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108608430249) (lf 101166210285606) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671497359) (lf 954848888547205148) (lf 10671497359) (lf 10671497359)) (node (lf 3154468903) (lf 139648178307096) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 116561655005256) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577380161132323242088) (lf 9003074047650059616292) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 17044108140563) (lf 109964249628744) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857884217955877012) (lf 94568603549726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761931) (lf 8781532959386884407304) (lf 761931) (lf 761931)) (node (lf 17249067249) (lf 129757942218856) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1409392645) (lf 3375433) (lf 1409392645) (lf 1409392645)) (node (lf 352291) (lf 774698304369164304) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 8855446054063609479208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 107762072190996) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 3375485) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 9371702677753190219800) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124504285601103884) (lf 116559910174766) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943787) (lf 140749837434936) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 963857187447791646) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664227982) (lf 774704902915325980) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215052822) (lf 1144046255204073548) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 140748629475366) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 1597516) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638497305) (lf 900806791724974110) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321693) (lf 9445705818034183798792) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 9445831971600308535400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 95119098552453) (lf 98965710602256) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 7896017206044386557996) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 129752439291926) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 878294295977984016) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154485291) (lf 9371729699350954491928) (lf 3154485291) (lf 3154485291)) (node (lf 14430150867) (lf 8855337974269622157364) (lf 14430150867) (lf 14430150867)) (node (lf 1080994218402152620) (lf 1933420) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220629) (lf 810742501865848876) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 1008892084880850972) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 76974940848136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975162455) (lf 8781541999571487998020) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 48929945329673) (lf 15033720928) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548349) (lf 8265105202209998159902) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 107761535320076) (lf 6376054815) (lf 6376054815)) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 96218610196615) (lf 9371900831738748370960) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166948361) (lf 1144008871808434220) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 134150485868566) (lf 15638257831) (lf 15638257831))) (node (node (lf 774698310208405636) (lf 954846689523949592) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7315234853) (lf 1080947480969445400) (lf 7315234853) (lf 7315234853)) (node (lf 119311307530437) (lf 117653516156982) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773485231) (lf 140753461313646) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339658901) (lf 963869282075697204) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 123155772080156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509781) (lf 134149546344456) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711431637323710524) (lf 130855172161606) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 119309428007049) (lf 684626311821590544) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523341879) (lf 783718697763455016) (lf 8523341879) (lf 8523341879)) (node (lf 1585337444088922204) (lf 118756785979406) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3162407)))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 1288081172555022350) (lf 711647911062257680) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 581699) (lf 9371846801737359360040) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1212436) (lf 1892547) (lf 1892547))) (node (node (lf 110512261111943) (lf 3285391) (lf 110512261111943) (lf 110512261111943)) (node (lf 3825541157) (lf 6641539518842936737816) (lf 3825541157) (lf 3825541157)) (node (lf 1044953874296258696) (lf 954858784151748654) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789159081) (lf 127554489745446) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11745222795) (lf 10469269532) (lf 11745222795) (lf 11745222795)) (node (lf 3154436111) (lf 6641539521041959993372) (lf 3154436111) (lf 3154436111)) (node (lf 65426915254355) (lf 131954818023496) (lf 65426915254355) (lf 65426915254355)) (node (lf 141303419347177) (lf 9076626837863919976486) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 30238247673863) (lf 1080973869248479299) (lf 30238247673863) (lf 30238247673863)) (node (lf 65424767508503) (lf 783713201681711134) (lf 65424767508503) (lf 65424767508503)) (node (lf 1558297154291384394) (lf 8781541966586139164680) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3162371) (lf 140753058660456) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 94567664025616) (lf 1400995) (lf 1400995)) (node (lf 1026937276696404162) (lf 9372026945722454507560) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315693605) (lf 134150351650836) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793767399556) (lf 3473789) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 7822194189957278826520) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966907023) (lf 9371909855430677545006) (lf 14966907023) (lf 14966907023)) (node (lf 7315742765) (lf 127556503011396) (lf 7315742765) (lf 7315742765))) (node (node (lf 9731948684) (lf 13087522846) (lf 9731948684) (lf 9731948684)) (node (lf 3154452497) (lf 9371720694350722990108) (lf 3154452497) (lf 3154452497)) (node (lf 122610110881991) (lf 123159530176596) (lf 122610110881991) (lf 122610110881991)) (node (lf 13724904574675183108148) (lf 9076897053841562697766) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 963857191877664914) (lf 1080980466318344259) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416524441) (lf 10603642910) (lf 12416524441) (lf 12416524441)) (node (lf 761933) (lf 90169349013516) (lf 761933) (lf 761933)) (lf 3326217))) (node (node (node (lf 4764803079) (lf 3424599) (lf 4764803079) (lf 4764803079)) (node (lf 99517413499013) (lf 1080943082922754064) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909063) (lf 9371756731943835041836) (lf 15503909063) (lf 15503909063)) (node (lf 7986815079) (lf 140747555733526) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932933) (lf 9663963152) (lf 42333143932933) (lf 42333143932933)) (node (lf 7181033515) (lf 9371756720948718764056) (lf 7181033515) (lf 7181033515)) (node (lf 14430134419) (lf 963869282075770932) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 2097280) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 1080971124496269356) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 954848888547278876) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 6789077433839769534472) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310421719) (lf 129755526299716) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10330573028832560988180) (lf 16107724912) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094009373) (lf 8855446048566051340318) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 129751768203276) (lf 17114603743) (lf 17114603743)) (lf 3522845))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 783718705347707014) (lf 9372026932528314974224) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12101460469257547055112) (lf 8855401020266358947884) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781959) (lf 8707836062781040951318) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 10201096216) (lf 1171471) (lf 1171471)) (node (lf 130303739125925) (lf 8855392002071987912728) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510599237829) (lf 1144030862041055286) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040911023) (lf 7305658340891777351716) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136316053) (lf 13087703092) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 7379454321087469649950) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709622509721) (lf 9445471630853560107016) (lf 123709622509721) (lf 123709622509721)) (node (lf 14093884494345342271550) (lf 8560262136579375169606) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 972878684850667656) (lf 83572547584016) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564847) (lf 8264925063722461151272) (lf 1564847) (lf 1564847)) (node (lf 141302345474265) (lf 134149948997646) (lf 141302345474265) (lf 141302345474265)) (lf 3326247)))) (node (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 105014031999119) (lf 9371657637358869921808) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630403) (lf 11274911784) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 130851816718356) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325701) (lf 3277173) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999397) (lf 8264852997332330070040) (lf 57728185999397) (lf 57728185999397)) (node (lf 12175328511995280900106) (lf 11677384750) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1049465172316979368) (lf 140748629475366) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11745353871) (lf 1144000075715338268) (lf 11745353871) (lf 11745353871)) (node (lf 61026049810447) (lf 7895918118056491204636) (lf 61026049810447) (lf 61026049810447)) (node (lf 47834326425623) (lf 14227767372) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753663525096) (lf 9076680881059448520742) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 47830836371463) (lf 13423370312) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104730989123407855654) (lf 95668115193886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 129751499767816) (lf 1827027) (lf 1827027)) (node (lf 3227907) (lf 134156391448686) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 29140078338053) (lf 7895990169053459496976) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276495052932) (lf 783720898263105580) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906709733) (lf 9076897043945958047764) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 128105521160329) (lf 9371720692151699734552) (lf 128105521160329) (lf 128105521160329)) (node (lf 122059348295822) (lf 131953073193006) (lf 122059348295822) (lf 122059348295822)) (node (lf 7315693645) (lf 1622086) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 900827139132686376) (lf 1543675923) (lf 1543675923)) (node (lf 7583670313) (lf 9371729701549977747484) (lf 7583670313) (lf 7583670313)) (node (lf 135804250415255) (lf 131955757547606) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706416615604) (lf 130854232637496) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1253401) (lf 1144030862041055299) (lf 1253401) (lf 1253401)) (node (lf 1414164371881738282) (lf 109961766567966) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101304989) (lf 1146892) (lf 15101304989) (lf 15101304989)) (lf 3457297))) (node (node (node (lf 2617434119) (lf 3277145) (lf 2617434119) (lf 2617434119)) (node (lf 8412490009117514285188) (lf 8265042144118633463824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 11543167020) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 101165136543766) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 1143993478645571600) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745452171) (lf 10200989720) (lf 11745452171) (lf 11745452171)) (node (lf 64327403610181) (lf 116560312827956) (lf 64327403610181) (lf 64327403610181)) (node (lf 13503521126143666995246) (lf 134154915053656) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 83418980840614172431630340) (lf 13087637548) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 1144000075715411996) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 91268592222216) (lf 48934106505241) (lf 48934106505241)) (node (lf 139654554599638) (lf 8707836088069808390212) (lf 139654554599638) (lf 139654554599638))) (node (node (lf 101715094462613) (lf 17046683715) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548461) (lf 9372026940224896368670) (lf 1548461) (lf 1548461)) (node (lf 14967038111) (lf 81373390077966) (lf 14967038111) (lf 14967038111)) (lf 3473695))) (node (node (node (lf 22541666230281) (lf 3195235) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035923583015338118) (lf 6346382606463792283672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 123156845821996) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 91270471270436) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750407) (lf 878294296783290396) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304812884109) (lf 8855401009271242670104) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311307415701) (lf 1144031961552699446) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946281) (lf 9076545771971115532324) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283269) (lf 5100822582) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025317) (lf 8855193846986918133790) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307448473) (lf 9002758780282980319240) (lf 119311307448473) (lf 119311307448473)) (node (lf 1153061708313116862) (lf 9076843028238220197958) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1279072875734867988) (lf 6346382602065745772560) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 17114325167) (lf 8264952085320225423400) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668572) (lf 118756785979406) (lf 140752589668572) (lf 140752589668572)) (lf 3211569))))) (node (node (node (node (node (lf 1138821) (lf 3408183) (lf 1138821) (lf 1138821)) (node (lf 103364630315148) (lf 85771570872336) (lf 103364630315148) (lf 103364630315148)) (node (lf 140750240579768) (lf 1080956277062287400) (lf 140750240579768) (lf 140750240579768)) (node (lf 1892581) (lf 82473304375316) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605864921497911300) (lf 3178857) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 7895909108658213191704) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 810743594062610478) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282128667113555558440) (lf 127554355527716) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96216999387271) (lf 810733699330375708) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709974640019669132) (lf 9371954879332323426328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406084) (lf 17046683702) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194665) (lf 9002983975657512042532) (lf 7584194665) (lf 7584194665))) (node (node (lf 7822230220957683957892) (lf 1597494) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 774706002426953758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905540248) (lf 9445561702846107680776) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 70927023743073) (lf 134154915053656) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (node (lf 999903581552427150) (lf 92368640737296) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 42336097181701) (lf 116559507521576) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 9002758786880050085908) (lf 1876069) (lf 1876069))) (node (node (lf 110512261177481) (lf 3449251) (lf 110512261177481) (lf 110512261177481)) (node (lf 57728185999369) (lf 756688305382555672) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249052438445024641036) (lf 11677564974) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726091) (lf 127555697705016) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973577) (lf 900806791725080606) (lf 1140973577) (lf 1140973577)) (node (lf 1071961176664260774) (lf 8264898035527627112476) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103366625961301253300994070) (lf 1080987063388209228) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 129753513033766) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301511) (lf 622627) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813353) (lf 8855247890182446678046) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321749) (lf 8560262102494514708488) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 9076843038133824847960) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 7822230214356251344912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 95669054717996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 1228822) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 878285499884830736) (lf 1155085) (lf 1155085)) (node (lf 1044936279962468488) (lf 7895990173451506008088) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728595) (lf 12080037940) (lf 1728595) (lf 1728595)) (node (lf 132507057823917) (lf 140750776959046) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161207443) (lf 13087604776) (lf 14161207443) (lf 14161207443)) (node (lf 11216124825265393434640) (lf 98966515908636) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 8191327264458147414166) (lf 139653010145376) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 8707908139066776682552) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 1144031961552699459) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564843) (lf 8855392005370522796062) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 134149814779916) (lf 8523620447) (lf 8523620447)) (lf 3408153))) (node (node (node (lf 11208302727) (lf 3473755) (lf 11208302727) (lf 11208302727)) (node (lf 88858040197222780681601030) (lf 1143993478645645328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 963864884029259820) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 127553416003606) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049477) (lf 83567380447256) (lf 95118293049477) (lf 95118293049477)) (node (lf 3020251149) (lf 954846689524023320) (lf 3020251149) (lf 3020251149)) (node (lf 102762089264516544363790356) (lf 139650057355316) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735727) (lf 135255768875116) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525670547) (lf 107214061273134) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987297813) (lf 117658213859356) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691760790363645214744) (lf 127552476479496) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1711438234930479164) (lf 118760544075846) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 101715094446217) (lf 6346364587667236257808) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 8264916056523206393896) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450695256) (lf 101164599672846) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3227941)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 990895282651824268) (lf 6420178585559972954128) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 17181409464) (lf 8265042157312772997160) (lf 17181409464) (lf 17181409464)) (node (lf 1876131) (lf 101165002326036) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499207) (lf 3178861) (lf 110510650499207) (lf 110510650499207)) (node (lf 31338833174537) (lf 6198817661073102192664) (lf 31338833174537) (lf 31338833174537)) (node (lf 972888033719779464) (lf 98967723868206) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789388489) (lf 108862791794726) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745239183) (lf 963856087936163868) (lf 11745239183) (lf 11745239183)) (node (lf 3154468879) (lf 6198817663272125448220) (lf 3154468879) (lf 3154468879)) (node (lf 9003002017000365523092) (lf 117661166649416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 9445795905419894161444) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 30238247673875) (lf 954873085252239432) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424645268) (lf 9371720695450234617886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778323) (lf 9445615746041636225032) (lf 778323) (lf 778323)) (node (lf 17249067233) (lf 130857453863016) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483134469) (lf 3408201) (lf 2483134469) (lf 2483134469)) (node (lf 417827) (lf 774698305845559312) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 123156577386536) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 9002893894868871446548) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454313395251101828) (lf 3391869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 6420241640352802766872) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040681671) (lf 9371900848231422787630) (lf 16040681671) (lf 16040681671)) (node (lf 1071986469458493610) (lf 108864805060676) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 79724123619464) (lf 1080950779504255006) (lf 79724123619464) (lf 79724123619464)) (node (lf 3154485289) (lf 7895981168451274506268) (lf 3154485289) (lf 3154485289)) (node (lf 103367511432038389123694614) (lf 17046683724) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852679221) (lf 8560262118987189125158) (lf 7852679221) (lf 7852679221))) (node (node (lf 118208171532423) (lf 139646433067075) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416622761) (lf 86866519310366) (lf 12416622761) (lf 12416622761)) (node (lf 6241820749) (lf 9003056017858387312648) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 9076897093423981297774) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3539285) (lf 1006706695) (lf 1006706695)) (node (lf 125905692598437) (lf 9371756716550672252944) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 8264952087519248678956) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 130851950936086) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 79168461365264) (lf 42333143965709) (lf 42333143965709)) (node (lf 3020251147) (lf 810731500911099928) (lf 3020251147) (lf 3020251147)) (node (lf 16309199059) (lf 109963242962996) (lf 16309199059) (lf 16309199059)) (node (lf 131957302050988) (lf 1949806) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 15944596496403) (lf 900827139401121836) (lf 15944596496403) (lf 15944596496403)) (node (lf 3691421747) (lf 10469425180) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 81372987424776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162423) (lf 9445624786226239815748) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 48932092846101) (lf 15033172035) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074925) (lf 8855401012569777553438) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 108861046964236) (lf 8523603999) (lf 8523603999)) (lf 3440925))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 127005338443943) (lf 117657408552976) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 8855392013067104190508) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 135249997512726) (lf 16577847527) (lf 16577847527))) (node (node (lf 774704907479523466) (lf 963853888912908312) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7315234829) (lf 10201169944) (lf 7315234829) (lf 7315234829)) (node (lf 134704738771155) (lf 622646) (lf 134704738771155) (lf 134704738771155)) (node (lf 16040943791) (lf 140753863966836) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525703317) (lf 12080021539) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593222676) (lf 131951865233436) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441764553) (lf 140746616209416) (lf 119311441764553) (lf 119311441764553)) (node (lf 2089087) (lf 134153707094086) (lf 2089087) (lf 2089087))) (node (node (lf 828746454143238280) (lf 684626313297985552) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 7379481348182792060968) (lf 4228243487) (lf 4228243487)) (node (lf 1585337444088922200) (lf 127552879132686) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3211559)))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 1288081174635470870) (lf 7822131135164449013776) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 614467) (lf 963862685006004264) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 118757188632596) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432581) (lf 3342703) (lf 84122371432581) (lf 84122371432581)) (node (lf 2751766537) (lf 711652307632373784) (lf 2751766537) (lf 2751766537)) (node (lf 1044953874296242312) (lf 963865983540707374) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080992019110461640) (lf 129753513033766) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96217938911367) (lf 10940022812) (lf 96217938911367) (lf 96217938911367)) (node (lf 7449468967) (lf 711654506655629340) (lf 7449468967) (lf 7449468967)) (node (lf 65426915254343) (lf 139651399532616) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507124990184) (lf 9445561719338782097446) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 47832447000599) (lf 13422362659) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633258007) (lf 7822203200455068467230) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 9445624753240890982408) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 130857722298476) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 9371720687753653223440) (lf 1466531) (lf 1466531)) (node (lf 954873085387358340) (lf 139649252048936) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564549) (lf 135249863294996) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 101716168319113) (lf 7895981166252251250712) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040648847) (lf 8855446057362144362542) (lf 16040648847) (lf 16040648847)) (node (lf 7584194637) (lf 129755526299716) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731948680) (lf 1144001175226966046) (lf 9731948680) (lf 9731948680)) (node (lf 7583686697) (lf 783712100693688348) (lf 7583686697) (lf 7583686697)) (node (lf 122610110881943) (lf 131955623329876) (lf 122610110881943) (lf 122610110881943)) (node (lf 134706483601589) (lf 118759604551736) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 963853893275631750) (lf 14228414548) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716906541208) (lf 1144001175226859550) (lf 101716906541208) (lf 101716906541208)) (node (lf 6241755165) (lf 91268860657676) (lf 6241755165) (lf 6241755165)) (lf 3178765))) (node (node (node (lf 1543626759) (lf 3490135) (lf 1543626759) (lf 1543626759)) (node (lf 125906229502117) (lf 9664118800) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430036103) (lf 94563100704812) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 6789140491931134230550) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 10939924496) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745468587) (lf 83567984427032) (lf 11745468587) (lf 11745468587)) (node (lf 16309182611) (lf 1080962874132234292) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574767) (lf 127557845188696) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 11543085091) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308936883) (lf 963856087936237596) (lf 16308936883) (lf 16308936883)) (node (lf 48934106603545) (lf 82472499068936) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310323415) (lf 130855037943876) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10330573028832560988168) (lf 1144046255204073539) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499757) (lf 123155906297886) (lf 499757) (lf 499757)) (node (lf 15101321375) (lf 134149814779916) (lf 15101321375) (lf 15101321375)) (lf 3359007))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035923583082487970) (lf 139647641436176) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12101532535098123517960) (lf 117659287601196) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16577781927) (lf 8781623039076013375510) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204107) (lf 13087473688) (lf 17043571204107) (lf 17043571204107)) (node (lf 130303739125901) (lf 116558433779736) (lf 130303739125901) (lf 130303739125901)) (node (lf 134705007239381) (lf 1008923970718318646) (lf 134705007239381) (lf 134705007239381)) (node (lf 17114718383) (lf 7969741127546529169444) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516339626117) (lf 1144013269854871604) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447589) (lf 7822176178857304195102) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441666201) (lf 6789149491433807593480) (lf 119311441666201) (lf 119311441666201)) (node (lf 141304358953199) (lf 8707836089169320017990) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 972878684850651272) (lf 9371630615761105649680) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564831) (lf 95668786282536) (lf 1564831) (lf 1564831)) (node (lf 1153045214564942040) (lf 140747018862606) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424553)))) (node (node (node (node (lf 1597587) (lf 3260741) (lf 1597587) (lf 1597587)) (node (lf 104464276177038) (lf 6420223621556246741008) (lf 104464276177038) (lf 104464276177038)) (node (lf 1663171) (lf 1144006672785178664) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 134150351650836) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370117) (lf 3162487) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 8855148807692109463576) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925323) (lf 1144009971319881774) (lf 1925323) (lf 1925323)) (node (lf 1080992019110232232) (lf 107764488110136) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 6420178585566483398790) (lf 756694358199435294) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 8855148809891132719132) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426781003799) (lf 1144030862041055308) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913395) (lf 108862791794726) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 1144024264971190339) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 9371729702649489375262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 130851011411976) (lf 1827019) (lf 1827019)) (node (lf 3260675) (lf 135255903092846) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3440973) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 8264925050528321617936) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 7822203208151649861676) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 90170020102166) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3408255) (lf 13624254603) (lf 13624254603)) (node (lf 828755251310133384) (lf 6641611576436974796824) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130855441318030) (lf 9372026949020989390894) (lf 130855441318030) (lf 130855441318030)) (node (lf 7315693613) (lf 118760544075846) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 107213658619944) (lf 10134659219) (lf 10134659219)) (node (lf 7583670289) (lf 810733698457960476) (lf 7583670289) (lf 7583670289)) (node (lf 135804116164807) (lf 9372026971011221946454) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706416484532) (lf 134152767569976) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 13745439023113) (lf 1080981565829988419) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 954849988058906654) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 118756651761676) (lf 14832803997) (lf 14832803997)) (lf 3277077))) (node (node (node (lf 4764917767) (lf 3293529) (lf 4764917767) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 109960827043856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166964805) (lf 1144008871808253996) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 107762206408726) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049483) (lf 702645109250031640) (lf 95118293049483) (lf 95118293049483)) (node (lf 15772016811) (lf 1143997876691976216) (lf 15772016811) (lf 15772016811)) (node (lf 48933972254741) (lf 117659824472116) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194347) (lf 140751984918616) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321931657363) (lf 810743593928343587) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987412517) (lf 8265096193911231774748) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287332425) (lf 101164197019656) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805928259798) (lf 8781623064364780814404) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119307280507029) (lf 17047249022) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548445) (lf 139648580960286) (lf 1548445) (lf 1548445)) (node (lf 2089183) (lf 81373390077966) (lf 2089183) (lf 2089183)) (lf 3490079))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 40133852274697) (lf 40133852274697)) (node (lf 1384489) (lf 6420169582758764707864) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 9371954890327439704108) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129453998121) (lf 101166076067876) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9961448974183116652550) (lf 774704902311346204) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 846771849111306380) (lf 117657945423896) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704738771093) (lf 1080987063388209206) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211053) (lf 9445480653445977653284) (lf 7584211053) (lf 7584211053))) (node (node (lf 6641530511650192507012) (lf 116553870237750) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 92369580261406) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622395033) (lf 9445480638052814864392) (lf 123709622395033) (lf 123709622395033)) (node (lf 1148553160883421374) (lf 9076897071433748742214) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1279072875734867980) (lf 6641530507245635469328) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 17114325151) (lf 98967321215016) (lf 17114325151) (lf 17114325151)) (node (lf 140752589668568) (lf 127552879132686) (lf 140752589668568) (lf 140752589668568)) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p40169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x165443188b110e217a289ec31504d144ee40c882b215d44e61ff85e3044544de291871f0ea544d63ae875f0cde12b2899c86d0fe544c63378777225f432c896c6190df114ce29b85330b4544ae3439087110d44a618b8268a24f186439d4637882618dc26e842a8a9b1d6c37686248a97152c2ce854ca24b15c4891c4cd0a914486390864b0c49447e26f842aa23b16242258582a237041409a4fcd88363f323d9c86d0f6544660f180650161445e33a806908b5445601b812d0ec1444e31f869ca0fb08a483e51118e760d5c369510f87f23fb23dcc8a10f71443629d845a912b002400281b08fe300140d947c1845604f40e0839104d606843f888950f81442e15e848b01650e3e128817d07170e3c1e0838aa213171c1f98771220f3efc10b51058bb2112c2a251038b7617442fc500d80ea4032880c16f0b7e142a80ec5d30bf93a961fe901c837306e470781cd1d4906e60e581d11c2d06d60dc8011036943fe7778e8b06ce388287ecd4f1ada0d9c6ad50fb8462010412c50f9827e05fa3a2c73316c51cfe2dd85790bf11b4e3a2860b0e7d1b3e36986090d9d1fe644d87f8a1ef130c25d80c3023d43d6327826089e713cc2d150f3817603a2878c7210e7943be390864b0e7943b62eb8224a1d7044c010427d87f609f2874c13f0365439e30390e58c121be2446c81911193c7e32b86591e3d438e1fb8fbb0446438609f8184a1bf1a9436850dd8176047a86dc5d90b451d8605d80ec8ebb1d743098760a1b30d3c847c3bd211e22b27f2cfe50b45431e0b390c6a1af08cc33b827ca1ab0fd481350d18b2e4342869c5d30bf243462cd84ba918b106c2dd843c8c03178411145ff8c02165c2ff4817918a0ef440d8816a19f0e7c866c8c11013229c40450cb8cde1ddc3ad50c98836192c21e85bf0a0a082a863c5bf04154316180830905b203aa80fc3fb203d430e1fa86f8a183175c2fc50bf817603aa85ec4cf0e5542ee11a82d9004142e63bb86f8a137015484d50b79f760ed40bf50b5872609aa859c3f50809209608481368f2f1e5c4128444a163004c31250af8cca111620a8444a15b10540308446a1571fa444ec895113942a67e487aea14f174c25e50a5856219cc0338278a147018c83c47e58fca428645587b08fff22843ff509f8d0a09a484ecfc9110d1fee45487faa137105422280872133209445487aea12f0b5c19250959166212e453884aa127106c243803d087542463338698a11f22f4406508d8452401412448af8b7242343d2c8af0f4a21c42f5508d8b721d92845c5ab0ec910a62098428a1131054220508791522092842d0851d2a0a04743508585320a3473e424584520912841c06501591d9e1e98766a103174c2fc507f8e46168a83ec3610c5e00c4123507b8c5a11ac343507985ae030408f50779b7a04946f55075827e0602079c5e307fe1df2077c0ef000e03ca838c3eb0322085a2c6c3d70d821daa256c5d520e112a6254858d095941ce2d3855f0bcd41c63c7906f87f21df2836c5290f4e1f6a835cd43081f1e0c6a341898bd613840fe4183830600240c4440d846200ec326837d056e097a05ac40f077e1032059c0b5000a02ca3cdc047086d1e66001879b0f3141a62f690678ee6419645d886e8f93229c3e4506387fa1dfa830c6410869417e11982b304f5417627f8582a0b714e422d50598cda09ea82bc63f0d3141560238184a0a73ecc5ad80d11665414609f81b6a09f015475e504d8c8e10d2825c64708794126327804908712086436882090b7216c823c8ab0fc92b8626f8ae0a08b05041e5485d912a217242bc36519b91f5e42b87d690f7093401047ad8fc217b43d6887aa0870f0c195502fa05e1f5a820c6d5065540fe13e86730cee1dfa81ec67704f540ee119827ca07305140d85037827e06c281ac5bd1f6940ce08e832aa0630f942f8502f917a21ba816c17902ce0082815c16302e60082814c11d204f0b5c19545f18b7e17c2812c4b71d79408e80485eca0430ed47f8501f8bc20474112501d8bbe1bdc3be501b846619e413e501987be102a80bc3dd080d4056266850ea0272c341da8c368f7f22543df50118e421cea807c8ab1039403633c827a90a322f4428500b8f9a21c2804cfc310e1215e45e88ac90ab21e442b47a78f4e2152803c3df04194016410886d0fd5400e1ee8fe88acf159c40e88ab10b5400640188a70f9d222640e88ab11113ffe40188a711653ff616b83269ff719a434b4ff98c7e1cf430986968d43181c3ad469f8d3e181c3504ff78f5622da7fac0c70d623fa25d6c66f0eb522661f98bac8f531ea444c4fdd87aa3f727f9c8bb11593fc61ee84049fdf0ed42024fed87623ee27f5c235046e0f2a7f4c2d706091f3645887cc9fcf092c1f082fe9fcb051c1114fe3883e10842d14fe1899214a27efc3711fb53f762dc86b90ed53f6e16b83e107953f662dc81fc9faf05340ea4fd587c605b41054fd3841a08241f181849fa316e43b44fcf82ea07da7e6c64b08753f2e3f18fc991521fb27e3c13f00413f16266850a9f8722c44574fc1917a1f5a7dfc8c30fbf21e43ef48bb917a22ea7dec0c706093eee1d78fb987b610127dbc3e106013ed61f2820c8f571eac3e94fb39f6631ac0678a349f67033406b8a648be305bc10545ef815207da2c5c5f10b1617ba7d8c49f0975) (ReplayFast.packedGroup 6 0x488e2ad8a6ea4430b7c312521f8b3a168426045058a0a10f290ec6110d91486e3568889817a0b82340c50111121a0290cc3f90815485e1fb840aa42b2c242ad8d3c914f0fdc45352138b764202908c6670c7a1c3c34c520f8c7a1a62906c5bb0a11482e84390aea257195c222862d225548262f18224a40f00dc09a520582d2052a901c31504d11e763ce80fea4031ba425f51ff8b3e17f28fec03d087147ee334869ca3f30f7c105513b872244ea780c4c11df302fc0754ef38e261a5a3dccef91e020a34779479d8f721e728fbc59f0bf121de31688769f9b14147e651f58c0e10e28f9c069110947c601e91e6a3df2ed41d38ba8a3db1784110469b8c7a1c3c34d51eb80ca06da8f4c009036d479e3208438a3cb174c2c351938ce2116a02dc05b2325448689090aea3c7191c21c51e18b3a168425e51bd894200828d7c0db0041464e8578665062a44828bbc791016944f62de8208a24320ac3fa8268a13f1c4c34f4ef985460a2477c503fa102174c8e548bd8ce609e2458c5bb203922a62f083ff0449000e3df8002914f178411248a18c7a1a5a44dc67908b52216335845a910742042e991bc831316b40c448818836464a2a6c66f0a9921fe33b875a90f3196484f48778cb246ba436c233207d21ae1c9917690d3014c89e481b88364482121c229048509261148248848308a412042478452091a216c4130859099e1158266888f10542234269845609a2224c4150891140623585008fc3206c3f047d590361f5241bc879106d210e43c8876903321e442147a390321e8a3ddc8190f751ed640c87b4902721b440947a190da1e8242fc86d10bd20a643688289083226c4204833913620ca3dec89b0f7920c645388309007229c40147f7914e1fda41ac8b110691e7e458879e907b22c441e4839917a20e2402c8bd10091276450849c899722a42654815915220523cac8a90f291816442860490cf220c302486591021812431c87f0c091656435859490c321942ca484590ce165241cc8610b2920de4348594906b218c2ca44cb908a132a24ec8370939205641a849c902720e424e43bd902a0ef2408c8110779203e40983bc8f3f203c1de40038f3e000a3cec79d00051e563ca80028f431e8400147a38f46000a8efc56d2205442e0f6910aa28301848a05117883a445a13ec23304f943d611890f4a14b08cc85250af80c242ba83ec29d20f91e6e20d879aa3bb0fd47f8504d88364132825c41b2095418620d906085c308d41704279846609e213bc23304ed0986118826084bf08c412f425b8462096a12ec23104b909d61198274886f106c21b443d883610f222dc41d08b50d6e11b835a89b3108426c4259846209627e8c3d91fa110e620d8438886b106c21a51db80e240f28cec5df233922ae33a88aaa0bf01c482f501b80ea406a824c41b209147661ed83b6a3af008430a8278888318b432b8415225611028eac4cd0a89474e0d18020a3a30404010516388d6458a8e7c2b12019473632286c8861312842d1430386060f0c18451cb8b3613028e4c6e90e2d14060198500a38f005c074509f851a427a8e2c10f0269470e240841d0a72445a8e0c03d091946fe2cb91bd8b3612f28ddc64722d5228e45188288fa71f4c1de8879102946e6158827b80ce08cc339827aa36f019c158903c8feb20643fa51b58b3215128d5c66f2355427e11583170e02427a8d9d09d0d0946c63528fb0a2c700cc83d88890a011f0e3a991630f8546be14890b5213a1a1a8d6c5a10a9d447e119867704ed40f6119903c909322c44244501882618b488f44f38a0213ca215c413085509ae115826aa3571ddc3ac51a980e2435a8d3c6452021469601381cd0111468e08a8020a25308ac89451a1817e168a8cfc6a50d9122363da888d0d09467637b9062a3372074044518d83ce46328ccd0a901094436039910ca32f13c42d15195896a168a455c41d00e6150c22d487d8dba181444888ab10f91f0602e87c0a327011c21c5177851e014c3319176a0d3171c83444c38abe2bda25fc4bf0b3e130a449c8a1112546463f68346a2d307948b4518b8cca0184115831723150d261158348a31f07a48c6c0390161462e35182690dba1fd440c8896a3131e2c8c3c5d50bf9203645e880d077945563359154a30b0fe43c6840aa3070f841c6513d84560a2c89e51818ba617da8bfc4db0b091b3631e86a50e1e1b32221c415088545f60f4917b807202b28bcc3f91f7544ee030913b22814036119900ca2ef42d438f875322c61fd282cc1db0161144611990588a1b14342cc8510a27744ec3fa517587ba0bfa21dc41b087545ce2df8208a2e318fc8b7c6690d311fee2d0859f0a890d2613483490fdb1fec3f6516d8b4215128b5c41b008610e28b4c53d03690de61bc916786e60f2a85ac22b21694596320848ea21b19ac20e847f221944ce8998828a2ab19048aa505b883a19a423f905aa2c720644525161915621f430248a390da228a8afc23304f5227e454889ea2bb19ac23d915b8c821a728acc01701e1455e1158053216b198c85a515588f61a5a8a9c413005610aa828c1dd20a14546332909aa29f449c364514d821e04da8a5c7cd0fb1452616f83caa14312dc09b481da14220728a3c203030d45160158636a28708ac331839904d54506115866504d5417e336905ea27f)) (q (ReplayFast.packedGroup 6 0x402c2f553f58b5a4f9c9f9d00b0bd91146344845109194fc62d0859f0a914fbe10c93eda05e17aa9e1c57127854fae45d8fc107e64e8410c86d501ea13128d6c5d9235a13129f4c4cd0bb2112c2b791050a8e1d1c0c59108a7cf0f5406681fea7cb3d4c6cd84631ed14f8e0848457097d4f86303861127bf1b4438b53dd818e03d409a53db811a04da9ecd27f09794f5e0b6838a86df3ffc1b753d5814604e29e9c06f0a9d4f463268260a79f176422b84c4865b1bdc194c32d078e0ca29ccc3e327314f3608793cb8dd20caa2c6c5a90f4a16329e4c78b278f1b9c9dd53c581ea086a9e1c16f0a114f063c0901ca77f06ac0fa53bd8c8609829ddc3fd0ef94ee62de8fd4a76f0fe43c793a8a76b1e442ff53b38e660db29d8c3f908094ebe0af93ad89aa052a9d5c3f51fdd4e262e783f30ea24e229a6c5bd07be082c1fc878f0baa4d3420453a987b60ec420453a780da09d29d2d00d097d4dbe9b788b2a7471b5c9d0c3f30b9e1dca9cfc5d50bf54e76401836aa0df176c837539b894203129ccc16d040d4c860a69320a72f0fd47f652df87aa4b7c39987d511724de2896c61322594e562da876aa72716f4840539184da0eda9c7c5bd270d4aa639392a8a71b0f6c204538b87b64baa9c4c19f0eea3efc10d53878f1e461a820c0f520814e162ef906ea70701c413a53818c92096a9bfcfff06d54df62de901ca5ab16ec96a537b8aa217fa400c36d101a20029bcc6c10b6a1db29bbc5b50b194dd63999348a6e71ba408784c0a6e317442fe536f909613a29acc4a126b14db636386c50c494dae1e987330ed114a642a8528a6d3092c1aa8384a6cf0f94072820702be05ac04580a321764cca9adc0e326b54d9616b9363821e1bdc1fe832aa6c31e042ff535f84960e129aec6d70ee54d6e06e8020a6b30414062535784960afa9aac81909494d4e1cf90cd0ee14d463c585fea69f1adc252534d83d617ea9a5c34f26930f4c97d8768a68f20243ed53458c9610e29a1c27720361bc425f53418ce609da99fc6e707fa0c9c99ec06d06554cd61f29334a6771ba4193533989a2052a99bc7d5109d4cd62de92c8a6670394103830505fe05ac997533185fe4cbe324825ea65b0ed404881f4a6570f642dc86b10ed544be337912ea653092c1c3532787ba4baa992c4cd0a8d4c8e22a8624a6431cb41c4531f84ca0e7298ec5d10aea17ea98dc57521014c660a68388a62f16ec98ac57b21014c4e0368020a623115c0d5854aa61f182c95f530d8b7a4c1a966c2b725994c2e08790d4a6130dfc36953078f22407296dc3fb25b54c161f9877126073efc10c5301876a403297fc7511a794bf60a981fca5f73ffc1b652f9871a4bde1e48300a5eb1014979c3c706014bc61fc878f08154bbe0bd820aa5db20dc46152eb87ea102a974c3f5065513be27785a2a5cf16f48fc52e58ea21dc2971c34f10190d7e1af82f0a5ab174496a5277a4ee1292970d2cf094d4b7e1e785af01ae4b760ad8200a5b7042c87652d98b7617ea96bc3b501694b562b685faa5a719b413b52d18f8e074a967c8410fa14b3601d80b090ab21544614819903222da965c64d04b512ae45a884109554b26072820c8f8f1f343e352c785fe4b1616d86c8a587011c8f152c18c8a1cf495fc6190d914af627f86d2a577011412c52b98c86096a95bc5bd200d4ad62de820c8fbb1ef43ee52618c764982959c643256300ec12e51f3890647ca957c04f024e02127e3c06b1f8d4ab63328268a55704fc2a452a982820d6a191c06d06454a9e01581d12337466c31b52a58c861a62951c88b0d094a860208138a45701b4915529f8f66222c32c8686a53b009c236924aa537010412e52818c9e4a023f9c7f308ba1ecc0435299852e18e41b380850fca091a93ac04524e94a5e2ee8224a52b001412f5147807e451a949c07122bd4a46022864d0706097a292c8530a494a3e0218436a51b18bc930528b8c9e012421e488d8cae11a4014862f11194a2617083ca8d5b1ab4170528780560222942c13f06f60612941c2ab20194a06024843a911b2234043527f8a6a14c42d147bf8f7e091a93ec2f3079549ee27e879a9f9b011c7e65279895649de42088448a230abc28852658c8249928cac4b1232944a632f9128a4eb0ae4321927386f6097a936c36324d949c631f8696a4df18ec214526d8c72091a3dfc7bf02b949ae22e9242a4d319ac933c47f0d39499623d84388f6f19e413c479580ce02c206cc7950f6e0362931c1e32105498601782eb04894466245803b05764462430c84b10c1497e326825ea4bb165c2a4525b87c23fa292cc643090619ac34e5257834a052a92ac06503c202c2929c64304b941ee1469203213a41ea86dc4cd21b549462dd8509249f16742fc524d857a02c2925c4df0855492614c846b2485491e02c83150cb20d22779c6671de5491601d8302a48718ec122900508554906327825ea47f0f74202923d878e0c1291dc64f04b91a063168680a47301940f080aaa46f00ec12c47e98bb215123dfc7bf0fd148d632c829304d148ce0298293234948c63c984010efd48be3328061062e4482916ca6f14e2154c535432386464746339903aa1d304fc8e890e8a4570c8c45e522989ae1c9c0a5519789f2465a444c2f70d522222407c2f10ff2203a913c5eb106a21c2912c67704f1) (q (ReplayFast.packedGroup 6 0x8dca77553185ae0ff4373945b29d219dc7fe552f8dce03ca820d3a120825112a96cff728c554ae7e187cd0b72518c3b580c70d62496a814c6f7205154a616d83caa9ab173ca6a55278daa1c5a8e9c1a723a5310e03180ae9673310ca548b388faf1f5c3b64b4d969a316a875c11921d5549612582c0aa47177c3be552183ee07cc03280aeaa3f1f34a2f8d28a20315c42669100aa3b0b2c180551b8b721daaa8cc3ef0431545e0208760a347046c8d1551586aa3f6aa89c5b907b254340fe55118aee07d208bc55103e9044608b8110aa1f08e41c254b581f20fbca5a5343a74e4d0a6f3cde7274e3a32a86cff71fa1542e7f58624969b52ac5a6550984aa42faa83d0dd000a1d82a82c5571a69540e39d8388aa0305940bb8020a9ff502c11154fd8d4a0c02904c86d00da4822a7dc0c728c553e66a18c7d29522db2910c3c90786488257dcafb033e2a72088c111004153de0b0802099ef088c7f281b695b72b6c67b8193176153d61ab872aa9e70e1c1c4804504b931a635c8c6896b316d42dc8b58a0530ff481454f1893e1abaa77c355004153b61eb85b929563fdc3b554eb8b4212eaa74c32729c20caaa73c043092d537e10594df041948867f59221079553960209252a9c701b481e54e180da457aa6fc03f01d95376106820b007e1d82a6dd07921ba3f9aa6cc3fd204d535e1ab83caa9ab03e410c54d3833e084aa68c42f0e721942a67c60b0c0e1d7a183c307071953361e58feb05b61892a1fc41f287d52ee1f094baa99701c443654c9808610f2a63c017036d531607a818b043d530e0338274a9831e047524fdf85ae0f847ef82fea97f133c28754bd81820b82a5dc30129730dc41e554b78bc60ffc3bf548b8b7e522aa5ac5cd043152ce07c94b18322084a977c3e325dd52be0cf85cd042d4e5635b9394a95b094c16454ab8b724f9aa54cfdd0b723fdc9f3430787920c1aa53c6df0dc21892a52c3e30415528e2ec84c0a9430b5c180549f8896152a9b3c6e326cd4a660189298a0f7196483d4ae188da2b828ccc28b2331099e02982668113014c0445249806a4922923c28d248d44ae230912aa6bb0fc49ae546b8b8a51aaa15c62b285546ce31c91b2a4730ac491c53c3899a4f0aa4ec10727b550562e69414a60b173c98252fd87a24bf2994c3e1265148ce2389232911b0a7c4465243806a490a925c0332495526e0a281b6a407016490144cb8832132a24ec4170939204e20b8812902b105c40a541387aa504aa42c5cf29094b961f692e4a8c70f64a31526f806a49ba956c06125594dae2d8936aa28b11b48a2537987ae4de2964c3e525914bbe2df92eea9330fdc876549787be17c2113c5e1044d0e8e32483a28a0b192c282523b809248ea959c2bb256547c624491f0913701d444d50f5809243d2a49c3f31f8222eca49549587ee4feaa49c5cf290a085c3a3818b0a9152462d485eca82716dca09548f8bae15ec2fd548da09246ec17f548b8416083405d902ca91305e4107548786324e82a42c3f30ee14c861ec85b90f9a3f0c0fe93211fa1520e2d8815507b207f2972c5cb25c9517e2db945e844f0fec08e8226a90319d429f845a8dc703949cc426f84de1b8c7fe547f8b8a16b42f5506da0da085aa3ec3c728f70efc180547987c617c2001c0b7005a000aa3bc5cd0326085aa3ac5c90f0e17b4834886f0daa3f0486a80f5043122661f68898a8e7175c3c885fca8e31784a37c10d044951b62f59065a0ca1dc2a35c5531fc151a62f183ff0ef5519e37280f2a6270c9c19580bb262551961f092f7070d518e2dc81fea8c301b486b545da8ba1302a2fc0cf03fd517686e806f0975516e1fe86e70ef10eee12582c88747010417d826087430e8c1dd83a084fb09f41115159807e080c8ac9146a46b014c91a4505808e1412a2cc193032e2ed28a7c645229d46ce1b3824684d346cc134545780d606ea43cc62d08d621e2a2ac3b5057d10a631d8428a24301848904429806a10a2858c0350c760912802c015216110a62149005048944863329120a87718f4a1d4ae1839a2b824f5d45513d605544ff545582b6055c4f048698cca21a2811c78920461daaa26c041289950f631e943ca67b4cf481e54538c261ceaa28c03f0261513e0ed80aaa89b192417d825ca89718f4934523983c2225491c5449903a46923dfc63906ce1efa133c28b062a07141c892af2152099aa23cfcb048951162e78218a88716e41ec876a8f6f01d43db54419f66281a8c8c315143d057618b91912251000e001815ca87f107425d543d8e2a1a628a8c28b22a150ee352870f0d9150e63368698a333014c8cc9128a86f19b41598698a86b184434b54339f9644a2a01c045280550c630c86d0911b0154446528d85324a32a17c055088d50b620d841d092550ae32a8686a853095417f542786ce25c2044c28f03a20222a12c6110da1508e27d838ca843411c3fe541f8b924fbaa0ec66d2075506e33682788f2f11743cb5419814e505e34a8490a82b064c10a541381ae07faa08c55f14bd4806225811d24011aae35585a2a81f16fc06185a2a81b16b497e540b835a06bc01054098b8e16b441a54078a96153c2668588a80b13342b78508a8070e0c9e8540185ba0caa3a0c6130c0e1d029ffc5ad27cd4ff62ee81a904414fee2ee81a904454fe62d693e727ef) (ReplayFast.packedGroup 6 0x200c1b45545807200440bf4ce3833e17341cf9347042d322e40187da989f0b341eb94ab07d21f4a5d2c2731686322c5d28c4f19c62f64aa24b4d969a3262b2bc63f0e795956165880caca70fd42035651916e1eac97e564f8012004405555ab8b720f64ad59462ac9b0c14180804124bd592e020803f070959266808d472c8f1d4469d5645a296504ab21d211210959060dd81eea3d358f48f480ecac7f1a9c262563d801e0014076563b8b9e0fcc10b563987e65112b1bc689089a1242b16d61b00760e12937c45d24dd579e0b6929b27315566aac8b0484e7579c1d782732c59420e44a9082903312a440c9376abcf579cb1ac3db2165349e3608d26ac67190c31f838aac63112caa9c5d92aa52f360cb8191179958be36a80f506514e969d283288ebf1864308875eac5b30bc19d8c7cac571b04a7656298cee1d7ab13c2dd2735589611a8233064d588e26a81b0ac43127c86d561f8bb61dfab0ed34707354c0e9d083f30b9e4c0ab0dc3852bee09726a2ccff1a8a58545ea56198ea21dd2b0bc6110d95585645d96150daa4e82b0ac3eb1f8222eca22839701ea2034165832aac27047411396118dea01c4192439787da173ca428397042d583e01f804107155836b068be7067e30b2b06c33b068231ea37ac6f50655582e6b38d5d050e356ab04c59b0942537a356c0c10d59581e34a871aac0b1f349f356038e421a8439d5601899a143c285856f237557fe26a85a2aa8f17847f19546abfb1f6cafdc7c903a941fe1c495f720fe1cea991c4c1097e127c991529babee4a6c1c255f9915a1daaafbc3850c9a0e22afac7470a9d57ce25080ecabe320f442484a70b261392af7cfc1282941b62e6855720d957b61c3864929e5074e3ed87c903a557ae16082c900ce40eaaf4d4d52966340aaf3ccb904e60cc463e55e580720602af1c06b036155de0b4838897630fe45d84b39996e55dc59c55e187f21e349d455dfa1ba001487955dd87ee0892aedc7390e6e529a7dcc3f71f7157661f483f11a05575e1fc9522abab0ce41988c7aaa1b5434a5555d387ee3fb2ad5c7d52b555516aa294aa97b30fbc1f88bd89d4f0fe4ae94de78186127c94442a7854e3a9c6f382931abd574e3c6840897631e34a914b4d969a340c5d895d18f960fc47e094d4ab770a9cadd8d5eab23199cac847c78f8e0762ae5c5b32b95573e86e8005217d57360d391ecab9705540fe55c980c6019c19246f58dea457c192437587920dd418055a987c20dc4ad455c7887a4a2c02182feab8b0f8412a956c9aff35fc68055c38ce61be2ac2c0f9197155c633495710eb509ce13983f52b0957062cf95bf81be0312adec3d928bd56ee152828b1e25561613983f92b0956ce1ec8fd8ab33113425f5585ab0a0ebcacc5585aa5609ccad9901b07ee0f1c1f081212b32092c18080b50e2a1c441649585097d56e60b681eeab6709cc1e383e12a56566412583012b630b0438a80b4ab5f4db4a78d4f10c49561603194daaa571e4c05a51078f0202d2836c4c920d92a761f985cf220e4e82139c3e1081609ccad795b30466561416b83e12b4a2a7430a86732a2a4c4c583c2ff06f6081a54ed5af2b7a5612139d5bb2b5e0ebc1d895b32b0a0b5c1f0812108161e04adf86770ce609cc33690d52b6203d48ce8c2f153a01f4adc4a9d953a54ac58355bf87c25614ad7840b2b7b0ebcad982d729d24cf43748792ab77407cac255b99ace3f6c14c83711ab556c61f0959f2b6154ae1f994450fb254ac5b6533d8dee4cf48ce55b780fa0eac6c055b387c256cc20555b588c23642ad9d5851ffa1ba4ac28ffd0dee1e4aa95c3d92a5556c6a1480aaab5f4774ac255ad9f82555aad5c8b90ed956a617a83caab4f088c0358224ab4b0f840bb80e7040d568e055959f0072081aad0c37b24fa081aac2d5851971563645688bb25c95616ac283af2b19567e01b80aaab3b43ac10f559b8b2e166c2625599ab1a32e2acbc73b070d565603281b0ab27424434c95918cd21dfaac7d07921ba0c12ac6c335185d562e22595898bb212eaac3c3c905fd56161f08404ab0700dc05655418bb25502aa6d0cd2a9956061f787832ac155fe031957b015555f603180af2af7001c08f5579912a01940555577996e1e0c65d55758b9a0fcc972819f220d0a9e1538291051e359a153ce95054e3572ab9ced91db61bf476b55718c161a62968c3d925a23f6277fc8050f9535fe1d58b0485373c5c6bf829b1dfd550e2f082232a8608926bbc265075635daab7c66f225a1d6aab6c03705fd55ae3a38774a79703d49e5556984ae519213dc32b04f60c92ab3c06722bd55961fb8fba8d0f1174343556385920b0403390d6a3a3019c8e855618dae53547df93a0a86b18f4a1a86c8aabf172c9ae503385ae0fec8194fe18aae3f82aaec191073d556e372871aaab334442b18d34aa9f4d04aa755578b9e41c2aaad11f2682406c13a93a700e246b2aa9d1e10a8d554688f901b04ea01c42a5554fa0364e9c25f554d832e1d441d050aba1561cd2904c5e307fe4822aa5c355027e0e12aa4c3c9071940ce3749032aa8f43ac1125545a2965352831c24b06051bce3799062aa87068c87542df85be53c2aa0d4eb0a8d54fe225848eaa7b53a433b8326aa471b94a91553b83ca088aa9cc44b097d54de0d584530a9554d621284a8aa67)))) (q (q (ReplayFast.packedGroup 6 0x2dac8359327066e32e2835cb6b1a860cf463e4d2788aa153a5b5cb6b185d322e0ad96592ccd0da61a783d102a6555c645836899ff424433390e496d7349c1fc901916d633825eac3d90f9a3f0ca31951b018e5a4a5b5c31b28de4b5c69385df07f21dec752874716d648641ee8cb9066631f25b5cb6b17aa2c0c65b83ef19fe557440387cd2a3d349e6938ce09ddb4d747f993949a4f351c05a831b1a865b741ef840b25d60f1c8358d271972039436b830505fe3bb4352824f0d915b76a3783b51a0241ac5eb85cf2dc24d745b68cb907a616e458283f52c2a5b72b70c8c30fbe555c582546f8bc20fdca37431b831e29c2109cfc1100a2034109831b07355b7e7f9876aadbb1f2c97e56db869e5a8a186d0fb2576081a0c7c18f061a2bee1ef921895b72bec56d55e988c2490a91ac3eb2bd148ce1fc960ca15348d48549232adb3193439e53c38b7e4f0ab6bc5bf04195b561d7835aad8f004cb638624aaf7018cabd80acad835b041e55457ad92515a5e6d6c92bc52bee5e68afaada73fac87556d18c7a0b02b67c16b040d5b36b2791eaad9700ec05556c9802e004408f56c7a00a006c08f56c5896e1232b61c2c1057e02a434b53bb8bb64eea671c3eb074e0d3c67156c1828a5afe393835aa63f0fac671418f9a860d040c750cd82360ca25d2c3ed0ea22e94866931ea5bb0f442d992dcad7b09d4a61807103dd5aee3228742ad73067c867560d875e4e329a3c34f074e173c1f88751033e4c7c9a3821aa9ff1774a7f5561878a4a6a186c30d1a8d51161ee83f528894fc69f894a2a91316fc1f280e729113bc61f8956117ad10263998d34861b5834993830d1a8641ac20483f71de23402186d60d264e0c32b5bc07120710c366a1830d081332e4ac08bd6861b58341ee830d04e60fdc1db8408ad6b0fdc30056b387da2e92a6ac3f129a959be0a9966eac1b0c34b064e2182aa38820e9c3ed0b9e06440e98216861b09fc18656b18bb2524ab57c49f0b455ab622b8076ad5710947ad56a980861d8297dd2fb2d415a9e2df90daad4b58f4ac155cda1d6573401055e98fb62024aae430d831e0f7c975830c9a0741044564c4f87d60fcc681430d831e59a41398c4f016a0e941da8cb9160a33845eb95e90fb21f6c4048d01069e06441cd834f07a60c343cf56a3859a0f3c3cf555d869e0ea4aae56a187a61db2b4fc6070c9257aab4ec2cd18f90db61d4836cad37001c00b8184acd30f7c90b4d278d9e3ba4634cd270d6e31a2693cd2718f53f967f295469fb359a47ec5699849e0b02b4bc2ff0d4a192436440138032004c08f569587f2065259cc3a9073d063e0c78b3916da0fe41ee918508161e046a196611a515a4e3588302a5c70fa49715001a0024bf2b48c3d102a6596497e566187b259829d9c3d12cce40049d9568f87820c120c7c18f1a8d5a3639484d506b544960c59124831f063c617568b8f024c9a1b5c34f06d5472e2cb91ca8e4b1d743928546ad0f135c3954ef19de24fec3ae5647ac8e3402b42cddb02523692778d3fb2c8e3bc2b0ccdf7024e35ba9a4c35907952bae00b800901d5089e00b80ea831f063c59c822716da0f7457592eaa0833f0445d904095d71e041ee83f5288a2f5a267c4cf0a15089e1138b6c85ab1ccc2d881572691089e59c818f04e633841ee93ab07ea0f4416a87cb2d0e34041f6834f044d0b561e8945f05aa2baaa8fc3d105aa2c0a5ecc793264d2e962e59618831f063c6a38cb9174a2db41e88bd917ae5354a8f87d8ad07112c24a566f82ae2d7ab31c3d327295756b338ff726d553e6126809d05914f2e11882330581063e617827319c2063c5b6539d806e03aa7f7c6070df1063e59c83dd0f465a1c0c747a387ee3fba1cec1530752598a16ac1531fb10b4e1fb819587ba102a0c7c3d1189e0fdc59c83dd024232e46808d47139e272c58285b9069e054c97e87cb0f9e2014406880305960b4c16a836d06d21cc4397823905fe0c341cd839d031606540c7874f043e181485f80230f4507560c981d490234e7440851c78d2a1c728a3c0f526093516390875a997700fc8e3914699331c843a0875a989f576464c83ed19752e961398ce096732ce45b64b4d8f1a3a9259ccc7d2d0a2ce45d88b392d0653e47524b39967252ac5a683f517ae2e941e1840b07ea1f2c1ec87811a0258546a34ba5a9562f5c9e58d46969b2e945a6834f189e32e259cd5d516720fd483594ab0f960f64a548d44abf757ec3e746ad87b259ba190c3210d5953e6a7c8792ad1300fc8794227900a20341658227023a062c19282630735433e1f68751219e4b920acc15102b21e8ab43cb0507523402b42d01f18fa5a0e1988cb8ad031e34a9754f98f021e34a7c56758c9259d2b3fc2d71fd259f6180967b808259e6321825eacef3f04b1c56758076097aa22c2d71fea22fc3ec9040a7970fcc3e58fc127965112b39c15325a159c63218302a24b1764892566f8f9a3f0c7ec83651fa159b6320850ca767056c9d9566b8cda5382b34c3671fa1598e97e87cb0f9e1f54406880311720b2cb31566787a216cc0ad81fcaccb16e40ad93749feb0f642dc87cd1f863fd2820c3f32081598e1b4876b04721ac41805661ab7a3fdc9ca54af87d652bab2fc6070e793fd6a318ff50ed5597688f93410efd596e3e681fca483012492056598f9e) (q (ReplayFast.packedGroup 6 0x197e32f8348af0f05dcb8a57838bca5c02b92c64108751c8e023838a82ef05dc34a872309220ebc94582c88e4705dc34a85e50e4522be1fa901a8e470ebc16482c707b64a2c24b911d2756406a0bbd72502ee1c8c248904b0e2d1c8e45783e102ee5c943c687810e2a1a2434787232f060f1c85f8304af071794bc194e107c210147f68ffd2f0b0f84ac7801501ea179485f843d218a5c7c247837106fa15442c194cd09a653d43a385ab2b6e29dabc1c5e102260fdc111943f1fda5e0421e81ad0b06123aa36cb4f2aea2d9a6f3c5c728da17ac1f883ed10e24c8459b47238d1e1a2445781772e4a434422e80f50f1a1e042f28fd5087a16ac24785510b061764ac5943f0b421284a5281652f021c8c1f3840107ea2f342a787472b6e507cbbf8de714391c8ea7083e1080a0dec391578187c204641fb90bb29dd5dfe5fc96fb170156de2e3946d260a469e1f883ed172540461f78c9e9bcf2a8cadb8bb686eb0f841ba4949a83e24d2457c1772e4a22bc248904b0e2e22be0bb901121e65c9407a878d0f021a3c21e848f0aa25c7c1ed8a071bce0ec47f683c507ee53cc4a4872d115d379e1ed855101ea17942c18a770bb2562ca1f84a11292047408c83f72a66379a4a4c5c70b562522808c3e302ee5c948688761041925066a085531a7105deb9285e5000a05dc1f082551282124424a80430866011c17f83c9078e41e41c683850bc212eca9d85a10b061c5c8d3873b0a9e184c949971f1d3f4214513494182ee0954b92800508ba1a248af87239d9e3a0c7488d631d7a0c5c142912082ef1794b92817709221254219804700924f7c30c849f0e76562c1c583b10b0505deb92800b001a117438a86890d1e250416f862506ae0f6c1fa8177090a011c024838d070a535c391901107620c7c88297211d3d05de2f2878d2e4a1c54344868f12820b7c1fa81770b5600340058625023a03d43c0848f0aa23fb444a85830bb2134c2a780ef0e8e5c7c53b85c728da4c141f68a12ae8b35346ce84a31b1125262f5886f10e23f043e696392ee522be50e8a3714ce172445749418016003491185e109763ec4312835707b60fdc6f34177a1a205dca52493b8b8e51b248fc9491282247caba893aae4b5d1425a84b107625c9438a8fed07ee0fd4a2e971f201a5df6add8a26ae4b0f6c1d89597089601bc20e871708fe0ec40fb97252e9d5deeb438624a863182ca184ef787c654cc1c48387046254026b8cef71af60a046b84ef7852e0a2c77b576b87c601bc20e820706e60f2c7f580c12a015d162f29744abdf1724a0f85eb07e60fac4378cfd2bde2b7a8d4d1a90a895d6e0c59728a8470decbad425182fa0944a11976a858b08c411982c4aef3358c7658ebd111a3a0a13ec677235209f2bbbc2d705fd5d0e1189742aeeb41241c55773946a27e4a098a14aee317243d68214aedf1ac438b576d8aca27d2bb5c17d04a2012abb4d01b21ed5d9eb2580f0ae4f4214b935765abde21babb1cb890d822f02badd0492eb548161aa9204aec3183c30e86d0a5631924958525786aa495aa12c60728494576335915d0d3a183c39c850d02fa5d4abafc73726d95d760da814aa7db17249f68214aeb70df42874a3d947252bc51e571186f65c42bacc1271ac55d5e9f28d6308de3ac2baac73721795baeb75855b0aca343aba9c16900415b4e24b842f0da1488e0038005023d13de91189f489df13dc27743818b361684284850702fa05a41c096d2aea3177ca5b83ff1156088aabbc7372aed53361f094ccae9f07dc0fa816103755d361df877eae971f340ff57498d8256aa4ccc9990abe26daba3c0a7026d5d1688e973188965cc2a7bc03f29ed5d0e11982beae8303c409c573f8d2a0b24163928b2c6e40eab9ec7cd28255cee7b38f8108d23662b9cc505070d4be61f092f8a2db45b425d57378c8e5322b9ac3c5077e0e32b99c03929ee02c28ccc1392992123a74fcedb1d263a1475f8281245d3a367468d5f1d563a7c0159198ae635c8476448af8d8222ba091cdeb1b7a048c6b1572f80d200ec057572da05e085ab95d70b1d915ca62e493ed042d52e65c694b901a2033458d54b9942a035c4fc4c438076310a1bbc37729715c9eb918ec8ae4b05c40b090eaae472aac2b28c12ae435b9457f855315ed5c7e6de81291ac5136622d861309b15c7631296252d8d5c6e321863f2a9343141818301007e5522b8bc3552e2d14fe29f9194ae3315842b28d0cae2f05840a557158bca1604b89d6ef1d915c46824837d0a195c3e1f194ef9fd653bc1e5570d83ee07bc29d8580aa4b0ecca924e9986320c5474c570bac1e5c2622596f3a82229aab07c5e524594446b25960f22221914b7957078c26181c39d5597846208dcacb5705954215845e4570397a2154c5e455978c42183cacb57018b123b22b7fc3e30c3252f4a6b56fda6ee2e3261dcc3b0aca2abab7dc3ef283d1f0632f87c09463504451856f98b8a2f42b7bc7ad04315bd643785ecade718fc38b56f181ca04e2b77d6e52dd55bb62d084c4add72bfc2ac8ae4add30e243909503abee540ab73c8430b155b962ad85611a615b8e53293771469531e00794c6adc30f8c0db91e902ca081ab6ec5bf25915a4e2cc872a84270fbc109551f814604daa8dc10d115148661828045265d43961db80b4a0d701c42a34b6b9a86) (ReplayFast.packedGroup 6 0x54cc1c4437386e605dc374871307b6101419183f7058e56eca83971f144d280e9f5884909ce2dda1b9c3af08020ec41ed817706e60c8497784b70e261e04a6b80ef2e3e1ba4501949b1649280e248841b085e235ca53437386e605dc19084b70dd21c4c3c6878107b610041d7832314050e062c48380940703d4a83971f14063a7c518928b0921280e8b3820686e704640898177064212e425b87130f1a0f6c1d88401075e088ca6b8323175a0dca1c0c3811d910dce2f2837301de5c7c1bb8e9e86e7537cb7085990a8a0f2c2c4837309225aa41034349ab6e5dfa0bbc349140647740bb4bf98e2e14441804177940605dc5fc83491b6e1c541dd92ef2b9e4e9cb8f977c9b6f280c0bb8bf9069236da6e2c5ab19425bec5de4db7a5de573c91f4a0394060d24b1a4a0382ee4bbc5fc8db71406488c1a483db080a0f146e2961b2bda05d427f94be9b8b0b1c03692569b6f1c5c501c78d02ee4bbc5fc95df2e3e03d43c095b90f1a05dc9778bf906923f3c5014d4b8bb250fa5fcc3491f7105a6004835502d2586a329c69d23f619aca0344cf81d6095497b964a87035bacb91962321090d261c081770bca1e3497783b1075e10041ed80f50f02133c38b942d0aa20d242d586530b0e176450a80bb2b9e03ac7fe889529c64034a034a15ae3e286c6b18ecb283e3f7c15283ef07e62fe2329c55101ea15bcaf78a1b2e3e02ecae780eb05ee10c4b1b94e8869305dc1c0878d07b60ec420083af099e50b42a8871725de1e0437d80f50b56509407794e12e3e285451a978d01ae352c6e28dc11b6e0a94329831700a60d22a16c7172c561b14363942d2e223b24b759723210a4034b11542d892a50b4037844d20f2535cb8e562ba5de52fe077971f24b73b24802c4f72d06526a267c40107620f6c0bb85e50f1a0e0497787810e2a58ac267925b2446573cac790c5060a01bc12b837d06f60b6c86890050b0e1334a1150058d121214a5f9004899f4bbc92d92232b1e431400a806f2e22095c1b8837d06f6434434484cf299958ae07a80ef14065c7cadcc5510b565e2a501c0ef2e3e280c764949baeda297a501c6891d9213dc2ec84cd08964c942a290d100d640dc6a2850a92cf134490248e389a206ea466c5ad0b52280a1c0c3b10701231e2c5887110e61f343e488e3118e233452f808303ad24f618190c5007e13bc97c48e392ce0cd4471893d00fe075a4b3c9672b7a2412592c58b10e21f347e195b9293658ac5f195bd164958aeb1596e2a9370cec19a8c46870304742f081770f1a1794a1f96ef07c210041d78223274e0e04bbd87152936161c29d853d0cf63fac9b6975586ae5d52a4dc6c707c204642b7875d036e4144a4d801d2f025c54baf5781889a19eabbdc3810bca1e340bb96ef0bc2100411182e3287e4bbc08984db0e2e4434bbd90d10976161c2d081ad28465e0418180432f36358c75e8e832f3f3ac42319242870317843c681772dde100411183af287e4bbc1c087152f3e5c4408e93a72e4d5e7e36383e102321254226844b2e2a06dc828949b003a5d7ebaf838c87030f842f0943f0232044c38b977b22ba5c4425d8303218a010c1c0577b87c21a24347971506064314180803f07924be439b94ccae2b0f84089823104aa0dc41be940b21d654a43ae977aaddf04741d7817725de1e04b69c0ef2e3e56e65038a352f1e2884bc7832f1475568624b96d308621aa4a7754db87c20ec48ee923f2b1e573c03595b894b7108430f86150eb615124ccc3e106e256820bbc1771332536c035806f14b61544aa096eb076207d252dc99929b601bc8688177000a10dc036806b0236296c1f085e52e2a10141e3979f0e2a0b1c89d970d2b9e5bba89dc5e522755e7eb8a85e5247e573c7ea913b8b1244eab8ac5e507625c02a6dca5b02ee1794a6d91dd07ea3ff41d883af201a1624b119714af3b540410554db94b641e41f0958f29b6437438a93a72ddf5c7c17f8a272b761004ad4499994b605dc2f0811307ee50fc7f68fbb04465e0c4cc96ef2e46502c12a979b9d060a5c6b157998f5a58e289dcd991ea23cdc7328f231ece118c150913a8cbf0c5c32f5797808610eabcac5c70bd9496e1f0811505ae496c180804101d55e4e210861f0c2a1d6c2a75791846a0c02a75c5990b2e43442a4845aa4af0b1c38b94252075444626a925694b717943c683db14b653ac3d183b302ee03d43c091112e1a5c7c518c5ab14625e2ebc68a152f1e2834bc58a36af1f504c3ea88b926ed285650a978b14cd5e36504978b13f15b8e9bb8b5a94c316a42d38a6094635b8c5189411116e281453087ab282558ae198962b17e15e2e1f9941eae1b0ec47ea816d2e1a4342a75c17714b60ec4a294f43a9d6153a6c1d377141930ee61d82a10546369a61dcd83054a3d0a52dcc3b02ee0f6c88885e50b12296aa29c3db080a0f14a298717224e57b2bc4cd9902523742893c645224e1b42888d1110ec1514ebc3869d28a653cabc3c63f0c860e1a61dc3af1875588e2ec806d29c655542a2854b023a588abb5c5c70b193cbe14582a51e5d30ee2f281770b1230ec0778a5bae3e3b24a08976d14b530eebc385d907b630ecb0484ba98771004bb580bb201a5e1c22a806f0bb250fc1ed85e502ee162476489992e465c2ca80876100824214889838d066a0cec1e494e91875))) (q (ReplayFast.packedGroup 6 0x592c82e84ff206e1764acb97932f3a03c225cc3d503fd05de1d8811902ee26cc4c984b709720414084810d0f1a41fc7e781f707b6565cba78a5b29ed41fe09c81189703171c2e48b80902f0b3440b49b382ee1c4c4c989b307660c8c16349b38762264c0bb84b90966046408281090e2217944d983e11fbe1b8c7f6923f078a42f42e08fe329ee41fa85ec3c502ea42f24d9c993023204141ed8fed02720f14af39766932704dc08c498f9366264c2a9898ea7ef003c00280f0936715642af89b2a3af08cc8eb525b971a476ea098b20a2232d4c2ac8b66a00b33ac3a88d0e9e8705848884e8d918e4fbc49a4c0b8bb219ac5fcc6691e852666320979682ef04641ed83b128de04e409b80bb021205dc7e781f72e9e565c6a594f682ef0f6c08c8139076210141e2964b026e04249cb85e502ee05b497786e32c365cfcb8641778aa20f6c08c8139076210141e2964b026e04241f380bb28de04843c085ab01e22664acb964b01ea02ec0de894929ee57dca818385087a184c12594e102ed266608c8139026e02ec1ed83b1080a0f14b2580f10b56154408480f507ce0f1ca3781bd02421e040ba857d2bee0e1421c82fb04962fe40bb48c78b8e17242e28bd282ef507c5bf8e8d05420a246ae41199816266437488c702ee04643c686d50aa21e042d58a03200946f6b9c8384a2cf192c21e5005a0ca286c2f5886f1f8222ec8b389f720e22962605d00513321ba4389811907623f548df901b181544ee07c96faa0cb171c2e48a1ca00b26643748713118e05dc08c83b10aa21e04501900507764d04bbe4fbd8f9a518c06383e1060a0f249904f2fa642518c1e48fbc93333cbc8328999118e15440bb81190f0217941d78401097e1c5c9d2911d0f6e4bbc501913aa3230d5c39b872aa277401451395a9210940164668a1b200a17249fb4c0bab760b1c60550bd89de0e22832c3b11e5d401651a8a0728262992797c9991e5e0b1c08c83db080a22bc25f4f2f93320464b1a84bf0f6e56ec605ca03144d28f651e8a0e96ef03e4a8c4a15ab7a2cd24ccc8c70232179461d866b221a11fc50a8b7703de05c40ba81610b02266430797430d392dde50a88c7023230ec23f910d243e15440bb87810bca16242c3920514060f6c20296350b56235c50d901b07ce2664a0f8d631d223a8c723802304cd28561d888c7023230ec23f866b243e472c38a87810bca162497783af28464e948898b772da5266620e94a308ae46f2463c1191332302cb1a8a150e261b841dd82771406231c7978fcf20092856605913b14293cbeb79970b0929231e6f68e93118e464261dc713097d30362ec85469333303460581f702c205c40fa8fcf02ee04643c690bd07b6565c8ed9065133217640d58a5b237a12f24ccc1f702da07d47e7974f00e23cbcadd82c7133230ea8edc4950896113cba7513b83ee05840b881f51f9e05dc08c84bf083a01cc1ed959700421284a51974ea17b046438984bf181a302c7e7906594065caa7f2c59d2dd93ee6039845a9e5f003c00280e89d3f5cb42f64c3b98765e2451347238c8e4a2c21e91270e4536de2e493f299ef21c42f64c21846e3082606c119181a046467b92ef1b6e3b24a4d80ef024536de25f844b1d92280c27b4cf7823233dc7648a03293533de67b87132e62125267bccf71d91369e5868d7b8aca345a67bc1192e4212fcb8584550896048c07783e32396083425f96092c7a528c22d4c2187920d5ca784c0b82320ec46058c0d8e26280c92d4c0b8762285608c8a14964b476c2a24a15897e3b24501949b089613da501d7591bd526664cc8c0b0aa630324ccc55f0ab2308249ec62505b656ba463cf2f1b4e0a346bd4725aeea143a299c60708b513d61ea81fc899f41942f64373ac1212f21a4c4a1097908161e283bf070d05de2f081192bb903b600b800901d904663c680f502ee1c4438986e9096e1b8436f84b906e60f8410281192b1e2c94035806d099e0eeca3295bb04ae5b1c1ab90bd0b561d1c3c087250aa20d22267c7130e224bbc1d7840107c2563c0358b25244603d43c08db72b9e16ac86283c904ae5b1c85e87250aa22852263c4a31b7904661b983e107ee10140bb84b907ee088c0c583af07620e943c683730e220f8410292ef02321b8425b84b30dd21c4c3c084cf098e154449e8257118e5c52263c3e11fbe131c29995da899f1254248856f09ea33da263d71116ed08161b983e102ee1b7c37086e90e261c443c68205098e48fc05d84ce898f081425c84b709661e041d884010646131c91183e12b9e4314b8f82572f0a526cbc144c7875e0ec42634533803e296c0db44c7844604642f285c11f7233dc1be8533092a5c9a102c3e1096e08141dd922b080a0f1c1fb830129b62f3494595bb09225c8c89d42058b560f8425c84b7096603d43c085e5076210041d789992b4a0c8c1818fe51d3e4be40a682050b46131c501879b0b121944b6384d32e25280e24a84910aa2108c50152f785020a5c6bc5167a7421dcc50783e91425280e842977f0b8e17ac4378a0310e13f962f2837f2192580ca5284910b3216242a297129fbf08c4bc84fb99b6e2ddc2e083c7046a09547f24e9fab4a0f844cc830106064be411a8165040a551a6dbc3e1060254241824b7787c25522592c7390e6e5b1a518c495092213f427d841b0862) (q (ReplayFast.packedGroup 6 0x419e0c883eb2e513f162dd856d1f890c1e1f0824b060d4176ad9914b042d408e97e914b28ed40461d88fed1f9f02d47dec3f90f251de61fe87789f731a2c38b4ef78de2177c25d4e8da6d61ccc9b74de787a207f26e2c06d283535de1f9821a9a970fc449d4c2184ee09d4303929498170faca694b598b562d625eac5bb291d2ede01891b2973f18fca1b499387a2503208ac1152c4d1bbe1ac968685bf1bbc16f494980523a0a48fc3f328e92096b1293128dbf17649ec438f8b9e4faa1c0c3e526650a9e03590e882fb16ac8114177854e0f8c0be8177023251bc1d78401027204dcb7892ef01b603840878109071e1c4c90d84b706ee0e04248841b219210f4307882487030ddc97785e507010e3e09c96f125de036c07081370212247c08796ff07c6179438b94e50dbe0e3c34791990e7610747f58824871f0e3c30786170d390e3e1c7859721a250fc335911310490e3e1f194a52f3a0e3c306869c8dbf160c88e85890bb21b7c7d8868f287e542a48fd44d2ec2449c329882587c65404a99838c89af44742488588854f05f408c83db28de0ebc2008139026e04241538825123e15440be817702321e3438987151fbe2524344868f13260c041e48de70aa24d6ca6684d71aee112c8828c0d1a8a40dc97c49499fbe15445cf96eb1326182c30686070c7e17643ad935b25f21354955491f8aa2046409b810f274e042409c817d02ee1e343c0898f2e46251c24a9683096e113448f871726b60bdc9a4936c904b04640be8139054e16ac09b810f01ea1004a3783db0f1a1e04412894913262f5443885eb1367171c5ef499386e249f24c7d0850e470bcc1bb42a7823205f409b810f01ea0ebca37878d0f02263c2d582a70e45263e4c982a78aa205f41d7811902720a9ca7287150e2604dc082810901ea031ca3783db02ee1e343c080f10b56003401f8043112a26cc344868f2a7e308439b838d0e5a263c59097491789263e4c7946d2c720f54ba587d8936716ac2a896eb1b4e55042e3915d2f325c124c9c119026e043c07a946f0f1a1e042d58949171a0cbc5ce4949a83e0fbc1f583f3193d209659096fb16751b7e2ec943f0c22302c170889529dd0a9e0be83af023204dc08793a7020a042407a8139080251bc1ed81770f1a1e041538717096e1b7c84289b28dbf010407842a7a89a42142d587230aa2352cb9189472b425cda0bec17d02320a9c38983e10e223f7c36f86e10dd205dc3c68139104a0374071946f07760f8413c95bb129215446a59723128e5a0c9ad95332e4210bcabb862492930eec13c95bb0b561e0409b80f50e450a9e08c817d2de204640be8993021e042474682a70d1640ec9ab42a79d1a04640bb899302fa1c54153810920fe0f847ef8405078a0f1c4a483e10aa22e7c3448bb71b8a379e20d841d091d37161f0935b2aee24f25dbc5512b8e54fcb904b9f8aa21a74b7586150cd619a42ec954126b6051c2a2494982fa3a3438a83e10232264c83f8405078e0c041f383c50b560424087941b1fbe0a9c07a946f02ee1e343c08949173e4d6c3448bb7127935de0da92052e412ede26b83e1176e53d43a38de7161a2f7c9f6941f032240425dbc4d70706052c0c593ed16423bdc5ef4b9f854e1a743918dc5173e4fb4af7818b18152e7e5908aa101063bdc5db8d77173d3bde2e385eb1f7a21c2746c1191326043c07a946f02fa0f840bb878d0f021c5c1dd85ab20fe0bec2028205274e0f14add83850a0a1c8c6a5c551092e5c8a153c63f2ad105f60be8713054e0b1c19189929703171c83385ea946314ec7dc42a782fa1ba4389817702321e343c0946f026e03d425b922b054e26ce2d587230aa21254b9147258bb245b2128c25101e1194e306861b0da10e3e30a86172a0105f608c83db13260424082838f0e2a05f420e8139080a0f14457964b058e586cbb095012ecd05f61c787150232264c0828109021e0f6c0be8495027210141e2976724ae4bbca29438f82321c5c1c7866b083a264c082810907b6194c34a868f184204e4392976702f6565ca80498f961a156c6a047379576156c63b465382321c5c1c7866b13261074082810901ea51bc1ed817d02ee1e343c08139080a0f14bc397672c961a749778ef72e863514bce94eb031616ac76497712e0912d61c38fcd07090e3e38b83db02fa0e3c34a86890d1e123c20d923b184246f21c7c11921a2264c082810901ea51bc1ed817d02ee1e343c0907f080a0f141f3964b2ece52949778165206e565c2d580212a82263c74642c587ae1da2128c017030105f62f2811902ee264c128817d0e2a52b416381050212043c1ed901b058a194c51885870bb21334a12838e82fb094438a81191326041408481770bca0f6c0be84b1096a44748cb872587b604e4ab084048e472e04bbf8b7f07e64fba0bec653146205f46a585868ca71624391849082fb43440b48a310b0e17642668fb12ec21b44010873902fa1c92128c1190e2e264c082810902ee17941ed86530d165d0c34a86910b12161c2ec84cd287e30841c7910d240a0084b258250871f50fc8688fb10c4a1cdc392838f2ea5194e1ed81190e2e264c082810902ee17944d9841d096a11fc886911d0b0e194c0b4860f2c6605f401049b387b6046438b8993020a042408681770f1a1794868907f080a0f14bc394f32536) (ReplayFast.packedGroup 6 0x5bee482950b13bd5b7eb6f93a0ade3542c3c289deaddf1b2c4a88ecc927f0ed4b4349399272163449f49d58f122752b76d6d507955b8e3848eccadc30f7497844c79d62131c76648dbae3e236ab69c0a5026d46e63dd91b923b95aa63c992eaa7e74fcca09569187aa0bbc0ff568787be1012b13c10b115154b62d69626a7cb42f4b33533787ca4cda20dc41d083654b49f2846108d23622a96c41d08363d24a968f68ac97572c0aa87c6ac675cf44384245848a246aa47c299291d58ae0ab9294ac4f17a48058992ac4b40bc2f4502387de408ab11c34f2d21542e20e841f0bbe542ab0dc8f70ab6271299bc0e51fd113a6b33933709d158267088e16abef183430f873cabdf0ebc05a53fb87fe4feaaf6d3950d6e22d442084a8abbf3bec1458d72ab5f0ec405a55a9814a07daab0c24b0715539e805858aa97f0fc45c0543f8562457a52dc3f9275127264388fc326d5269620e841b14b5232e465943f139217fa465d43f0c2a1834465869692ab0aec12f48cba10216f42ff8781119525464a889a50d8225524a8c6b70d722542a1fc7ef083a106c246899ca86f394c72452978ba2151a930c9d10aca23da8c5c3f7252d425e1ee92f4912f0bacad792608f770fd484b40ff912e1eec07f4f89857a1a7278dc5bd0bf53a7e31a94368fdf1fbcab0841d08be3af23f7ce9f0836539c13f95a9287e0ad43f78f1b297e3e2437d943f0e261c547c2918b1eb93e26a738e9f083656a4a1f82bd01691fbe20d95a9287e117430a860d0d2e56a47c48f831d3e539c20d943f056a3c8c03082bb1d0600d431d82bd1e6e09fc30f870f1f0a44a43f7904724da091c7c3835d2cad3e26ad48e9f29ce106ca1f82b51e46018415e8f3705763a0c13f845d0c2a187cadb87e31f9244a485a8f851f125464aedc6e50eb556e618b896aab6f0bb485855778b2e082aa5fd4bf2aee3b5aa5fd5a9083652faadac2051f7556bea108342ab53107475f54e7883a3afc22e86150c1a1a74a7355a187ba4612a73c41b287d52fe2308eb2a87f3d442308f809d3f539c74f5059806a41624ecc7850f12276274fcd99083a106c7a884631ecd244e2e483eb1d3d24164ea861b0c1a1b24a1989ac91970914489841d0836123c465848c91fb0fec11248cb883a3af422e91bf120a232c1a08339224223f415a8e90920b029c08788fd066e2412a19c6b71d993b1e09691be93931c4c251c5d3287d09164e484a31d8e107c21082451fc717cc2fa85a2848b107412294be9d8f558420e8ec708be3f8c76f44a388363ac44e482450946118476544a3939210741228ec108d627442c58871094626b2122c41d1d7a3b54ab0846308ba1854306869d0d2e3bcc13f87151d9e358c76682bd05760ad43198ea31d063a4401a806128660912acbc1551c2d55de22e95198c2a183434b54e7a9ce107420d9518aa5b11bcada55199b12117c6c854e788da539aa81d5192b654b8697095bca6ab08b4117879ea6670fbc999516d8b724d54a2149c9939227448b68fe39fc63b528b6d16d2ac23b24a8189baa2db2674a96857922d954b64e489d094b7029424749c9935a55844e4887109471f347e194630946510a4e4c99d0b721854306841d0836162c2f685510b8617142e389c914b655dc247952d0919296e20e841f2a15272652d89c8aaef2754b3088daa5c3033c9705419883a106ca0c5569829a56caab0c41b1d613f8e2fa85f31fc555263e7884b09cd551e1ed840a94b7107452d552d814e1a62a8ccff72885542e37284baa2db106c21085bb22da1424396814d2a2545b620d842122d95426a969442aa07137426f9512a9cf107420d84671e91514e01b94e6a2a718b4237945322a50576380815c8d03195423586808d531a94354832aa9ff019c8c646858c5e1a12a79c1e123d553c674282971ac953ae1ef92eaa9cb0f5c35c85ab0ed5536e1ef948aa97f52fc7644ec5a9a62dfa729ce531c8a146c7624e538a32145c7294e11a9ae384426e8e1ea9af138426f8eb8a68b14249a2850aa9a719fc5ed54bf9d96119475e54ad8b7617e2a47c2951e713fbe3528fef0d9151d66178d430cfe3442122c2ed052a0912a36c5e50f2551962b7928aa89f0194a275453903a495a609c6b70d7231aa4a3c947182551466159273986e1d4460449478d12251c3125157808a49ca147c28f22ad4a160229284a50f0e8c09c474387061d0a83dc46f250d016602c907a9f97199414092031f9642c21a2d0b128420d12a1bc2ed048909a602c828d062a09a2a16c7d52b79508e3258fc4a83706049d48186a81b1adc0be4a638d721b0453153ef87be081a9f6c6670ce60b0a134c65904d14faeb05829f052639f29ecc03928a14dbe0aa95fb2b954d5e36b9068a66703e4955531387ae1ae40be52ab8b9216ac3c496f6831306247e8529b8bae0fdc1115295832241c41d495fca11b00ac319842aa0b318ec8464d7580ca00e482c429b85360a3c1418d748fdb018418b91290fda0d1293ec0630159495e029828b010d42b633290aca40b421c22451bd9d063cfc8d9c3671c51466603480b0a2db16ec2834d1b87be5b5a637c5a10b36141a581cc6f0d82346a57ac3db040a101a571caf51606157c57144cf8b8e133a846d08d085943a68748c10a2bb0f1c20350e9955201fc51250bda01617a283fc3f729fd))))) (q (q (q (ReplayFast.packedGroup 6 0x62c9a9495385de0bac744494b867608cc11a83350682252c4a983f52675586e48b80cd12b12ce61a78b38ac0b027412682be94c703440678b34945f298c51786b7146538a61ec85c9281907060e08d571cba072c70341c1838235440e28e28838307040df8d80abfb573437a55fba01a005252ec27314b957de820886eab9b003c00280eaab7357ecad9559d82ea3f12aa1c5b11069164e253859309cd54ce1da9652aa33064c2ad9728aa171b548345501821a47b2a7bc3fb0216087a876c3fb21d953be0c586d51539536e1fa8fbaa9b3156c2f554cd87be16f495a94470415529e2f08faf844a569c7d7548b8b8a4b42a3dc7570eaa1892a24c55b28fd511e94d9357293150be2e48b76a833171c2d3878528171e949b553df889630329ecc5d50f1e0fe43bd40ff81fe1b729ebc6f729b14f06087951ea73f109425250ed8bae43b40068222a6db57f410b5367889612f29afc5bd273d13a62d9815b09d141b60c9906ca6b71bc43758624a4db417c8e7848c84d700a41428053288e09aa92bc6690e4e189284cc665285e426492b489fa4da1c7c3f1889f0ea54a7e04f8093004144a68f09104a0f70a2c894462d8c5a014c149929f20f54d5e05d803f00194c8e11283bf04193ff616b947b1ff91a6e333869aa60f1a943388624a5ef4aac1dc817ca5a3169c2f54003ab66000ca314fc78b925cb42f4400d801a3f1a94ec00d29b541fe006907ea4c30034bce5221801a533249ec00d127948160069532a3af0034a7751d3801a5c3a8d7c00d29ed468e0069732a2c70034a805115801a5732877c00d23a543ae0069322a1770034a5350af801a567282ac00d2a8540c600691a2a05b00348754111801a0442815c00d24413ebe006948a904b00344124f89801a4db27bfc00d28153cd6006902a9e2700348164e8d801a4d6a721c00d26cd0a9e00682a68a9b00342a64e0f801a42ea312c00d0c490086006802099af1e4c0c7495580762552628d44925392ee627e9054803f16ac2e3801e976f13244efc5b11d19276601e843693ab3fcca4249d1916e1eac4c949c58da643bc28449bb9376312435b8c5093771b0435c8cd6933b18f44ce49adabaa2ee24d2c66d056a559a4cec7150d9526360568039041d261e32a916292cb25945db4975829a4b424b5c2b10649259690287e292bb00e403281db01591d663038758926b13342b6850690f700341828301017621ea482c3f92c3d22361e483c307091fc600680e1235d194e7218d5f037e383a30fc00d27b2008406d817e8c3700243f842a5854a359c1458e94854b0a941468d5c8c2b05b49af460d8a463afa251c84b107d107e2ee88fc883b16f49e042458d920c0a006c00d1209006e3c3801a8457171c9ae401b87e24d5a00ac3f51ff9003600d83dd0946274430a860d002a003430f950b083e24d43ad903b04560fdca4a87a31fda2234afb825f083a194c81882448457257430a861b126a187c30696c7002a40ec11589651d3225aa4b2c0150c2a24d481d822b1bca56e46f94935803608ac30a801507ea3ff48af801b083e23de1ee93aa883b006c37d82e3045610747bf8faf1e6a3c4414087ec9197039417f44218322244a20fc4a32a16185430f875b083e2744210855124c2586c882899c883f128c4e885ab119608ac20e841f11ee261c83389350bc212ea4aec01b045610744ae80e521a2401a4aec4a3048a27424a8c3d52b95253e1f994769273581443847b98f72246e14a829905023c4a46dc3b127ad091612288cbade227523f7c10f0651194e4ba87331375007e3d2876a8037006c3298ecc8037006c46d895080371ac400d84a313a208ac48d87190f02232c3f78551003d246e00d9518803f08ac20e841f135a25742c685c30975006e30d860d2dde006c25189d12de2091200dc01b003e0f7c115841d21a2537a00fc00d0c1a506412e8e8309462744a85891b0456107400f8015083e006c25d90d12b1612fc08785c3200e26948eb8939222a4bda4a3c0a50271246e3c0822b0c361834368871913b1236e115861b0c1a4f7a465c98d0d82253a251c22b094522364c389df0ea22712311d2f71d0508ae4b289d1045616f4983441b8b6213240ab8e8c882307a4105422b935a246c46d822b002a006c482896513a21e44993819507ee1854b7d811f025a02d4306841108ba106c387971105721a72208c015003624144b289d10f224c9c0ca83f70c2a5bec08f812d024240ec05a84110e1e5c4415c860d120a187c311861b1d22358c1458946882325944e896fb120a1bec38e82fb1d063b2c812888d1ac508ae00a801b120a25944e88791264e06541fb86152d2a5bec08f903b078e02d41ee88cb0c1a007c00682ff02720adc8ab81ed016206c422e8dbd12ca2744b7d80d5019640947488411045642bc03088270f323e2409e8e469f13185430f875b1c0e38dc1cc898691b7186c306800d003603c43688f89120a25944e88791119602d438e910b11b53e26482896513a21e4446586150c1a04e405a871d09163e22983c90512ca4c1c4e856fb883a107c8534965920a1ba448296f12df61b542d5906907e20fb44b241199f7602ac08c49a58aa22694b0d571582aa3852b89c5970a9d5c461ee92f3a5e60652b86c3ed20d15c2ea738992adff097c180442985da10a247ec10b11f9) (q (ReplayFast.packedGroup 6 0x4c3400c8013016a09fc1db88b10c1e002c00e86210e7525160f685fe926317fc80e8917890246fa479c5bd23111e76018969e8c2f465c2c24013928a004c30b800b003a188400c879d2d8e23cc1da83af0eb608d43c089831da625c4973818525aa26a44ed48f380320f747ef8233046256c211ac9e50031004e4a2801905c6004c00c83dd2dde08d4063878125ae102c1fb891728c61f2c479898312623f04aab89da8e77060439d4b258b7616124f2c2e3002521ae3c69466846b08d411891750031208e2d4891285370a6c78b8f05050a361a3e0c5bb0af217da3dac5ab28151cee39d8db48f3b0f7cb774743831657d231bc57f2101180e266856d0a91144612794a088ef48ec022850c85433cd481b428f84da4332133d00d1649022633f808108ed01d6163803b058100ce03a828f1da200cc1c18267257a0222133c47b1f9900ce9328e151d6200cc03a827f05760abc15c828f1ac63a447518ed1011211fc8868e4704ce37ac03784b7110a3b3c28987c080eb49646b1864324d23b2415092751c2a0734288807500de01cc7488a03026e07c414589e48a2349646b182a124ea3854013864324d23b249328eb1011211b4768863710461ed4301828b0a21180e7648d631c2a469402992831d210a8632192591ac649a47648ea30542074430192651d620224768919b00a614462888e908c0701bc0398a03026e07d44f2428f85760abc15c8d631d223a8c147847f221a391c9328eb10056099c6f5806f20b62214769851310d50a3e15d8d63055e3a4402982b91d4609fc76492a724ca3ac2044c64304623ac4764860305760abc15c8d631d223a8c236802b01121ec43d7900f1f9241ec1478ecf1da61c849838ecd0c66423492584db0e863852301c603201a3a42301cec91d6249646b1846d25223854029828b234a31443d786031f92480c83d8deb096e3b3a05bc057016e1e72abbd577044535d601c8d750042050c2a456fb8d9e3b9a279c4a109e55bc63279156a4cb012493256b9837e5a7e09e87beaca718f436848198d82206292fc37d24bd466e015846d23354a9e23692a6a91f002400281b68f2b00ec3ca53cb9326402ca2452578d6e542265dd48f1d05080e1018cba87031b8c1c0459f8b3e4f2a115c787045541ee029907a846f08dc92b544f8072513ab09c3dd2ca524d62dd8934a9ff0ac4a7f528583ba4a126bbc5cf1aed40ae1e3902a92ab190c4aa54e58f1253928f4d4c723d143ae2ec90eaa67b0ff499e526187c6498249ed0bb12790da61d48368aabb18f4b4f542787f6584a7f5c3eb2ab937de2ed947b0ef525a66198787186d2566266856f27bd004e4ac942707ba3f7c11a823105fe5ae4072861d0c1e1b244b482331fd60fdc0098df70e2237926fbce9d062a37dab77c235046e0fe41e556b9846a08c41ee82ff018e3f7c3589509122d595e0679508a84f509c4ac562f87fa0f2ab0fc5bd2635232e1f288caa19f0d3c8675487a90e58e2861c3f921853a6630e860f2c3d37ce1a796b89bcb3a646f983171bc9586e09682feabbf15fc2ff5455ade20062a13c3f52de14f2e2d084af0a894f260bb8272a48f0f44a2f5129889644a2881c573210143fe0f081ed0a9143f636b8a9ca16f1e149724e278ab251fa70cc575220537c606392dc9b6b08dc1189182939b17549e4489191221b724a9c5730bfd0bbe4a98dc305de0bb46da42d5869e0b524e0c5c920e12676b1c962f2741235e2e38772900f15849684387891e0af4246421b87ae503200cc01904360fd41c383af100d0e1e1188019077e086c11b8385029a0e1c39683f90c1e188439d817b09fe235c3c085ff12e326744e648d7aa26245a10dc01904360fd4403c969128a0cbc4ac43119176203418887728437260c00c83f512d237c470c85cf00320f9c4b88959069e0cc446b96a313821f6440388f303220ea41cd83150435386600c83f913b5382e3c1935c9be300641fb89309383028ca1349b7859a423a4d4c751138126763c289da92c317ac80584b88033256400c86c11351197e32f897092975bbcaef40199fd6252c00c494d9c4e0a3471d401987b600644b8861704fe183c1188233210a1a6411a895904763a24387832f064e25a232fc733136d006632f894507be0f6c00c8e0b122d006630e8233001608d4310823100324f2c05a894d2cae2674074812d1d523a2474b8ee5064a37c41b1831512c1382e1ef83db0016007420182bd076a42dc4b8860f0c421cf411890ff12b208cc11888d711e6054c7068e0b1c320bac3858db1248e04b46ee465f87be0f6c3078233001600743108231128a0afc1619427216e1cf448b88f312e218743078233046243f40a98e0d1c36014c365870f0df6197c70e494b9fd6252c1ef800b00320484074971ea84f08cc11894549297509c4a5494d8c3a25324a5c94b1289509e1ef800b0032048407483db0c1e007431082312df64f2c85b873d2c3636c46e394271b695bee1ef800b0032048407483db0c3a0af44a6c0b5133a18841188dc31d523a244a99657129a0d8c77256f1846a08dc1ee83caab2f1584acb56ef852e0a046be53eb84763c3a743d3eb2c163a541428e869fb3062c86746ad8f9a3f0c3568fd91cfd5b1e30e860f07ca587e3648fdea63f1d4498f53b38ea22ce29a9c34f27654cee2a285470e8e) (ReplayFast.packedGroup 6 0x211447585b7119215b420c8417109e24ac47d89bd0b9e20e43e595b291f723242b6857511da10549ec853d0a7225fc0c88e44909f211447585b7119215d42a884130832139c42787d511ea520c42248eb908a23242b689a10b66104c2a884190aea240c475483390662362422c9ab108a2462251c5af094e128c2734845a56e031c782938f108920ce4d594e7119215d42b685510826105c41988ed2b6220bc41e884d121a4adc06385b5094d21362098417019e16dc2534833919215d42a88413083216bc419884d09ce05349739455123120cea7388c90aea1544209841710662104ad884a7018e033c95b88de91a7115c05648c9a7264d844d587e108264c1c4ca8ebb11a6048447d916d11924a7a469c4130fc226ac9b089951d761e4498388d322da2462469c8d325c2244275dcedf1d764b5483084371dc600f42388d6e932b4d844d587e1121245b49da8994a5c3104c20b92e0908b105c20985b5094e210420c8845225f44bc49952779252525447548fb8bfe1e444e948c98826106420b890b119251bc47d85cf0d6e49da293c419082a149ab63d5910d2d5a7e45484b72ea1180e2e88602ac7f146ca4255f5938640d62ae88f49e6b0f9481a80df0416039c79a55ed8aaa270a292d1630a4956c6209841500fe11d2a16c76f285955263ae8ed28a6710dc21a80050a65550e01e8069015913962098419082e16bc2aa84a509461392a93c15f13b54bb620c84170b964bb497254e78fc2266aa43c44b110550b63ae87511da5218643084e6a80b112c60695412aa6134c26a87132d8a25c4219865ea6b716649ef47e18fc22364a3794048a4f458c4298526936316e4209841912070554aa494828fc31f84481935b270d240e9ec87470f1e1754481873f0bfe15442b9857f1362062c89c892b12525154a16884e9363106420a948728aa26844d8852b10a653363e695bca90f106420a8847109e21443ea852b2b7a268aa2ac5b908261064273937582aa23d24ebc84909cd1f86090937507b25014a4387e10bfe43043c087910b32166ca2a89d70b96274c8b689a3220a562c80f956e8fc315cc2bf89dd0b7207e44e188f50b961f82a43d4050bae1cfc4dc547b8f220652a02c90312654dd64818933253b3c1448c516d8826105c8b6452f883210543a8852e8fc3106420b88390f96520c48c45958832105c2ca87e1042d240e481929ca6af112c934c7fb2b15240e3c78903225f173c4ee490392061e3c9ba92690832105c2dc8839106a1f2c3ec95b320e244bcb1d8988a25f104c20a81c3037e3acc75f847d1ac926d67bf850b0c965012481d269276a174c9ab947b225e53349348419082e17e439f85a50b7a20e441a9487115a22fc4da83d307b2241c48888df123a4e5c9ae8902936b51549ca89b4a99b49a4a53c78f0bfd44be93485ff0f1e49a42e185f90b3616642e685cf0bfe271c22591052b16220c087912ea8f74d5c93485d321021cfc2ff85a50b7a529c2e7929f0f1e275e4d783d90826275ca3d88dca94f104c20c841710721f2c41d88ad290e529c9a78910a94f0f64ade939511a5521e4d0890b07b25152a3dc0cf2bd9515620c84170b624f7641c88ad27b9511e0638946a817562c3bb9104a7bb274c9ca89aaa6eb49a4840935b8b7a24629abd26926c14c1e2dc85b512154a9e35b9442a53f1e3c48e529da4d217fa8b6c6b722d94a462da89aaa5071e3c2fd52698afe49a447a52658b9a216693288590fc2253a934c5730af249a44e185cd1372106420b9542a4d315cc93485cd138549a642985511386499620c84150326149a930c5dd264909ae1cc826aa4ab093c34882c8a497259c4a251af8b7e183c28751a59f8222eca4351a3a1da466e8059246a313092cab151758f12598277fc5b50f0a5e5259cd2fd1dfe2ce28b1c417083220d20bec3d902f9343e2b0936b13be22dc2c78843100d3196687855f1a6131260378884965b319462495d51659450e0af87f08813102467050b5850642d20c0c03f044e060288ac5ed0b8e17245ef50efa9061584a7350ed8b525e52875c63d0d3943369ee96389dfb0a2c14b8efc9997523c92a4a5d94ba332a85dc02102fe061406f96d6a15f16c41d390ab869e4dd2846c6a52c7d41fe0f283b6a0b70d9c8558246a0ab04b4acf4795855a1e52818c6450d4e08c2150c299048d002e00582a09aeb002c6ba502d8016529a6fbc00b1bed3f7e00593569f9b002c94f4faf80164c1a7c4c00b26b53dfe005947a9e6b002c8764f178016511a789c00b1f5d3c1600594cc90f7002c43d47f180161fc230fc00b0c3d0036005800c9d33002c94e4e8d801641fa6dac00b24c124f6005893c9b0f002c8d74c518016468a4f2c00b22c5276e00591149353002c8774983801643aa4b8c00b2175251600590ae9037002c82a473b801640c232fc00b2059044600581108c4b002c7c4462180163dfa30ec00b1e69183e0058f128a9b002c74642a780160a9a11ac00b0a9908ce005881a8463002c31240218016008200cc05d2285004e3589526801708cc0098231046a1ee4005861d0c1e188400c8fdf0e2a1b22310c3bf28a908d6005840128a900762cb82228017004c30782330c4208c400c83dd2dde08d400580b5076225c439e89451296197c2bd85fe801708d400c83dd2dde25c400c83dd1d32))) (q (ReplayFast.packedGroup 6 0x23445e848e1958e4ccc57e48dfa66632ca46ec7891a79236e5d88d4091b35354aab8c9691a323244378fc129aa32ca464ceff1a4521660c88cfa90a70fd45e88c77067616ac1eb8cfb0322419cb0a8a9d18565bac45686d50d2a5dbc3b5484f98ee0cec615484d99660cc463b484ba74e09d403891ec908f48d4838484588461432009c5ab003e004c5c0483f80ae03ec06cc7cd1f86036241dc3fd032920de3c78ea481b305e41ec85b92b6607fc9ca813d005a03621cbc3f31f8222ec1cb880c90671f64b1d447784b24b2c23b47a78f2253aa251d6332921105e3f896ce82f3105c251951b11b205e44d544a38f4e24ca0bcc179094616b49704133814604ca3d3c179094616b42e487a722c633da20bc41713b910662a893f0882f128c2e387a702f216b420c8417281233da416c6eb1bed1e9e3d384a30f12274a3d3c4a30f0a2ec44ee4595899a5ac2239c4d329e905e62398179139d10561fb85dd0f4e462a0bcc1791231104e22b8c0c82f3105420985950b7e16ac2a88419082e47e447a85650ab6266c4e181791266172441a87d920e226122cac83311e9104e20994971371104e20a8595135616ac20c841709b62114209882d13ba25cc9fd83d30e6624cc2e48837281a22dc4e993792b42256a416c4db02da384494588da8827105426d88450abe26ac2d585510832105c3699399107e031c209882d1071104e2d58413082e20ec253482d8b9224ca2cac4150b2a270c4169497108b270c2a989b8905b156c47a4595905a1e142e385ab0832105c2ca85f122020f343968769107222b22cac82d082a26e4a4a8594907f4ff40d4816d27323d0c0f880bb1f9a266a2cac1bd0f0a171c2d58551107e05b47a19399018e0ec40f981f7031606ac01b802101be21141f98594908b104c93b8819124120fe3c285c70b56106420b8839115a4dac4b9482d882a23d42b2882d106715844dc48318ee21dcc3a386d526ad20b64cd882d12661774273482d8f0a4fa20bcc5dd099a059c0bc8221281e1884010845324c108862ee84cd0b7e088499191a10c41105620a84a30b56106420b87850b8e489a3f0d0db27c61284307452f831635da20ac52f08291e9e7ef8222882b270c4ee84a3082a17242d58419082e489c3c48bb113a516ce1fc878d2031105625185ab0826105420b8933227226ac3d385b30b161e3443889d3107a4d3a3d3d1390f0251a429e8ec88b6751a429e85431ef514be25192910832105c2e2913e8a570fdc40d421f87f6044410f45278f0259a2292c60f22e5139e1ef83f71e2513961fb801d23f1128e23989ce88eb09941d044738f4e136c41987e10a4a11cc23a89c7121e139429344758a5e11cc29287a708ea24742de92b723f2031c0a689af0826106420b84a288eb1e9c26d88330fc216cc23a84e5a69a161223ac52f27b21d1c23987a70fc2104c20c8415082e24242d88bb11216244435b84a509ca20ec41f873310a220c442589070a5611d427393b7037e237a2d9c84f0bfd14be2398525109e1e9c3f085510a4e15544cf935f1211149e2398525109e20cc4e3935f121d11ce3d388330fc2149c4c895ed0a4e149441989c70a5e1e9c2d984130832275c239452f8f4e20cc0aa815b11de4edc4b644738a4e20cc29289c70fc226443d385b3109e104c20c8415082e20bc2398bb1134626fc35b867f094a250c41f9233109625b40ad84e68a4f1494297882d108a1734293819f1311149e3d385b30a4d21162e687a70b6623b49ec482d8f4e1f842aa899a8a5f213c3f0882d124e4dec297482d8f4e16cc29284130832105420b8555105a14bc49b93d90e8e2ec4494892f0d6e1294272883b0e662144491852b276e065c470452f8a4a213c3d383f7108a14bca3793a9135e23744bb80cf109a4b3c96e48458fc25a7c20a8ebc905b1e9c29284db0fc2104c20a893313125a7c5d8946f12fa26044688f490d6e033c826928f1ba914be3d389b111f114963d388eb0b9621642d9882d0a5e1554422852503161d4494d89248a5f172c8b188530fc2249c94d818b0a5e25e2416c8eb0b961e9c42c85b322c61f643f0882d295e25e2416c85907e623ac2e587a70b66458c3ec94771192211c4168413083210542aa8475108a139c03c818b033e05340ad88e703de0ec44b9485990b223ac3d387e111fe262c48585550b7a23ea47fc85911d6213c2098417119220ec25284a70d621b0406392b711fe0f74430d23d032921662d887a6909f20cc4e1884f123221643c087a70b664bb44c2484f8f1e07e42de91f9029a2774475884f0f4e16c43f084130832105c4cd855510c123ee3d38413083247e40a684e71192211a476c7470a4923ae41989c29193106420b85cb10711e9e3d389b913ba1e3c2dd91868a4b106420a852490b31e3c4ee47a79066270c47588c90f4e213c4dc87e1292e266c81a893310b223d2475c7a7123123263d3929c909f20cc2e585cf121e3c1449647a78f4e213c3b789b9225e16ec2bd91810832105c3c087910b720f649ee47a7909e20cc94d818b1372270c4c28bd50b9614bc3c087a711824b92427c8330fc2266c4e188f52bea172c93289332536062c2dc8526908b172c2934833908a51bc4194845908a23242ba884f26ea211447585b7119215d42b688ed125623ec4de85cf07e616540c8897e909f) (q (ReplayFast.packedGroup 6 0x882614c3c72b4e383a5dfc5a70b522efa5f2c5772a6d2f560d5932c973309941cd4b2fa682447c4824b0bab2250f253ac4570a95293e3998ba893bb069401049d781be0bfa4e9c78914e5273e3c48bda938f1e1453b49c38f0a2f7a4dfc453091d26f69b58a4e937306940af81f29363112c24949ab8aee26aa4d7ce0f079526ae0108fcd277d268e87b81ab2a8126863c2878914e9267e17f83030c7a4b124cdc7850f122c2a4cac73315ed0b561d482d484435224110498b8cbe06bc3108e0f102925de03780208c2b0f9430a47ad8b921eb4a174937802200140c249238ac234ca3c3c7871a812326b908d3a909f0564302423f81ce008211ec23d047e1e623b2d0432a6508ce1198a6f0eca23244919177076a213a491ca6f119231dc19f8d3c91bf0ed48bb48c98eca08cc53783dd2dc21d7446483f5275651ec769884d068230aa464c765046629bc464879125ae248a464d6e10eba3b4c6598339109b34fc97f8cf88ecb34ec53782330eca213446488df203e2ec447c893716ce53b4bb1898b1a8124de5978b89131631e246fc3df2756213a464ca6f04661d9442683f511be0ed4b4388c891bf237c5f2833f1851237e1a0833b18e91d9669d83dd0466237c3c087652a6623e4a9888dc8ecb29bc4918a6f07ba237c46e8765046625dc3c283b51d4e32d45b48bd3285e1f643e695bd1a49237e3b288df203e0f7449b48df8eca08cc53788df176225dc5e88d4113162d9a46fc977132a237c6584995867234f24c5c5c90b5636dca3181252f3125de3d1892399660cd461547659a761d943c087852d2a35023b2c23311b214aca4b8765272e250c481c6d31da1219e16b88668ecb08cc5378923292e25e448185c90bda21bc4388fc11f862ddc4bb8cb119561adc1a0936b0eca2fcc644872d076a262a4c8c7272c51262e0b69560843f56f48058efe82230fec16b83e511b2262c10f811113525704112498b8346057cabb498987a207fa4c2c06503752606bc78c7492ff4b04b2647a387ba1e8a4bec57b295925e62d885b51a3125de5e0942f194925ce5b294e5165d25b67f9936a92b7037c2cc89db1352052a41dc78d1075250e66f87331a6125063c693c691932374537901f119217245e78b8929522c72464c8dd119124de2d58b671fea21c42f689338b922f42433c6f7267a0052409c81310cd1e663cc8866925f16ac2f6892da0124dda495c7cd1e5d24a61fb968691bf237c5e8492796ee24968a593fe924729bc42685ab292e568447c8bd1196650bc07c83ef1f82507c437894121da348a490c59729b924769bb8c7692335744ade49118f263b52487c7810f12063a486c16d03e523660b580e727dd227637488d90e35224e38f86dd8dba224c43147a18c621cd639a889d0f41242e1258fb691f7052c01041798b7a3cd205bc179016d000e0bc800282b305e40ac486382f2218a433c17910cd21960bc91608c0b05e430247a182f221923ccc1790f411cee0bc879884672bfc39d82328dd711fc38d42339a4608cc0a78b670dd629bcade87cb1f82407c4e683f50f221ba438d87190c7a2f4446c86d10d5203d4b1c8d4091b3584c86a8015056659aa375cd2314de56f43e58fc111b22ec43758bd091b329bc067879107ee4a6c0c5819501de1e441ec901d276a16ec2a88d3102aa4dbc6d883a5271a060a375c8d919fa32d41f594b28467242c5378b67029e23ec69180cf27b212b433787810dd65a5436780ef1b86131c3b182331b8d242e5b38d2314de598469e49098b621cccb50490787d60644429c15520b91cee0a78853261a1cea47dcd3d0f06350239dc14f120e1cec97392b70ba61cfc69e83f51a4634c435b8ecd11f61b3c17b873323ba0de466f473b94de053c2e983f525ce4adc01f83df0b7a42042c2919709e213fc27e90c7094246bc39d94df05ae5724501490794de4e3c48189071a811f763ee812a920f34f4ac08cb292072f3c19c8b9883a705340e948ff8f16548a47dcecd229e3b42447d28f0f3644f2429cf05029d20e62dc92fc902b1284adf41b7aa2a06da0a7c14f1a751b0e3698edc829f053c80f8852829f214c0a785e3102a139c361481597622d9c5378d3d22ea348a1ddc3af0775053e4298a6f15fe053c6a085ab1a7a006c659414f829e0f7c1fb902d0d875c84265c5831d91053e47c8d4111f632cc17185ab0b8e17b44388fc30f9a21bc45d86fb07e241a43b886d916ce56f4a3194832b663f44a2180c9029e18c438f86c3111e2054265883891f716ac2e385ed10e21f345b393f52b7a319a47cc7851a8123be1e9940c91d71e143c48d3e91a30c64095487d82f20f5c1f985ab0bda41a4437887111763f0ca4282c50ed61c7c32d86310d6a21f2429cd3b11a22f442e48853176223ac993878111de2bf457486b725ee23d607a93d691df16ac2108cfa91d7172469e931318ed214e53788d117a2214c47588ed87be5aa2475cbd90b9223ac63c93131a7d23ae2e48785119331dc9898b652f1e3482429caff07ea23aca75878110a60b5c6a095f71191214e47594eb0f02214c6a048eb91d635049938781288a2d9a475cd410f0a2d9c473cc7711c35e3c69148db9fea21c2468ca6f11a216ac5e885c911c2236c65887890bda21bc7e09071192d236e2e485ab14de50bc7e0886f11ba17b2468c8db14de) (ReplayFast.packedGroup 6 0x32245024ac19bd63a447418ebd1f963ac2502c5d9097e46fc355820b21c2153c337c66f21710e1e15b933d060508861c384cd044210041da8a05158256fc501809525ee4f7a502d249070d18ae4e2850a870f0e1c11084010bb20ebc1da95c10d2a2b042258495091a02845024227912a573411343878c5613341108401076a0f74a738ac12b7e280c15b85d9089642341c354e78c564926110840129ce0ed4a9984db04fe0b8c746824d1d923a0caf682bd007a3b2c9248eb0abdb5c7c6b180431d6257262369242a9cf08841da93c6a65b093c1614e8d8bb2088c0d6865e8c571794315879295830f742ee918b044606b4a73918b2e3e02ec74680432a7d18ae1da82210c5610042ed8ac12b922f34adf844b265a152c26990caab930ebc1ee8a03012a0284ae495d189aa383c9ee55c99406028483b85e5234317048d080ea95830f748c58223035a2b04a73c0a1056e30a431080bb05fd2b068c583dd2e3e02ec746953f049a539a315cac11d9108861da83dd2b9218ac26685bf218e0884106823f2b7e440604a8a028c570ebc1da8c8922025744ae442699da23b2c7488deb0c5609a2ae8c695075e0ed422593df092a02841a490e12b7e46fc8fc55c987ba0ebc1da95c90b7e52248638221041642ec26683b5082601acaca8a02ab930ebc1da95c0979750243d68d4b179550265cb9408996332d46589704928b176411181ad128957063698ec91da25c644ca8ad2ab7f2f349ef5101876a0ebc200910107ba17943c985db2b7e13342df9489218e41ac105820d2176025498396bf2a520f2c7bf82f30d260b0aadfc4010bca1e4c1d783b5191241ac88091050eee3b3cadf8e90a0d7176c436901b20d556fe13f95b188ba112c9178ebca2030f742f28ec9158216fca4490c7041642ec3c985db09ce4c1c3bb845722024c92560d71915814a7e801929f060155deb3e8304aac33b5c1468e92844f089c0d84ddb9bb6380aa9bc4550cce5622570cec91d6238545708d62aa674f1cabd95cf2e3d54c60368063058d53d612682c0a9df0b5c1ee93312005357e7658ea305223a420dcc1b91a9e357c0e78d64a11b539c86286472119539e0218433258d4876303921ca9a312dcafd54b385ae5724057803b2ad906263ec8fc10f9a3f0c4378188a947582476e84e31d653e3e1fa82d707ba400c9f886a90d9101667658eb11d2201646f54de19bc23e343808f969bc31bfc3838f8e9b6737840928db2a58f4b1c1814ae38d4e528a560c5e515820ce4571540fa036435c2a553c7940641dc687d5cd2b051b7e2ec86df08aa260c2d095c3278e153a547ca8f1a1e0cd4a0c4c91993e211c6484d0fa0d22a8c3d68acc992b01f4b054a8fa81e2a3a5cbc58b10de3f045c885c920e2321c6878c9497232e445cb54558b925894a1754198f0a2b3260ac7851829503e3c28aaca8132b1455f941915992b06562855f1581423684686c8a80b35e41468d9a954b1aac37c4a75a1ba01ac53a4a8f954a1eb454753fdad92488c0c253f1860a192417f53e5899a32229eed68d0795234e9ef88d318192e465c88d0f15254f1e93182c6a77f134cb46952904614ede3489698a71b15dc9ef537f991e32b40ad8b3aa6f716b42af93e4a6eb4dfcb50436d869e054c1b6536188e211ac6c4535f8aca3f1a228c4510c49201e403900b29054d5e246803d09294d3e37493a49adf07846b7534d84ae1a3ca68533d806e43128e0c44b02ee47041a4532d88965502983c4cd0a8a01cc89152f7912a06c400b80eb20ed46462ec84cd0a8a11548c8893ca5db087c57752e1967650bc59052cf96a6157c5b152c5a0923a0a94ecce7253a34e2960c6430d2d31e663c8a1aa46717642a88ebb143629dc91994ef19494a7e02090bea53b599c5b849a38aee268a5e5cbcb1756343c55151c99d7a3b2c23084691d6200f46b14a05a51610f436391c90606573c502434988961764a02862102260d22948c03d23c549de257927ea4cb281cb338a4ca4c34a04181525d807a011c0f84a478bb244fa502cef9097927c64f58a0513e2054c523523d892a123c320843ca46b0b5cb1752338aa2268cb794db787ca08fc707816b041d01de03b8db704ee181c21e518794d6293468789f4a2db01ac81b516387ca082a8b0c5c92ded44fe8f0854e930f3b247588e15130e3b2a897c79b251e081a4c5c359275925164c589449347112c4d15101979a12fa852cacb0ac232b2821ca4f179140d637d87130e223b347648deb14063b2c3148589214a11741348e90a01333645778d0f1a393fce4fa906714353f364fb856114d93ed62cc925c9e6b29349b58a6a9e5f29ac3998a4c9d773aec5354f13949a50645354ebb8ac227d2722d6792482124a6edc1251bb537562c494070a8e2eb47f24db780ee4b4c248445981be116269fd195181934ce26a86ef1a4a168c2a784af1305343e0ab8d0e8cf71684ac5445981ce1882062c59b018909c622c82710cf51cae269872a9a4b46542a74d199fca303267bc0df13bb06ac4ee423f81be08fa65acb0d0ac234e2658c5d907e617242f28c89196217ac49d972910de1d1c0c59493223a153a658c5d904221544a49886f222932ae3a386d501ea46b2652c54b0e8e4c1407a955299130f942cc84d51f6a082c073818498f317b42ca886e84430f9486394890cbe)))) (q (q (ReplayFast.packedGroup 6 0x52c7074067892a123c320909080b3234c02c8067274e3ef460880631b6a4154b6583030e221c548428c8898233ef402c8067274e234c225878107ba17949e4971f17de488cb6490dd00d62564ae78cb1054a1c4c8688c11030a47e27dec05900ce234c2f2908d2312018c1ee9495013e428c86e958f05fe4cbc7de8feca313019c846806300b20f7482a80ab2d96488c01c830305fe2fbc1e482db239a0e32846c05900ce4e9c469845d08964234874cd6305163a42846cebd1d22448481ac3391865019e469844b0bb2117402c92f723c240d437d878d187641dc501908d23f2513c4ac938d0a9e567c033960304d140d6469844b00b219bc2bb8a031d8a0194acf90769d8b112c9e34db58bb20f74a4a89a30e22563a608c5d9292a268a469c5e500b236d469988d30f264f243c083dd2e3e358c5f78cb121ba0a2c0368e9097df0fdca4a83b70809234e02c8db51a6601646da93430f1a1a7c3c08d631d960a942d58bef11a630425f7c3f9292a3a34b4f90e923922fba350c60b0d4137563808ece9b6b01641ee8a03082302cc83b8037015e003c0328069237e554c208939c982330445f7c33917dd34ceabe949501652dd65f787ad16e932c62d58bf70f5a2dfa469cec50f5a2fda110d0c7047d016602c83dd044210141fb83c70f02176422594f50d2a234cb64953110f61c4487b48d38d2a112c2ec83dd080a0fdc1fc907714064bdc25e908d015202549ef84a10416183c11f860b1b6a40dc2d586d31a6632c45e548158ce646b202cc3dd044210141fb83e7078e1e042ec903500b203d4911881511a6018cabd958f21ba047c36387110e2a478c7f382ff018643dc1568455127a134c2d185a51baa15c402ece471d223ac47658ecf1d92017443c4dd58da63b448b0904291a70f74110840507ee016440a86fb04fe0b8cb8f90dd00da01bc26b87ec902b0f74a7340599406234c04883dd044210141e3933d206a17641e285e500b245f42b893ad00422054250939b231212f202cca0311a602441ee8221080a0f1c99e94f5206a1764a0781f3276e10e46ea861d0942130438980591d913756110940f276e17942ec90772aa6115449e84d3234226e411f48d387ba088420283c714064cf4a7a90350bb20fdc1fc87810bca48bc03494070e8e234c2a891a691a701a42ec88d32bea134c6ea533d849a55b281ac5d907ba088420283f704fe53d499e92232d9201ac5e6903521ba1b1c3888715087243dcb8f853b0a86076c4c3533d844253d41ee84052a664cf44ee83c72736031c40a83f707f21e042d595ed0b8e17b443788711f821f34a3192e0abdb2f7c3d68cc0930f261c7695533880a0fdc8418a02a9eb0f7411094e7880a0fe4a36522f815a093401b83030e2a53d4ab1901b280d2fe6269875a9583176485c922f00da01aca9884d717f22b02917d0b9245e43dc33984d68e7b1cf430995eaa34f539c2e39533290a469c3b85533adce230aa73c58b10de3f0445d94e70b5654cc64fcb9d20ce327a4b2c56f0ae21334af6849f049a00dc01e803912ca0c0a284c03d00721422afac06500d24c92ad8c0372b6157b693195c1815a01a49e355b1800a093443683032da24b1aa99ca93290a2b32a73d42f0b56352c5ef53ed8d56570a85cd01b2171462629a8531203658148d04bcb8b561d1c8c48bcaa7bf12fc8e893b712e14f1e2ec84bf23c244c42a7533da9f2581480d8c3aa5ef112c8df52c1891e12540218693087948be81d8ac0a1732b0433582c68cdf176425f84bd0ff6127c3374fb1aaba467a560c2c725820afa26bc2c7057e190c77942219f62088426b84010df615bc1da82e321722b04911957b2e3e437422b806d017609fc17180eb0b7e436c25987ed9d7a3a443f68ece95830ebc1da907714060ac415b8037015a01a400891bf278e47e45dc8ac0a173176437d856f09b609fc17185132316088c746853b0a7a09347698ebd1d0619842778ecf0fda3a4415982b123921c5cb8f924323763ac27d8cfb10442135c2b784cd075e0ed413f85d921722f34abd96c92e3e4374036806f0a9e44c4868953323f23af47488d631d9e2ee491784631d6142e62ec9077140600dc93180ad00d2153c89884be9f63088426b84010bba088c29e8ed30a76462c07a95a70f0215bc26684db0aa209fc17185131d1a09342c58ebd1d0621d433087bd09de3ec486890b9018e010cbcf812aa1735c7c181917d007a25968e6850e89df12cc19184ef232e3a447688e1500c2259281ace0f10f53f2e16193ed207537d66fa81271ad9251664794551751135e1da85e5044216244a2869508020f747e590351d1a135c04a82b721714afe86e82fe89af162434a971f09ae4374036928b058540d62c480a12e3e010c26b4fcb876a17941108589089625142a89035097d25167e583b50bca08842c4840107ba251404a80a1056e3a3485cd0dd21460bfa4a2c3b50bca08842c48fcb128a5c7cae7971f076a17942c4844b0bb210041ee8223035a3a3429e824d00861244346869321720c041e59249a57e5b5285cc3af07920b6c11886d30e55322674895b11d9d25161d783b5191210042ec844b2172088c4a2845901425c7a85cc5d9179a4ff42a791f90f261ddc8684fcb876a17941108589075e0f7483b8a03014212047e5908d8bb212f4250939c9f97) (q (ReplayFast.packedGroup 6 0x102c1fb80ab20de30545e68bf92c0e256436f4c919d9e5c7c38190dd00de1fb260ac0ab2a722fe602c80b504fe083c1ee840b07ee02ac83789c30b5632445d68a8f28a92f2e69795bd16e12eb63c28cc096eb42e425f4a8f8aca36ca32ec65d089244cc83d49698f0a30da3eec71b0e3212fc31e844b08aa1a72342c5651941134e5fc854a888327749c643879c1e0bfa092c691046102ae092805907ba02aca4a922325ae0e1c03190a321ba221c9f895af04bd0e1e02c812501564b5ca4a9223096e0f741c385771bb61254a9f92110d1e10f4ac781ab12b10e1e02c812501564b5ca4a83dd070e199c908869d1822190c18095cf078e40621c3d1ad00b2049405592d70646525491184b3096e17641c386e10e3a478c31284d30b4616941529757182a2dd21c3d1ad00b2049405592d706461102182c6a50cce1c3c37c40ab824a01641ee8387060a018c055921724451916322838c860b016405a8059024a12cc1c383052d2a12dc2ec86d507ba179434286e108160f1c1f383f7179a25642d587dd24221a3c18091571ac62a3c72381bf1c291f76248871d0d8e189421e84d32446168cb3485c08d0b049491584b700b233fc03390e7092215bc945843d0086188c4b49684860b016405a8059024a0e1c2f284b724560c1434287dd1daa1c3c15290251ac63b2c2348c148fbb0edc37084b70bb21c7434e91130c16304432192f9175a3f7ca034685824a12dc1c3922b060a0164220ced521d225a2182c05907ba0fe4a918305080e0edc34f82571d06188c8528f951b4a3dcc2348684870f049425b85d90daa01641ee844100c61f740509695070e1b8434a871d0c4a134c73896c9036241e486e95bf110e25642a78fe70aa20adc3a38bcb227e270a738c3f71d19221e83c92be870f02d47f7806307ba563cb3483868d0b3e547968f731e3e482c890888706721a123eec12508820f7402c92172af5110602c80b5024a0f7402c8323096e11046ff866705721a4c18287dd0d2a1be26ffc49509225194161444187ba016422082b91bfe1c3c9794e399c7239c47d296b91b4937fe220866700b21a5cb4a90e69bf71e245844441824a0c8c13f82c3209212dc28997571d6240942208eca9bb715dc0334db38f0a345a092c12500b236cc50183dd016a10460f081ed2c6210426d9c12500b24b5a648c785202520b61fc8df684d3158468e4125824a280c13490768fbb0b6ca7e430587f220b2134d5cd0bb24e7401b84a126ce02b2092c12504d241dc50180b32b3e122c032963084d30c1437080590e3a189426986c720ee0bdcb3481250df60f74aaa859f08ba112c3ee964f1b661c8413447dd892212542b795c68b3f02cc5014125860a0164092870f2e220ae405a41d38bca501c2a2818b0aa23f1a092c059060a04942cf80592cd20c14aeb820f1386049437086d52bd60e941d797110c4a280c03c8ddb0e8e1c842e480c70fba506489f8c91193a16fc0e996009bb7134c0738db300221bbc05686d30ade44a26d9c5d9047e565422b854e8b3f0bec38e420f80b23b52092c059060a376c092870f02460c0c8318954824b59a4aeb89c307ba1b8438e86250d8e048c09282f504960adc20383c50b3e1d1c9cd812304fe176436a913f0b7e5a9c10784af0c1e013404a80652bea52346d9855122ba064464e80f91bfe37ec8958df8a2bb16aca2a9418824b048c8e886d507ba0bfc16083c9075e167c3a3872105fe0b64091827f05c63a0c89f94890b7e04941078439012a183a89fc5c90b56266ca2a85e9283221bc64888bb07e61dd24cdc7851969167e39586d30b7e5a9c10784ff0b3d0c162ec91ad21ce0c1433386f90d2e127c9b346df939e46cc4cd4305860a1b7c8d390a48dbf46b4182912d00b259a42ec8bad2c3202ccabc844b227d0c168d6912d21ce0164b3485d9175a0c1407391af139e266c8ae91b3099a16fcb538a030d562a942cf82b70ade1b7a8d9c5c90b5646242b085e928aa21bc64e95ad198145768d68fef22b946be02c91ad1fde4574b0c82b7016945761ee805925e50c1609190e707ba3fbc9638305056e45728d6c0592d291f76a1780f90fb937268388c9c824b136c26691af08ae04946fd8df92bd237fa092c1251b92373c6e68dd308c2016a5b9c5ab16e5469e19a91a18f1232f28c4c7891a6d42963c48c329ccb0d8c8d94345876a0b1a02cc059068a17947de8e64a11b097c3888300a0ab176c3bb854e9f7b0f749d591dd272e0b5c1fa93dd0bb23ef43748015201a538c2a781e50a893ef61ee93ab10ce1e4a732c3dd275643543dd86732ace280a6dac2d707ba4a7a570c06b20710d1602c901f15c217941a2887f0f250d1602c91dd07ea0f742f28db50dd200541a294b327920eda1a2c6fb05ae0c2c171827f05565284a468e83068a3ac26dacae128d921fe22585d907ea0b5c1ee86e921a2562c86a80150b42046c1e5903910fe1c9c692487fa07221fc2a74ae180b20fd416b83dd27ae467437b886702361d5400a91dd29b60aac15894a12eee0f2cb6a92a9001242fc110820b2e6e166cac585e50b122b82315c4cd0c564412554c61d03ed0dde1bb82fe954f5b2c8424a7b94f62a9cb308aa899630d0419a8cbc97db5c143d690a496e730dc619801b17ed27065b989c117d932260e28e64982318f4b3848d38792) (ReplayFast.packedGroup 6 0x9561f6826a835b00941ee81ad292a095438a887b1fda0f1c180890b0e2617640bb89a32e5e310c61d4255804a06b443d8fed078e0164148949502ee571444b8a1b04aa115c457844b2a4a02ba44bc05914ed21ee0d68059052252548328a610f0229ac29bc5370bd621c47e18f13137914deb84923284ab0fcc0d6949500b229843c0829124665ca45c0893b283e062c65541ad80b2009453087810522179475d887b0cde06b483285eb10de22ec52180ab0a6e352c0bb86d50e8e02ccabc8887293d02ae0558a1c835b19bc43d802500b20f742ee83f72316088cad38405274e06b4513888d0e2a52ec614825502ee567c181488d954e0a92443c5890bb2447487b958b2a72434403585a11a4921ee01283dd0cde0ebc1258fbb078e0814180867bae0e1c54af5466f80b21e048c3453797024e841f88a0e882300e444695c485235684012c025082219bcaaa805910f6268474e94950a6e221c22585770cf63b8c53b8a1b05220a4c6528d6f1d59221e4d0869f1dc629cc33f8a5e90f75a54337d46d08225254012805907ba0fe433794972aaa21ec2028571099a0f741d8888712b2441444b81dd22de45c4b3648878d3e1972337c025165e0fe41ee84050822221c2bb8059004a1e045138a6107f217641ee83a5076219bc3698a57112e564434c864114d62934a6b90aa925729cc4778a4c912f0a94049809f03c257449c6488780b200942088a2707f20f7434f96f3080a55840f682a490f7289450589fb1c522882411c3d9281919ee2088577089617640128cff0cf62056ab88544882301644e984111da901de3db9551274e530c13a8589000a01c403b470193e629548338a188dbf00f421e4411804a17942088b2f0f251aae0c18e1e8cbb3b2c1468e90882317943c980250cba1044355856f0d3e02cc15246ab88220fe41ee84050cba13342ec802500b219bca4d91050eae0edc97786ab054a4214afa96ca8d5750f4b8d916e882300942084509a1a2142232ec3f90bb2009402c83dd1d76289c202865d016619bc88590852d96018c0328ec48cdf3a4cab082812b224a94742465d804a01648748a268b3f4cac4954537944a287c5108a29097b16a400d441180b2289a1c8d225102a09e2135c3f11471089e36b94be8383099474940ab94b227dc7e69066812b5afc4d7405b80a206fc94c404fa03646a2012c059004a274c76a402ba396143a012c0ab00561764012806d06465da2012c04f005602ac851806321ba3f9c1ee888712aa0094ac7955d0bb2016c1ee958f2d9203d43c08059096e16ac364861906b654a41f391611d963b3c3808a18809f009415f824b009e02ac015844b0bb25b24911802500b6003c4d580ab005603d4012878100b22f344ac8a6127fa07044f489ed13c60fa48b0405b87ba563c7d890f6809f02ac0158025158100ae015804f23a2406c25f404f804a02ac3c080591bd63a8c748831514720e44027402b804a0f7420283f900560254a9c867300b502561ee8025080a0fe401582c70d1a016e22585d92a724bdc8f08aa48057176401283dd080a0fe401588af237e47849f684be8057135c5ba402581560f7401282b70056018c443402b804a0ac436f83af076a02ac0158ec5012a016481b844b08ba176413f92f7097a19bc8fc896513e2016a015d0832b8100961da80ab00b20f74012802b044e01b41558886844f112c22e8dff0572358c75e8e9112924542015c5d9179a016428985e529363b246b18e4700a200aca038ebd22623b3c32e94611d2100ae2ec84b70a7248c2012c0251d8a00aa02dcddd1c26016c706404f9476283c4118a38804b0f7402c827f01560ed41d786df0056112c22e953923c219bc898856f1da62814870822713e2353c7098db10cc20094208402b876a100413f805905c61794a4d8ec91ac6162426d84cd009e00aa019c66304d500ae6b193c70b3e406c01990491d223b2c758802b22a5013e6f5804f0a2614dc29e853b1da63af43308ebd1bd646fc25f84490d5620ac3fa92031d22532cae146df815609fc02c9223049a1b7c1588037007a3a446de8eb11d0637ac18a88968dbf0ed4055889524463b141da80ab112a0934911805905c6526c764859f9ac6391c74193c72036115429c82c31d221a5c76986630c4e09aa055c3f707ba02ac20242db849a1e4c90495b1057d02ae8c583f71d1a0f748c585dd07ee088c0d695a705b621ec02c85130bca008c126933d05fe010c3c983f7241202ac1e582c30d264922208c18313e2353c84d8e1285b717741fb8223035a30a4126949507920b6c1d7827f00b20b8c2f28793241210440508037057a257401e969f27de47247418e151d6227ac9214411849a008c1fb85dd00b20f7428982c32b22267c02180ab0d263dfc9df8231220a1cac2b786d281575a7c6b18e911d623af4231909880b3016499380aa84df09bc16b82ab04da5ddca50823f2692189211ac3af05ae0f7439396bf15d65ddc9f882ab046a0052107c785161902ae1078b7300b20f7420585d907ee02ac4d1420f882201641ee840b0dbe555410783f701560b8cabf859e96e7104402c86df2aaa083c0558d3307ba102c1fb82e30b3f43a4648441180b21b7c05587dd0b3e016405a83dd0dbe5554055906f16e61044874459f815654e42cf86df80b202d41da820f07ba))) (q (ReplayFast.packedGroup 6 0x17946a583f117021d1c36a8795002621fc76493e31bd63a642c447958bca21fc0bb93e30bb20f6c6998deb0f2a555480d8105075e0264a03954b0041004e2d483f117021b54a3783f10932004c9f1941d1a6506363c685a90422257c0c68c9f159906364af878d0bca24040c692ef2e0106362c5886f1f8258ecb1c80570b520fcc5c0893b0cb621c47e187cd1596419c0c6896301962cda480c2110b1621c47e1940912025b742d493771576419c61c49018b1621bc7e0963b2c72015c2d483f3170224ec32d88711f861f345658b3b12020634065495f8b52221e1f78877a2c2187e43f86d50c3d1a165a890671519187e07a8886894f2ef42b28aa089330f646ed41d383a63b52189c58b10e23f0c2d48a6316464a9c5ee41d3a8de074c26184cd0d0a15442f287930bb616a418987770a92062c24c85651542244c56e4499977a244c6754313899a1e4c1fc906b1a65074e2f287930b52162c438883d03a60f7ca3783130d3e257c3bb8ed3165e3b247658e910b1216fc97790c721b647e41069277076e126425980c70c3e3af475184a7009a118443b495f87be0fe42ed877f1d921624977895e86270f7c2f2879306263b242c485bf218e436c10687f109664f6a189c3f91f760f7c2ed85e50efe257c1898349203651847f2495f92be1622189cfbb07be17944af858919220c4a4afc5bf2dba431cb5396212d7e257a189c5e50b121b4c5cb8edd132a2afa0e9d46f03a61a7c2c585e50f262cbc4388fc30b5219747488b0f13820c4c18a9160938321c47e1886f1f82270440044ef89de3c92587cb0f254e2df2277c2891e71074ea37827f2f0613342c588711f8617943c985db0b52144c6658c8d1d9235bc3bb8da503a62e0c6fe8c791da63af40638661026a04e427782b71d0537f61ee93b09bb70f4c58a4da58bca1e4c2c588711f86332c6468d6f096e1b546f58887862a221a6b7c3f90bb64f8c4368d339d9e0c5c7484ccb8bca32ae8bc879298f31f34a318b209707162c43887cd18f20ccc5c18b112e162a42652d3f7025d326e9538a7c95734ddc55c4c919d260c5c76d4c8d90022cecb8592a7191930562ed877f1f0a305418b94611e451a163428aca92bf1284944490192025c2c4af459f9412167a0e9c3ef03a5317e5a8941318bd320e8738ef298530fc4a858c288e872e3ca098b22871f22ec7e085d9071e58eca4285a10e85298e5318b9c98f32e2ca098b1e94c7006c5ed4a0994c6282406b8a36985330a47d04c4381de41da614c31706321c6c7968e030d2a371260acf85063237f25cdcb9b20ce326a5fcc27f274e43a2261d71909852f362b28d0a96eb1e0c77644178012105a5b9c16b2a4d2b060f08cca846b44b411a422187ca0882553c6c726990db61e8836c913b1e4444e490d87622432552c3e126d118561d986149473154ca4542a18c5e0a82514c5132859106e2ab841a935f0fb44d74a218b7a18da487c6fb121d282e0128232940b11f4aa149ed8562530a4f5c2bb24b126f61d786d286ef477416b83f507ba0dda4dac3ed26751ab61ec86ac935f065c9d947bf80621efa00fc785003d0576146815c9347029c0bb49a1917620c24b2c5c9083322fc3ec8871290a4e84b1d96390bd61d1c36a818b01ea10623ccc3f30f31002e22585d912b215bc035800b136a1512485c15320b91e6622585d91f8222ec10c821701ea062ca9c91e10daa55ac2a746b38f025ca4a0f818b01ea3b12065cfd10e3e518ca2180d501961acc35e879890ff03d418c887e912f04f405b44c389862b92443c1371d9e4744748487f9c0212fc18a901b1e5112ae49793770d821644255430f861e2032400ca7f254e2b223f6c621044519be09a8139021202c2316c73307520d3c0ab88008b3f03bc6de45098d6e320a12ac9f713ce5dac4f740c5844a0f1c0629322846b439c7d7411b856e194202cc46f0c5900960128059264d02861fa82d708263034a6886f480b3028401280590bca046a0d6c2d7211a53a208dc6e91f7a435202cc059014216ac012878d0f021ba4819887f21aa4194a4d80f50bd609544379677143502862f28793004a02841ee93ab10cd02ae2b791228143179401280a107ba1e4c9eb919d10ce046c8ee8e99046a48d2050c781004a0b5c02c866f2c6a0ebc433942714c229cc055891f1435009602c80a1292a00945d89065035a271ca4b88cd0ae231e453b441181521a541a243498bb20a4680d804f181902861a480a1004a06b402c95d7138e29dc14887ed29350a4602c80250142575c4e383490b560a421a4c2d30143028444341af9f86167a050c0a1035a00940bb81af0ade0d220d7c3f70166092c1d78411249606bc0564349899a05dc8e0834908961c4c28440a18142221e012878d0f0206b402c85ab0522526c43dca770fdb4fa450d42919fe6295a12ac9f7143a419c52c40a187ba2fbc1fb83dd080a016401281ad0f021e342ee84e714ee095446680a117021b541fb85dd2bba3a34126822300b2009437d8ec90a760a4415982b12ef10a4613f86fb05c61fb2050c5dd07ee577402c81ad0aa2526c74680a1086254fa0d6c1ad10f656bc14845378e8e133a148c059052221eca4a906514c229ac4e3853690f7016475d81ad032a0fdc1f382910bca29844e380ab170224ec76f86d50e8e221a135c66b0a89) (q (ReplayFast.packedGroup 6 0x271c1988c848a6f51bc5ed41cf8026073c29b88478f1234aa29bc1cf085e14da1afc3d70d82504c06b87cb0fa256ac40687f906bd20060c5905c839f004c0e78801105351bc4e748078f123202400c013085e073c3cc85db0f020fe43bd87471bf61f841ed85c90f021e24682907103221f6c2038809074a0ebc1d0826518651f862e487891a0a211c67247998f1235220e7c013039e2ec43cc47d381320b0a3ccd46f1385073e00981cf077b2ec410741cf802610bc0e78781077a1e642d995ef065e25a23cccbb10cc317246838b712c8a41c21dec2cd07de17245d88ce71a0e0f3c8388349869e1f7c1de41cf80261e040e7820f2d2a2aea0e7c013085e1e0433083db0692073c3cc901901ca0f1c58380b48f330f6c8c285c916e2341c83887d90f9a520c69c41cfadba073a1a4c3db0b921e0462e8c8520e206442ed83f90ef63a9c3ed8747074a0ebc40483a104ca2faa0e7c25517620fbc683819126be36cc553856f0b9241c47e0886f0fb62024266905d0bd2073c8c883490e8e0e84132896904960ebc05382be8cc31e043cc8ce7190a0f74330899b0fa62dc480c80e5078e02d42e182ff056e04e23e9c5c902a64a546834661adba19823ccc5c90f02176c1fc877b2d2a1d1c62e884718a519865b88ce707de172497e87cb1f82085c0c589591af654b22b0c5612c5518a69f383d50fa5170e1ef80e5119648649f74475875611d22cfc3f12db5034606880cf166510be3c28013802610bc6534537976234ba283d4a916b510be009842f0a0e0cc45324507804a31aa217c013194e16aca378013178a004c57780130b3e14dc69583ef0b9251bc2ec85c30aa234bc2b08bcd07f2347422584cd12b215140c587470eaa1d5c10b889519de1f644238fc319b253946358507020a2b840069221085e1ce428645078bb2112c26685450eaa54e497b8f89085e1ce428345c3a0ce004c677459f8026329c5d880131a5e14de0098aef28de2f142d583f10b3e170c2d58d1d0ac214da2e1d3e90b7e2f348fc8b810daa1f822cfc5ab0b8e2d6c4038d1d27d22f3429bd06719dd129e2e385a907ae4ddc36088ad1f86007c45d89650aa220c425344ab97622f7a12acbb116e1004e12a801302fb03442d484aa80270954009802502f9095612a8013004a311a12ac01304aa14dc1988537004a159619c8c808a6f009429b817da6ee24bc45b85c30b92210c2c58ebb1436139c0be4537804a28d212ac2550f32095400980250b52171c2f688711f860dce9bb8c4684ab004c01285a90bb22ec412a83730c5214dc2b28cb509ce167a2b2c5c707e243b443788bb10620cc455d856518c514de2ec949b1d7629dc22584cd07e214dc2a2462984aa3b221b9c2551762004c2d4862906e62fb43d684cd094e2f7c88283f10a6d18a65d88013004a16a431487ad06622e32314c013004a41942c68a3486e7526c43d8eba84ab2ec42ec86fb0026009428985e50aa209541fb837307be577427394dd0b124474111859b08ba14f476a958b1d7a3b4c3898711064619848448ecb1d9a1974414862925450dce2c588710f9a00941b9880106622852400c3310f2b087c5994373804a05f212ac25507be176400980250bca1e542c4911d1daa0dcca6e950721a24fbc38893fd098e121c0bb47958bb216fc10594df0942465a12ac5510b1621c47e18013004a16a412a87ad2df90956009858b10e21f344378fc117620094832977304aa41c4359ca012f1e28b2211d377171d05f651a8077af1e281a009c01300ee21fa027d3771715004ea37817d00ee013c009970517b65b74189c6cf2865004e0be8077009e004c2c5845d0a261acc2ed83f92032112c30f8ebd1bd604244368d331d221b543bb90ad1da620a444588750f5221c47e18bdb0d6e0cdc845942b0e1905f603b804f00260c4ca3785512e0a2f6c26685a916421adc953817d116a22dc2c888410f56129422591052b66108c0a6953f091a14340539170862701dc027801328de0c4c1fc88011542162c4388fc30f292006266856f220a30543bb8f8a8f2b1e549538b208f2b2c7c8778bc6862751bc189431589324e545ed407780ee16a42e485ed10de3f0418a8aca8d671794488462188960e3a0e9c5c9042216a40e99071173623bc64341d3959223bc55f418d8b521724108880120e22e6c9538b3680ef004c03b85a90b9217b44378fc107de458407a82170316074a03bc5a907de013c00986b31da9013e009804f031a21fa027c013031a16a403b85510f2a24041fb85dd231604041118ed50c421e3404d8cb502721334a29804f0e2634ca480c39117bd1e562a885c707e217b44d0886e80ef004c0c680771daa1e343ca40778b1621bc45d80130df604842d485e50b8e0fc461487730daa24047648d330ade406c03b80a70d2a04e4bbc83a30e2d24062f28ec91a6615bc4d180768f332ec466043158b9237220c6c18d062a33041c8c78d1da90c562d485c90bda1e64437418d8b5217242f6886f1f820fbc8b0821701ea062c0c681d38aa258c20c6c5a90b9217b44378fc107de085c0c5916101ea3b2409b8481011e029c18a83911d21004e76a81d30b521e340098da70b8e17b4437818d28de129a0c6cda7098615442ca401383a60634009887fa8de2e72009c1d3031a1e340098795a8de2f7a009c18d0b52) (ReplayFast.packedGroup 6 0x24742ad85eb10de21c44398fc11f861f244a08423032650540eb80f518bd25062d48b06923b231c4a088711f8609bc48e492391ce004ca3785a90bca248c2ad895f127216a4463855b0bd621c47e18b07929e5bf24afd6dd0b0606d4a2c8e489247231c2d48923125a25062d485e50bd62324b758bed094f0424253492d90e23f0c48e4923918e1794b6e88c90bd621bc4918cb3234a2f42473c9410026239ca378b71118e16a44af8b670ab6253c2f5892d1621239ea3789410026231c4739449160e21c47e1895f16a2108a583d44910e21f34a09886f117616a44a792e512be2e12473c01311cd269ea098c7691cf257c473497b929e4b9458b494f87e65462491c923129d25469728bb4928316a4009894128de2cec5b3873516412506009946f0b52231c4a08938929f33f48338bd2927324e45ef4941928251244378fc1117642dc4a78bb4928333ec5e890711f822afa49cccc11a821cd61f79518858b3f0ca724013802605f4577426980fa0eac0eb40138026407c0be8bc5058a0094134817d0e690b16134817d00260b140878d2f178a4f5c39ac5c91a564c4c63542c5802609a41fa85e50ede25043c2801302fa16ac1fa8bc5160e24e44bd835d18d60f5c4d38b5b19de2544b0a8191115a4424a2182c50e9e1d2c31886b50e692c1ea228b5a92731f344b24269802609a44d1893884d31e141344a339986264c5a449c196364bf45d0493982fa34ba2c5c9390b1525ee2d588e996b64bf466c42698026268c0be8d2f11d217744e0801307ea05f44bd85ab09ce088cb43818b074a2bbc2e385ed10e61f240be801304d229940eb807d183a536c8044a2b956627bc9fa8a8492f7171c4e0802502fa299463593f516b523a600989a302fa34bc0be89c1004a1bec009830b0b8e25ec4748a9910fa2aca4bdc17d0b8e2704515886f1f82009437d801306162f14838897b10fa315a4e0c17d15de05f400986e927c630a42f28bcd13822fb4b804a2b8b5617b24d9d2a72b7a28ca0bec013203e05f216fc9fd25fa28aa0bec17d05be2a823ccd1dd07ba0b5c1bb93f120064b1c1db86c905561a9400a44a7811e04da16fc01305be53040be8799094e26ca547d3131575129e0be82df002653042e48a8f094d2ae63e6899c951f4d94009479985be268c00942df85be05f410742df82fa0b7c3cc49b3804a16a42e485ed10e23f0c367943315711e665868b0f10de004c4388fc30f31267655d941315151e661fa904105ae17242f28ab90f3225063c990188f3324bc64d42df85be05f401285c9094f24bc55d42df802605f42e482df160e21c47e19377157a0f741378ff515190b7e16f83f3094d0b7e4af8aba82fb05f43c080131d4a0b7c4e1817c85bf05f43c080131d4a0b7c0be87438f0a1e6216fc0130e8605f43c082df004a16a43ca87851a0e06441f58fc7151e1ace19d86b312d119863c286608f2b1e14642474382fa0b7c4e346b38dd2581a1c7c6c1171505f6359817d05be00941c78b8c8d671acc1c7c743071e004c3ca833f05be00942e485a90bda21bc7e0907118b91e562ed89410b5217245c185ec8e8717242d485ed10de3f0483882df14ad1ace16f8a1a871f16a43a1838f10e23f0c16f80252df90e3e35982df004a0e3c4388fc317d50e3e1ef801307ea21bc7e088bb004a1794b1d94852082062c3a382dd0f2a0e3c88e8fb529bd1e561fa904105ba0f7c01285bf29bd1ace2d486b30e8752442e489b28d670b7c01288710f9a1accbb9874323b61e52359c2df10e23f0c0128beb05be009400983f510de410445d8fc1133a0c7c2e4907118861aca4d9c9b30bd92f1e08181070041258e37b8c288fc3496c3ea88b92df9194609a81370942258a196c03701610b7e3f08c3900260fd4b4390190bca1e4c5e382df075e043c8ce86f7065a1d5c614900d2526162468c42df80261f8461c85e507ea40643c98bc70b861b3cb4383b70da6043c8ce86f7065a0b7c7bf8c2905560acc1588651251e04ba62fc079026d170e1fa90190f260f7c16b80e517ba48d446585c31f1e4fbc0a0824d020e42ea61cc01307ea1f84b43810f0dd2472ca9c8137065253fc8fc426f85ae2f742e183f52d0e40641ef933704de1c4400a4c29821e54e260acb7f04762e325f6c3df1a36431c3f84beba6ee32125eec0e506ed2f1e1fa968717370f7c9778d1b218e0edca4e87f08ac317242b04b97821e4d3a5c1c86f1f8241c46824b5190de21c47e087cd20e2317a59bc5a9176a5c3436a930a965f128c5c64b0f8b925242583c5a90bd6369c08786e92a712afe2d496f4921706441f5890a954f21bc4388fc10f9a41c497e8cc8942b503464049a38bb62502065c65b01951f8600983f5142a1e043c292eb07b6268c3cc89cf0bb61dec3a387e093471e0499389a2942b004c50a83f5021e467437b832d06560f0c85991b7026d298e0638376942b004c2f28a150f264c9c3678ee90d6e1b046404a15802627064af89a387ea043c3749401134304d409b8963806e03c24afc3f505ae4f32488c5b317b62ed45d482d517925b741998b8c92030fb4418487b8abe1ed2436cadd069e2b4a0e7c4030795004e4368013039e2ec48d0486d80262eb40e7c5ab039d10be5d88846839f004c0e7842f10da00941988bb1100d21b65d889d2885f004c21781cf004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc20dbd40d0d09013e02781211416156c00985e512f60f740eb8013036e074e91a86f7233a264400a41b7ab4216a40908a0b0ab617142f488711f8606dc5ed9663128906de2d481211416156c2e285e910de3f04a5a81d2809f075c0908a0b07f2013c7dd88670b52156c2e285e910e21f344378fc12b7a4b82027c1212b4216a4505855b0b8a17a44388fc310de3f0418a94b5282a23d4646402f83aa00bc02781d7036e156c00985e506422ec497786cf0b063b64a378a2e8643075c0db855b0b8a004c1908bb10b5217ac4388fc30f9a16344d989fc8643178c1ed83f92c4e22a489c95a70202523c8eb94bd05bf0c8441d41b7802651bc537404f83aa00bc02781b6831b065c0c98a12809f16a42ad85c50bd621c47e181d7002617940c68bb10d9e0b7c02786b725de160c76c42df831a156c00985e503260b6e9778583036a39220c6c2490b52156c2e285eb10e23f0c0c685a90ab617142f588711f864ddc16d418d965e063216dc5a92a320ee42e28a1484932ec40eb41b783aa00bc0eb85a9002606dc9778bd12e42172412441b7976206dc5e841d5805e07540eb80130bca0b6c2f18bb109ce1b3cb9085831db2546c51742db83ae004c16d892b14dd0b6e1ef81d70b52004c2f285b30d9e0b6c2e2855b0bd621c47e182df21661bdc087832927220edc5f682b30b0655cc5c1804e85bf16cca1985a90b8a156c2f588711f86013c39a837285b7004c0eb89330b660b6c39b821b24290b6e2d48249925a17aa0eac02f0b52004c0ea8a6f0b8a156c2f588710f9a3f0c9bb82de83ab075ca8d802f0b52004c0eb8bb103aa156c2e285eb10e23f0c3e684992a320ee4124940d16dd092697e89bb288507564e881b7923a1724a4888711f864a9c4b9418da6ee2c42017c1d507c2075c00985e507f206340178a6f0ab609242f188a925de569489c95a70b06531c00681b723a6081c90482f31d263a147dd8281144d09262d48a6f0ab617142f5886f1f82092451e9635075e219a124c735143500be1fc83e106ba0b8c00985e517ba248c07285b325de5a1c0da8fbb040e5c842c1837b06fe36fc7428edd1c924b1c4cf802f0c72181ca678ed7049209dc76982990fc63a4c7e48018831b075c009818d084240a400981d7031a2ec421085a914de156c2e285eb10e23f0c43788050bca170c0cb82db2bde51a441187470756128c1d042dba412178c1fc83e10e020ebc12582db218a55743648fb110771d7ca5b47019046178c1fc87012b4e2232411ca25254e27ea380c3e12b2250f4b8d86988b8728049538a548947099452144218b5229bc2ad85c50bd621c47e195a10e0220ec95389f8831b51bc0eb9365084216a42ad85c50bd621c47e184a3031a2c849538bda894756840eb4421a8de075c0098bb108422f420eac1d70bca075425188230b8640a42ad85a9169a1c042d485c50ab617ac4388fc31076598c508483b8b8a16a44a045c3ab42170a411c4a303ae24442d485c50ab617ac4388fc30f9a20ec411491183ae589cad085a90b8a156c24c951920ce0ee4a068d048947075c0098a6283ab075c00984a3130224ac2d4855b0b8a17ac43987c907ba0fe4b43892301ca4b241d282070b7e05340ea89111721128e00981d71302128c4af48239046292c95389fe8947004c0eb89812b420634a3784998b52156c2e285eb10e23f0c3e68499094506362d4855b0b8a17ac4388fc310de3f0439a818c930317945378aa7259216fc4c04aa7ab421084a3789d1979e2c745d189d1093110862e4842094c74d94537492b8b8a2ec449549a78e6a290a4c0c8c90b061b4c4a18edc92bf16a42e2855b0bd621c47e187cd104627fc9538bb11495208e4c98a0689472c7c97e8ba683af075c251801312be08cc53b855b0b52208c4c08c371a0e419cab28bde930317142ad85eb10e61f246838269832e09a2411c5c50ab617ac43987c919ce106c69c85bf1a0e065c1d4882292bf004c4af8a0913022da459a85c5125d2606a3187cd10e251246a0495f94ee282c2d4855b0b8a17a443887cd1795128e0eb895f094514a63a8852892f74bbc265495f92be004c1fb823307be156c2f2902d0995257e00985a90466156c4a785c70bd621bc45d89508947075c251493986622cca251c1ff0b8e156c2d485e710de22ec9728b4f043e295a0ffc0130465075e0eb81ff094624e24a0d5190772503249cd46f00260f7c2f296a9127107562ad81d4927316a449c492387ee039496493ef0b2e5a1cad390510445128ea3784a290473f5c8fc4685a6ee3112251c5c70b5252444378fc11176128c4a789508947004c5e885c720e233ea0ffd46f0026128c41188c717be16a42ad85eb10e21f34a8c87350d0a2d4455383b9193e298c0ff4823918e2f4ca48886f1f8241c467e44a38026231c0eb84a31045126624c9394894716a44a7855b0bd621bc45d92e512f62ecc251801b170a2cdc5c94823918e248c5e885a907e64854a48801b22c241a44378871196603d436a8fc10f9a435483889a7169510862d484211045248e5e885a90bd621bc45d83f320ce507c9d08cf9169603d436a801b0946325c86a8c58904733e44118b4a923b26045b248e782165844a7b41d78026239c49181d7021623f4a7b859723f2401c09f87f100ca04da0ebc3f52d0e0e9413785a9118e) (q (ReplayFast.packedGroup 6 0x35606a8b0506422274577835f261a128a322d01d2d2625c2274c79105a5128e3c884a309d20b4c55044e98b9e2a2c56589f52b7a452c5bb44a397622c321afc79105a62a841ee87910bfe0b4c8bb8195078a0f1c80e85990946038c063930d06be22c41f385cf09d257bc54594630f963f0410c80f5026e46fc498919889470bfc09c813527e24d6401d8063259a0adc8ab80210ae65d721afd6e116190c865778abb160a03541af83210946407c55044a386be1e9c3c88a8b28261f2c7e0963901ea174c37484c10e361c6424f965286432c1406a832106bf2bbc1af8abb13ea0cc4565435f8f2245dc251835f23b2102c1fb8aa086bf0d7c25187910e0245dc1d787910c891c062de8f050bfa2a5c2e88a291535128e1af84a3261a0fcc2e787910e0203d410c8ab90fb11c0609a89a1026e4fdc00389310161128e8bb8791075e4c34322435fa2ee1c042518735161a45dc1d79185270e0f342dd89bd03061e6456989951c3e056c55a8ac515b20b341f4835e8f3329f453f8a8115061d1416683e9069e423c9bc473591e63c145514701a3b24bc455e8acd065e2ab2251d177075e1c0439a8bb109451cd65d88a8c8e0323cc5864645916213a6369818315162b4c4ca8e1f02b62bda265c7190e36512c86844a3957a2b3456a82cd07de0d7a217c5bb0a15075e0eb94ae88531ccc2744375a09a418438e432b869e4c7a190c9cd16190c4e1f194a502ca1fc410643078ae654fa17bc3752c9909a67a98f8108da366a0bcc4970cd6123a06acb0515de2c241898aef161203540bc87810f064c9cb70826882f305e406a89f506722b2a134cacd067227da0bcc26905ee0c1c0bc8aa0860f407c53c42f78d6e5424063879884d30b5c1fa82690ede41044569663060e4b9cb43837915a509a6993878f16190356b70933501aa2bb45788a850f0609a456182f728de2a6217bc783274622fc46187cd0fbe4334a314269a66a2a14b708af125b6511454c40d596120354a378aa081ab0bdc3c08321266a04841348a8b0b9e1adc1ec92a72a122dd445688b701aa23947e087ab2c7658e444b95b284d30bdc3c083210d6e4cd4b708a8d159a4a9ca8483ef115a22dc0638fc10f5656cc09a814d01ea08642e68b0123be2be40ad8ad504d20cdc5564321a66a5b8496d8aa1060f2c34a228a8a85ef5b849938b09016a3b543c18acd066e404a170d1b921a909a61f0824b1fce418c0a7d2c707921912001c13d000500be0178251085e013e19583db04a20fe42f280130996053c2ad802f0946178c02788a925de44e419095a70b06531ca47800d08ba474c90293ef23d20bcc7dd82f7071a3a14b668ed9219253c42148eb2809f00bc5ad802f0656132c2f28013029e0b842d5804f10e23f0c7e8872d28861ac43e695b3029a518c0638269060e3eca134c55b0b56013c43987c914ca09a460e42e18b56013c4388fc30f9a156c2e28b4914a24fe4a3195b328863f4462b80c7029a1ac43969003060e324c19a8c0085bf523c8e982df05c1132ea3784a38b56004c0178d230ab633bc8338bc48657004c19584cb0466094401787010bc6139c251470180260cac119802f0ab62f1467785ab20cd0cae195951b04a11a1631c905a8cc3065c0c98bae86570cac00981b504a200bc69185c50ab62f140c986610b7e16cc96491f90d9e053472689bb252a33ba195c02f002616ac195855b009e21c43e689c120ce28ca195cced16ae2f041958cd48947128c66c4661805e40222e1c5c31682055c5aa45c382a6055466944cb8b56004c01784cb1a4514a697281970a5109462d582508a4f20144d744a3883634720eac1d50f950946251802f0a4e0942296c2dd0041149e027886f117634bc9728cee8997013c43887cd11d1128e01787851a5d0946009802f1a45092601f825083ab21447f0402f884200bc293802f0f1210840ea802f0026092425185c50ab616a44038b6f217a504a251d46f04650926124842188420754009802f11ba273c0c9855b0f0216a47e383ef09333a948d0442183aa1d0c01743b987ba3a9a1d5c78129d50e860c9839f836a391a0eacbb103a90cae2e4890a85b7065c3a88fe083ab075401780130f0223e42ad82db0b8a59a419543498f0a2dc2195c3f70f02551c3c28b712a5a339a16dc8f90ab617943ca89c303260cac16d879506561e1467383cf138623e43c0901929d60f9c5d694771a0e0b341a4432b8cc2270a0eac1d5049300bc3c082d283ab004c0ea802e83af1f7c46196b283ab270c46385a911f2156c0ea83f505ae1ba419580f52eca17a20eac9c311f2064c2ad85a9175a0fbc7e3404f8b8a5362017c1d7009e178c01780130bca0e7c2ad8249009e407c01781d5073e17142d4855b0bd221c47e187cd06e656f449c439f824207fa190c0130bca161c764431587d20e7a0eac1d7009e40a401781211416156c0eb804f0bc6004c2f281d50493139c26541d58b5200bc0908a0b0ab617142f488710f9a0754ade8b3a83ab075c5d8802f03aa0ce45b741d58b5200bc0908a0b0ab617142f481b7a99a21c2027c02f049204840098233009e075c0db85c5125e2e320dbc5df0b52156c2e285e910e23f0c3e6886f10a23f0409094b52a32064ca0a83b901ea517c0db86f7233a1d1c296843f098a566c25081d507be537a0eac92f281a) (ReplayFast.packedGroup 6 0x1dcad7817102fa0ec4ad787812bc22be42e4831d156a321218ec2cd063a5e3c9bb83d7115a0e5c5a7431daf1e095203bc1131496108c0128bb10fc2249c5d8802507de17242d487ad00ee27f451b83d9157e3f0445d821911ae0c741cb8a2c80ef16a43d680768fc3292c5d880250fc2271c19887948fc300945258113084616a43d68a351496044c211817d2732031c0b683ef07620f6c16682f1a6ee0f5c36082f088471fe40be83b1084656bc3f081719e8605dc04b808b014605c23f0c17d15f21f82211c0251762108c55489af2f1e087c5064423976200940be83b11faa05b49cc80c72a0e2c1c437887110ea22ec7e187bd1b06108c1f888d70daa234403c81f703de14ecacd4b078b5244524b2cfc312c92aa64fc8331162129e60098a791551249e2e483490f2a249c4e34aa980260ec455483db15b22c1caf08af91fda0f142d58b5b1a5e4c844b24b0794962aa42d587ad14c92b66009910f0bca2b62580cd370abe345257ccf4302da4e6406d80e10fe2277404581ee8f0b1e146834aed8f0a34e2439c09710e52b663c995ae958b15dc54680a5128e04dc55ecfdf03e91fe65d889c2869b00bc57442f1915a22d440687f9069a543c1784ab9809e2ba255ad1a5157d26be5c7978f164505c60b889ae955b34742af8d0a95570f642e4941f2e5217ac80580028dc71b8c5054aa982262f120c4c3d903112a9e69c855f1a2d2a6e0278a9a8e031ae41eb870094f75c1c9384a51809e2bfa525c1af191d20063c4858c8f4b56a4052814d100207d207bc5ab0b9224bc1f985530992007c49d941f244e1afc35a87490e9a03dc40944198b560ee63d294e486e73fb41e283b1016a0f6c52895e6835f292c1d883db0b56044c5ce85c9077229e41b986e31fda2cec1fc81af19821064531437394f2311c1b98a7a94f31e04ad74373988e0f5c2e48fd50b32165c65386c1281a56bc65e87810f1a0dcc66088ad003e298c2a8949287730ec453c8c4714160ee454bc5c90b562a5c2f64a798b924c4c65e8a790b9224bc65343b9a3420ee45d64a9790de3f04a578c9c951b15dcad44a7b96765e3c653400380ae000c0fe48318aee20c2489c19f122529e65d88bac8227044c53c95d3191d29e60898a4a94c732cc3ae8ed319821d4464e43ff8c26597a089d46f0226293408983ff13b70ce467243ff93b656841ff49db8226339c08983ff141600944cdc75d09ca3b4a487ced319ce13963a88cc687ff0ffc0898a4c87ff044c27283ff09ca044c435cbb102311ca6394835a89cb13944359495022608cc48785c527ea314a272c86b02260f7c49483b5061a266c425862303c2079c272499b86622f82487c33116550ffe2f283fe90d7044c0178ad287ff243c67242df96564c4c5a241198f0a339a089c11302320ffc7f641138232546c08c82df005e27d4017811307fe3eec89c802510d65b344548dfb17f229ea089c8a902260ffc7dd85e32b4e00941ed85e525de56944f295a30b065c848e993ef24120bcc6b88aaa85bf0b7c01789f485bf04641ff95470f020b7c017886b13350b7e454811300260b7a4cdcb09157652a454545658662159208cd5d3023107065148a56836f154c5b14119a8de06dc08c878506920fdc3c085e525de004cb06899b0b0625a442581c11a0d04660278a8b13ea0fdc2f083390662569c5848abb05a6569408c44178ea2295a0dbd46f036e0efe128820e836f09440db92ed13e906de12880130b5a27dc5788b010b8a069e0db85ec834704342f094712a020efc0d181a70fe2105c06289da94ab504c55b42df8bc60ffcad3913905be22a2528c0a302ed194636a86510981292e0178aca947b31c42af8c62946700dc87948558ea24b9442a946a8f3f154c68f42e787d652bc3ec87cd0f3e0b9ca314a258ae22aa250ac1032a3d284e1ef830c8ef31e34373877907fa46141e1933f207a0c9a47dc09703ce23ea508c79316d50dbe9b5873302b60dba4ffc34f04ca52bc0cf961c850b0a146b98f0b05263bea4fdc9d11b310a7e03684be850f002400281ba850b0a14143829f1af90a1679982851b5d27469b0826893833b646b481cd1c3526fe70b8e05038e353a4d9cd9b2e7611946c8402ba43e00aa491c9231a750b6e16d88552d6526be16c8020919306f446449a98cd612fa464d505119126460458577137d26060f981ef014a16024bdc34f191525ce2ec89dd0a9d257e49e89711f7105c67a18171011615320b8c0dd1e862774aaa81710a992516051967485b7172c16d494183de028cb1647ef8dd21fba49cc5710b2924ce0c18e16926343ec91b812e925b02942be81f69183521446088091fd524ae6a3875d2c8e3b4a491c55d1a2124762ab936e911b15dc24743fb911a025c1fd4911814a544247ac61d03e1042e16b810a91e704bc16c88e982120082472c10f2da52236a389501078e068c0d389a90a9a4d621fdd501021a068c0d3854d025d04ce1658326821753dc1fd810b0346069c473854d026521ce045802082e30424b56416182c205c401044739efe11ca16cc2d926b108be2b891d4845b08b4117880c90a31d4456e483b88964344881482387a60f6454047ed9f7e302a3e4c54d248a04e23ccd2e515b91cd6ac693768e031b5cb6f4319869e4d1c18c8ba4894717743f6435f81ea04da190c10927b5))) (q (ReplayFast.packedGroup 6 0x33921a9c7cb06a33f0445d831dac7e58ea0d0c16918a503fe45d80570ee61dc432d80ff101a06841cb83530f8503fe16782d101fd06861cb880d06a206820d1cb21009705a40d1946f292e14ac077831d146e05cc218809f0096299c24b4a37a8de25045d881a3292e14ac0b99495046605a4077831d14b65a7c53c94cf146e5c7a53cc0ef14aa373c6ec85171ba10c764a0946f1762068ca4b80ef063a5c7c52d4a6783ee0ae4218850d2596012a52dc6cf145e3b3252ad053288128de87891fd0a192506a3789410346525c52d8a550b8a51bc0b48a3718a628d48d18c6a946f16b40b48a3718da31548cd85ec94b72ccc52ac5c514aa4fd42d6946f27e6299252acb7110c622fc7e187369473407c5214a2d9412299a4e4c169168d26062ac8418924b329c1668c6a8e6f2d6c9bb8b32834726049fd8925034608cc2e2901f1a3a28b445b88430b56272439b85e6945b4ddc6384981834624945358981066231c24c0c925203e068c53589810b8e2722500c32321a1272661f892f194526066398331195d2506a4a8232924b52540d182330b8a154c80f87b50225068e0d1949528de2494535823316c631c42e293f4924b525480f811328de08cc48bc9c91471233e51c88710f9a05a49324863a5ca2d3a42ac4f516e11e962a98bb68d7f154c3da451f83ea04bc08189dc89eb1d445a741af833e21520b8c01f0d7e02e20b4c171035e05a41ae851f022621d41ae816914b506bea3c821a82d30d7428f81af07de086c0b8817500ee144c08983db076213d42a885ab0f4a27f40f980a3011605a40dd47a582e20d7410d851f00ee06bca4b87a510c62d3c5039575266609545b74863924a1e1a3d2c5ab0f5a28d227ac5ab06ba086c1d883db02e2147c0d783ef02ea5ca40c584f5128216061e2840489eb0d7428f8077035e086c0b8949709b606f41f79729033e44ec27a88cf155505c61ae851f022601dc2e28171177e144cb8185eb10de22ec10d8951221e2f7a0b8c17106ba147c03b851304360ec42c087a50aa206dc2ac855302da56a468647a58b020d7410d85ab0a3e06bc1f7817100ee144c2f297290316067c4c0816d169d16061ae85ab0a3e01dc0d785810a261cde39b83312c1d16061ae821b0762147c0d783ef02e201dc28985e5283e44ecb9480f5140e062c0b68fd5121a27f448b858089eb0fbcb94913b033e28020b8c35d0436147c03b8513022613d4b81947f10de22ec2e289512b5e2f7c3c6817089eb218c1ae851f00ee17140d7821b07de13d42a885590aa634341d887a489eb28b41ae851f035e0fbc43185ad00ee144c10d85e528fe5ca4438818b0f9a13d40a68980945b0d7428f81af07de16b403b85130e6e5ca40cf8c5c93030ec44c0486386ba147c03b85c50a26044c431970314aa29e2431c35d0a3e01dc43181ae924b2494a5a486387de16b44318a2c94f30d7452dc51f02262e32431ca5b10c6295a52dc5ad0a2617940cf972910c648b2516c3ef0a261cdc89d9729033e28b252ad3f91435000e45688b71f821eac10b8fc1043208b40014a0d8ab22d4a4fec1f703de1544bad45098a1231b24d7c5c90bd621bc7e097292c760fac67a492787aa249a0b8c5ab02e217aa493c7cd1f865a443b5489387ae2dbca068b5a90eb2c84bc78bc4816f58ec05b9638836f06dc5b348638b924fd239bc73718ed1e1ebc78a648e6f154c63846b5a01a457c33684948d1b403443a915e8a3f4e5c10d431d83c644e210dc21b06ba05f41df9365063a1e1c009831d15fd12767698e470a463af21dfc21b14160c741ae817d2c6a0ebc4338786863b249c027421b86ba05f410d8b4d077e086c1ae817d169a004c24e802f063a1cdc577978f25de2a2a18ec013063a231c24e85ab0bd621c43e692ef005e1a3224ec21b06ba05f45a6821b005e0d740be830b063a1bec00997210d6902e62f5886f1f8221c41f98b81127658e4b1d93550d46196c3a4851f10c6489c05c849c8d6b16ac55088c70bd62c3443883f31f862e0449d865b15760f5c00f876926aa1ad43188892924f1e041ae938b02f9244e1f983eb15bd086e0178dfb063a244c10d88711f8621bc7e08927295e2b5c9bb8ab0924f2a649bb8a90922700bc0098a9b15d22adc2e4892e8437171410d48eb8f0e2bfa470c013069a295454348d78f122dba468c7891a0921d633b854a90a309ec09b47f9acb621c23f0c46f1d651e1e289875d1da61b8e4288b0c8d1b2674577452d8a5a1bd2269c2991d9507f61ea85ad03f9108e3468693046110860178b09281a2bba1f3c4d30a8d0dce16b83e128510c761ae901f02f90bc64f2820682fb00bc0be820f176237ea10dd49115dd05f60178077022616ac550891315b905c64388fc317b653945c6407782e201dc1ed81130436282c0be83b10dc656842d588c711f210141e283e717a22d9c99087d910e2085c10c85eb031603d42a881f5026a07cc04580dd1b0d086e0b8807702fa08ccad7878118ee0dcc4708b6682fb01dc0178afe82e3044c03b85e502e240440be8d2115721e04b4a878682fb108457f41719496044c03b8bd107de0f6c0b8821b07621b3c0be943318ea0b34bc78b6502da4e6406382f0843717242108afd04362ada0b8ca4b00ee05c20bec78114b623aa0b8cd210666319a03bca7902fa292c0898ad90846) (q (ReplayFast.packedGroup 6 0x12c14d8ba90f6a171c255429b82d2012c2af85a717b62ea49b584190d7222d42c88841273e2f1211ec189009605a450d8a4d0b9250443da41af88ae25ca0ccc1690332157c14d41998332169c2c581a30b921ed44e441998312012c0b48a0707aa286c52685a702b6066a0c4c169033215440c483b9035e0294b698139058a0ed450982cf0d6906be1dc81af031216cc1ef81990aa2012c0b48cdd047a2ab45538c650b522f241f983cf19e64ddc360834f115a5b7c7e0880d0daa0b2c1668cad07ea4eac974832701ea041c297868c877306bc0c481990aa205a42a9858f014a5b4c168813919be0b141da8a13059e0ee4615458f8332154c2af85a7035e06242d9804b02d22a9c5de8ccf12ca31920c4c1990aa205a40c4858f014a5b4c09c82c5076a0b3c87d86b599ba0ee4613458f833206242a881690b1e0ed405193d52a3e167e55e81f68b1f343466e855114b6309c2c6c23b1d0506260cc8551009605a42af829b014a5b4c09c80f5058a0e941da82cf21f606241dc8b2926a630221dcc23b1ab60a2c73e42c5814a2af4ad44189968e2ea42e4818904320fac663429b8772333a0dbc0a52da604e405d80f1007e010c0f8953f050d06be0b485ab036e0e941da81af1a0a34dc6958ce518660f3c1a787330d8208ec9ba41af835e05a40db83b503320b14369858d02d20ed450986cf0aa6163c14d86b90e663c3411d833317ed163e2f288ed12c6129619e8c2a853705a419e8bfe836f06bc0b483df009642cc14d8bdb1a6e339465e83cf26d60b341f781b6853706bc1ef93b10332154416280a503ea06bc1ef90b302d216ac02585e50f264b5c509938305362dfc5fb8701186d0b160cc8169155a2c0435d86d30d9e0b1425283b50b1b0cf461344a5833205a40d78aad16021aec36986cf058a0f7c859833319590b162af8ccf0e663b9211ec5591a1906de86c8d04835f08f40d785c9058906be11e81b7035e06640b485a70abe0ee4aea85c916de53944568fc1094a0ed442444a5814a2444546818b034a061c5a7803f07d64f1409743b9abaa2d4a11ec04b1792068c0db81af0332012c2af89ad158a0f3c1d283b5176a30544bd41b7847a17240d78199036e5754162d3131a6d08f60cc804b2e0506be0cc8169168e3374672855f0d72333ca239508833306645d8816903321b4c1fc804b035e24fc3678a13047a0dac2e483b91a5634dc61986c105890ee635c8801183a3474162c23b05890dae5ed8c1517921ae4162c7331e1906be02582c5076a028c11e83d70b560dac1dc8b6319e6066c1f581ae877317249b588b70f56599c5b7880116b50dae5ed8b211792056c4ef858f083108f62d5804b02d208f2162c16900960dac2d583b90b920b142d5884887732f6c19e8b7e86d716ac11ec3b9175106be0a689fc833325840cc823d079e06bc2e483df06d60fcc1b78cef1a3a0d3c9b588ad101a24949d58b9686df1b0400f436b8b1a34ba168c0a50aee5b4c09c80bb01c227740f891431322114c21e868f09290b3e03686b4847b06bc2e481690b1a33620d7c1af00962f149bb86c1115a22d445b88bb1082210c5ef8bc9176a171c25283ed10622ef20cdc5c90ff217aa0cccaa90b920dbc05183b50b5629e40cc85eb2baa26bc438818b0f9a55a40f74199955229e41b785ab2a3e03d41e787450ed222cc40188ad1f822d3c2cf891516e20fac1a7874f0e9635dc406819b03320e5416782d1047a0daa53cca7915530dbc02581691752012c5908bc913ab4dac45b87ab1be24f522cfc74516e227543b4436f80960dbc55485ab15ae172442485eb2baa21c46798cad0b3e34e256bc3f5079e172442485eb2baa21bc67996151a7121261e78745169e2ca44248fff0ed12aa6025836f14f305a45a380d719b1258602581690bca2aa447686cf0f264b5c50989610b922b6453c8ad7186529e611d8f0f0d8229e256cc5e50f261b3c0b489bb1dd125862f2879312c22f1436093eb16fd2b5ea728801115a307c5f888bb1c152aa60b485e50f262b5c56c86d302423bbc554874495b316ac1dc4ad78bca1e4c96b804b06df05a45908ba907aa2dfc11d91ef06de2f224b0cba717422eac2e388008f4b2f7c4a88bd0835f1e942e4858d035d1e960d7804b2df2163206bc5c90b52035c4b041af80961e9456b85b3178a348c0d78d1c95af34ac199833d194e4f0460e41af9a5e06bc67747a5809605a42d587a50b922adc5ad85eb2baa21bc6988fc1157352bc6794ab782d23362162c5eb2baa21c41628d36877317241dc8ce48f4b2ea45e48bd10f4a2c82558c0f50daa4ba24d6c9ad16311e960ad87a4955317242d585eb10e21f3494e9667016e34da54dc6e92b11296e87a92372572274243ec5c926261eb443e4849879e08ec52d443182de4f0c42491730862036c4ee484982de15c426685f122e607cc0f883c101b6022c47d44a58b52109483985910949164e41e88490b252a462a98d1c950f55d452b4a798d7234aa533c6b91a5905c60b8937692cb25949b54a5b874e0daa275c73326d64254275431d8b521eb2113c1f503de15f40c341fd917e1f64438831d0bd505c636088ad06a2007a069c55902e102de2e485ad0bd6089c4378fc12c7621c43e685ad07aa07f425c80d3027a3f041f9822d016d104e0d58412946f5e3c68447c382d2) (ReplayFast.packedGroup 6 0x172465e88ef194d12ae115804b2b420fe4810853710fe51bc20cc33716fd036606c821680af015c5d4422b8096179420c8bd90456345c11584191942345425e8d0a8457106402585e517b208aa20cc40f0832345c20c84ab0b8e2ef46508ab51a1512ae1fd804a8833103c115c04b07f603742d6822b149610644438bde8833292c1f8887717522ed451480768457012c1fd80dd0b5a08ac5ef8887198108ae06e804b07f608ac1f985c701ba16b49bd91610bda187c4378cad1272298a115c5c707a22e745e28bb5157e0d3c18840dd80960dbc025822b2b42106402580a50272038c06e836b06e60fecb6980f516e22c845b384f5260905de0bb95ae88e715f447a4419809608acad0841888830ecc0b08aa488332d4c5ad8b710b52012c11583fb0216171c20c80a32a3e0c8407a8b21076a4b5c5a78177168e21ec5b18a2522222d9c2f3902f181510662e385a9009608ac207810b16762ca4aa78b4f04ca10642a88a0d259e444403b84cd0bb22d1c1a783a707a626d422b861d1c4a0c4445687690e5a0d9c962850c86230fc418844198b8e16a42f38f2310de22ec9728b6700ee15c45a3887b16c5103e374810f2a3e4e92115c04b07ba103c5b7804b07ba08ac207ce4301ca081c46c812f02be0ee21c0d2d720320f1c1c043b9821623a2115c40f0772012c5ad8b3b2cc622b445d822b16e20fe481083371651103e2f29011168d0ee602583dd0bca4eac43396a886e71354220436f81ca0f94103815f11b2390c479436b928e129c2a6434d93ba1522186c5b109d50bde3c1870085bf004c1a642d987a2322a167c3c905ed0b162e5852884ab16c485542518f12103a11ed6e5119108563058472836f130caac41a181c60dca0ccc3df216506262d580d480070b8c001417d86ba05f203bc35d00ed05460a48728822f06f4128404f837a013a085c0dd05b100be0de802e8017133400540ff87a618b207bc56f0c55034e2ec8d248197463c6ba403180621a1202bc10b0225012e0698bb10006012c07b9497171a16ac63585c90bda21bc4388fc111761f347e181a11666255c64295b307e641a4b1c963b290a054402b80ca81a7000c6408003009603dca4b8b8d0b92034c0b4949110e23f0c95388ef1655034e6358003847a172406993f500061e1c069c23d01ee525c2e4892f16b5000e07b80030afa525c02581b6800708f406980032f1e17249fa8a6481a716ac0698003047a03dca4b8a07122a21f412a40d3847a172407b94971125000e11e85c901a616b400183b501464f5408b951e8007034c001978f1a15000e11e80d30b5a000c2e4978f124e1f644388e2703122ec437d81bd172e33bc1ea812107d60d3c10c821701ea04d406384b90f96203416680ff19810626069978f156d034e06983cf0006066496b878d01460ed411e80f7292e2dc41f981890aa228340fb81f516ce05cc4ee8b4f069e285459d82cd101a22b439b4189800603dca4b819925ae1e345b880d3079e06220ccc0f7292e2d4c0018bb101a603dca4b81690332154452d858d1651066606980f7292e0f3c5b8818986de2d6a069c0f7292e2722001c23d0b92034c1da80a3000616b409c8137022f031c07a84b90f961f347e08871042a17ac0c58116800703dca4b8b5301ee525c5b780d300060fe41da840507864b5c051823d0b9203dca4b8189059219f435c94e50332106445a855106661ea40fb8b6716761c340b981630a3e1b54412418982d203dc11e85c9076a012c87a818908320a6e2a889d08313190c7fd8ef304c22414004800502e65902069c0d305365e3c69540d3816e08f2001c5e5031208f414d8003016e5e3c60d40b78b924c4a001c23d0536048407b84db037a05a42f280d3000608ec3c98e8b270211dc7748551146e1aec05b8a6680070f542d685c9199a3344a7283f30005034e11e829b07aa16b42e480f702d2179434f87931dc619fc6728d492f1e08ec0698e8b1a7a15c423b429b81ee525c59480f7292e0cf45b7423d81ee525c02588748347534c5de41998b8a26020c4c79325ad03de07b8c7101ee06240cc85c902d20684369873326d622b445b8eef122e210c3c68c7725a232143108a3c833303dc64086cf033203dc0b486d318d61ccc35b8f98833303dc0d0418980962e3407bc0f7031217244978d1c831303dc0258bc881ef012c0b48199047a1b4c07b818903461ccc9b588ad11760a6c2e4892f1dde1e343108d2e85370f7c0258bb5053646145ef429b8b8e15dc48041a3975217244978cd8831303dc11e8199053606249b588ad116e1eac9ff81a30c4209520c4c5a7009605a40c48b4727ce1f2c5d8862119cd062658a8a4f2a1903de11e8189009605a411982c505be245c1eb83df175225bc07b82ce85bf062411985530b8a05a43da8a4c858b062411988cf122e17142a993f9139108f611e85c9262624bc695423d8096062411e816907be2ea450d82c527560cc45ce42c58da60f7c18686cf06d508f611e85c905360b14aea823d0b92224a162c16927ea0b7a14dc16903122934aea8a06847b06240258169143608f4aea8b20847b2e9ca548b148333012c0cc8bbd0b9224bc6854199847a06640b4855f0536172416285a70b920f7c3da896f10fa0b3e8c28ce6858b169c2af85e710e23f0c0b487b529ca339214dc1690abe)))) (q (q (ReplayFast.packedGroup 6 0x12c5d8822b159229fc55794a928de27a2115c20928de08ac03b804b051e29f44f3917515650a3e1048113045601dc025816910461ae4a7282cd115a27d4a7692e3150508ae03b804b041f2ec4584420980ee012c5d88209041e2b2405b8aae841f01dc025811916124ccc4fa420980ee012c550411980ee03f208ad2e3115901de08c874300ee0fe408a878127520efa08ac119022a0f5208cc781023201dcad783be82332ec408c8115822a08243a140c5841e057c5b980c5001e08fa107c8d910360f141f2820712b6082a062c5e102d6057c5b9865f0189045608a82090f022bb4115828f041e0cac08a8209041e2bb416c835d0f0217941a481830dd2581c2c49596851f0a3c115c20900ee08ac505879512d20cec4e3422b822a08245768781045625a4147820f062a0caeb3489c30ac21e1218ac11504122bb410781570bca144c2c1855306ba24ca147c78125ad08ae1048077138e0b641fa8781203208ac19d8794822b0b641d581152d160b62115c2d90f02584c1d280771416082416989c3138e0d243c2832b295e1f643e695bd1a5d045603b822b0466004c104834900ee08cc2d580ef0ae2525416c83f5041201dc3c089c70f2a270c9f386e9022a1f2c3e887d51f82210445c828f067658e44b480f50ec90a3e03b89c7019a0cec6978c3726f20a3c360872d0c3a2114254422b84120d242d5820904560b6410487810f2a4ffc3e68871062a1acc6d9441790aa2d9a16cc209175a0b6410481170f024b5c10742d985b2082419a8968862b17142ac85e885cf105c53b42d9841208ae03b89c684131e047528781041259a45d888d700ee274c8d088d104565a54403422b87a24ffc16692e30f9508265d88209005e37ea104c0771762274c4e7820914160fe43c08ea5234250bc11588d7127e0b9a115c7d90f9a01dc4e99247108d08265d88781100e126403b833113a505c687d92bb041101de3c0817100ee0b641ea82d90e8608ac3c083f920324b5c16c84411bf6235c2ed88d113261dec1a783a90f961d1c4028feb139e107c89c91a103160c5216ccbb10f020b6496b8171002623e216cc22b02e21e044358077a71601da115d10706ba0edc11583a506ba1e043a190a511a20fe41a796952032201c46b823b08820b648c4857108ee3a0a220c17111b908ae220822b00250e06a6193a7194a09d2115c441292a2ec44e185c90f021e141f5834f12d20e941ae85ab07020d241e8822b08e608e482482d904de2bb40a6857108ee1434993864d2db2103461086130d3a0a92239c7810b5652544e185c90f0a0fac1c0834912d211cc3ca83dd264e06541e382ff0602031c4c487cb1f82086407a95552c861f72239c58d12d10e063c08969070253ac3ca832f175911060b88bb111f110a61408c2a877b27749d7802084df59646f3417182e21d0ca6083bd02fa05c41378dfb11ae46841ea85ad204620a21eac78919c90ef63c481710e8605c4a378cbd0f020fe49d492d702e23394173d0a5139e23441d3842882e30ef43c09327005e09bc1de83f50f0205c41a4820f0f2a1e1496b95af07aa4bac08c83c3069e239c17389c282e309bc1de87812a5e11045458aa1157605c456e83d1069e0b9a220d2d70ef10ef63c08441005e0ef2220d5af02f90ef61de8bb10f0202d41d292d70a2604643c2896928de270c531842987de27fa1a9c4c9085109be13787430f022bea187c3a7173109be1d587810b6659a408b80b51386083c1d883b50f0a525c1c08119142625a40cf8aed0f2a08ec2a9826f03ca38fa137ce59270607846b8419b8fde043c37484bf2da6226a0b8c21b15a503f6027800315de000c10d804f15a6000c027830f0b9203f44778b0881fb2ec406bc00306a603f41fa8171061e000c2f2879329d6035a0b8c0030436013c56980fd0006013c187819b04de2bbc5868abb07a605c20cdc0fd07ea0c3c00180d7809e172406b8aef161a0b5c8208abe81fb000c10d804f15a6110418780030436013c0c485c915962bbc58688f11516208c55f8fc111760d44b1c93a1290a007c0cd80fd01f61b6c36c87490d7a213a220c003009e1b8c187891302fa004c22096dd161a2b2c55d886d290a0f4c40b44418dc61d742f286d32e42160c4ca8fa88833013c57740d7809e2bbc5868a8b1576035c4ce43538026294206bc35301ad0c3e001830f0006013c009951b11d50dae02786bf15cd0c3e0278aa082ef07cc0fa808b0c39015e7e187cd07b2510c10086b1018e48fa001c00311ca015a06ed3bb0dda37da02bc05702ee0fbc06e8003014a5b4c07a830e82ef000c02b85c901ba16b45258ca7292221c43e694471311015e00180a50096042c1fd8b9d06d6129c02b8177088210645ed40578006012c085836b00120dcc4a380c707f6129c5ce80dd0b5a015c23995a107f22f6c810841888e72ed41a783d117a202945ef87a5117e1f3496e8201179205344968473074a3f62187c5c904321f643e694fb027108ae05296d3027203d406382192296262206cc7770a91000e115804b26ca08ac02595a107f23fb481080031496339419b8bfe800708ac02595a101ba16b4001812107a212ac2e484b907de0c3c95585ed01fa03ec43788711f8208b406c430f81ba12ac115804b2b4212e41f785ad0b920f44682834f1a5645841878abe8973) (q (ReplayFast.packedGroup 6 0x1dc02780130172282c4704013816e045c2d580fb0b8e00bc06b812100ee17b40ce8a0b0466004c089419d90de22ec07d802f00ee1e62089c5ab00ee2aec478887d1541044680f801a81f70efc017c0fb005e006c03b804b022202e45148bb481f716ac07d86fb005e02e41f980772aea006c1858cef21da4e5c1ea8cc681f702e401780772aea012c00d891f1a0900be00d80b7272e525c6738077017202dc01740d7823227d400d80770096044405c83ab143502e603b804b0006282a00dc0b7022e02e400d80b700ee035ca378a0b0312250456340d78a2602e405b8a62817302dc08b819d01f6035c05c801b022601dc545819fa3462bba0cec0770096006ca4a80fb01ae02e40898121141602dc03b8a290eba3b4c27a817da34633ba07dc01b28de27d400d946f017201dc02581c11415035e06b81210036004c11983df07ee044c03b820f205a245c57b40d78036046410789f48027525400940b9816e045c1df80b9003601dc02587a3016e0cd461b40c980ee02dc06b8189046617142d58d2f034e2dc205cc07700060a3a017c9171a71007e05b8b708037046400d8b9d0036007c017817d1642032405c80b7022e278a064c0b7022e2a8a05cc077009e2a648d18a94805f007c00d80770096282c50d85c50b5601dc5e281a71641007e00d801f005e2a8200fc01f0036525c03b804b004a282c1f885ab00ee5c0c49d87511769007e1a4801b833e006c00f80b904560dac52580b700ee2cf49e58acc8173007c00d8077063a0b7c0cf801b003e0caca1787df118617241f780770ee61b6407c93050cb61f6418e87490b5644ec4a78515106a0324542401f9486067c00d80b9065608ac03b88cd09b6253c4f0801f13dd006e00d86fb00ee012c50580fb14960c541f985ab07aa43b465340fb81f607f40ce40c99f861f341ec94631fa2510c9aa80c883fb01dc0258a0b2aea0c74677419d80ee0c7405b8d2e81f7290c0cf80b901f60a3a0acc5c900ee07f200fc3d907de172403b8abf045a007a07dc8cd00ee012c50581bd09b6281c46a8a65003f0f641f785c900ee2afc7e088bb06a258ecb1c87730ee251fc00f8aab033a03ec36d86d90e9221c435e81590c09067e104819f04560c5403b8acb0b56253a1eac3d30b9201dc437887111760d441168fc30ee61dc400f87690e9a1d2435187310db90826104822a877f02dc58642098172525c03b8209063a01dc20c4209841227d21d5ca87051d067e03b804b152e282a064c0c90c62204a05cc19f031208cc1d580b9075601dcaba8c9c8173062411983f301710eae2d580b700ee0eac5258917195d0eae05b8077063a1e7c89d419f80ee06241198a87031208cc53080b700ee29b4522855307de5ca40cf8a5886d701dc0278a4b1586468c53f432b80ee013c05b8af1159a0c744fb40b980ee0c7407c8a910b56507a00dc0b917b60dac19580b906920eac2d5801a875701dc0278a4b15262e548d1949716250dae05c80b7177e062446380770bda21bc45d807706924d745ce4349816e2f7a195c0b9143505663e683d11bce4d540ac430fad4e08ca147c0b714ed02e62e4807703120a3c1878a4b0b560f4c11985ed10de21c47e187690ed61cc4397832b07e6133c834835126aa196c35180b910ca23bc448432b949602dc65488ef197d0c5605b8cc0861f01dc2d587ac851f17241478a4b148223bc51d428f816e29dc53984bd14c908ae0c48232841f01dc062804a831301dc0098025009502de03b80fd016e062401281d387ba074a05bc22b00ee05a4107828f18a602dc5d4428f841e2ec403b87c28457407c0c4420f80ee013c1158a0b0b8a083c1478bb107a61082147c18907f224fc433422b80ee012c009823300ee012c5d88b090b8a01dc0258a8e841f062403b85ab0456004c11985c50bda21c410783dd1fea2a2a107c077002608cc2e2835d1456083c411940c845716ac0c48bb100ee012c1ee8a0b0b8a08ac438828f061e23bc5ad430f831201dc02583dd1fe90a3e2d58a0b045621c403b8ff516dd08ae2e280770bd9062603b804f031108262d58077134d0626115946f051e08ac08985e304122ec403b80250466171418784e703125c841b585e710e23f0cb318b08861f0824012828f04562ec411985c502262a2c1e88420851f08ac10480c5176201dc001828f197a290c59d9175194d0a3e1158bb10412044c03b80032272062ca4a82330b8a1e8c14785ab11de17b4437880519de30741a783e9061d0b6619b8a26851f29cc19a8c32845708ac56582090232009411985c5045605f45d882d9051e4ccc54a88ef15310b662d589f300ee1eb454f428f823227d2115c20900ee000c01282330b8a08aca4b828f14961afc656428fa92e16ac1fc807700060094119828f0f5a2f2448b8fed17510a3ea4b85ab00ee000c01282330b8a583c2f588711f863fb403b8f34845708241158b3b051e01dc0018025046617142d581a7194d0a3e03b8003148508ae115828f17622c849998b6e851f08ac03b80030412009411985c50b5601dc0d38bb1178a17142d58077034e4ccc695422b845601dc0018a06845708ac03b8003041200941ec8077000608cc2e2940d14c908ae03b8003176229ca104c2090226178c03b804b02d21794115801309ce160c3699721132a3b72115c20900ee) (ReplayFast.packedGroup 6 0x3b8476e90a91d3506b600184091205069e6b681291b8d06760018e87181d06264fd829b0fc209a20bec0030635045e0018d108143406c14f903a812b2364025823307ca025416b83f527564f74a7780df13ba045c05040d98bb6036208bc095264e47741f293ab07ea0b5c46c804b0466525c2ba857703d6077c10587930796166c08b835b00221bd4a688a9a822f182c30981ac812b012c119961f000623640258233292e06740ff81af012a045c21b86d308120824aa886a104be05f40258233015e08ac0af81a503e105f68fd81ab009a176422b83e70dc205f208bc003012a06bc0ff819d11b2012c119949707ca3264aa886a1087a097c2048209031206541e283c705fe037c08b83bc8313083c1d288d907ca1e0420081a7031208ac0af81a52452234c228830084570f94707823f05fd083e46c83e513725a1c4d583c713ad08260018a10812b000c0d781ff033a525c0ef86d30812012c11985db07f2597446c83e52d2a5a1c3c083a5034e025400b8372834f000c0d581a7012607c44a5814d183230145fe85b5269507fe001819d11b2012c11994970aee06bc0ef86d30812447c350825f23f607f40f68285185d07f600187b9185d077e00195a10da610240fe41af80060674a4b893f07f232642048ed0833b23640258233292e0f940ff86d3035e06740af81df041208fc70790071f6a0774998923e841306bc02593110465077e0258233033a057c49f83b525ae0f143c9872b17aa08fc803923f0b32165c31284550a8906be00181af03fe525c3698409009608cc2bb820911b20f940ef8275015e083c0f581e50416081c2cc80df047e234c4b983bd06b211543129577054a0442107c003035e236402582330aee02bc0ff94970da61024104827507ca5a1c05a83c5078e0ef410d80df2b765c7c51141df8bb2236449f83b5078a0ef439580df27de401c91f81df0b32349c31241af800607fca4b86d30812012c11985770412236410781ae843f06ac0f4806904161664b89421b8e2a55da0d7c003001e15dc2a894970bb2115caaa81af0b3216848fc814d03d607a405a878109761c4cadd8c1917fa308c60784250619083e001804b046607fca4b86d3081215dc104893f076a024492a83c50e5624f44b8868b04e108263c992d703f907fe001804b0466525c1fc95a10da6102449f81fd0aee2f940c4910483fb000ca3a869f1dc1069e22980931c89067e4b69484833b23641f2820b040e33dc7da418987ca166426a8db727b905f67708e9b1d723b7443c8eea82d316f40acc04b263608ca08bc45701262232025c04b022e0f7c973815f02d64adc9d585bd02b25374b1e83f50a590566025811725ce47740f59392823304643c0937d022d046608b804b1e0a0f7ca4b93ab25ce4e3c0a68169023205648f78bb504aa2f220acd49700960f7c08b93ab271e4b9c0a6816902321b4c3d385bd02fa05c40ac81891a6e0cfc53541898476144c3ae87331e220cec173411987a6302408c8c2682fb012c1ef93ab23ba0e946f98d0514ae0d0460441699a0e34e48578c3682b331c426489df0aaa288463141198e6616c4064411780960f7c9d5811701f6007c19d8110822f012c28981d30227000c4954111800630ba07ec0031a0103ee0018c7c818b000c5eb404b809603149dc8c8f018a4ee40258a4d06724c3467240d78a261d7448740c9ab1a1da2062c04b017301dc05bc00304e629c203bc00319c1012e0258f05000632e400180770a2624aa03bcbb100060f4c025835d003e063c3c09497081201dc0628c690ece22b4b4e92e280ef000c19880c518b5012e03b930d009501de025800307be144c8c2892a809f000cb24404b809e012c65e9497195a4e3c973814d19821e0c26489df0aaa2884650404f8096013c5ed83d300ee172c5ba8bc480ef4e3c5ef404f809e012ca4b83391a6e4adc06380f90e6616c46958a211a2a155421295f10fb2302c682404f8096013c5078a19292e4e3c50b8a1d0b96382c3c1896c809f290c025938f0b9a0f4c5398a7716ea2992025c00317ae000c65c9497003e000c07c818f0f0234d49b588ad1f82302c680402f800632e2012c0031a69007e0018a708037000c5b540139a8e000e00d901f003e086c05c807702d2006c1f08003002600947fa88bf12a10096017801380ee007c0b4821b0036004c2d5800301720f84aba81591fea2d3a001c01f043601dc00180c8803f046405b811701ae012c027821f004a007c56740d7804a007c05b811715a9012e009801f01ae009600f80b700ee012c05c80251336032206bc0b7022e2a02027ca4d003f046400f80d7009e004c07d40d7803601dc02583dd01ae032405c8ff5117e4b940be8a5681af004c05c8077016e2dc40ce8eff16b5013e06b8077009e06240cf84f681af035c11540c9802602dc0648a7681f707fc2ad8a8a81af02dc2ad8b0c803f01dc07e801e805f004c590401f80ee069c00f85c7005e16b42f588710f9a264c08980fb13e900be00f80d70b8e01dc2d585eb10e21f3401740d7803e16ac03b85c70bd621bc45d81a7002642dc541894f02222c5a00fc1a701ae007a0d3c0770096044c05c85c500ee004c00f85ab0bd6067643788bb10c5044e00d807714160f7446d947e81f74fe455d40d783fe02dc03b93cb1619007e009801e805f))) (q (ReplayFast.packedGroup 6 0x32e023843c805b0f6495395032a1222b40168fc1045a085c44b8218819347848c9921e80af042c02b80c9035627740d281fe8193015c1ee819d080a0f1408580c9275a21cc0f740c986de042c02b819d02ee17041ee8405078e0fe405a87930f0242cc0648137027204242a6816109aa034c86b80cb00ee0c344ea80248197086cadd81108193067402b89110bb20dbc085808b014621cc06581e918a2554c22a81fc80af0f740ce840507f20f1405a878106de42cca37804f0eba08dc13f954f061a0314017852d09ea03f400985b707b20994a4280c91e2a22fc39683a700ae4c6403b423781fa0f740ce840507f202d4027878128de031427a81110026547ca4280f50fd906760ce823707f60b3c1d883b5176204441d280c5005e13d407e80770632004a17cd70722250b3e2078237876a0ec417c82cf223e006c9a0823685f34d9410442cf859e043c3dd42cf82220eac19b802e846f1e4c2ef923083bf19b4a708136833b06740d581e1034a077a0cec2f90bb204e409b819d01c60394087810903be3d0c26a82cf03d615c49d686d308121704aff80d3093e12cc86b82370e2e0d6415c9678846f1b1c17d823712960b0c08842cf85f204dc08481df027203941de81f0833b0be40858139026e038c072810f021200847a1837309aa06741de93ad11a607c41ac83c10ae24a042e080d3076a0b3cabb8c2108120ecc2b48daf05163cca1dec4d502c607ac2e08d3e86b313549d682fd91a60f04180419d85f204e4071810b026e04240108373021e487417d819d20762284161419d85f204dc087813911120bf417d80e3021604240108373237613547a180e52aaa1a7c0ce81890ae225fc2e08409050a0ecc06942f98bb2042c052808b012e028c439918d03da3d0c26a93ad11a630342a483c106b2115417c869f0ad23b2a17cc6252aee576c38b41fd821621cc04b89dd077a042c439809713ba390c0bb85c105f2135405181e9181a07f42d184af0e321c5c1ee821b078e10120fec40f0b52028c36389450d3a07f217cc10b10e6025c4ee82f903d20ef69d683c10b010be6085809713ba21cc26a80a3181a4034051810b012e27740bb843710e613542a483b3181a07cc72185c10d3e022c3dc825f0b46032c30484af06520be21d9c3d509320f941de84110d6e10943998f551eb21c84b5d41778ae205da17cc5a901461a7c29f812d05f21ee423985b31bc90be6096810b10e6135404b89dd1c86028cb3d894505f216049d6816303d2170460685a3095e37946f083b28a7f042c43984d5012e27740458e43014604d429f894501964eb4469968e81971354065453f821621cc26a809713ba022c72180a30b5a4eb4065c163019607a42e0853f1819091612f82448b670f7486184048b5b0f04ac345ab83c223ea2d4c08b014609e22d3c489007a10ea2b3c3930e3e227c3a98001114a1fd485a450188d6159c28045918b9a064c4294003800659ba2c7c00312451636001964681ab000c06a458b8006335a204c003081115ae0018a5c8ad3000ca3a456180062b6a0c7c003031d157e0018c4e8ab7000c6344273800609ca2acc0031afd154e00195d88a87000c5294537800628fa297c003139514b60018d288a53000c2b4451f800615aa28ac00319d1140e0018a6889ef000c57944f5800634ea275c0031775133e0018a488987000c56844bd8006336a25cc003151112ae0018b048953000c63d449980062ff2239c00317e9114e0018be688a3000c5bd444180062d0a210c00316bd10660018c308823000c61143f180062c9a1f2c00318310f560018c2c877f000c51143bd8006303a1d9c003196d0eae0018d42870b000c63f436b8006344a1adc00318c10d463508ffa86930f9c370954086572ca46198c1d2cc2289a18ec49509220c6e2bc928a862b4b9c3c943118baa17fc59285fc85bf02ec096939c853f0b5cb4b8fe885371e04458424d8eae1bca0d3c00308121b4c0d3417580d2116a02ec3dd076a408496b83f911ee0f141e3805d049608141c28fb702ea19ec3c9405d80064b5c3c0902111ee0fe43d1805d1a86000c65c80031de2004a02ec28f0f4640841fc88f725ae0ed408983c707ba048402e8715247e0c04126895505be4374501405d85360a3c3d1902107f223dc96b878102260174063829e85bf0ed4008809103562f540f78571030d0a7e0018b6d197233845eb8d011a8e0f4ca31834f0b9e0c443e5405d876a53e481083c7078a23dc96b87a307ba048491f82ff27e21c44362971f0152024415691e30bb243dc22a82310e56470c2a1805c853740841fc88f725ae0ed408983c707ba09fc09086d30536093412796d921e2184c2b88bd5053e40ec91f84110e2a10e416385d9224625744c3429fa0420fe447b92d7076a044c369857117aa0f741e3829b05be25540fb8a250a060a7a16fc003076a1b4c1ee92d711ee40841e3829b2db2184c12790f1049a1bec3d181210ae22f5453a903b08220b7c21c80c51da656146ee8def1bda1a046f4430d80062db216fc5030c3a0a7e05f90da85370c04aae87150e790a3e090809500960ecc30a816d04660d549cc88d901be08fc4ee809103dd09c644d8269896249fa12ad081021e46fc81f96d3026e022c8c9422b9ca61834769420f814a1a7a0ffc09703bf153409c41af9ada) (q (ReplayFast.packedGroup 6 0x20bc41e95348b8b15fc9da89da8b571e44aef443199ca1ccc69b43c98aea07c21b6d13900d622a2193c02f066203ea17fd62724110b4621882d085c3030406242dd8182044a14fd00106d9054604583f507920f0c16e840510e613542d541498b921e441fa83dd05ae47742e2814905fe0aac14f832682930fd42e4879107ba1714a6d91dd076a4cd40d081830292054430582d707965b54008914d014e0b820a4d1dd0b8a0ed406a80e3266a0684a6d818305ae0f742e492db07ea0c0415b82ab064e0c942598107178e0f2c81c81490b8d054606a92db0d921aa4353914915c204b40a885c79fc60efa2e2c2d70b8906861fa810305ae4774909857b0b8e0edca8a81a1178e21422e3c10323ba0b5c1fa85c685c3477416b83dd05c24b34b0d459fa8720052081c59f262e0fd408183c3173610122cfc59f0205160ea2c86e283fb0af434f41038b764c5408192e703fa005c2c141fda3be040c1fa85c90f221714a6d85c725b606d406a86cf0bc607f432989bb0752341435b8cee8bc752740538099178e00841928135017e226c85345e19a924bfc68245df81324a822e5c4c705de31aa284cee70dfe3e7a0bfc5091865040e8e285bb07ea00fc2e58bed01e2005c08186f529b64c540bf45cb87ea041c9fb832525de0f7cb4385f12721172605a83f5081617241e183b50b8917261fa82f307ea102c1e180b50b8f043c4b5914c8b8b0fd4087885087ab0f543308cec8b831e0c5ef45b38306465c96c45a98c161d622cfc2dd0b07043c4d0419f96fa30d40cf8c24845b15fc4a380a5045a04da2c0c7130f2515a69bb852c8acf055466e4553984e1ccc5ff402d87e600b22a1c3d307ae314a29fd66326d6347212cc25921f600ec09c453787fe444a28bc1830da6000c70f450999ca08ec64045078a0e1ae435b8be28a0f34ac3608be88547141c14a82a31e11141e7a382991e05140e367855b1e7506de17181b71459140633593e089f703bc52a8dbc86e733940a9837289cf16ec86d435b8a0e31aa137c6630acd04963458124842f434480e412ba36a17ea060c01d042e14b4281949501aa03f406088390f9e200c1b683a916b20fdc095826f0f02045c060818f28ce139c900802f0812154c26689590ade062c8828747167109be06083f70a06525406a80fd075204ac0a995032cc25e3c35883ab0a06525406a80fd10720d3c1d483d316b2054c13782390f962ec41ad9201005e03ec27d92e286b70dac1ad83ed0a0104ae06788390fa21ef403f812b298a59ca25ec1550979140e2738076833b0cc40ce4501901a13ee1ee951c89cf51bc05b44df89be1402073c15701cd053e1f08303029e0bfa26cc1532a0500b63c183d902ca00b2267c5cf1c1512a636b93a3153a4c0c41f88be805b173c01641798d3205e434f44a39cba36040e38f3689330554a81445993665cec23884671ed1106e2cc924e882b477c881843a8823145c28c8e7887df39341f78d68881f115c227858487f713ec8b343ef837e386a1dcce4f037e3872103c6fd1d9d05962e78b748197191c0654131ab4a0f84072820702ca0ee4098431b863641221f4d27f09b10f563308191178104c609883e102164b2410389e500d246fa1dfc9bf077e06fc0e68e48877f35940e18d52877b30dc6158a2918110ece2cd91fe874f166c8fb438f8af64e4a1c2d3b901a90dce672815716c10dbe2ea928286331e4caa342fb8086479a179d54721c90b3e8269260805b1adc016423f8f06106a11bc1a502c64eb2116c12d0b3d088e1f7906c843703ec11d80768433031410bc01d06190836303961683ff2f6c35b8bc4836f28240668b5c834f142435c86c11a59065e35b86b9170d05161c78bc2823b064c0cb8bb281ff0ea468240e787520d3c39992fa803b007478280c1a8de007a00ec3f7003a177411184e72b4e52541ef81210182116410380e72b46051487140e7803a07fc060c0c11e0a039c08e8bb101fd0476198838481ff0ce419884a881cf00748c58f05023a00ba060c01d231603040a28e70818300748c585dd09ce0fdcad38f051252039c20a81a713ca03041bc40e7803a0f7c78280e704e62fba073c01d2316083409093ef0ec2010c1fb85dd044624a40db80e70a761dbc07f94951e0a139ca0b8588836f0fdc00e85dd0446139c8c592852a2e4fba073c76f003a03fc49485dd09ce5254782821701ce0ebc4de8695081206dc76e40e7803a0f7c0738bee842f08341ef801d0242462ca6e8599292a03541fb85dd04463c1410c83df003a04848c5820d29ba16642ee82168433099c64a8110842f0b0c80f829081ff03fcb34420d803a07fe1fb85dd04461164b8f419d866a114a0a2c039006e4fba07fcf050f25039e7828272803b51bc119804b2d6a531c00e81ff07be17848f4819d040d00761fb83df080a0fdc30083df07ee0074a3782330096035480f8f05114e3f7c03580e7047e08842a18537028a140c1f482cb05e6155c07f84cf075e212cad183bf0b0635c20ffd46f0466012c1fb83df291e47b44908222803b083400e85972b4d07f67548d690396386a00ec207041a414400e419d87ee5774006822281cf037c1fb80e7094647e42df81210466012c06a82730b0608f420486c2828b0fdc1ef819d044605141e5419d87ee0f7c2cb904523f105de32086470e39) (ReplayFast.packedGroup 6 0x5984685424d8352345c3c18151022e560465083f5049a511416b8b53208216f48fc88ad23ba342c1bc9663199d09360a8833f18c505460d48d17022e297c126946f177a0a443c0815119420fd40a481a118c6343467583d70d7216c4b0a95f882a3045c148878114be0934a378bbd0352345c4cb93a302a222fc5a98fc3266a318c9bb8d0a8523297c12685c91942297ca378bbd0352345c4cb811726fa05445a9424d822e073e0d48d171a2a1e442ff81cf177a173c675853d0aea4b549b88ae51a1a16f44838b52839f345408b879107ee007427494732a8e2d4c6858c630b76333c96f8d0c83530a440e78c6303520932148c78f022d09365d88d1483530ccc0d441cfadc2045a0d4cea51941063e1df80d481d3064c0c88c028007000c25c84c302b613da001c003097a1102060d2810969025606083b501d2063c04a8137021e5542074c095018206940d4818f01d2417c038826303160e941268021039e007cb8f945300860624275856b06d614542af963b069e5872126c18f049a007cb8f80bb06ad09360608095039f174420d83b504cd03ae1fa83ca8183063c04a905f2d06073c038903b031e025482f829108b206242a0824d0182225481b81b1002e10e421b864b0a1616fc8a6801f01d65c7a126c18f20be0a4404a818900e2093444a903705e310e4a1184368523073c038903b203e062c13180e900e2073c8af8d17074a226467583af177a58ec3ed880907360d3c667424d80e2073c10fd01f2075073e04a86790cee19cc392418f812a01c40f082b113da063c13385970bba565491c9039206e0edc00b83f507b647e4a8a83cb063e26820c7c071056202544f681e1028e06c40c78095099a0ac49498607239e417c9ab843d24d9063e20f80b281d3025403885db043e063c126943f01d1063e2ed807124120a440a381b081d3063c03883fd043e407c44a90370362005ca8a81cf026e0bc41ab80e9139a5c7c06a86cf145e2702178c01707c603b417841cf87fa063c10f8071203e06c4a8a8017206e40e444a831f23a65d041fe83cb1fb60f8c05b89cd0d9e035407789c12e3e28ba0c7c21f012a176c1fc94cb1346529c0e788fd1152007c191831f031e52dc20196c0839f0fe4a65807120720d5c191831f039e1df21abc1371406007a10fc09500e2087c81d90d720361fec77b421f812a176c038824d076a457a04ac0952036403480f8356812b12a482f821f092a025429ec75d1da6401468b44a9a0be087c24a8095294e045a1abc3b50369087e0f082b129e606d4a37964e812b417c22e845905622b0202ec0fb00af02541ab821f0952015c29e80c480af015c02e801f066a00ba1f8c3dd2cfe484431e859e843f525402e8057003e12a4089878d06820eaa02ec21f06ae017420c809507e2015c00f84a90f0211442f1830b0b8d178ea2284728b8f031401794d50fb21f3418695bd0a5914f63c08013288a0c3202ec05700ba007a1abc09509521e3402b83ab003e1e0418696610a59087e3d1811081bf027c295409580ae2364a4b84a907ba0254025816d27323f541d8823301be166c7a189dd004224340f7821f00c65ba41ab90cb279d12a629e818f09524c9c01744a985a656842548013018a246429644a9895214f602b801e89530484139809506190e0636382570e724be213dc71f0d461d3c3d04255acce3fdc48441518b720bdc3c184a881e70224399840901e64c345b141198f024c72079c0f315ee0484044840903f216e40a992fd03061f2c7e08bb11a720464821955719e50466274815081e702242048255208603cc4a18575276903ce090811901e62d8a12ac121292a3c142748d3119e603bc52a8bb10eba34e43a88dd881e72ae43ec87cd248e3472044c0890f0210249be80f282a329540778db0811302242048151261a2d1c20480890f22337412a8ad281131024672827b149a02245a3819b0f06339c41b8339191d022613d8a4d19ca022404a833f18a5022620483df0b7a4b9c13d969b29be10249c78ce70112410c13d8a4d19ca560464783f525ce4adc01f818502820f7c16b83ca84f702248218ce519ba16c420480f3271e4cd46738543137633643c181652dbe323c36a8151229a0664087832905620eda079cb4702a22b4c0c1971519b902260448ad319ba1024369801d25362d1c0c1818b07b205541c0878f28d203cc13d87631c361a9429e8943123a17161d280b48a7b20b429e86472c110e06672946f149a00745a38ce70f06066a13dcad319ba00745a38255830638820cdd66119b10546044904308120544526819b1286012c5a382550b9a323c5bb87d90f9a56f466c42558336250c41b80d6833715d498d93b50bfe16f46728cd90f0259845a34151881209541fa914d021e066c051815104f5095604490430812323c2e28255261a0e022e2d3352dc22d1c67383d90b8a33940b28cd88b8b5b846738cdd276a1e442ba857f19b21d744a18ccf06ea1394b554381991e102412a93b50f224b5c05a838104b2154c0f6862284ab314c2048cdd0b62339417b86b919ce529c3c7857f25ae333c36785530d3e19fc7c6419b833645340a4810f0146029412a89310aa61a7c0f68cba8113407c6478cd9003a2d1c204949512863374a378a4d019e171466784250aaa0cc462987a309d2154c67280890d6e))))) (q (q (q (ReplayFast.packedGroup 6 0xec408c85ab04be035c6728d3d17b630cc6828ce30e8e4f642f040d7835207b42ff825f023202941d881e70352078494d81ed074a06f43c0878f04661d7419580d7253606dc1a08a1a836f4b9c0db8df3068229da0dbcb4f2baa08ac0db8cf286570e948098bff16fe37cc604425f8352181408c41b788fa494208cc1a90c5a1a7c0bf81a3023215541d881e703da078419586d3294e4b9c12f81b716e2107c69c815b1c75097e36980891dc106de0f681e10762079c19586d325ce4a6c1e9878304be2c845b18b4f0e8a0fcc2e7936b069e3eb40db88ad0802100cb2a93dc865716ec7e284cd138a180a12fc3b103ce477c369825f19e6056c3998e3a84bf07843c191df07a20ec494d83a507da0d3cb328bc90b9e06dc2cc931d0802100c9ee82cb101a22b429f41b78f06477c2e890ff0e8e1dc445f8fc30a7d04660d181ed03c206a40bf94a70ba20ec40f392e7074a06f48098bff165230243c1834f023259940db9123184d09163968fc50aa506de0348bff2902180460e920d0da6154c0db8c268233174499292970232309a0d1c1a902fe1744316869f0762079c97381e103da0e946728b6f1a0a0d3c0d18245264a4a5c69b81198b320464b32424599ca01a4a4086011a56483436984311a6e06de0ad81d51c5d068e9738b6f18660ec467285d12246152c36984311a6e40340ad894c82ff18b434f83b1035207840f681bd065618c49ec81a302fe06dc28d8ed282ff06f40f681e103520ec4316832b0c62068c04580970d3e464c22d85d3207e181c308921d07fe25f4096825f048a3784218817f1e15068e9ec929b074a068c325864d19ca352468285ff0f0237ca326c3a50aaa404c5ff8c090e1637ca325cd3d0aaa30aa318d4a70eb9146e4268c2b066e0cf4659814918ed0cae31681e703524b9c0f081ed0c621e043c7875d04661a7c769832b0bc2155428d463183da17fc0d4462d835207b49da41a383462dfa315ce112945051607781448c1b18347608ed708223ad2310ceb108d63b2226fcdb11b7e370426f8dba8c3f15545134615807a0bc2306c60d08c611ac757460d9d7e117c759451b9dae146c725460583c207b49ad90808c0300f423484368a533dbc7ac84111f0d11a62dd934488bb464c082903e84371fc48b941a983da044422e801f014a015c1d89237035214a43698409043613d401284691e0d14a622e801f0762015c08881ed03ce1804286860523e214a2302c1e703da143404b80a523ea559a300c11100ae0ec491b845d003e0ffcab380a50a6f14dc84241a988ba007c0d488732236117400f81a910e607b404581e10d1a0ec402b9237014a044409680bf210a1a7c302854b0c0219ac2ce84cd26e62ec490f911308120c147cc8e8305da03ea302c69f23f615765d886a08353117400f80a503c2079c9d684d507820f14205855d0d3e1e340d486018bb243fa2aec45d003e07840f6808b0d1a0ec408880570a5348dc842445d82220cee02b833a810f1174043451f88ba14a2215c45d085511b622e851e888f1174223444588ba1112221c45d0885045e23681168aab19fc08b446f88de045a235c46b022d02060408116884f109c08b407b80f6045a238c55d022d11a62aa811688cf11a408b446588ce045a231c465022d1186231811688bf118408b441188be045a141c471022d06de20881b684df0a0c13745f18e26320a17bc48505ed05461d781508b031ddc2c042cfa51e0b3a2f6c12d1465085630c82148b4f19042d345eb87a64dd22f4c5bd227a00e47e945b18c822202210c5b10b7210822f3c3d9136e3f722f2d2810521164e7448e9704de3b922b1c563022d148e1b582910ae615b421a44a580d64f4a128c2510755107618680c50026173c07e890b00ed10462088e730a463e9a115c22b286d0bde06a857b20c103ae16b83dd01d506de7318f750a363df2095c5d10255040e0818a290465040e20e937d0b7a4b249c7875d25ce1e4436781030b2605ec25281b70ea231dc4bc82f7196512963c885bd25924e3ca6d84a48b27320469587351a79040e367875d020623044dd8ee682071d4497f8c771a46337c1eb82d502ca34c40818cb2894b1d742c98751094a31da2c9c6cf036f304c773407f80fe045a0cbc5af0b25051636794b91b86065c0a241a78d9e04840d38dc301a206da10cc1f9043110564628414836f06dc63645e3852212dc38d45dd8cd6171e134845a8b3f2fdc81a8a268b1f02640468020837307dc0dc80d48ad7050c0a381f1031d0ee61dc8d6a8a83002400880b08a7b375476543878a9a0e1a28bc489098505e60bc81888a2b071c14b95c91cbd07460e88c888a1719e43368290892f361471581cd1e8906260c48497022d13de3858f3882ab34dc0aa8b6e89d7122c0fe44c385761a7a25ec4c71a563b3425cc7071d950326064814a896b3bcc4d486968953191c84942518df61e0400d878104a212561fc954688a70cfc1a0845286770cec07d44918812145a22cc27300ed1106aa2917a884b054c0aa8c4a883f34e43998ce685cf0b9c537439ba5fa054c3e3437981fa12ac1d480768107020c08b436b892a116408b431f8b1e12aa148c491049b5d5c08b41d5884a045a061c0c312ed073e0ea95ca83531a848fd415184962bd208bc117039e06a468b878302a209345de801d16a6) (q (ReplayFast.packedGroup 6 0x174406181452bd60b2416086070cf20274054822f0c090516061805d01a20ed406080b7066a024403a8ed311be02d43c7867702c6280c0a282ad21ce093c6f2864a82c7237c1da91df1da64a2c0b183451362406c126416381520ab430684b70a7a3a8c3108d0507263a520a2c05d0122034446f83b5066a02dc0608075016a1e3c76986770186477c501809d015210ec094c6211d95030e02e809101a2237c1da80b50f1e0cd405b80c100ea3b4c33b80c30242237c1da80b50f1e01d47698bd5283a144c13f81292aba190487381451bca32f465386b70b263aa20a2c12114ea48fc2e541298ba20ed405a878f11be0afcb6180a90cd6199c90e854b0ff613140c5895d14ea4b9c1c5923f05de04a2061c05d016e034404888df076a02d43c78335018201d4769867717aa0abc15d81f503ee069402280210942139c945830709ae42e48694075876a02d43c788df2ade1d7403a883b06a101d61da80b50f1e1d745ea90d70d421d1c3c088df0242558c16380750152030c21d860d115619d40f9875b0c321c9c364816327723fb49948161078e051407781a7228e4e6a0b1c3b502420984147853f247d030e061959d04c1030602e80d1076a02d43c780c11da61d748ef96028183017406883b5016a1e3c46f8091016e048433b816301820f6c8ef86d281830ed428981bd080a0f148ef86d32e0e4ee4af5824b280617bc06080ef14aa137a0b1c3b511be2f548ef86d32e0e29ec81d80a90bde0e0c15f40d180ba02dc9da8091019b0484658859e81875b848ef875c812301740619177016a1e3c06685bb01224c6c0db4091819a017406180b50f1e1e048ee917702d20cd40908091029a3864119875d1da6105c2f09503067e1bfc62e8c8503ae2e32048c05d019a16ec1fa80c3016a1e3c8ee917702d23fb405b833503e607dc0c58091013a03441ff93d11a8a3b4c094833f26361782094c7811666314c6428b8d0d5a20ca068cfc511c610ba066c05d07ea030c8ee81691fda02dc09086d3025203340b180ef1b7236fc6d884e110ad03368bb80d1067e03345b740d1a3ba034405a8781165904a602e83f51fda1b4c20283c3079a02d43c7878123ba45dc0b48335029a3b448218431067e2ccc09481fb0f964104642412981a22cb2061c05d07ea3fb418580b7076a035c06183dd2dc20b5ca3d83f1036e17449ee81290da605cc0f88267054a154c0d78e1e82e70f7416b83f527ba07742a492a901d504a6061805d07ea0ed4b70947b0405030e1da80d700ba0fd47f680b7018607c409485bb08ee0dbc0b983ff2526477c02e8fed07fe351476983b5024208cc0db92730b5614da0b9c5bb06de3f1421781b70b3a1e442fd4129876a035c0b483f51fda1b4c0ce81211ada04a40b1c0ef1b8d030e1da80d702d20fd47f6812104aa030c3698d6d1bea04a4b448dc6818707741da80d700ba0fd47f680b70b76058c0b993b506de06dc2e886030d4243c40618df484ab0ed402e83f5016e06742dd836f276a080e8ef81b7824208cc3ae867a833b0ed47f68553068219ca0b4c05d024205a202ec19d07560cfc02e419d82420cec02b80fb033a00bc1fa83b52d0e0c3402b81b704060334a5582550f961e043c6950905d2004c1cb80fc84ab0ed4090819d005e0fd420383c32d0e080ca5587cb1f8209544d18233295e03f212ac7cb1f821f3402b83350abe095400983312c761d1c892858c8663173c45f87d90eea2ac4b1c4203866a03120cec33100b902de090819d0afe15dc025830d033a15fc09080b700ee06742bf857d024215dc119855106a600920cec20300ae0d940ce85710406114c32642558842048405b830d01f6009403b80c501fa09542af834f0c21193609080b70812015c19a80b50f021e340628013064e0fd48599687079a0f0c2108d030ed1114e1018121076a0cea0cec20300ae19341da811308a606741fc83ab005e1e348c2945b0dce0f0ca9e464d816a080c02b81130f1a0d961d5833f01f5080e2ba864d016a1e3c3ae8ed30cc2193405a878f22ee15d4090857b0bc20ce453191dd2756536c1b281e904065c7a1b2c36529b619de53183390bc10d9636985e1067e3b447518e1506ca314a330c64d016a1e3c8bb85750cc219dc33dced324e60d042f046778c9a02d43c785750eb919360908575009615ec19a81ed0cee1e3c326467787620ed4330875d1da649cc1a080810da635b4339c0f30861198609082328097012c11945e5876a17941a2465f9eb63dc42308da28cb73b2c2378eb08bcb0b2444d85e48ca75734091432b88120caa326c1212e3e280c75295ce8c63174c2eb91931e01175e77c90a6866b0cd432686310bae0fdca9d4335866a18c43c885ff0c61193631891770669030e2dd84cd264a030c2d14335a03e0cd42b2c5650c9732f419f8c46866b18c494d818b0242525411983f72ba6407c3d183dd2dc2101420583a50f020cd42cf834119790cd619a833919ca301c8678c348c63015c80f83268c230ba431446058876183219dc1110676007a300c005087114fe575818688db13748a2881f10ba11b228dc69502210f5e1eb8086892700940ea852c87af1e5c3d743d19d5635ac0e28e4e86571b4c6b6425f94ca281c53592df1469079e3db92d329860a420f0c4930c1906de1ec83d71665035e0f081a92536) (ReplayFast.packedGroup 6 0x397c01881e522fd00ce0b2807b0c863a0c15982bd0c8218f431f86930c4e09fc88680851eaa362478c8f591c5a397c176813d0066016c0df87bf1eb602dc26d85390b0902160b2843f00f615443218e830c7a18fc349860704fe02e40428f9904aa0e1471940858566059488680b9071e01ec32182bd0c820cec741863f0d26189c13f8e9f05da1fac3d9882106ce02140de80e1085a136c2c2853901da138c19040ed9c4a381c0198e3681c30384076801e871f014c0288e5a86cf02dc03f80d48173059403d8643057a3a0c31e863f1b3a36846a882ed06ce138c82c80e101da02e20b2c643057a190419d8e83056618f431f86910d26189c13f8329071e05941e78d9d1b323a7c26e87eb104210b407080ed0756007c37f8d9f096e280a1e7c38f022e3b221c7c3291ea23d546c48f191d3e0bb43f187eb1f921ecc83d8f57096e37e490192af0cc6158c7ad88ab0a290ca61948f511b1211947a443298652045c2308f66865336442088d9880f7190c15e864106763a0c159863d0d221a4c313827f03d60ca406a83611d3e1f8c3f58fc910420f3c26d83f10756161c289807b085a038400f807f06720e3a03dc3611d3e1f8c8438d891e9201ec06d43f183d60ca41e786431d0609fc15e864106761a4c31e83611d3e1f8c7e482b30536362478c8f4920f621a41cb8df90ba612cc8cb43cf8c863a0c13f82bd0c820cec349863d06c23a7c3f1908701aa161428982b3057a190434983cf1b2235e403080da879f144c34982bd0c820acc03d80db1d790e5e1f88f56871f36449568d78865318f431f8693071e1a4c0f583290a6a47921c7ced103d613e42c48ecd0bea1d8c76a432983d60af432082b30c7a1a4434981a7071e379419481371d9a280c1cb8a730dfe3d5a1cbc2bd026e280c00f80ed14750e3e25792770c2d0e1627181bf0f3903b6070869303aa03b414d4321837e39b20b2cda1022e3e1a081d43314e503b62e982bd0c8218f431f86910d26182430383b5075e03b460883dd0a22040c9c7801d0df251742588ecd14061adc539410381aa5734442893514d601fc6ce8da10d6e10c2076c0d50c86190431e80ed01de0bbcba2807f146903b695b938f25ce0074076963d0d4200fc81b88850c060612070c3af02061a4c0ea8427057a190c320863d0c7e1a4413f81651d0603841c2838f0812143480a85970642094429c910d1c724284918438f9f320e3c1e1438582060af431e863f0d260c841c28f99071f1bfc8508f9c870b1a4c31e82bd02060384190816508121adc6ce81171f0604dc27c826881c3040c34982bd0c7a0384190c6b7064103860818693057a18f40708137096e0c9637f8ece81c30af4070870321423e5a070c2bd1b3a0c8408b80e086433dac2308d9c82cb1a4c0b2829b8d260af40b7cd6308c23af20b2c3211109040e15e86410c7e1a44349860b0756040c1d783c3086216ec49a83ab270e44d42f0865e828310c41e141038d221a4c0ea81031a6e1a4414d83aa82071a4c213864304fe040c741812105da3a7c3f387ff0695040e34982bd0c7a040c08b8d9c820718f434986910756038615e8f9b1f0617d409b83210bb902f62e986910c12181c04c82bd056a17b407880b5017a02fc3c784c10df2430c19240db889219946bc84611e31018e9c78d410206036c031946f0b7a4b240708c67189a2e2462083d302c9040e9c993b925de105c1e640e181b616f496480630df61b3c9c985d3200e0384a3791f9271e4af4081812d02123a643f891430b0a050c19e81410eba1bbc0b5816f2d5e108a0b7cfcb1bc105ae87a93bd232a0a420a0cb79182e2fec5f983cf02c9040e2de80630df64e4c8fc813703d2040c0088321011e01a45dc8396820716f48fc9393026e07a406a80db2592018c37d86cf26fa0f7ca37900717da1fc42c281412e8e122c5098de11d0622f490d83cb0802246c5bc81031805036e9c985bd23f206848a68199021e07a42c284a72e8e0f341db40639a7a018c9c785bd1a8251cc5e8810319f5032625b829080c72bfc69e83850b7a4b24064815f02d605bc4a186d300c6036c8a18873026e1094037857f247903261c785bd04160f0489e80db070a250c369842f025a21cc052808b2726078c064442f8b7a4b2431b8425826e08bc1e1806f096e140422d406382de057c09c8947026a018c43981e908ba10861178528882f129c2c2440783aa3ac21f8c4611ed90f362de831287873dbc6d084611eb10e5e34f81ae87073d7c7a684651b190d962e8900d04ce4a5a1b0cd691d6e1184761435386a6364c6d484111b150d4e1a98f5d08ca3d2a1a9c11708c23dda1a8c79b03110cee7418949006a362219ac75d1da63a1ca2843318bc25522172d4c7291e03c216bc4671ac50b0623c927b05e2116a156c65b1ac50a3e2128b3284ab3e0c7b58a311cd103066b380c11ac909361778a34845f4a3c4ec8138840758e49d080f50ca107ee0a9845883af075ca3780c483af064407e41b781ca267a001c0030812060c3698e1e835f3af4758845f1d95069e03785dc834b0b94314419f824e368a0cec3611c6905ce0bb916a82c71a8434e414581de0b5cafe40d19ba235341418dd28187067c67240c188d63582048cdcd1ba611ac6e8407580ba02dc19a809101a2237c1da80b50f1e030403a8ed30cee))) (q (ReplayFast.packedGroup 6 0x2c00f811301fa14b4aab81910fb22a747e186d526ee4f8c07d8bed026200949b5807683b3173c02e81f9083a0d7429780fd2aae064448387d90fbe2a747e188c31fa2510c13d948483a7054c03b41d186be4e220d6c05d01890696442800523cd05f60a6972480bb017416e414d807a105a07bc099082d0176005951b003d002e005814d00ba568416e405d81ee0c34005814d0b7209cc02e84ab08b20c9c1bc9681002603f407d962307da0d3c0d2414d80ba12ac07b8459029a0c3400980c5084203f20a6cbb1001503de02e80f700160f7c8c28121022606b468d963d0b7e47e468d801d02423a6481b8a0312b25a9207bc4ab0432002c13983df230a0de408980770bb24f9407b81d100160f7c8c281130bb2346ca44822108ae05341a495f500d6280a0a6c5bf23f2053400583df230a044c22b85d900fa15442b781d90f8a20140be87471fd603f20bec121094a153c9318a0281ef1b4c1ff8d450b7e346c110930709fe47e200ac007000a00dc292400b80ba12ac00583ab02260cfc19c80fb03a600ba005c2e104e606f41d5858b07f203dc03e9687076e002c195833f06720ac401786f70029002e0de82730422162c07b83f92d0e0edc03e83df0242144c18785bf0942127c105860f08ae05f4005910082fb13341fc85db075604840be83cf0a7a358c4ae905481ef162c090817d037a084413981fb08b2124407b807f1ac6110470a40f7899a25642b78895281643e42cd80f6802b005407d41598b822f6a03ec159024201f4025801d0ac20e7a03ec15900ba01f406a807f0ade05640d6c273035907462048ed0808b0afc16380452779073607586ce824f07340938dde80fb056403e81d100ae0efe2ad86cf1d990746090815900fa05f403c801d01aa01fcb41953f0c82074421e8895008e0efa0e8c44b0bb20f7c00e90c7099a4c94af191050b0254e203ec15900f2074406a807d00fe146cb4141d180ba056609085bd03a2056406a41d18b7a01fc881807f00fa06f4973814d0b7a4e3c090801d046606d40e8875d210215442bc8ed324e6160c4de8e51024208cc93983af037a160c1d290430b9a4db41f9841e83a34b9c03f81bd003a06d40e88579256e00fc21d818500f20484b438a0307ea5b2221dd38f0eba45dc76996350ced074603c81d1094510be2e78012885b1b3c2ad8ee4884b191c36f4377a5160c0c323919e85b33e447ac846b1f0d0b5638a812884bf154c2aa843084031a7c0188ffa831b00b45d88a7682b7007c8bb83b111be16ac31687910bfe15d42bd8f2f0da60dd41e1818d27b229da016c01f0ede00b45398791040245dc1d885ff0aea15ec0f582e70eba3cbc3698e3d149a056c5354201805a29cc1ec8a6501aa0b5400f879114ca16dc0fc8a1b14ae0fdc274954714aa29340a9825f04024b543e5852714dd0b5600f87910ede173c52b89071216555c0c88a6b149a1f643ed87df25aa1f3440488c314de0b9c3ae941328c65accbaa8a35018e1b541bb87190e36290c3628475024a289a016c3d914ca16dc35b8783272a22b445d802d2dbe10b453285b707b21e0c35b96df084a295c3c1801f14360fdca4a80d523be29ac16a8a4d1f760b62216c78314de557c212442793e238d2016c02d0dae109651c8a1a805b00b45324423aca21db2210c5cf1215105e021813887e30c0c51a43cfad8e00c434f439987d652c21cbc75d05ce3b4a08dc9d902350a660418d5b0532359a113c0a9044d0e3eac1898c870b0fcc2c843678afe03520d4c0a303510d8e09b97370bc50cee11e84aa8643162425b84208537427c0188ef2831b0a6c3ae83f9003e17549c791350e42533c33a818d1156445c22d831111fe00440028a732d8e25f4a0d8f2f03de0ed430f8f90831b007c3ae84ad096e52642ea938f226a1c843e08f2f2bbe29bc06a81b5030627c40c68e08853712543ae4205945e5bea0e0d4872d8a20ea0cbc3db075e3eec1258205229e4bd20bdc01f25ce05ec535829b14ca065c00f85bd220607041194197803e4ee406a92b7018e4b9c0a6801d0ac607540cb88bf0fb2286c00f93b901aa0c840c88a568643007c14d930d14e64adc0638d7701ea1e0c26793a11032290c36a90d514690a6e00f938f14ed0a2e14b850683f707ec1864255ab9a2bac0d941e586820ce4956416583da4932076c12d096e1c5c25e40e18516014c3f9907a817b00a414b8086810b3d547c6845f1ed500c601880b5017a1e3c05e83f90062190c31e863f0d223a0c7f885030ab63e641b1808500ed02f631e8ecd04aa18f4348863f0c8600c41ef83dd017a059452a80bd0d2218f432180310d2618fc12a83db01da3a0c07091c503c902f6348863d0c8600c434987930c7e09541ed80ed07ba0f7c74180e101de02f48a681e58be21bfc0f242558c7a190c01892f5182603820f2cf9d06c63cf20b2ce831bae372c1b195b501d904f635b8d1c81db425c4dd40e181c200c475140e18d2200c4321863f01c218fc3218e8306c63b42070d5b519c9036e0b78eb081730e5c6cf40858062190c31f95b480f7078c30d926280b7016c23281171e9d016e6cb84111b1d00ce2308f7a806309fc3498641057a0acc3218e8302ca01ec019863f07860cec31e83611d3e1f8c7e490870536362478c8f491c5a014c8a080db0a26533c32f871f0732) (q (ReplayFast.packedGroup 6 0xc6403b84010036004c128800b036e007a017c04f0316015c017801304a20eac02e813108e6114487e841880ef044c026404f809e01341f080030016007c12583bb075e552c2c74057805e0134001801304a20eac005801f07f245e402b8113270601dc06380e5061a263c92b83e480ef015c00d81bd00ba002c00f8895009e01340098077029e003481b8065025d01de026805d00260fe48bc80570226006c0de81b50bb62254aa383e104ae497c1b882152a5208c47bf86f12461015e005801f0036075c723404f809a002c085801e805f0134005801f26ca00ba026c013077d00be1fa80130631006e00d80d5002600bc7f6816d07f20c54ad7402f8026006c06a8057292e1b4c204842c803712ac186801300ae156c00d83b1272e04cc02681108037017406280fd07d6004c128805701f60eac7ee88ad07b201dc1a785e7101a00bc16580130016007c00d93630f25006e009801a809b000c009804d04ee09d4303820d000a0974151404d8006004c1d5800b003e1ee4add80a52562155479882891e8d000e027808f05660abc02e81070156000c0da856103a2004c06a83791cae0ad46aa802900160fe4b43830d0cda045413f8251035203643f387eb0ffe1ecc1a180870616013481d40d99d3e136412040ab809e023c15981728007004c027866d022a074404782b50566041c02e83f92d0e000c2b784cd20d609b405596b7206e03ac06a855b0d9e0de424b40ab811e00c41fc8013009e19b408a810703a20accb4380030ade133483580dd0bb602ac99280d90eaa3dfc87891552056143463792a9039a1aba0e8c04f011e0acc09941b783ae395208ac69f00621a5a083c04f134a004c336808f00621a5c005801f020e1e4c1fc8fed056624fc08a914d20750456008800500e2089a083c00b003e013c4d292d703bd023e02789a52cd60d5a027c1d1036e0454009805d0016007c08389550076190c1f08057009e0fe47f8916f0d3e4244ac9837124ea2414047859d036a234c1e5404f822a041c0db805713d6190c0e880130d3e044cab885172122122c20692750a1a49a4009879304a2013c19d8faa820f004c0fc820903f206dc0e880130632041ca3e41f9836e015c1ee81d1022a004c02e800b003e0fe4b4a8ff103fa13ac1db84830136023c1c381f90bb6135458585470a8a40dc8b892f883f3017406a8561036a39244b3823c83a3045415e8113036f045400983ab00ba002c00f81b703a200c415e80a70d2e0804333820d02e624142b081b50b0e0c7c73a86ff1ced07661ed838c83a3004c1d58111067a03ea0dbc0130016007c0d6c0a3041d06a6009825107561ae41759508826300bc009833707550456009800b003e43a409881a9005e06b41ef8111057206dc1d7801304a203ec03b80fd0a8614b4166811526ed06b68748111061a04c41ec81a9035a015c01783a500ba002c00f83af018a01dc25580fd03ae0d3c41c82130f9506b601780fb00260ccc1d540dd87fa03720d4c00b229a007a0b9c0132a5504c609882bf21d20442099c013195602d2098c6430026002c00f8113016a1e4c1fc840507b64ae42ef82608227004c7e78ff0820f004c07ad21d241d039e6e28136804b5534b59401381ea1b9408380e70016007c00981310619004e08980f50dd200bc08380fd00ba03143c080e72b5e12ac0c8802503b20e941d7811102665d543a3847510161f7cb1d801282671b8431289710e3a1a3c1c0808312e9041e089878101ce041caf78110804b03f402e80c50026173c4838024820f044c07d878101ce4e2c197802e81cf044c02e80c50abe03f407a86d50f02002c00f8077069e039c18685b903f612ac96b80b500ae06a408883a501f6096409b8139065e08ec19180bb005e4bac08383c1026618740b9872d0026074427a8571046e14340218bc682e70f4c40882e90bd504ce20486d31295039e089878129d600bc07392d700ae044419780fa81cf044c3c0800b003e02d429685b500ee0f4c07e80f509560edc099871d0d6205cc09b808d17da039c01241738016007c1918173025a029c68d84090da60c820b9d287058504ce08987810016007c05a852d203203d43878695057a0ae4a3e8137027203ec25b81730d820d8207ac1130f02002c00f805d0e362ec406280fd0abe04cc2558191035a04440fc8077069e07ec186901929d60f1c05a802f057a0ae409b88cb01ea03ecb5187d91aee004a0fdc42f121507e63c095ee835b044c09987810e3619f438c827f035a07649c5802f25a6379413f878105e60f1c25581ad0ab203f402e80c50d6203d40fd81f90e5a0df4101830d07b216e43eb83988407002c00f92ef1196449a0fdc0fd095606b43c0938b005e099402e80c5032245b472041f98f02002c00f938b005e099413f84ab2e6a08e4a26813900f20e6415487f70fb507668838112835b09fc3c090e482672ec4089805d018a157c07e800b003e1e0438c86b10e3656bc96b80b500ae01dc0d480fb026e04e41e9834f2cd6031c088832f047600bc40783f50265044e5d880130016007c0ec8057022617640d681f907b63fb41d883c515f20c3499088bf0fb2080a0fcc1ad03b207e4186811300ae01dcaea80250ae21654456856901f507e6005801f0226525c168822f08121b4c2498eb883b306b425581d9061a) (ReplayFast.packedGroup 6 0x5be7fc83c30a1e10c20a4c291059e0bc40b681b4814304b41819119061606ba007c00f020e099c05091e305aa487451881ae8143041c00782d50142487451840a185aa003c08380a125220522050c0a102de3ac48268173291d02860b681e3209a0ab4758910d02dd003e08382d5001e08d494880a11c8d08d60078149a43a04540d740a19d7a05bc6b18eb108ce49ec7658e15037e0bda007d21d001e1b3a008c06f0b8d003e08a843f05aa06a406c80fd261e00440a4831103f208d41358137098205d400780a1206205cc06a8197030614f417ac43106e638d2135c1090b8d028621f806902ea003c0588269240d004621f801101424a440ba800f0165028608a82d5014205cc82682ac8143004407e811505aa06a444d845b00de1eec11a84c10d4e1b243248e871bca280c50f4011a61e0f7408a82d501b20cf4050889b08b60b0c163801105ea1004b7640a184d249dc13590d501424cb219ec3dd087e0b5406c929100d205d4007917d02e609a4ac1838f229e065c83b8f2f084d0b5619e82d506ca045433580ae86cb0cf409442d585aa0cf6824864723764a441b2833d08064b1c367433d8e2a0cf21b2d2c3252206e208bc11701810d7e20192c6867b062408c904c822f3b5c08b8eb4862305348f1429d96761264656426b8d92467c57142678e2a50d20f9c1d50ac63d420edd0d10409058e8f98c49026d0466089802e818b11846d540a981523de2057c0c51d9102a61c181171b29027e19d8097013e001c21f8133059602760d680e505ba12340e886a10a89025e0548007087e04cc0d682dd05962052049c3b50231001e007800701520274178835f086d007e099860c801f001c09980a9025204cc16e833d04d5001e0ed800706ce120c75e40078266003c0ed81ad012e02bc01d809302520c44099801f035a025c003939d0cd6058a0cece650339058e34e8c110b95024e07d82dd035a1514306869f0cd2042c0b1400f83b604cc0d6806500d2024c606859901ba003c30641db83a600f40ed864f05d5076e0d68133012e0df474081db035a04cc04b837d01ae3a820edc5a7035a04cc04b837d1d820e1c2d381ad0266025c1be803d01ae144c0de862f053a076ca9081f30a3e0b7442f826711160e0432c868683b706b4099809706fa076c1b24387835a04cc04b837d1ecd0e067908e231dea41f442d851e86fb00f4034847d015d003e34f854b0cd206b408583e6800f001c00780ae86f30c0c2e5424dae3e09321b8c48f06510dbe32082ea86cb0b74606435f899a04cc0d6841309e61872195c26b022a1684a9b426b835a0454100826a84bb1334195401f826603ec00f836503a60d7c065825c803f074c1af80cb0266007c09443678266007a1afc35f026603ec0e98107229d0d7e1af813303a610940d680970d620c4407d878103a618ac5b18d1d2cae29aa1b2c715243a483c054811486bf04cc0e9835f209a5a0c1af81d30c8e413409981f701f60b740d6847b0e2a15141da916e86bf04cc07d818904bb1c5431e921d2a7e1a5a11dc25d0476082433a80fd1a890cde14381bb086e15ac19b42c1825e025a001c2c100050d5e1b2800280c7018c001434d879a000a1a4c3c900050d0e1b38002867f1854001433d91be000a19dc5ab00050cde23480028657483400143278c62000a190c5d700050c7ea438002863b0dbc0014245848a000a17bc2f700050c6e2f48002825704ac00143198a46000a0a4c14900050bc617880028623587c001430f8b66000a186d0a7000506860d08002845b08b40014217842e000a185c31b00050c1e9b8800285d7105400142e992a6000a170c3b300050b7620d800285b30e9c00142d192fa000a166c31100050b2ea5380028563577c00142af863a000a154c83b00050a8e18380028513223c001427ba71e000a13bc645000509d6274800284e72274001426d9e36000a132c837000509869da800284bb180c0014259a206000a12bc8b100050946986800284834f64001423d9e2e000a11dc935000508deb708002844f52b40014221a5ce000a10cd473000508569dc8002842745dc0014211a70e000a107d2b50005083695b800284134b540014205a302000a101d351000507ee978800283f34cd400141dfa07e000a0ebc8830005074e8ef800283a3231400141cda182000a0e0c73f000506de2568002835b174400141a98be6000a0b9c56d000505b62bd8002829f15e400141338aea000a098c573000504be2e98002822716ec00141118afe000a085c78b0005041e3c8800281fb1e3c00140fb8bfe000a075c5fd000503962fc800281bb17dc00140d98bea000a052c5bd0005025e7648097014a000c4be822f018b3af42088eb0812f000c0528097014603148f9866b0bfe106c06c93510e261a7481f86a1020a0d3206cc1ad018b000c052897d045e04a2055c4631d95023e27b8f4080ef49bc40e80bc80bb3d6c6d1846f1f25015e001803f027e47ac8ef91030b7a41d2027c2e7040901363a28088805f4204001401f8382000a00dd01d0005004e9be8002801700d49354003800600bc0098208800701341fc8ff100260eac001800b0d6e14b2005c02f0026094400d830d03a6540a001c02f003606f41db804d0006002c00f80e527de5b7498484090272029c2c4822f05b100be0098057005e)))) (q (q (ReplayFast.packedGroup 6 0xe2c0a192b306aa15320fcc0a5020e0c1a00cc6550d06427400c41ef87b2592a0e5cebd05ae3b2a0dcc93722f9047608e8cf903222f3a031c0630465046e170811a833b06748de41298e1204a20d4c3f7036906860168a7682e304bc25d415d8106161202ed4510eba0172016c02d140d020e0a7815d02da0354041817082fb044c8b991630b46010caf9417182da053c0ae80b31ac5058637492228107020c03f8a2682bb05b40b9814f04ae003c0b0816302ba05be09b813500d20cb20b0c14f02ce1a7c0b081ae82d719bc01d837882cf041c12b416184ae041c0a78257029a044c02d84ed0872168c0b38161097d059e12b814f096600020b0c6090c0e03f40d086f882bb12dc38b800082931a9c368414387120e2c1f092b281a7464c0a180d2828f042caad4143801e1c5a037c16d022208bc09b81330d3e0a4403784b708b606dc90e8675010a178402e411b825a0c32069d1f323261c6a05cc0a501d5021604280b91bc204dc25b8291017a08ba05cc0bd010a1bec01981150cd605f405c40858df602f4069811b010a07f410081150d3e130c15a8f3b1dce1d040518e831e4e3e642c2851304dd02160428de1025201a48c98f9b01b249da094c70b1f19046e05e89d881a702f436980d3097103fe03492772325034e37d81fd040200cc34f84c3056a142405185851d06144c37f8f3d1f3a09bc79440bd829e3b34076848b017a1b4c06987071f21034e04486b701a502f6076848b017a0d0c07680a719ca03fc1d68c3281ff053c08880ed014e10c436983b71e7d03b608880ed1d9a053c0288d6301fe060c05281f902e20a2c74140ff822203b40a7811b044203fc06a411b80a204dc09c80ed1d9a0c9425c922b2cf6031431182370a0d01466b1811101aa053c02885df00a6046c15c8116823704440a780510bbe014c09b80ed04420abc08880d5029e12dc6f080fe80a704dc0c18185028602940fc816a80a304a413f8137027203b4766813102220484029803f054e046c3838e830052014402a8e6708fe398208dc111029e060c098806301aa4af411e827b023a17843ae8e7a80a7044407680d51d9a053c029811b02220354110814f01ff1b4c17a405380a633941b9815703f22c0a029c13702421c1c07f8e831da20c947658029173e12dc02980551d1d04a613f813701da3b340a7812108623a0c1928029096e413a08dc13702423a0c1928029096e015471840bd820e1c72014c0291d3e1f9405e41179c2a03fe0e58ea281db04440838213238e0eda069c7331a3903160878cfe8183287401689f8817f16c40dc40af81aa02a60b681330a65028624389d8800701a401e800280b706a412b4031825e00c4113822e806304a40578261004319ac08a40118022003c010401180620042010c3530dfe0082019c667022900c638180208057030408b846f05063aca010c0a907061044062401180b63d840198dac801b05dc21c4001801a04dc09a84bf00d200dc00180010d3e00c425a4003a3ea000a000c00d097e04dc03481a9098204d405f80370042487c007801101e2000406a813303d2028c0f1845b02965c5c469860707825bfa000c4bf026e01a40d484c1026a02fc01b8021037a02c400080a10496093c015853b1316260a015c4bf08b616141ff802a814306a4a3e8235044a00e629d81b4800304dc09a8037097e01a40de80b104fe0b8c6f081a92386048401c947d204e1dfc7dd901b030605cc74185e11dce0d2c3fe90471d3e56dc0008f631e3a05747b24039856e092c67280ff1d4500460078de1001a12fc09b80690352130409a80bf006e00848e1834d01a64af467281e9231e059c37780d50b0a10c44c1811b1a0a0ea479f400d820a0284006801101da06bc0a68039044203c2076c0ed028305348f340ed801a080406981150cda1a7c082810f014200440d484bb0b42036400780ed025a03c405c816f00820ebc15f40ed8272131c95982ef1a6630f201cc00f1bc206bc18582ef1901004606c9195001a0284082810901b2003ca4081a70022181c01c80090872034c07880ed0271034e0d480d9062a5d34105403981b209c40d381090a6212c40868105001e00841f4816d0436035430d803905be01041f787d30532141a01cc14d001e12f2006c1090352036400685a1028613c41f484ba801b49ec050810d020a06a406c800f01a600e409681e9001a465425e80d50402153c26383d51c8d034e93d8105021204e47ef803f004203c40b3815f232a1614148820101a502860878105021203640078147004202840a481ef24f6050c8ca8291022a02e416a816d02c25c1c0a042d5801e49ec0d48143052208042a782fd24ea51f41e7833c81730b5405c433d852204543368d3314c50bf606a82910402003c1e880fd05aa178476942d58dfe0d820f7c00f021205240a380a1020a00840d480d903de08d4185826b09760a442d0869f02960ae41e28ff084d7004422a919504cf13442c2423586b2161426882fd267107be0078149028e06a406c813302da07bc21b823528fa099c6f08291232a520402e877f0bc1099e810869e846b08d415c869e846b003c6f08d2b080e34da0a4c12d06060c2c26184bc828f00243e440a18212043408280d9001e00340108147232a02840a4869f23ce0d8411a816f0dfe02e211ac3af1549) (q (ReplayFast.packedGroup 6 0x43ac38c405d84a203bc13995ce80b31e0410480470cd6004406a8a6500fe02cc128812301de06046a885c305f21a7431e864325f1011e3c0825706ea036c3c08011008e098412b83750b0a0c1c1708203035e1664109946f035a059402c88950a9d01663c08257042e1b841ba81af0aba1a72023c781025e011c1ba811301060372023c781008e1b8400880b305221c3c8898ecd0ec60f0a023c12f00221c6c0ed8719097e05c486880830c7a16840a482190b0a47ec252827321ed01160c4853306d500ae3c18d2e803f049c7644019872a0e4c7204011805602d400f804704660044015811102da022c0de800f1d9a011475886330096078c7238019093a013e10081ae803303648f9889b222e03fc7658e911abe3b4c10380188097036c01082ac808b0bdc05080af039500ae1da802b008a553c02540458022044404983b50762011c022801f01161d743af94cf046e1b2c12d80ef0499012e008808b02220ed434f8093008e007c1208ed305ce51440409404808f0044088808b008e0ec41da809300dd011e0088111005605b400f808b016a03f402380a30bca17c40004047808e02d407e80110222007c045869f00961d7476985e128a21554277404b80565af2023c0b50022044400f808b03d204dc023869f009648ac000404b816a03f4add927b00b9011e00881e9026e04440b6801f0bca050462480da808b004400f808b014a012c10a8221041a4b240af81e903d61fc4037813700da0112015c011005608840f5819880570044088816d003e022c01585c9272e03f400786d30eba02142f084311f4500ae00f84fb046e01d41cb401786722cea008c011058201d400f8059016a03f402581a08023004400b804706d64c040154017802e007c3ae94cf01fa0c7415881130869011e008836b002e013c0f8850524ba5ad4008834500560ec49208241025e007c04580fb005e04641688781014a032c0238186809f005c008834500560ec4920801f01160774110804f28de14ac02180fb0232027c219835e809f00ac0ee822100e6005c008834507624904120812f003e022c0dd8287066e0ac4168878120961b4c023c047096e37842f080c2808f04bc16882b1002e007c04596d303be2bac1bb809e8057005c00f81f703ea011c09f80730a5606ea00bc1890023025c06f801f01f6047c1da806503ea004403a804f11ee005a008c065011600cc05f80110055047e08f808b0d3e025c06f80fb003e03d401780a5022648f40bc814d00860124181809e823f022c04b91650d3d037e00f82cb0eb9025e00f82cb0eba025c06f81f500e607dc09f80fb003e06ec80f801681bf025c23d808b076a05e480686430482007c06bced30c465142061c5090862252c061409f809e03bcb8f40978cd6022c08a402b80ea29ca00fc01f011600ac099832a8057022c00f802b076a025c10582a88057007c0458097026607f200fc0df023e00ac04f8007087e007a04fc09f13b101661da80d6805701d40d583b1076a00ac9208133035a0b4416e86d306ae0164797821a80b304cc08f8030805706ac1da8133037a0784806802b069208ec984824b1d3635b475c80591dc1092e0d5813303c20ed41d8802b0476154c0d583b50266078480682a4805706ac09983b1037a077412e86d304963b840158d671d6a11b476b424b826607840d583b103ba097436983b5201a092c12742538f062dc2127c62b1d3635b41498c26849704cc0d583b103ba09741da808b023e097a116c7831a7106ae09981f70356047c1a841ab826607d40d581ad022613341848a24823f04cc04f968281bf044c0b6802e80cb08b40184017845a012c00b945707ee10141ee80ef009e037cb8f404f820e0904027401780ca0444453801703ee04fc0dd807303ad0196116804b00ca01cc08f88a70376090457590770341047e116804b020e0904a2b83f7080a0f742b281a080cb08b4088935703ae14aca2b4017836a08b40888065130a005c08f848303ad089626a8266843f1614018420b8cce045484886410545080e084830c80d701ac0f6d737029e46ea035c043026e02ec0358fdf069a03c41fd92f8834706f40da4071834604c405e94c90c0e094c1618071043e06d20d1c5850a764a3c148419d820e1c741b1813882ff053c01741778406042c37286eb042d05d6a2c885917a1056e2dc842281170cec04540b78e3605dc30091928117084c05b808b0df603ec0ba817f06520dac38a971f2092056a0bfc1a3057a02aa0bac0b701f6084c10586fb033a05fc0d181750c26181c3388501001e257a0cec0fb18920a6c0ef417f841602dc0c48119823214ca0adc03105de0fc205bc08b041602dc9ea813902fe084a05bc20b016e295c5378a2902b5050e6af94508153041c38d408b844a05b4054824f049607b40f4808b01460be40a189551d0606740448bff052a3cfa125c22502da02a44cc824b01b5093e105804b049602a411281bd05ee093c01b80da849f42fc190424b8152082c0b1888500965732054c24b044a082c05482ad00d2034a125c1af044a05b494740ab9d7a02ac7644225844a00dc10580310096573416f8326844b089419482fb06d508961058031009600c4ae6845b110a181c8b5818905be00dc193421b850a289a105c13304c107f60fb844b06d6123c023836e8287) (ReplayFast.packedGroup 6 0xfc00180bd0306061435897370746018c09d8eb11d06148428e863b00ee08a421585af0e76126c93c400380020d741bf837b1d060a84123863b0c723e442428f58800300c40068003000a009404680d901fe00640b180d3000100660028025001a010c2c780110062003c06c800304d604d407f91c3013205cc29d803b01e2000438b82b513d63ff401e8ed31bca006464e403d802200c40b9803b000a009400680430b1e003c04680030a76026406c826b026a03c407f80010e2e27ac11a818306ba0af415a86fb04fe04846f28ea9007a39fa01dc005004a0034021858f002200c4112800f01b200ec2d1849f000603fc8e1808d06261b4c00086ef024a1c5a021c005004a00c406c80030076041425080ff098100160028003026e04e4018810d034e036401c403d8c6a0bb41a394210485000e021803d022a4874019800d000612fc02682bb025a0de2021c003035e0134021806f009a003415d80430e2a000c1bc4043804a0132006c00d0d3e010c02d802500ca01be0968c3a80cb003434f805b004a1c54008800302d5016e021804d8006036a021c031001a1a7c008866b02de499c25b863d0e3203640d3403d800606ba006c031000a009406c8047000600440d7826902dd00161568003806200f40028043000600c493d814d05e210e42d48ed2800b0014001803124f605040a6831105e210e46f086070c121be480f949d08b60032021c005000600c493d814d05e21782002c03124f6001419f806e800b041c018814106ea001404140038282051c0188003007b020c1174003807a00c411781730282000ca8d800c807b00c4117817320920504161889b05fe003201dc031002206b402d821e804b009401b80fb0aa2004476a803d00f202d412b858503f20c1c06a85a5007657bc4de8ed1009a0e6c044403b81f6004401b82570b0a0c1c02191bf006e00ec032869b04ae3b5400f89d9025a131a032c217008703ec008803704ae16141838065004900ee12b8011004a00dc4ec871b035e12dc0b74025806e03ec012827f01061a7c2e489d9035e00ec3db9084804b0094021801101aa00dc07d80b504ae57bc2c281ad0172060c4de82f4804b3b5407d8037008601cc0128ed480e7023404c803d02ca00cc3818f3c808700dc76a803d0d3e30cc094808f01f6020c2548011006e150402181ad0172579434f81af229e1b3c0398069007615342d69182806f03ec240811b00f600dc00880d501f604c405385c92a8e04d49d383f907ee1d747698011036a51440ba828d1cb501ee053801121c901ce00883b6806f03ec2458eca8013002401b831a807b1e042e2400d8022161402c800d035e011c07b801101aa478c76684b9036a0474723400d802206bc11981cb00f600f493e84391daa127430591ab097d0016824871b001a1ba40028fca80df022c0b3821e80db05dc08582cc80a305545844043808e00c4059403b80d200ec021404780220572021c011016100e605a803907820f14205403980da006c05282df022603ec00880bb00720f6c1ee915901de4fdc07880090086011c03781b2808f38542e4801b0226029400880d5051e170c36083ef008e01cc1dc403980da006c05282df0226004406a80bb007203bc07882490b92010c020840b03f622540288047224e07641dc8e1500e7391c0df937f062e3572028c011112a006c08980a501f6035403989bd075e014404282f50e3212dc06d407381aa0fbc00d8113076e5cd4b01970700e61c7417c82a301ad01ce2839057054900e6036801b014a0b7c08980fb264e573c084854d01c6102c1e3803903da4a2c180403988160f1c11b801b014a166407d8011025e01cc1db8081096e132c01c814b06f651f407a833505d20ab2040c01b0b3203ec86882912876031418092750c86497c0a5916904ed01ce07d82e100220ebc187814b036a01be174853b01b501b600d80a505be02ec036806f032a03bc07885c90086142c81d406f915e2802023d43b019100ae1ee801f046e30741d78cef16b6336469783d90b720fb41a7839c803f011c00f8d2b005606dca1d96e28057007c0158d2a808f007c69580258e163b2a00fc78100e601bc00f808114ca011c012408184ae0672023c0a904fe48ac38e801101aa3254a26971e804b01cc09b8a0314c9007e03780a90daa1e0438e8073008e2ec400880d51a5e3074049826301020b241d2832319de229c09b802514ca007c11940938022035416182c7047219241d790df074633646778275041a2f141b48b5a81030abc32482ab115e405c86f406f808e1e0403783f72a8e02d4b5a869520fe03ea037c781002601ba03acefd1ab101be023826102621e0412b8bb1002201bc06a401f8246048400880d503f204c410481812b9a2bac764801f1aa2070c0d88d5680e7011c5d8878104c2095c098848b01521b5400880d51a3a34bc69182db19dd01be5ad8d1d1a5e2f141c28d22808f004406a806f03f21e041048047220e0ebc2e181831c2901be3c0801100b2161407d40598f02095a023c781008e01641ba8209034a02da02cc04700221e0402c826104ae087c183806582de12dc2654059808e004406a878114ca02cc02c80a90e3a178c37481230f6e513464a8c1c80b300440598a6504a2011c335805908b631243294059808e19ac3c08059096e))) (q (ReplayFast.packedGroup 6 0x4bc00080250116041c07580d5004608cc174807f0006084c08980fb0aa202942d283af074a009c014839b169d00a659f81ef1989008e097808b020e03ac06a82e10006084c1d780a5061e009c28980230eba3b4c42a802909ca332201bcd0f1ac500d6097800109da13f40be4031825e03ac07d8113001900a60a98e14804f04bc045810701d603540018213022626f405283af05c20c3c2d2802501e6009c5b18b4702ae387a013ce1f053e159a012c12f0002041c07580a5031a281a011c08b00d9006600c80230b72054c01280272a26007c35b829f19e1009e1ae813d086100962dc92fd0faa22e41e9835d0ed6056c21887831a72099419c8cac80472d8c00cc73302ae0d7436980110d5500360088584800b00041cb4003800609cc00186e9000a02a2005c00f1d99001608380030dd21c64005800d0009002e00186e90152000400186e9169a0944083827303421c640ed800d01de18f434e84832e3d000e00080230f02000c00e821907ee044caa3800b0031008e001801d0432041c1fb81132a8e0e4400080198da606840798ed08017041c05a808b23b207ea001c00b0032008c372810707ba09840128305004e000c430800104a2017402083208007000401282610006002c00c825100461b941828027005208cc04580d506060174ae6825504f200c40608a27032600043ae82e700e900c600082330c461d74a2c9451033e378a014c0010106022c09882cf22261a741e1864318220604ae692f904f2188c1224027820e499c3219710804b0984041800b0006009416782ac804b000400581070e3a1b1c130808300461b941288003004e0a440f6843d02c2048c0124027804612dc3db82610262041c38e86e504a2022c06a8003004a048ca268c950779009600081a08047008c08380a904c211fc10b40238002008c0548019001604bc07d869d001e190c18182d928b9008e05480190116002c04180470d3a1b1c011840f0002002c08383dd2b1e1f72011c0190152456c00180da8033000c09786070dc2008c00c802508aa011c1138044804b0dac18c8046804700043708607000656643449637089a488c21e808306d50066000812f0cd219ac25d84bf21ee168491184a523ce011c1b8400d8dc2041ca128718801700040058a35144e0cbc521400b8002094407780032e3d001609794310c7a08c493391b080070004045957f0166000c240812f237e002a001c0010116000c059844f2b3e55fc83b8001011602cc0018a05089e567c07d957f03be00045328711098d000e000808b2afe075a000c001001a1e0401280fb026e0014001400d9daa041c000400b820e03aa000c00b000204c4174844b05520c7c16e87e9021e44c2005c01128de06d400880d528de05d47234005804a000423c847f0bc5000e002800d1d7a000400c805f000612341b580a70016072428c8ea30386385476584432de2209c7419047251a36f4763802e801700347644003801a3b2475e801900be062c00280030002072428c8ea30386358c70a84430046122493a88271d623a0c807800b0c7600d42158e9109ba2e7c76840199c8e00340eb800d0002000c6b180a70136008c00c82dd01f600043f480fd2ae2027200cc011021a06d2005c00b0002029c0068019001a152c21440198002029c16595708017000424480a7000a003475e85570a3200641158e5f22de0a0431e800b05da39a200cc5130031008e130800d8006358c0118001006e029c01380fd001a0004098875d28a239bc07496b516fd009e0118031000200dc00684870916029c09880fd0eba3a8c723849d0cba00a4013819117a100c60008037090e122c0538131074a03f43ae80312c6a079c0a18ed28063000405396b5074a0034245814f026202f4369967502ea32ec2a98e6c80533af40008e4709a63b2c32e805f1d06195c8db840d093a3b4c7688447114644da013d01f03cd008e0008131003300440d494710369000e75e8001002201e400c8005004e00a40a781370272000c0188291004607b410e80ed00e201ac391923a806301e409c905f00620ae402092532cf61004391403180f23a443328055000204844a4862307ad000e0018e468053000c7238079000200c40148113258204e2014c001002200a2018c019012a01e41b58371004e00c431189490c820004090810701fa019c8b7814d05d6514476780e11e5500c63208001002201240e88029839a09640da402781f600640018ebd00aa01e400080110262009c24280312cd204e401d803904fe0ae4741894900520b4c172403980f204dc723821d00220bca018c039006100a60008121010e1ec48238e5f1cb600a485880e11cd20b8c3668e6a807301e401c81368077009c00c807905661724073403180f204e2013c005000601e414880272cd204dc09c814d02020b4c07840279c8e008e00081310345006600880d50006391c03c813702723f7c08b4003800600140e28ea2800701e400182971d064a840008023029e000c14b8e8300f200340df80188047000c14b8e83031601e4008803a8007062c03c80110006008c4a48027006200ee1b59275031d00c603c8001029e00660088e1506f6014a006c3430001000e001800580220352001c1c71d9201e409c81bf1d7a38540638001029e04c402a8121010e1ec4823900f0022) (q (ReplayFast.packedGroup 5 0x405283068003000c00f80070262004406a8033003600648268d631d6200040ea8dbd004a2d8a00dc0070262004400187810036029400f8021098e000401c4021800e04c400880d50066006400180a10f3641847668d511b361c1401e400780061e0417480030f02001c01080290255001e001878100320814052801f000e0624826928f1d9a034401286b70015001e0018781040a007c05280ab08ae10fc00c89d9000e00b404880d5004a07cc5b1401980b2000a002c0230032001201fc341000900f60118050802f005c00240218046008201bc02302b100060008d0e806b0794002403380fe0012017c02303fd00b6000958280570004119402980460802013c12f04f900960678004803b008c5ed401580463392005c02316dd0026002802300222c241328cbd2b7a03e43e58fc107323412001c0050046002405281130022035400c8003001600545a394db06822ca200ac00500120294001800b04ca407cb30800516b60d6c69794451789002e001800b00120294089801101aa0a74007c3390009002e0008009014a13ec01180050012000c05281130022035400c800b032e066c00b400b800a1adc1a08c1c800700140118009014a044c00880d5003234ac5b78ce52cae5e3c3588c81032e000c00083f5200636d40a240098046001400880d50012002c695835b06720d0401591dd194d002e0008023000a0024008800b019e003c017814f1b7a060470a966100a1003e00280010022035400580cf001201fc01b8dbc8017002400582590422009c5b88a29169d002e011800916de1adc0058ed4801b008c5ed8d3716de0e146a44009801205fc0068001000a008c0b48009002a02b4034927d005e00d40d78033097d0036002816901aa00240e9806308e201fc6b280350071002609780e5000a00040068259051205a4004820f27de0f8c0dc8038801300140008023051205a401c800924fa498c012804f148d0036002800d00c605a406a801d07422f22006c12f001e0034072400f800a00bc007855100c605a406a84c9003a09ec5ef82c51769003e0028063001e064c03e8221041a391c0148d62801f00140b480d4800b04bc000803d0ede00140d080a504b207040164005807a1dbc0078004805b29bc01180010022035401e876f14e60684535817b047e2932007c001007a1dbc532800f02e6068453583df02f644bc0ea86d31e5e3d62007c12f000200f4007826d0059003e0008023001e040c532403d800229dc011800104ca290c5398333046e28d201dc023066100e6011804a8053004402b400380060332004c0150011009e0318b66804b000403495828047) (ReplayFast.packedGroup 3 0x4400187810026000400180d5000a002480f801f0076005c0128dbd047a5c540034009800200ac00c8003001a001c12980010056000c01b85cd070a241c6834007803208b4001400580060354003801f000200ac13282410e8e002c00c80030f0200240128005001e00bc5ce8ba92b560ccc396803f171a05445bf400f800200ac00c85cd0326003c65683d9039d002e00c8b3b16c6088c59040098016002400e400781aa0064b5a82cb031615440028007001600f400a95b907b60e949d8400780061e044538001006209941b68241004e4e1474890250cca0184222882b0fea00d2000c0030f02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40169 : (runProg 6 (evenMask 217) (s40169,get4 s40169 0) p40169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h40 h60 h62 h80 h88 h91 h96 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have good : Claims4 f s40169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z696 u13 13),(R Z4756 u91 91),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u96 Z1639 96),(R (R Z5354 u91 91) u102 102),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7148 u40 40) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z160,Z3771,Z160,Z160⟩,⟨(R u24 Z990 24),Z4908,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1853,(R (R Z5503 u60 60) u124 124),Z1853,Z1853⟩,⟨(R Z2649 u60 60),(R (R Z7402 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z328,Z4133,Z328,Z328⟩,⟨(R Z1143 u88 88),Z5046,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2180,(R (R (R Z5699 u60 60) u91 91) u124 124),Z2180,Z2180⟩,⟨(R u24 Z2847 24),Z7516,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z507,(R Z4499 u91 91),Z507,Z507⟩,⟨Z1352,Z5207,Z1352,Z1352⟩,⟨(R Z2289 u124 124),(R (R Z6831 u40 40) u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3264,(R (R Z7797 u40 40) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R Z4790 u102 102),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5397,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z183,Z3854,Z183,Z183⟩,⟨(R u24 Z1006 24),(R (R Z4934 u60 60) u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5548 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2680 u124 124),(R (R Z7435 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z353,Z4195,Z353,Z353⟩,⟨Z1190,(R (R Z5070 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2207,(R Z5803 u102 102),Z2207,Z2207⟩,⟨(R u113 Z2921 113),Z7599,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z536,(R Z4595 u102 102),Z536,Z536⟩,⟨Z1384,(R Z5238 u102 102),Z1384,Z1384⟩,⟨(R u109 Z2322 109),(R (R Z6860 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,(R (R Z7814 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z904,Z4822,Z904,Z904⟩,⟨(R Z1786 u39 39),Z5425,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2551 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1037 u88 88),Z4969,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5585 u60 60) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u62 Z2754 62),(R (R Z7455 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4290,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1220 24),(R Z5118 u102 102),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2230,(R (R Z5861 u60 60) u124 124),Z2230,Z2230⟩,⟨(R Z2996 u124 124),(R (R Z7711 u40 40) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z568,(R (R Z4682 u60 60) u124 124),Z568,Z568⟩,⟨(R u93 Z1485 93),(R Z5279 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6940 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z934,(R Z4869 u102 102),Z934,Z934⟩,⟨Z1821,Z5468,Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R (R Z7362 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z284,Z4055,Z284,Z284⟩,⟨Z1091,Z5014,Z1091,Z1091⟩,⟨Z2152,(R (R Z5644 u60 60) u124 124),Z2152,Z2152⟩,⟨(R u103 Z2819 103),(R (R Z7476 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z488,Z4370,Z488,Z488⟩,⟨Z1321,Z5174,Z1321,Z1321⟩,⟨Z2255,(R (R Z6783 u16 16) u80 80),Z2255,Z2255⟩,⟨(R (R Z3050 u91 91) u124 124),Z7753,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z599,Z4733,Z599,Z599⟩,⟨(R u93 Z1531 93),Z5314,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7060 u40 40) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z719 u77 77) u80 80),Z4767,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R (R Z5360 u60 60) u91 91) u124 124),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2507 113),Z7185,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z165,Z3794,Z165,Z165⟩,⟨(R u24 Z994 24),Z4916,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1860,Z5515,Z1860,Z1860⟩,⟨Z2660,(R (R Z7406 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u103 Z333 103),Z4151,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1147 u88 88),(R (R Z5051 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2184,(R Z5757 u102 102),Z2184,Z2184⟩,⟨(R u24 Z2855 24),Z7552,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z511,(R Z4511 u91 91),Z511,Z511⟩,⟨Z1356,Z5216,Z1356,Z1356⟩,⟨(R Z2294 u124 124),(R (R Z6840 u40 40) u104 104),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u62 Z3278 62),(R (R Z7801 u40 40) u104 104),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4798,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5404,Z1735,Z1735⟩,⟨(R u49 Z2523 49),(R (R Z7240 u40 40) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z187,Z3866,Z187,Z187⟩,⟨Z1013,Z4948,Z1013,Z1013⟩,⟨(R Z1947 u40 40),(R Z5558 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2714 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4219 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1197 u88 88),(R (R Z5085 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2212,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2212,Z2212⟩,⟨(R u113 Z2939 113),(R (R Z7608 u40 40) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z545,(R (R (R Z4610 u60 60) u102 102) u124 124),Z545,Z545⟩,⟨Z1416,(R (R Z5244 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u45 Z2331 45),Z6864,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,Z7830,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z908,Z4833,Z908,Z908⟩,⟨(R Z1791 u39 39),(R Z5434 u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2555 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z249,Z3979,Z249,Z249⟩,⟨(R Z1041 u88 88),Z4975,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5597 u91 91),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4310,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u24 Z1226 24) u32 32),(R (R Z5129 u91 91) u102 102),(R (R u24 Z1226 24) u32 32),(R (R u24 Z1226 24) u32 32)⟩,⟨Z2238,(R (R Z5870 u60 60) u124 124),Z2238,Z2238⟩,⟨Z3011,(R (R Z7733 u40 40) u104 104),Z3011,Z3011⟩⟩,⟨⟨Z575,Z4692,Z575,Z575⟩,⟨(R u93 Z1493 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),(R (R Z6963 u40 40) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z959,Z4884,Z959,Z959⟩,⟨Z1828,(R Z5476 u102 102),Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R (R Z7372 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,(R Z4085 u102 102),Z294,Z294⟩,⟨(R u24 Z1099 24),(R Z5023 u102 102),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2159,(R Z5667 u91 91),Z2159,Z2159⟩,⟨(R u103 Z2823 103),(R (R Z7482 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z495,(R (R Z4410 u60 60) u124 124),Z495,Z495⟩,⟨Z1328,Z5182,Z1328,Z1328⟩,⟨(R Z2267 u60 60),(R (R Z6788 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7770 u40 40) u104 104),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z606,Z4737,Z606,Z606⟩,⟨(R u29 Z1564 29),Z5323,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7072 u16 16) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z724,Z4771,Z724,Z724⟩,⟨Z1659,Z5378,Z1659,Z1659⟩,⟨(R u113 Z2511 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z175,Z3820,Z175,Z175⟩,⟨Z998,Z4922,Z998,Z998⟩,⟨(R Z1867 u104 104),Z5520,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2667,(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),Z2667,Z2667⟩⟩,⟨⟨Z340,Z4175,Z340,Z340⟩,⟨(R u24 Z1152 24),Z5058,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2188,(R (R Z5780 u60 60) u124 124),Z2188,Z2188⟩,⟨Z2868,Z7564,Z2868,Z2868⟩⟩,⟨⟨Z518,Z4567,Z518,Z518⟩,⟨Z1368,Z5222,Z1368,Z1368⟩,⟨(R u45 Z2303 45),(R (R Z6848 u40 40) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u96 Z3310 96),(R (R Z7805 u40 40) u104 104),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4806,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,Z5411,Z1753,Z1753⟩,⟨(R u49 Z2527 49),(R (R Z7257 u40 40) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z191,Z3875,Z191,Z191⟩,⟨Z1023,(R Z4954 u91 91),Z1023,Z1023⟩,⟨(R u103 Z2016 103),Z5573,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2734,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z2734,Z2734⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4242 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u24 Z1204 24),Z5098,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2217,(R (R Z5840 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u62 Z2964 62),Z7618,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z559 u91 91),Z4651,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u96 Z1451 96),(R Z5253 u91 91),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6902 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z923,(R (R Z4840 u91 91) u102 102),Z923,Z923⟩,⟨Z1799,Z5439,Z1799,Z1799⟩,⟨Z2574,(R (R Z7304 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z263,(R Z4003 u91 91),Z263,Z263⟩,⟨(R u29 Z1051 29),Z4986,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z2116 109),Z5616,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z465,(R Z4336 u102 102),Z465,Z465⟩,⟨(R u29 Z1260 29),(R Z5137 u91 91),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2242,(R (R Z6756 u40 40) u104 104),Z2242,Z2242⟩,⟨Z3018,(R (R Z7741 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z585,(R (R Z4700 u60 60) u124 124),Z585,Z585⟩,⟨(R u29 Z1506 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R (R Z7009 u40 40) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z972,(R (R Z4895 u60 60) u124 124),Z972,Z972⟩,⟨Z1838,(R (R Z5491 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2613 113),(R (R Z7376 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4109 u60 60) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1120,(R Z5028 u102 102),Z1120,Z1120⟩,⟨Z2166,(R Z5689 u91 91),Z2166,Z2166⟩,⟨(R u103 Z2830 103),(R (R Z7488 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z499,(R (R Z4458 u60 60) u124 124),Z499,Z499⟩,⟨Z1335,(R (R Z5191 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2272,Z6799,Z2272,Z2272⟩,⟨(R Z3234 u61 61),(R (R Z7774 u40 40) u104 104),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R Z613 u80 80),Z4744,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1568 29),(R Z5331 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2461 u16 16) u40 40),(R (R Z7077 u16 16) u80 80),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4780,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5385 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z179,Z3829,Z179,Z179⟩,⟨(R u24 Z1002 24),(R Z4928 u102 102),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1871,(R Z5527 u91 91),Z1871,Z1871⟩,⟨(R Z2676 u124 124),(R (R Z7419 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4179 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1158 24),Z5063,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2198,(R Z5796 u102 102),Z2198,Z2198⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7589 u40 40) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z524,(R (R Z4578 u60 60) u124 124),Z524,Z524⟩,⟨Z1380,Z5229,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R (R Z6856 u40 40) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3319,(R (R Z7809 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,(R Z4814 u91 91),Z883,Z883⟩,⟨(R Z1761 u102 102),(R Z5419 u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2531 49),(R (R Z7271 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3879,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1030,Z4962,Z1030,Z1030⟩,⟨(R u103 Z2023 103),(R (R Z5578 u60 60) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u62 Z2749 62),(R (R Z7450 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4256,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1211 24),Z5110,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2223,(R (R Z5851 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2992,(R (R Z7706 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4663 u60 60) u124 124),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1468 29),Z5270,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6935 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z930,(R Z4848 u91 91),Z930,Z930⟩,⟨Z1811,(R Z5448 u91 91),Z1811,Z1811⟩,⟨(R u49 Z2579 49),Z7313,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,(R (R Z4039 u60 60) u124 124),Z270,Z270⟩,⟨(R u93 Z1076 93),(R Z4995 u91 91),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2133,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2133,Z2133⟩,⟨Z2802,(R (R Z7469 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z476,(R (R Z4358 u60 60) u124 124),Z476,Z476⟩,⟨(R u93 Z1299 93),(R Z5160 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2247,Z6777,Z2247,Z2247⟩,⟨(R Z3046 u124 124),(R (R Z7745 u40 40) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4720,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5306,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7014 u40 40) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3462⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z985,Z4904,Z985,Z985⟩,⟨Z1846,Z5498,Z1846,Z1846⟩,⟨(R u113 Z2617 113),Z7386,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z4119,Z308,Z308⟩,⟨Z1138,Z5041,Z1138,Z1138⟩,⟨Z2175,(R Z5694 u91 91),Z2175,Z2175⟩,⟨Z2835,Z7495,Z2835,Z2835⟩⟩,⟨⟨Z503,(R Z4475 u91 91),Z503,Z503⟩,⟨Z1345,Z5202,Z1345,Z1345⟩,⟨Z2279,(R (R Z6810 u40 40) u104 104),Z2279,Z2279⟩,⟨(R Z3259 u125 125),Z7778,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z671,Z4751,Z671,Z671⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5339,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7129 u40 40) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z714,(R Z4759 u102 102),Z714,Z714⟩,⟨(R u96 Z1645 96),(R Z5357 u91 91),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2490 49),(R (R Z7151 u40 40) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z161,Z3773,Z161,Z161⟩,⟨Z991,(R Z4909 u91 91),Z991,Z991⟩,⟨Z1854,Z5505,Z1854,Z1854⟩,⟨(R Z2650 u60 60),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z329,Z4135,Z329,Z329⟩,⟨(R Z1144 u88 88),Z5047,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2181,(R Z5701 u91 91),Z2181,Z2181⟩,⟨(R u24 Z2849 24),Z7517,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨Z508,(R (R (R Z4502 u60 60) u91 91) u124 124),Z508,Z508⟩,⟨Z1353,Z5209,Z1353,Z1353⟩,⟨(R Z2291 u124 124),Z6832,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u62 Z3266 62),(R (R Z7798 u40 40) u104 104),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨(R (R Z773 u77 77) u80 80),Z4794,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1712,Z5398,Z1712,Z1712⟩,⟨(R u113 Z2520 113),Z7218,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z184,Z3856,Z184,Z184⟩,⟨(R u24 Z1007 24),Z4936,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1943,(R Z5552 u102 102),Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,Z4203,Z354,Z354⟩,⟨Z1193,Z5072,Z1193,Z1193⟩,⟨Z2209,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R (R Z7605 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z539,(R Z4599 u102 102),Z539,Z539⟩,⟨Z1385,Z5241,Z1385,Z1385⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z6861 u40 40) u104 104),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3327,(R (R Z7815 u40 40) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z905,(R (R Z4823 u60 60) u124 124),Z905,Z905⟩,⟨(R Z1787 u39 39),Z5426,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2552 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1038 u88 88),(R Z4970 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5589 u91 91) u102 102),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2757,(R (R Z7456 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z441 65),Z4291,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u24 Z1222 24) u32 32),Z5122,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨Z2235,(R (R Z5863 u60 60) u124 124),Z2235,Z2235⟩,⟨(R Z2997 u126 126),Z7712,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z569,(R (R Z4683 u60 60) u124 124),Z569,Z569⟩,⟨(R u93 Z1486 93),(R Z5281 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R (R Z6941 u16 16) u80 80),Z2382,Z2382⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,(R Z4872 u102 102),Z936,Z936⟩,⟨Z1822,(R (R Z5470 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z7364,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z285,Z4060,Z285,Z285⟩,⟨Z1095,Z5017,Z1095,Z1095⟩,⟨Z2156,Z5646,Z2156,Z2156⟩,⟨Z2820,(R (R Z7478 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z489,(R Z4373 u91 91),Z489,Z489⟩,⟨Z1322,(R (R Z5175 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2257,(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),Z2257,Z2257⟩,⟨(R u62 Z3169 62),Z7757,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z600,Z4734,Z600,Z600⟩,⟨(R u93 Z1532 93),(R Z5318 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2424 109),Z7066,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z720 u77 77) u80 80),Z4768,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),Z5375,(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u113 Z2508 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z172,Z3799,Z172,Z172⟩,⟨(R u24 Z995 24),(R (R Z4918 u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1864,Z5516,Z1864,Z1864⟩,⟨Z2661,(R (R Z7410 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z334,(R Z4155 u102 102),Z334,Z334⟩,⟨Z1148,Z5053,Z1148,Z1148⟩,⟨Z2185,(R (R (R Z5758 u60 60) u102 102) u124 124),Z2185,Z2185⟩,⟨(R u24 Z2858 24),Z7554,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z512,(R Z4555 u102 102),Z512,Z512⟩,⟨Z1357,Z5218,Z1357,Z1357⟩,⟨(R u45 Z2297 45),Z6843,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3298,(R (R Z7802 u40 40) u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4800,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R (R Z5405 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z7243,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z188,Z3868,Z188,Z188⟩,⟨Z1017,(R (R Z4949 u60 60) u124 124),Z1017,Z1017⟩,⟨(R Z1948 u40 40),Z5566,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2719 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4227,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1198 u88 88),Z5089,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2213,(R (R (R Z5811 u60 60) u102 102) u124 124),Z2213,Z2213⟩,⟨(R Z2942 u125 125),(R (R Z7610 u40 40) u104 104),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z547,(R (R (R Z4611 u60 60) u102 102) u124 124),Z547,Z547⟩,⟨Z1421,Z5246,Z1421,Z1421⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6865,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3337,Z7832,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,⟨Z920,Z4834,Z920,Z920⟩,⟨(R u103 Z1796 103),Z5436,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2556 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z256,Z3980,Z256,Z256⟩,⟨Z1042,(R (R Z4976 u60 60) u124 124),Z1042,Z1042⟩,⟨Z2107,Z5612,Z2107,Z2107⟩,⟨(R Z2782 u126 126),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z455 u77 77),Z4314,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R u24 Z1227 24) u32 32),(R Z5132 u91 91),(R (R u24 Z1227 24) u32 32),(R (R u24 Z1227 24) u32 32)⟩,⟨Z2239,(R (R Z6716 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3012,Z7736,Z3012,Z3012⟩⟩,⟨⟨Z579,(R (R Z4697 u60 60) u124 124),Z579,Z579⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5297,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2394 45),(R (R Z6984 u40 40) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z960,(R (R Z4886 u60 60) u124 124),Z960,Z960⟩,⟨Z1832,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2604 113),(R (R Z7373 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4087 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1107 24),(R Z5024 u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2162,(R (R (R Z5669 u60 60) u91 91) u124 124),Z2162,Z2162⟩,⟨(R u103 Z2827 103),(R (R Z7483 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z496,(R (R Z4412 u60 60) u124 124),Z496,Z496⟩,⟨Z1329,Z5183,Z1329,Z1329⟩,⟨(R Z2268 u60 60),(R (R Z6789 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7771 u40 40) u104 104),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z607,Z4738,Z607,Z607⟩,⟨(R u29 Z1565 29),(R (R Z5324 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2458 u16 16),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z745 u13 13) u16 16),(R Z4772 u91 91),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5379 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z176,Z3821,Z176,Z176⟩,⟨Z999,Z4923,Z999,Z999⟩,⟨Z1868,(R (R Z5523 u91 91) u102 102),Z1868,Z1868⟩,⟨Z2670,(R (R Z7416 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u103 Z341 103),Z4176,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1153 24),Z5059,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2189,Z5782,Z2189,Z2189⟩,⟨Z2871,Z7582,Z2871,Z2871⟩⟩,⟨⟨Z519,Z4568,Z519,Z519⟩,⟨Z1369,(R Z5223 u91 91),Z1369,Z1369⟩,⟨(R u45 Z2306 45),Z6851,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z7806 u40 40) u104 104),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4809,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R (R Z5412 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R (R Z7267 u40 40) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z192,Z3876,Z192,Z192⟩,⟨Z1024,(R Z4957 u102 102),Z1024,Z1024⟩,⟨(R u103 Z2019 103),(R (R Z5574 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u62 Z2742 62),(R (R Z7446 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4243 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1205 24),(R (R Z5099 u60 60) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2219,Z5842,Z2219,Z2219⟩,⟨(R u62 Z2965 62),Z7620,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z560,Z4652,Z560,Z560⟩,⟨Z1453,(R Z5254 u91 91),Z1453,Z1453⟩,⟨(R u45 Z2336 45),(R (R Z6924 u40 40) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z924,(R Z4844 u91 91),Z924,Z924⟩,⟨Z1800,(R (R Z5440 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2576 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z264,Z4035,Z264,Z264⟩,⟨(R u29 Z1056 29),(R (R Z4988 u60 60) u124 124),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z2121 109),(R Z5618 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z471,Z4354,Z471,Z471⟩,⟨(R u29 Z1261 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2243,(R (R Z6764 u16 16) u80 80),Z2243,Z2243⟩,⟨(R Z3023 u60 60),(R (R Z7742 u40 40) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4711 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5302,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7010 u40 40) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z981,(R (R Z4898 u60 60) u124 124),Z981,Z981⟩,⟨(R Z1839 u40 40),Z5493,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2614 113),Z7377,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4110 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1127,Z5037,Z1127,Z1127⟩,⟨Z2171,(R (R (R Z5690 u60 60) u91 91) u124 124),Z2171,Z2171⟩,⟨Z2831,Z7490,Z2831,Z2831⟩⟩,⟨⟨Z500,(R (R Z4459 u60 60) u124 124),Z500,Z500⟩,⟨Z1336,Z5194,Z1336,Z1336⟩,⟨Z2273,Z6803,Z2273,Z2273⟩,⟨(R Z3235 u61 61),(R (R Z7775 u40 40) u104 104),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R Z614 u80 80),Z4747,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1569 29),Z5334,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2467,(R (R Z7078 u16 16) u80 80),Z2467,Z2467⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z750 u13 13),(R (R Z4781 u60 60) u124 124),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5386 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z180,Z3830,Z180,Z180⟩,⟨Z1003,Z4931,Z1003,Z1003⟩,⟨(R u45 Z1880 45),(R Z5528 u91 91),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2677,(R (R Z7420 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4180 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1160,(R Z5064 u102 102),Z1160,Z1160⟩,⟨Z2199,(R Z5798 u102 102),Z2199,Z2199⟩,⟨(R (R Z2891 u88 88) u104 104),Z7590,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z529,(R (R Z4579 u60 60) u124 124),Z529,Z529⟩,⟨Z1381,Z5231,Z1381,Z1381⟩,⟨(R u109 Z2315 109),(R (R Z6857 u40 40) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3320,(R (R Z7811 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,(R Z4817 u102 102),Z894,Z894⟩,⟨Z1762,Z5421,Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z7280,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1031,(R (R Z4963 u60 60) u124 124),Z1031,Z1031⟩,⟨(R (R u103 Z2024 103) u104 104),Z5580,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2750,(R (R Z7452 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z406,(R Z4266 u91 91),Z406,Z406⟩,⟨(R u24 Z1213 24),(R (R Z5112 u60 60) u124 124),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2224,(R (R Z5854 u60 60) u124 124),Z2224,Z2224⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7707 u40 40) u104 104),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4664 u60 60) u124 124),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1473 29),Z5272,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3726,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z931,Z4861,Z931,Z931⟩,⟨Z1815,(R Z5449 u91 91),Z1815,Z1815⟩,⟨(R u49 Z2586 49),(R (R Z7324 u40 40) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z275,(R (R Z4040 u60 60) u124 124),Z275,Z275⟩,⟨(R u93 Z1077 93),(R Z4997 u91 91),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨Z2805,(R (R Z7470 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z478,(R (R Z4359 u60 60) u124 124),Z478,Z478⟩,⟨(R Z1304 u91 91),(R (R (R Z5162 u60 60) u102 102) u124 124),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2249,(R (R Z6779 u16 16) u80 80),Z2249,Z2249⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R Z7746 u40 40) u104 104),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z593,(R (R Z4726 u60 60) u124 124),Z593,Z593⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5307 u60 60) u124 124),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2420 109),(R (R Z7015 u40 40) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3463⟩⟩,⟨⟨⟨Z150,Z3764,Z150,Z150⟩,⟨(R Z986 u91 91),Z4905,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1847,Z5499,Z1847,Z1847⟩,⟨Z2626,Z7395,Z2626,Z2626⟩⟩,⟨⟨Z314,Z4123,Z314,Z314⟩,⟨Z1140,Z5042,Z1140,Z1140⟩,⟨Z2176,(R (R (R Z5695 u60 60) u91 91) u124 124),Z2176,Z2176⟩,⟨Z2840,Z7498,Z2840,Z2840⟩⟩,⟨⟨Z504,(R (R Z4477 u91 91) u102 102),Z504,Z504⟩,⟨Z1347,Z5203,Z1347,Z1347⟩,⟨Z2281,Z6811,Z2281,Z2281⟩,⟨(R Z3260 u125 125),Z7781,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4752,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5346,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2484 u80 80),(R (R Z7137 u40 40) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z715,Z4761,Z715,Z715⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),(R Z5358 u91 91),(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u49 Z2505 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z162,Z3774,Z162,Z162⟩,⟨Z992,(R Z4912 u102 102),Z992,Z992⟩,⟨Z1858,(R (R Z5507 u60 60) u124 124),Z1858,Z1858⟩,⟨Z2651,(R (R Z7404 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u103 Z330 103),Z4136,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1145 u88 88),(R (R Z5048 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2182,(R (R (R Z5702 u60 60) u91 91) u124 124),Z2182,Z2182⟩,⟨Z2851,Z7521,Z2851,Z2851⟩⟩,⟨⟨Z509,(R (R (R Z4503 u60 60) u91 91) u124 124),Z509,Z509⟩,⟨Z1354,(R Z5210 u91 91),Z1354,Z1354⟩,⟨(R Z2292 u124 124),Z6834,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u62 Z3267 62),(R (R Z7799 u40 40) u104 104),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z774 u77 77) u80 80),Z4795,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1723,Z5399,Z1723,Z1723⟩,⟨(R u113 Z2521 113),(R (R Z7219 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z185,Z3857,Z185,Z185⟩,⟨(R u24 Z1008 24),Z4938,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1945 u40 40),(R Z5553 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2708 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4207 u91 91),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1195 u88 88),Z5073,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2210,(R Z5806 u102 102),Z2210,Z2210⟩,⟨(R u113 Z2933 113),(R (R Z7606 u40 40) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z542,(R Z4608 u102 102),Z542,Z542⟩,⟨Z1413,Z5242,Z1413,Z1413⟩,⟨Z2329,(R (R Z6862 u40 40) u104 104),Z2329,Z2329⟩,⟨Z3331,(R (R Z7816 u40 40) u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3697,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z906,Z4825,Z906,Z906⟩,⟨(R Z1788 u39 39),Z5427,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2553 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3886,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1039,Z4972,Z1039,Z1039⟩,⟨(R u103 Z2029 103),(R Z5591 u91 91),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2764,(R (R Z7459 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4302 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u24 Z1223 24) u32 32),Z5123,(R (R u24 Z1223 24) u32 32),(R (R u24 Z1223 24) u32 32)⟩,⟨Z2236,Z5865,Z2236,Z2236⟩,⟨(R (R Z2998 u124 124) u126 126),Z7713,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z573,(R (R Z4684 u60 60) u124 124),Z573,Z573⟩,⟨(R u93 Z1489 93),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R (R Z6942 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z941,(R (R (R Z4873 u60 60) u102 102) u124 124),Z941,Z941⟩,⟨Z1826,(R Z5474 u102 102),Z1826,Z1826⟩,⟨(R u49 Z2591 49),(R (R Z7370 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z287,Z4065,Z287,Z287⟩,⟨(R u24 Z1096 24),(R (R Z5018 u60 60) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2157,(R (R Z5647 u60 60) u124 124),Z2157,Z2157⟩,⟨(R u103 Z2821 103),(R (R Z7480 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z491,(R Z4376 u91 91),Z491,Z491⟩,⟨Z1323,Z5179,Z1323,Z1323⟩,⟨Z2260,(R (R Z6786 u16 16) u80 80),Z2260,Z2260⟩,⟨(R u62 (R Z3179 u61 61) 62),Z7764,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z601,Z4735,Z601,Z601⟩,⟨(R u93 Z1534 93),Z5321,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R (R Z7069 u16 16) u80 80),Z2435,Z2435⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z721 u77 77) u80 80),Z4769,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),Z5376,(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u113 Z2509 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z173,Z3800,Z173,Z173⟩,⟨(R u24 Z996 24),Z4920,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1865 u104 104),Z5517,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2664,(R (R Z7412 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u103 Z335 103),Z4163,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1149 24),(R (R Z5055 u60 60) u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2186,(R (R Z5771 u60 60) u124 124),Z2186,Z2186⟩,⟨(R Z2861 u40 40),Z7558,(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨Z513,(R Z4556 u102 102),Z513,Z513⟩,⟨Z1358,(R (R Z5219 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u45 Z2299 45),Z6844,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u96 Z3299 96),(R (R Z7803 u40 40) u104 104),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4801 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,Z5408,Z1737,Z1737⟩,⟨(R u49 Z2525 49),(R (R Z7249 u40 40) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z189,Z3873,Z189,Z189⟩,⟨Z1018,Z4951,Z1018,Z1018⟩,⟨(R Z1950 u40 40),(R (R Z5569 u60 60) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2720 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z380,Z4231,Z380,Z380⟩,⟨(R Z1199 u88 88),(R Z5093 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2214,(R Z5813 u102 102),Z2214,Z2214⟩,⟨Z2946,(R (R Z7611 u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z551,(R (R (R Z4612 u60 60) u102 102) u124 124),Z551,Z551⟩,⟨Z1427,(R Z5248 u91 91),Z1427,Z1427⟩,⟨(R u45 Z2333 45),Z6868,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3339,Z7841,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨Z921,(R (R Z4835 u60 60) u124 124),Z921,Z921⟩,⟨(R u103 Z1797 103),Z5437,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2557 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z261,Z3988,Z261,Z261⟩,⟨(R u29 Z1044 29),Z4978,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2110 109),Z5613,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2783 u102 102),(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z459,Z4318,Z459,Z459⟩,⟨Z1254,(R Z5133 u91 91),Z1254,Z1254⟩,⟨Z2240,(R (R Z6723 u40 40) u104 104),Z2240,Z2240⟩,⟨Z3016,Z7737,Z3016,Z3016⟩⟩,⟨⟨Z580,(R (R Z4698 u60 60) u124 124),Z580,Z580⟩,⟨Z1500,Z5298,Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R (R Z6993 u40 40) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z968,Z4888,Z968,Z968⟩,⟨Z1833,(R Z5480 u102 102),Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R (R Z7374 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4095,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1108 24),(R Z5025 u102 102),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2164,(R (R Z5674 u91 91) u102 102),Z2164,Z2164⟩,⟨Z2828,(R (R Z7485 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z497,Z4447,Z497,Z497⟩,⟨Z1330,(R (R Z5184 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2269,(R (R Z6790 u16 16) u80 80),Z2269,Z2269⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7772 u40 40) u104 104),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z611,(R Z4739 u91 91),Z611,Z611⟩,⟨(R u29 Z1566 29),(R Z5328 u91 91),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2459 u16 16) u40 40),(R (R Z7075 u16 16) u80 80),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z746 u13 13) u16 16),(R Z4775 u102 102),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5381,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z177,Z3823,Z177,Z177⟩,⟨(R u24 Z1000 24),Z4924,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1869 u104 104),(R Z5525 u91 91),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2673,(R (R Z7417 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4177 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1154 24),Z5060,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2192,(R (R Z5783 u60 60) u124 124),Z2192,Z2192⟩,⟨Z2877,Z7586,Z2877,Z2877⟩⟩,⟨⟨Z520,Z4575,Z520,Z520⟩,⟨Z1370,(R Z5226 u102 102),Z1370,Z1370⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6852,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3317,(R (R Z7807 u40 40) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4810 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u102 102),Z5414,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2529 49),(R (R Z7269 u40 40) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z193,Z3877,Z193,Z193⟩,⟨Z1025,Z4959,Z1025,Z1025⟩,⟨(R u103 Z2021 103),Z5576,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u62 Z2743 62),(R (R Z7447 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4244 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1207 24),Z5101,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2220,(R (R Z5844 u60 60) u124 124),Z2220,Z2220⟩,⟨(R Z2970 u60 60),Z7630,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z561 u91 91),Z4659,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u96 Z1456 96),(R (R (R Z5255 u60 60) u91 91) u124 124),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6932 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z926,(R Z4845 u91 91),Z926,Z926⟩,⟨(R u103 Z1808 103),Z5442,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2577 49),(R (R Z7306 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z265,(R (R Z4037 u60 60) u124 124),Z265,Z265⟩,⟨(R u29 Z1057 29),Z4990,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z2122 109),(R Z5619 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,(R (R (R (R Z7467 u16 16) u40 40) u80 80) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z472,Z4356,Z472,Z472⟩,⟨(R u93 Z1286 93),(R Z5158 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2244,Z6768,Z2244,Z2244⟩,⟨Z3037,(R (R Z7743 u40 40) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4712 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1508 29),Z5303,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),(R (R Z7011 u40 40) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z983 u91 91),Z4900,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R Z1840 u40 40),Z5495,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2615 113),Z7378,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,(R (R Z4111 u60 60) u124 124),Z300,Z300⟩,⟨Z1128,Z5038,Z1128,Z1128⟩,⟨Z2173,(R Z5692 u91 91),Z2173,Z2173⟩,⟨(R u103 Z2832 103),Z7492,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z501,(R (R Z4460 u60 60) u124 124),Z501,Z501⟩,⟨Z1342,Z5198,Z1342,Z1342⟩,⟨Z2275,Z6805,Z2275,Z2275⟩,⟨(R Z3237 u61 61),Z7776,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4748 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5335,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2473,(R (R Z7079 u16 16) u80 80),Z2473,Z2473⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z767,Z4783,Z767,Z767⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z181,Z3847,Z181,Z181⟩,⟨Z1004,Z4932,Z1004,Z1004⟩,⟨(R Z1894 u39 39),(R (R (R Z5529 u60 60) u91 91) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2678 u124 124),(R (R Z7422 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4187,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1164,Z5067,Z1164,Z1164⟩,⟨Z2204,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2204,Z2204⟩,⟨(R (R Z2892 u88 88) u104 104),Z7595,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z530,(R (R Z4580 u60 60) u124 124),Z530,Z530⟩,⟨Z1382,(R (R Z5232 u60 60) u124 124),Z1382,Z1382⟩,⟨(R u109 Z2318 109),(R (R Z6858 u40 40) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3321,(R (R Z7812 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z900,Z4820,Z900,Z900⟩,⟨(R Z1763 u102 102),(R Z5422 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2549 113),Z7290,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1035,Z4965,Z1035,Z1035⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5581 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u62 Z2751 62),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4276,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1214 24),Z5114,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2225,(R (R Z5857 u60 60) u124 124),Z2225,Z2225⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7708 u40 40) u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z565,Z4671,Z565,Z565⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5274 u60 60) u124 124),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2359 109),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3729,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z932,Z4863,Z932,Z932⟩,⟨Z1818,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R (R Z7345 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,Z4047,Z276,Z276⟩,⟨(R u93 Z1082 93),(R (R (R Z4999 u60 60) u91 91) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2150,(R (R Z5635 u60 60) u124 124),Z2150,Z2150⟩,⟨(R Z2810 u39 39),(R (R Z7471 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z483,(R (R Z4360 u60 60) u124 124),Z483,Z483⟩,⟨Z1307,(R Z5164 u102 102),Z1307,Z1307⟩,⟨Z2251,(R (R Z6780 u16 16) u80 80),Z2251,Z2251⟩,⟨(R (R Z3048 u91 91) u124 124),Z7749,(R (R Z3048 u91 91) u124 124),(R (R Z3048 u91 91) u124 124)⟩⟩,⟨⟨Z594,(R (R Z4727 u60 60) u124 124),Z594,Z594⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5309,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2421 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3464⟩⟩,⟨⟨⟨Z158,Z3767,Z158,Z158⟩,⟨(R Z988 u91 91),Z4906,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1848,(R (R Z5500 u60 60) u124 124),Z1848,Z1848⟩,⟨Z2628,(R (R Z7398 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z317,Z4128,Z317,Z317⟩,⟨Z1141,Z5043,Z1141,Z1141⟩,⟨Z2177,(R Z5697 u91 91),Z2177,Z2177⟩,⟨Z2841,Z7499,Z2841,Z2841⟩⟩,⟨⟨Z505,(R (R Z4479 u91 91) u102 102),Z505,Z505⟩,⟨Z1348,Z5204,Z1348,Z1348⟩,⟨Z2283,Z6815,Z2283,Z2283⟩,⟨(R Z3261 u125 125),Z7785,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4753,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1594 93),Z5347,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7145 u40 40) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z718 u77 77) u80 80),(R (R Z4765 u60 60) u124 124),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u96 (R Z1654 u88 88) 96),(R Z5359 u91 91),(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u113 Z2506 113),(R (R Z7180 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z164,Z3793,Z164,Z164⟩,⟨Z993,Z4915,Z993,Z993⟩,⟨Z1859,(R Z5509 u91 91),Z1859,Z1859⟩,⟨(R Z2652 u60 60),(R (R Z7405 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z332,Z4139,Z332,Z332⟩,⟨Z1146,Z5050,Z1146,Z1146⟩,⟨Z2183,(R (R (R Z5706 u60 60) u91 91) u124 124),Z2183,Z2183⟩,⟨(R u24 Z2853 24),Z7549,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z510,(R (R (R Z4504 u60 60) u91 91) u124 124),Z510,Z510⟩,⟨Z1355,(R Z5213 u102 102),Z1355,Z1355⟩,⟨(R Z2293 u124 124),Z6838,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3272,(R (R Z7800 u40 40) u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z776 u77 77),(R (R Z4796 u60 60) u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1725,(R (R Z5400 u60 60) u124 124),Z1725,Z1725⟩,⟨Z2522,Z7224,Z2522,Z2522⟩⟩,⟨⟨Z186,Z3861,Z186,Z186⟩,⟨Z1009,(R Z4943 u102 102),Z1009,Z1009⟩,⟨(R Z1946 u40 40),(R (R (R Z5556 u60 60) u102 102) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2713 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4215,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1196 u88 88),Z5083,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2211,(R Z5807 u102 102),Z2211,Z2211⟩,⟨(R u113 Z2934 113),(R (R Z7607 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z543,(R (R (R Z4609 u60 60) u102 102) u124 124),Z543,Z543⟩,⟨Z1415,Z5243,Z1415,Z1415⟩,⟨(R u45 Z2330 45),Z6863,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,Z7821,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z907,Z4831,Z907,Z907⟩,⟨Z1789,(R (R Z5428 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2554 113),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3976,Z247,Z247⟩,⟨(R Z1040 u88 88),Z4973,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2083,(R (R (R Z5595 u60 60) u91 91) u124 124),Z2083,Z2083⟩,⟨Z2773,(R (R Z7460 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4304 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1224 24),(R (R Z5124 u60 60) u124 124),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2237,(R (R Z5867 u60 60) u124 124),Z2237,Z2237⟩,⟨Z2999,Z7718,Z2999,Z2999⟩⟩,⟨⟨Z574,Z4691,Z574,Z574⟩,⟨(R u93 Z1490 93),Z5294,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3738,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z957,(R Z4875 u102 102),Z957,Z957⟩,⟨Z1827,(R Z5475 u102 102),Z1827,Z1827⟩,⟨(R u113 Z2602 113),(R (R Z7371 u40 40) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z290,(R Z4075 u91 91),Z290,Z290⟩,⟨(R u24 Z1098 24),(R Z5022 u102 102),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2158,(R (R Z5651 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2822,(R (R Z7481 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z492,(R Z4388 u102 102),Z492,Z492⟩,⟨Z1327,(R (R Z5180 u60 60) u124 124),Z1327,Z1327⟩,⟨(R Z2266 u60 60),(R (R Z6787 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7769 u40 40) u104 104),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z605,Z4736,Z605,Z605⟩,⟨Z1553,Z5322,Z1553,Z1553⟩,⟨(R Z2456 u40 40),(R (R Z7071 u16 16) u80 80),(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z722 u77 77),Z4770,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),Z5377,(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R u113 Z2510 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z174,Z3810,Z174,Z174⟩,⟨Z997,Z4921,Z997,Z997⟩,⟨(R Z1866 u104 104),(R (R Z5518 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2666,(R (R Z7414 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u103 Z336 103),Z4167,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1151 24),Z5057,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2187,(R (R Z5776 u60 60) u124 124),Z2187,Z2187⟩,⟨Z2867,Z7560,Z2867,Z2867⟩⟩,⟨⟨Z515,Z4564,Z515,Z515⟩,⟨Z1359,Z5221,Z1359,Z1359⟩,⟨(R u45 Z2302 45),Z6847,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u96 Z3300 96),(R (R Z7804 u40 40) u104 104),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4804 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1752,(R (R Z5409 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u49 Z2526 49),Z7254,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z190,Z3874,Z190,Z190⟩,⟨Z1019,Z4952,Z1019,Z1019⟩,⟨(R u103 Z2015 103),Z5571,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2731 u125 125),(R (R Z7444 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4239,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1202 24),Z5096,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2215,(R (R (R Z5815 u60 60) u102 102) u124 124),Z2215,Z2215⟩,⟨(R u62 Z2953 62),Z7612,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z556,(R Z4619 u102 102),Z556,Z556⟩,⟨(R u96 Z1450 96),(R (R Z5249 u91 91) u102 102),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u45 Z2334 45),Z6871,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,Z7849,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z922,Z4837,Z922,Z922⟩,⟨(R u103 Z1798 103),Z5438,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2558 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,(R Z4001 u91 91),Z262,Z262⟩,⟨(R u29 Z1050 29),(R Z4982 u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z2115 109),(R (R Z5614 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z460,Z4332,Z460,Z460⟩,⟨(R u29 Z1255 29),(R (R (R Z5135 u60 60) u91 91) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2241,(R (R Z6749 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3017,Z7740,Z3017,Z3017⟩⟩,⟨⟨Z581,(R (R Z4699 u60 60) u124 124),Z581,Z581⟩,⟨(R u29 Z1505 29),Z5299,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),(R (R Z7001 u40 40) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z969,(R (R Z4891 u60 60) u124 124),Z969,Z969⟩,⟨Z1834,Z5490,Z1834,Z1834⟩,⟨(R u113 Z2612 113),(R (R Z7375 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4099,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 Z1111 24),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2165,(R (R (R (R Z5677 u60 60) u91 91) u102 102) u124 124),Z2165,Z2165⟩,⟨(R u103 Z2829 103),(R (R Z7487 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z498,(R (R Z4457 u60 60) u124 124),Z498,Z498⟩,⟨Z1333,(R (R Z5187 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2270,(R (R Z6792 u16 16) u80 80),Z2270,Z2270⟩,⟨Z3211,(R (R Z7773 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z612 u80 80),(R Z4742 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1567 29),Z5330,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z7076 u16 16) u80 80),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4777,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5384 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z178,Z3825,Z178,Z178⟩,⟨(R u24 Z1001 24),(R Z4925 u91 91),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1870 u104 104),(R Z5526 u91 91),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2675 u124 124),(R (R Z7418 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z343,(R (R Z4178 u60 60) u124 124),Z343,Z343⟩,⟨(R u24 Z1155 24),(R Z5061 u91 91),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2197,(R (R Z5787 u60 60) u124 124),Z2197,Z2197⟩,⟨(R (R Z2889 u88 88) u104 104),Z7587,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z522,(R (R Z4577 u60 60) u124 124),Z522,Z522⟩,⟨Z1376,Z5228,Z1376,Z1376⟩,⟨(R u109 Z2313 109),Z6855,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,(R (R Z7808 u40 40) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4812,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u102 102),(R (R Z5416 u60 60) u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2530 49),(R (R Z7270 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1029,Z4960,Z1029,Z1029⟩,⟨(R u103 Z2022 103),Z5577,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u62 Z2748 62),(R (R Z7448 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4251,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1208 24),(R Z5103 u91 91),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2222,(R (R Z5847 u60 60) u124 124),Z2222,Z2222⟩,⟨Z2982,(R (R Z7705 u40 40) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4662 u60 60) u124 124),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5257 u91 91),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2338 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3722,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z927,(R (R (R Z4846 u60 60) u91 91) u124 124),Z927,Z927⟩,⟨(R u103 Z1809 103),(R (R Z5445 u91 91) u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2578 49),Z7309,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z267,(R (R Z4038 u60 60) u124 124),Z267,Z267⟩,⟨(R u93 Z1070 93),(R (R Z4993 u91 91) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2128 109),(R Z5621 u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2796,(R (R Z7468 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z475,(R (R Z4357 u60 60) u124 124),Z475,Z475⟩,⟨(R u93 Z1287 93),(R Z5159 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2246,(R (R Z6771 u40 40) u104 104),Z2246,Z2246⟩,⟨Z3042,(R (R Z7744 u40 40) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R Z590 u16 16),Z4719,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5304 u60 60) u124 124),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2412 109),(R (R Z7013 u40 40) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3460⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨(R Z984 u91 91),(R (R Z4902 u60 60) u124 124),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R Z1844 u40 40),(R (R Z5496 u60 60) u124 124),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2616 113),Z7379,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z302,(R (R Z4112 u60 60) u124 124),Z302,Z302⟩,⟨Z1131,(R (R Z5039 u60 60) u124 124),Z1131,Z1131⟩,⟨Z2174,(R Z5693 u91 91),Z2174,Z2174⟩,⟨(R u103 Z2833 103),Z7494,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z502,Z4467,Z502,Z502⟩,⟨Z1344,Z5201,Z1344,Z1344⟩,⟨Z2277,Z6807,Z2277,Z2277⟩,⟨Z3242,Z7777,Z3242,Z3242⟩⟩,⟨⟨(R Z617 u80 80),Z4750,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z5337 u60 60) u124 124),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R Z2482 u104 104),(R (R Z7081 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3637,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z4785,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5389 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z182,Z3850,Z182,Z182⟩,⟨Z1005,Z4933,Z1005,Z1005⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5531 u91 91),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2679 u124 124),(R (R Z7434 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z347,Z4190,Z347,Z347⟩,⟨Z1186,Z5069,Z1186,Z1186⟩,⟨Z2205,(R Z5801 u102 102),Z2205,Z2205⟩,⟨(R u49 Z2895 49),(R (R Z7597 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,Z4587,Z531,Z531⟩,⟨Z1383,Z5234,Z1383,Z1383⟩,⟨(R u109 Z2319 109),(R (R Z6859 u40 40) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3323,(R (R Z7813 u40 40) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3674,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z901,Z4821,Z901,Z901⟩,⟨Z1765,Z5424,Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3882,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1036 u88 88),Z4966,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5583,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u62 Z2752 62),(R (R Z7454 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4280 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1217 24),(R Z5115 u91 91),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2229,Z5859,Z2229,Z2229⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7709 u40 40) u104 104),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z567,Z4679,Z567,Z567⟩,⟨(R u93 Z1484 93),(R Z5278 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3730,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z933,(R (R Z4865 u60 60) u124 124),Z933,Z933⟩,⟨Z1820,(R Z5453 u91 91),Z1820,Z1820⟩,⟨(R u49 Z2588 49),(R (R Z7354 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z281,Z4051,Z281,Z281⟩,⟨(R u93 Z1083 93),(R Z5001 u91 91),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2151,(R (R Z5640 u60 60) u124 124),Z2151,Z2151⟩,⟨(R u103 Z2816 103),(R (R Z7473 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z486,Z4369,Z486,Z486⟩,⟨Z1316,Z5173,Z1316,Z1316⟩,⟨Z2253,(R (R Z6782 u16 16) u80 80),Z2253,Z2253⟩,⟨(R (R Z3049 u91 91) u124 124),Z7750,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z595,(R (R Z4728 u60 60) u124 124),Z595,Z595⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z5311 u60 60) u124 124),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7045 u40 40) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3465⟩⟩,⟨⟨⟨Z159,Z3769,Z159,Z159⟩,⟨Z989,Z4907,Z989,Z989⟩,⟨Z1852,Z5502,Z1852,Z1852⟩,⟨Z2647,(R (R Z7400 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R Z323 u39 39),Z4131,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1142 u88 88),(R (R Z5044 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2178,(R Z5698 u91 91),Z2178,Z2178⟩,⟨(R u24 Z2844 24),Z7500,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z506,(R Z4487 u91 91),Z506,Z506⟩,⟨Z1349,(R (R Z5205 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2286,Z6817,Z2286,Z2286⟩,⟨(R Z3263 u125 125),Z7794,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4755,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7146 u40 40) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40169 ok40169)
