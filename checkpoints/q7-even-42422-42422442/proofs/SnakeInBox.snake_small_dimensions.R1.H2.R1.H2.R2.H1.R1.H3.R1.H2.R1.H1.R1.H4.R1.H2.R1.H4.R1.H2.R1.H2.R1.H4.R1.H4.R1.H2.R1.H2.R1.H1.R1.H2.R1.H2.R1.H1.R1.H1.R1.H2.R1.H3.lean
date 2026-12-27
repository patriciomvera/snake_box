import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s34737 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 1153035864956862502) (lf 57349)) (node (lf 794653) (lf 1135012670153392192) (lf 794653) (lf 794653)) (node (lf 3825655849) (lf 900825483825446976) (lf 3825655849) (lf 3825655849)) (node (lf 1108003719927611542) (lf 1153029265873731592) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1122313) (lf 3359067) (lf 9003074058645175894072) (lf 1122313)) (node (lf 57728185999399) (lf 9297942718657935556624) (lf 57728185999399) (lf 57728185999399)) (node (lf 1564855) (lf 1107970729880502284) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 7674737324360576057356) (lf 1990887) (lf 1990887))) (node (node (lf 3154255887) (lf 10939924496) (lf 3154255887) (lf 3154255887)) (node (lf 8707709976289488486564) (lf 783720896249823260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259986953) (lf 1062940781927301158) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 82473304375316) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801155093) (lf 900827139132686376) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308936883) (lf 7527136365566029725736) (lf 16308936883) (lf 16308936883)) (node (lf 61029271330887) (lf 1099009161364930670) (lf 61029271330887) (lf 61029271330887)) (node (lf 1693418338862825528) (lf 8781442902787499622436) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1335435) (lf 3244337) (lf 7674728336952530599984) (lf 1335435)) (node (lf 1368227) (lf 1135023665269669972) (lf 1368227) (lf 1368227)) (node (lf 106115288703129) (lf 123158993305676) (lf 106115288703129) (lf 106115288703129)) (node (lf 999920077649821850) (lf 135249057988616) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 110510650499205) (lf 3178861) (lf 17181474884) (lf 110510650499205)) (node (lf 97318121824393) (lf 109960827043856) (lf 97318121824393) (lf 97318121824393)) (node (lf 1153027620096901296) (lf 1107970730014720014) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564549) (lf 1153055654421626892) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854093) (lf 864774695835664408) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318524510351) (lf 12080021532) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044949476249747652) (lf 140749300785200) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1067481769849749676) (lf 7305793440084505690132) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 918828887084204067) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 138549740404776) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396644407632368042000) (lf 6051171642093026263048) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1153060608667254972) (lf 1153029267752779812) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 130853695766576) (lf 9463472261)) (node (lf 125906229502117) (lf 83572547584016) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564843) (lf 130852286586990) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 9002650696090946486284) (lf 16980353237) (lf 16980353237))) (node (node (lf 9597722763) (lf 3219847) (lf 1153055658313941062) (lf 9597722763)) (node (lf 8560081976655523119240) (lf 6346436649659320827928) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681115943859833552900) (lf 747682760361295894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 91268994875406) (lf 7986815079) (lf 7986815079))) (node (node (lf 44533509398537) (lf 94568939094044) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416622125) (lf 13690830876) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162629) (lf 1098986071620747332) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007157) (lf 8781388851895389683734) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 107214061289518) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 9298077842039919706156) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 6125057697579801018376) (lf 16309182611) (lf 16309182611)) (node (lf 3162371) (lf 9003056033251550101540) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543626759) (lf 3375437) (lf 7674737348549831868472) (lf 1543626759)) (node (lf 100617059360903) (lf 756683907470262288) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559213) (lf 1107970729612066824) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668572) (lf 7674593209172499939340) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 81000834017446539126980612) (lf 878294295977984016) (lf 135255500439656) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 112160387203096) (lf 59926403964941) (lf 59926403964941)) (node (lf 98531217821732469624815622) (lf 882795697320525860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1153029266276384782) (lf 16577781959) (lf 16577781959))) (node (node (lf 936845489248256136) (lf 123156241842204) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318524526737) (lf 7895981175048344272936) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306960662733) (lf 1107999867945271376) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298262528114529304756) (lf 17181098006) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 101715094446217) (lf 1008906383028650038) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669463) (lf 1135002771931119662) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 6789194527430081380360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195149) (lf 8560118003799113007142) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548871) (lf 3211559) (lf 134151559610406) (lf 548871)) (node (lf 532497) (lf 13423370312) (lf 532497) (lf 532497)) (node (lf 3825639465) (lf 116561118134336) (lf 3825639465) (lf 3825639465)) (node (lf 1007699) (lf 9002902895471056437256) (lf 1007699) (lf 1007699))) (node (node (lf 79791760605864921497911300) (lf 3490139) (lf 9002902928456405270596) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 98965710602256) (lf 57727649128485) (lf 57727649128485)) (node (lf 11806208975238779568176) (lf 738675560569667598) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 1153030365653811212) (lf 1925315) (lf 1925315))) (node (node (lf 81605370723237347941498886) (lf 1134986279256612880) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709976289488437388) (lf 1008900880973791260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874249) (lf 140748629696550) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 6789140490831622602772) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980840616371656237060) (lf 963862690173468712) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638579237) (lf 9298023796645367906344) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465358) (lf 140753864188020) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1024123) (lf 7231952429390097743908) (lf 1024123) (lf 1024123)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 1153029268558086192) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 1135030262339436640) (lf 29140078370853) (lf 29140078370853)) (node (lf 864792845495992472) (lf 16912449614) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389402717) (lf 1153049057083326472) (lf 8389402717) (lf 8389402717))) (node (node (lf 92919001391241) (lf 3342701) (lf 8707800060372300988486) (lf 92919001391241)) (node (lf 128104447402121) (lf 1134986279256702992) (lf 128104447402121) (lf 128104447402121)) (node (lf 614467) (lf 792718756500865044) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 6125057700878335901710) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898505) (lf 954852741401444376) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403519221903) (lf 12214255644) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044949476249747592) (lf 12349300792) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13503516619794991923246) (lf 129752305074196) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5838659603) (lf 107213927071788) (lf 5838659603) (lf 5838659603)) (node (lf 101716973625493) (lf 7527082324569524437036) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085524113) (lf 7674485120582419595272) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248936159) (lf 8781541981979301953572) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 9003056039848619868208) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 810727101253779472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1400987) (lf 698140414741495816) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 82472767504396) (lf 6510338127) (lf 6510338127))) (node (node (lf 13624270987) (lf 3441021) (lf 134154378182736) (lf 13624270987)) (node (lf 1400875) (lf 7822176175558769311768) (lf 1400875) (lf 1400875)) (node (lf 125908377247941) (lf 891797948437413910) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 8560081961807954444302) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697059469) (lf 98966985670684) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416622097) (lf 14227767324) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344827939109294114947140) (lf 13288824902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852564533) (lf 7231916392896497319958) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910037) (lf 11677491246) (lf 1677910037) (lf 1677910037)) (node (lf 93694038668630720082395158) (lf 9298113870836938735660) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879364) (lf 8560027915313891016712) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3260675) (lf 1153055656032239652) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 114361557975096) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 6641602564839673528336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16980091053) (lf 738675560435449868) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 7674638245168773726220) (lf 843877) (lf 843877))) (node (node (lf 95117487743109) (lf 783715955024183312) (lf 135256305746036) (lf 95117487743109)) (node (lf 59926403915789) (lf 138548666662936) (lf 59926403915789) (lf 59926403915789)) (node (lf 127008023044231) (lf 1062939682415673380) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047028777) (lf 1153030365788028942) (lf 7047028777) (lf 7047028777))) (node (node (lf 10134659219) (lf 1597468) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766697) (lf 7379481348182792060968) (lf 106114751766697) (lf 106114751766697)) (node (lf 130305886822541) (lf 15973179502) (lf 130305886822541) (lf 130305886822541)) (node (lf 13798700558169410289718) (lf 7231871364596804927524) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 101165338640520) (lf 105558351306816) (lf 101165338640520) (lf 101165338640520)) (node (lf 7010591510958326464662) (lf 7822284277342989189172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672326) (lf 8707655911099364409352) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211535) (lf 107763280150566) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1153049059096592422) (lf 1204357)) (node (lf 4362313753) (lf 13691543628) (lf 4362313753) (lf 4362313753)) (node (lf 3825541145) (lf 138551351017536) (lf 3825541145) (lf 3825541145)) (node (lf 1810635) (lf 8781587002582412951560) (lf 1810635) (lf 1810635))) (node (node (lf 84122371432583) (lf 3514795) (lf 9002947964452679057476) (lf 84122371432583)) (node (lf 31339370061833) (lf 100065222246416) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115557171377) (lf 882790748645785614) (lf 106115557171377) (lf 106115557171377)) (node (lf 8929278100447367282850) (lf 127552744914956) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79174434898054) (lf 756694357796782104) (lf 79174434898054) (lf 79174434898054)) (node (lf 61026184060943) (lf 963865983540641820) (lf 61026184060943) (lf 61026184060943)) (node (lf 110514274869385) (lf 891809493645049904) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429720636300764741676) (lf 9002749779680795328532) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108257235077) (lf 13087604776) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864357) (lf 109962437656616) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412365) (lf 6124949611188743929864) (lf 53331750412365) (lf 53331750412365)) (node (lf 14020088513050675347516) (lf 8707691955289546227748) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 114361021104176) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 6198790635077291409424) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516147) (lf 138552827412566) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 1153055654153191432) (lf 6241820701) (lf 6241820701))) (node (node (lf 6198790635083801870468) (lf 3482023) (lf 1153035867104346182) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 123154966773776) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663171) (lf 936833944576983060) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 7305649321597894688782) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140957193) (lf 963877532842246168) (lf 1140957193) (lf 1140957193)) (node (lf 7010555477762724118670) (lf 1008911876090232860) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772262603) (lf 1107986673805738040) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 1153055654958497812) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615582834823) (lf 11544059948) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702859460757) (lf 105564659515436) (lf 134702859460757) (lf 134702859460757)) (node (lf 123159329702032) (lf 9002650693891923230728) (lf 123159329702032) (lf 123159329702032)) (node (lf 140753998954686) (lf 127554355527716) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 1153055656837546032) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 954842291477118992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8389140541) (lf 828747552714588168) (lf 8389140541) (lf 8389140541)) (node (lf 778319) (lf 7231862344203410636812) (lf 778319) (lf 778319))) (node (node (lf 24740957888523) (lf 3383707) (lf 8781713142954398154832) (lf 24740957888523)) (node (lf 15772000427) (lf 94568200896536) (lf 15772000427) (lf 15772000427)) (node (lf 7822338331541218279556) (lf 1071941933532561430) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 7231952417295469838350) (lf 6912794663) (lf 6912794663))) (node (node (lf 97316510998665) (lf 107215269134364) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416572945) (lf 16912449564) (lf 35737416572945) (lf 35737416572945)) (node (lf 100344827939107644646129676) (lf 1098987171132375110) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104664461525) (lf 7305793441184017317910) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759301641) (lf 918841538447507508) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407757334) (lf 98967723868206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117112149942421) (lf 6494001586253917896712) (lf 117112149942421) (lf 117112149942421)) (node (lf 3482023) (lf 96768163708966) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3244369) (lf 9076734934150581715000) (lf 13355786375)) (node (lf 26940786663461) (lf 7822194185559232315408) (lf 26940786663461) (lf 26940786663461)) (node (lf 532543) (lf 882790748511567884) (lf 532543) (lf 532543)) (node (lf 843811) (lf 9002803818478277361676) (lf 843811) (lf 843811))) (node (node (lf 774698310208405636) (lf 878307490117713936) (lf 1153055660595642472) (lf 774698310208405636)) (node (lf 90673421238057828838834188) (lf 864783491727163420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466154191170060422) (lf 140748495478820) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 9002947934765865107470) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161207443) (lf 783718705078321192) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544936) (lf 95668786282536) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8707854109071898132620) (lf 1071984265065775208) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781943) (lf 8707610890496253411364) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946329101) (lf 963875884313002048) (lf 1946329101) (lf 1946329101)) (node (lf 9076653869361651826838) (lf 112162266251316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 101164197019656) (lf 135804116164807) (lf 135804116164807)) (node (lf 3440925) (lf 108862791794726) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 101166881374256) (lf 1204359)) (node (lf 6510092313) (lf 1335374) (lf 6510092313) (lf 6510092313)) (node (lf 106115288719529) (lf 123158724870216) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826971) (lf 127552476479496) (lf 1826971) (lf 1826971))) (node (node (lf 110511187370119) (lf 3211625) (lf 129755526299716) (lf 110511187370119)) (node (lf 101716168335525) (lf 9298023783451228373008) (lf 101716168335525) (lf 101716168335525)) (node (lf 869299194305118384) (lf 1044920335231418382) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258181) (lf 8707908114877520871436) (lf 7047258181) (lf 7047258181))) (node (node (lf 95667109314694) (lf 783715955561054232) (lf 95667109314694) (lf 95667109314694)) (node (lf 91276186993368266130636814) (lf 98961281417244) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035269) (lf 1062946279485440048) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307497500845) (lf 9002803822876323872788) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954846693886673028) (lf 810742501865848876) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93091568025198314593337380) (lf 9298113868637915480104) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 101553310987325458780586000) (lf 76974940848136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141304224719085) (lf 7305793448880598712356) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 9076734929752535203888) (lf 4630618117)) (node (lf 125905692598437) (lf 7084234350616960499728) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548467) (lf 91269867986982) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 7674485122781442850828) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454317793767399558) (lf 3424633) (lf 134153707094086) (lf 7379454317793767399558)) (node (lf 128104984289417) (lf 783709901133414424) (lf 128104984289417) (lf 128104984289417)) (node (lf 42336097181701) (lf 1071941933398343700) (lf 42336097181701) (lf 42336097181701)) (node (lf 15369543845) (lf 1153011674090078222) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435957261) (lf 1134996726496591896) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 1008916274136809500) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 13154607172) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 7305649325995941199894) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145159) (lf 900827139535339566) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002857885867424759956) (lf 918828887218683948) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 8559955857719852957704) (lf 14430150867) (lf 14430150867)) (node (lf 17249050817) (lf 135250937036836) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 107764488110136) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 6346436645261274316816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4094009373) (lf 10402988040) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 8707601870102859120652) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42334217707533) (lf 878285499884830736) (lf 1153055658985029712) (lf 42334217707533)) (node (lf 8633859947400709554314) (lf 8265006119719660945432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 747687708499165220) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1153022669206519822) (lf 15638257831) (lf 15638257831))) (node (node (lf 792713258540826760) (lf 13086867484) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11215908654132681310224) (lf 7379472340983537303592) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 130305886871749) (lf 1044949473161969744) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135041812513980628) (lf 9076734915458884042774) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3825410057) (lf 12080930868) (lf 3825410057) (lf 3825410057)) (node (lf 105015777091751) (lf 112161863598126) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364932) (lf 8560036922513145774088) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227913) (lf 1153018272770555942) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 134152767569976) (lf 11208417415)) (node (lf 31339370061863) (lf 783705505234534416) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953575607) (lf 1044920335097200652) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 8707691942095406694412) (lf 1990885) (lf 1990885))) (node (node (lf 918828891447050372) (lf 89619861979152) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577741) (lf 963862685005709340) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259987013) (lf 891803996086911014) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541313192) (lf 129751902421006) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 29139004465171) (lf 819747502097350696) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 8264952085320225423400) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 1071986464089030764) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986913385) (lf 7305703376888051138596) (lf 7986913385) (lf 7986913385))) (node (node (lf 1288081174635397134) (lf 1008913531800387648) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 31339772813353) (lf 105565330604086) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 7674728314962298044424) (lf 135804116066455) (lf 135804116066455)) (node (lf 3359007) (lf 8707800042780114944038) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 127554489745446) (lf 90117)) (node (lf 204817) (lf 918844280247222307) (lf 204817) (lf 204817)) (node (lf 3825655833) (lf 109964048269376) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568553853078) (lf 7674737322161552801800) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 40134926082057) (lf 3391835) (lf 7674737355146901635140) (lf 40134926082057)) (node (lf 57727112241161) (lf 7084360451406527102992) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564847) (lf 140747891376140) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 108861046964236) (lf 1892547) (lf 1892547))) (node (node (lf 5301739535) (lf 9664225296) (lf 5301739535) (lf 5301739535)) (node (lf 8707655931444491223180) (lf 810742494416699420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874309) (lf 1071947981182058534) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 9002686729286012026900) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 918826693899681832) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 7822284270745919422504) (lf 12282388627) (lf 12282388627)) (node (lf 61028197523471) (lf 1108016360619688046) (lf 61028197523471) (lf 61028197523471)) (node (lf 206716105818168) (lf 9002803831672416895012) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 1597579) (lf 3309873) (lf 107763951239216) (lf 1597579)) (node (lf 1400995) (lf 14362001475) (lf 1400995) (lf 1400995)) (node (lf 101716973658265) (lf 138552156323916) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810525) (lf 17180983304) (lf 1810525) (lf 1810525))) (node (node (lf 92919001325701) (lf 3195245) (lf 9003074065242245660740) (lf 92919001325701)) (node (lf 128104984289447) (lf 918813494055895056) (lf 128104984289447) (lf 128104984289447)) (node (lf 1597507) (lf 698140415546802196) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 7231799294908138962958) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898509) (lf 878307490654584856) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015240155303) (lf 1135006070465789980) (lf 105015240155303) (lf 105015240155303)) (node (lf 936859236700815496) (lf 882806692436803640) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1135037413930401964) (lf 107762072190996) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3691192343) (lf 918828892922937388) (lf 3691192343) (lf 3691192343)) (node (lf 99517816152213) (lf 7527055302971760164908) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 6124958618387998687240) (lf 123709085556937) (lf 123709085556937)) (node (lf 1139544861982818492) (lf 108862657576996) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 135251742343216) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 756683904920027152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564827) (lf 698134917183275016) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 1152999579327774732) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476770955) (lf 3375485) (lf 127557308317776) (lf 11476770955)) (node (lf 8560118005452542083208) (lf 6420223625954293252120) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117111747322053) (lf 792718756635082774) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 9002758783581515202574) (lf 7047274567) (lf 7047274567))) (node (node (lf 5436219409) (lf 107213926793244) (lf 5436219409) (lf 5436219409)) (node (lf 26941189365777) (lf 123151745400860) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535388872717) (lf 1107993270875504708) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852679221) (lf 9076536757075279380502) (lf 7852679221) (lf 7852679221))) (node (node (lf 963870386017198214) (lf 1008913530592428078) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339772698647) (lf 963864884029276204) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 6493992579054663139336) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 1153049058962374692) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 108863999754296) (lf 2617368583)) (node (lf 127005875364007) (lf 7895963147455695224848) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980123837) (lf 698136016963354636) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 9002758782482003574796) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81000834017453136398098436) (lf 774708755769425936) (lf 17181769832) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 10201186328) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768159698950) (lf 891802896575283236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 7674737325460087685134) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845489248239752) (lf 123158389325852) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751783081) (lf 8264916056523206393896) (lf 106114751783081) (lf 106114751783081)) (node (lf 130306155323533) (lf 140751448268880) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135041811574325428) (lf 9003056025554968707094) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 828746454143238280) (lf 900827140743299136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968418983) (lf 116559910174766) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653250196) (lf 7674638242969750470664) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3244301) (lf 8707691956389057855526) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 17181229094) (lf 77978150488493595035746308)) (node (lf 794641) (lf 112161125417036) (lf 794641) (lf 794641)) (node (lf 3825639449) (lf 9298113881832055013440) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844770111562) (lf 1153030365385375752) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 79791760605869319544422404) (lf 3318163) (lf 1153030369411907652) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 9297969740255699828752) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691389105) (lf 747682759824424974) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925283) (lf 114358605185036) (lf 1925283) (lf 1925283))) (node (node (lf 96216999387275) (lf 89620398440472) (lf 96216999387275) (lf 96216999387275)) (node (lf 1433647) (lf 11543085084) (lf 1433647) (lf 1433647)) (node (lf 12101532530700077023300) (lf 140748629434406) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1071986469458493610) (lf 7305649324896429572116) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516071190675) (lf 1008898686447255592) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579221) (lf 7527172394363048755240) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644900102929432590) (lf 140753998405750) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1007731) (lf 7305739405685070168100) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1089541) (lf 3506485) (lf 7674737344151785357360) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 16912769148) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 833265998702641304) (lf 123159530176596) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321693) (lf 9003074032256896827400) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187435657) (lf 3162479) (lf 8781587036667273412678) (lf 110511187435657)) (node (lf 97318121808009) (lf 116557896908816) (lf 97318121808009) (lf 97318121808009)) (node (lf 680003) (lf 828747553519894548) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 6493992582353198022670) (lf 15638241477) (lf 15638241477))) (node (node (lf 3288473615) (lf 954846689523949592) (lf 3288473615) (lf 3288473615)) (node (lf 96218744414351) (lf 918839882200645660) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249731208) (lf 1044936279022436408) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1648378493358686254) (lf 8707908119275567382548) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5838921751) (lf 963864889196724268) (lf 5838921751) (lf 5838921751)) (node (lf 134702591025317) (lf 98967589650476) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 78074452492296) (lf 123159329734856) (lf 123159329734856)) (node (lf 17248936127) (lf 9076689887159191650340) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 1153049059767681072) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 864770297587531792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 855787295240175770) (lf 738675560167014408) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 794719) (lf 6125057699778824273932) (lf 794719) (lf 794719))) (node (node (lf 13624500363) (lf 3473789) (lf 135253889826896) (lf 13624500363)) (node (lf 3154485291) (lf 92369177608216) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 936833944711200790) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 8707655914397899292686) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316511015049) (lf 100066497314844) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416605737) (lf 1135023662652096540) (lf 35737416605737) (lf 35737416605737)) (node (lf 100344237589254090412032012) (lf 1044943975603830854) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852433461) (lf 96767089967126) (lf 7852433461) (lf 7852433461))) (node (node (lf 13745439023113) (lf 13087653934) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407855654) (lf 117659287601196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879316) (lf 8707601867903835865096) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3326211) (lf 6789194543922755797030) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 8707800052675719594040) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 7379472327789397770256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1135012671898681516) (lf 747682759690207244) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 876645) (lf 96766418878476) (lf 876645) (lf 876645))) (node (node (lf 112709673787525) (lf 878297594512916496) (lf 17181868148) (lf 112709673787525)) (node (lf 90671650296583557193433100) (lf 774711497837576220) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575462789314) (lf 1071946881670430756) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282128667113555558440) (lf 114358739402766) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013707411) (lf 138549404860444) (lf 12013707411) (lf 12013707411)) (node (lf 97318390276241) (lf 7527055300772736909352) (lf 97318390276241) (lf 97318390276241)) (node (lf 8707854109071898132676) (lf 16375832692) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880279) (lf 7305658340891777351716) (lf 16577880279) (lf 16577880279))) (node (node (lf 101165338624136) (lf 107215269249088) (lf 101165338624136) (lf 101165338624136)) (node (lf 9076653869361651925158) (lf 105565196386356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12617996332616565440534) (lf 9002803816279254106120) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3244303) (lf 8707745999584586399782) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 9003074048749571244070) (lf 1335429)) (node (lf 6509797401) (lf 13690830915) (lf 6509797401) (lf 6509797401)) (node (lf 106115288719541) (lf 918844280381472840) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 9002947931467330224136) (lf 1810587) (lf 1810587))) (node (node (lf 92918464454791) (lf 3162467) (lf 9076734940747651481668) (lf 92918464454791)) (node (lf 57728186064937) (lf 7822284257551779889168) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197728441) (lf 891797947900542990) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069))) (node (node (lf 783705509597364358) (lf 878294296514854936) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 25841409253391) (lf 11677319196) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035271) (lf 936845489918836784) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900154029) (lf 1153011674492731412) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136316053) (lf 1134999476013858856) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864341) (lf 112161460944936) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523155985) (lf 6493884492663606050824) (lf 44535523155985) (lf 44535523155985)) (node (lf 14020088513050675216444) (lf 8781478931584518651940) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630585349) (lf 3473719) (lf 8707800048277673082928) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 6346364587667236257808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 417835) (lf 138553498501216) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 6051171644292049518604) (lf 8389369933) (lf 8389369933))) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 127556637229126) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 138548129792016) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728707) (lf 10403086356) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 90169483231246) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175837705) (lf 1008895936929988632) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959783715651750) (lf 12885426204) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 140749837656120) (lf 13758980235) (lf 13758980235)) (node (lf 1990771) (lf 6125057705276382412822) (lf 1990771) (lf 1990771))) (node (node (lf 118207768879239) (lf 13087637548) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702322458773) (lf 7527172396562072010796) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008921229187940496) (lf 9076437670186895654920) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140753462083774) (lf 129753378816036) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 1153056756349190192) (lf 13221798021)) (node (lf 88859811120685952419553314) (lf 1008885487810871312) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4094074925) (lf 882790748243132424) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 7305649320498383061004) (lf 15101321431) (lf 15101321431))) (node (node (lf 42333143932939) (lf 684626310546522128) (lf 9003074071839315427408) (lf 42333143932939)) (node (lf 11745452171) (lf 783709903281045528) (lf 11745452171) (lf 11745452171)) (node (lf 8412634141899923931268) (lf 1098963531296833558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 7674674275065304383502) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697043081) (lf 112155286855708) (lf 114908697043081) (lf 114908697043081)) (node (lf 91880723694654925561987088) (lf 6420241649148895789096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100344827939109294114897932) (lf 1107994370387132486) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104664461493) (lf 107762206408726) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677893641) (lf 954862087988478004) (lf 1677893641) (lf 1677893641)) (node (lf 101717107957927) (lf 864786791201767470) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 6789149491433807593480) (lf 134705007206597) (lf 134705007206597)) (node (lf 3514795) (lf 8560081975002093977638) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 1153035866164822072) (lf 10134610055)) (node (lf 31338833174565) (lf 94567664025616) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228309039) (lf 891797947766325260) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 1153018271025725452) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918813498284261508) (lf 918813493921341456) (lf 1153052362329145452) (lf 918813498284261508)) (node (lf 97318390292645) (lf 900812289282998300) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 792724804284579878) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 9076734911060837531662) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7748434236364146507923) (lf 878297596123529256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 797232803100295312) (lf 6715425583125804515368) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8707854107422429315212) (lf 1099005862830047336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577650871) (lf 9002758795676143108132) (lf 16577650871) (lf 16577650871))) (node (node (lf 6241361941) (lf 963875879145463872) (lf 6241361941) (lf 6241361941)) (node (lf 9076653868811560468630) (lf 12080234548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 8560117987306438590472) (lf 118211661586583) (lf 118211661586583)) (node (lf 3473693) (lf 8707755006783841157158) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 8560118009296671146032) (lf 1335431)) (node (lf 303139) (lf 639043) (lf 303139) (lf 303139)) (node (lf 106115288719513) (lf 138551887888456) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728715) (lf 129751499767816) (lf 1728715) (lf 1728715))) (node (node (lf 110512261111943) (lf 3228009) (lf 130855037943876) (lf 110512261111943)) (node (lf 92919941079177) (lf 7527172381168909221904) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231151800) (lf 1062934733740933134) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 1153049057351761932) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 810737553325326360) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 954862082686615580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455598217) (lf 1071953478740197424) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127393965) (lf 1153018271562596372) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087250813074) (lf 819749701120606252) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93091568025198314593337364) (lf 8265105207707556298792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396576851988690042896) (lf 8559919828922833928200) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153060609204256988) (lf 107763145932836) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 1153035865627951152) (lf 2483200005)) (node (lf 99517145063557) (lf 7379382255796850196496) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548459) (lf 96767426125872) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 78074720927756) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379454317793767399556) (lf 3449251) (lf 135253218738246) (lf 7379454317793767399556)) (node (lf 128105521160329) (lf 864774695634042904) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926090784102505085681668) (lf 1098963531162615828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041038983332) (lf 6494001589552452780046) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44533509398541) (lf 1134990677303123992) (lf 44533509398541) (lf 44533509398541)) (node (lf 8781505959233624260750) (lf 13422362652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388921925) (lf 1044942876092203076) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577880243) (lf 90170020102166) (lf 16577880243) (lf 16577880243))) (node (node (lf 819738705199775878) (lf 918829992434565166) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9002839869819446395028) (lf 7822338316140471222316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 82472499068936) (lf 14295916691) (lf 14295916691)) (node (lf 17248821441) (lf 17181212708) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 8707746009480191049784) (lf 1543577607)) (node (lf 100617059377319) (lf 6420223621556246741008) (lf 100617059377319) (lf 100617059377319)) (node (lf 8389107757) (lf 1044920334828765192) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490641) (lf 9002749775282748817420) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 42334217805837) (lf 89619861569552) (lf 129757942218856) (lf 42334217805837)) (node (lf 1417261) (lf 105563317338136) (lf 1417261) (lf 1417261)) (node (lf 47834058006599) (lf 747687706351681572) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577847527) (lf 107761669537806) (lf 16577847527) (lf 16577847527))) (node (node (lf 936828446616682632) (lf 116553870237724) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11215908654132547092496) (lf 7527046293573482151976) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130305886871693) (lf 1062963871671484496) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135041812513980596) (lf 127553416003606) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84122774184073) (lf 12080144436) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505339063) (lf 954858784151945262) (lf 135802505339063) (lf 135802505339063)) (node (lf 990909030104334484) (lf 8707610875103090622472) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3293449) (lf 7231952430489609371686) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 135252279214136) (lf 13355901063)) (node (lf 26940786663433) (lf 7822203192758487072784) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575599) (lf 1062934733606715404) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 107761535320076) (lf 1876163) (lf 1876163))) (node (node (lf 918828891648401540) (lf 79170072240144) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739076749) (lf 1008898681950502940) (lf 130303739076749) (lf 130303739076749)) (node (lf 40136939708425) (lf 936839992360697894) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108407095464) (lf 130851414065166) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 46731190509587) (lf 864783498371137576) (lf 46731190509587) (lf 46731190509587)) (node (lf 3691421747) (lf 9297969753449839362088) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806735) (lf 1099008061853302892) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986913337) (lf 96768029491236) (lf 7986913337) (lf 7986913337))) (node (node (lf 237593) (lf 12886237248) (lf 237593) (lf 237593)) (node (lf 3825655861) (lf 112162400469046) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951430) (lf 107761266884616) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3440927) (lf 8781587019075087368230) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 129753513033766) (lf 155653)) (node (lf 532505) (lf 918844288233209928) (lf 532505) (lf 532505)) (node (lf 4362543157) (lf 112163071557696) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 108860778528776) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 79790579942186610048679940) (lf 3440987) (lf 108864805060676) (lf 79790579942186610048679940)) (node (lf 31339370061861) (lf 7527082309176361648144) (lf 31339370061861) (lf 31339370061861)) (node (lf 1581121) (lf 698139315632504846) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 8707754992490189996044) (lf 1892515) (lf 1892515))) (node (node (lf 3154239499) (lf 13087408144) (lf 3154239499) (lf 3154239499)) (node (lf 8707709976289488486540) (lf 900814488306286620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120437257) (lf 1098969578946330662) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 6125057704176870785044) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371656237074) (lf 107213658636328) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8929043885775664726162) (lf 7896071247040891846696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929465414) (lf 140753461534830) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 206716105719864) (lf 9076590807967389319204) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 1335443) (lf 3326257) (lf 8707746005082144538672) (lf 1335443)) (node (lf 1466531) (lf 15033172035) (lf 1466531) (lf 1466531)) (node (lf 106115288604825) (lf 14227767374) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321749) (lf 8707908112678497615880) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187370117) (lf 3244397) (lf 1153055658179723332) (lf 110511187370117)) (node (lf 101716168335497) (lf 112159850332176) (lf 101716168335497) (lf 101716168335497)) (node (lf 565315) (lf 738675560972320788) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 7674521152677973508110) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140973577) (lf 918841536568459288) (lf 1140973577) (lf 1140973577)) (node (lf 97318524477583) (lf 954863182198259740) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560226109437932765320) (lf 891813891691561016) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135037413527748780) (lf 108861583835156) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5838675991) (lf 918841537910636588) (lf 5838675991) (lf 5838675991)) (node (lf 134702322573461) (lf 783720898397323308) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 6493893499862860808200) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249001711) (lf 8560181053094384680996) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 17181311024) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 774698303697944592) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1466539) (lf 698136016694919176) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 6051198665889813790732) (lf 1826911) (lf 1826911))) (node (node (lf 13624254603) (lf 3391869) (lf 129756331606096) (lf 13624254603)) (node (lf 8560118009301034123400) (lf 6641584554839210524696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 112713432342661) (lf 828747553654112278) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 7674638246268285353998) (lf 7047274535) (lf 7047274535))) (node (node (lf 79724190736521) (lf 95668450738204) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416622121) (lf 639004) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162573) (lf 140750642962500) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389566549) (lf 1153011674626949142) (lf 8389566549) (lf 8389566549))) (node (node (lf 963870385950048390) (lf 11677319203) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 65424767508519) (lf 11543363628) (lf 65424767508519) (lf 65424767508519)) (node (lf 46734814781461) (lf 6789140484234552836104) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195139) (lf 9003074047650059616292) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 8707755016679445807160) (lf 4764852231)) (node (lf 6715398561535624495238) (lf 92368640737296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12685058221) (lf 698139315498287116) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668560) (lf 1153012773467504652) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 95117487743115) (lf 774698305241579536) (lf 134156257230956) (lf 95117487743115)) (node (lf 59926672416805) (lf 116558433779736) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023060679) (lf 11007123492) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 108861181181966) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 1335324) (lf 1204243) (lf 1204243)) (node (lf 97318524493969) (lf 94569274638376) (lf 97318524493969) (lf 97318524493969)) (node (lf 130306960629957) (lf 15570526312) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023543) (lf 6494001601647080685604) (lf 2023543) (lf 2023543))) (node (node (lf 84122707067016) (lf 918839882200670272) (lf 84122707067016) (lf 84122707067016)) (node (lf 135801968418967) (lf 123156980039726) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 96766150443016) (lf 1761367) (lf 1761367)) (node (lf 3260685) (lf 1153022670817132582) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 8707908129171172032550) (lf 1106053)) (node (lf 794689) (lf 954875276826345539) (lf 794689) (lf 794689)) (node (lf 4362543145) (lf 117660629778496) (lf 4362543145) (lf 4362543145)) (node (lf 1827037) (lf 114358336749576) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605869320014209030) (lf 3408225) (lf 114362363281476) (lf 79791760605869320014209030)) (node (lf 57728185999397) (lf 7084369458605781860368) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197744825) (lf 792718756098211854) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990851) (lf 8707800028486463782924) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387271) (lf 83567380234264) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189316623) (lf 95662746484764) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 828759098861748272) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 90169885884436) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 1008913530189774888) (lf 117108257235091) (lf 117108257235091)) (node (lf 29140480991253) (lf 900812289685913640) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 5239505895649074839560) (lf 1712209) (lf 1712209)) (node (lf 1007723) (lf 101166076067876) (lf 1007723) (lf 1007723)))) (node (node (node (lf 872488965) (lf 3359031) (lf 108863462883376) (lf 872488965)) (node (lf 88255274414894044227608610) (lf 16912449603) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 864792845495894168) (lf 138552693194836) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6241820749) (lf 1153051256106614792) (lf 6241820749) (lf 6241820749))) (node (node (lf 110512261177481) (lf 3244399) (lf 9002947965552190685254) (lf 110512261177481)) (node (lf 128104984289445) (lf 9298113855443775946768) (lf 128104984289445) (lf 128104984289445)) (node (lf 1614019) (lf 882790749048438804) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 6789140487533087719438) (lf 15638241445) (lf 15638241445))) (node (node (lf 5435957263) (lf 963859940656201752) (lf 5435957263) (lf 5435957263)) (node (lf 131403384971431) (lf 105558351282204) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 1062950677531951160) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 9003056024455457079316) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834835) (lf 963877534184423468) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702591025301) (lf 7527091331768779194412) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912656949392) (lf 8559928836122088685576) (lf 114912656949392) (lf 114912656949392)) (node (lf 140753999085790) (lf 1153030367264423972) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 8781713125362212110384) (lf 13221601413)) (node (lf 1368103) (lf 900799095143366672) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 747682759421771784) (lf 1548349) (lf 1548349)) (node (lf 6376054863) (lf 6493992581253686394892) (lf 6376054863) (lf 6376054863))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 17181573200) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 7527046284777389129752) (lf 11745468587) (lf 11745468587)) (node (lf 125908377182341) (lf 10403102742) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986798663) (lf 9002803819577788989454) (lf 7986798663) (lf 7986798663))) (node (node (lf 114908697059465) (lf 105564055535644) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941055115281) (lf 14362001436) (lf 26941055115281) (lf 26941055115281)) (node (lf 100344827885064449117683724) (lf 1062958374113345606) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727329169461) (lf 7674674279463350894614) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1677910025) (lf 864790095440904244) (lf 1677910025) (lf 1677910025)) (node (lf 93696104730989123407855638) (lf 123156845821996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726246480931749908) (lf 9002749773083725561864) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3350935) (lf 7231916401692590342182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3490127) (lf 8781587028970692018232) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 7527046280379342618640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564735) (lf 792718755963994124) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 8560081960708442816524) (lf 827427) (lf 827427))) (node (node (lf 112711552868493) (lf 810737552788455440) (lf 17181884534) (lf 112711552868493)) (node (lf 90673421238059478307651620) (lf 783718697226534940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 963880284776317062) (lf 1098968479434702884) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608430249) (lf 8707800029585975410702) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161191059) (lf 774711505823563816) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 783718699374067752) (lf 106114751766673) (lf 106114751766673)) (node (lf 8117504253868195217548) (lf 16510050422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880247) (lf 91270471270436) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269907) (lf 954868685058244672) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925142) (lf 9298023803242437673012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672278) (lf 1153018270757289992) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277077) (lf 9002893904764476096550) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 7231952435987167510576) (lf 1597573)) (node (lf 4362313745) (lf 13691805772) (lf 4362313745) (lf 4362313745)) (node (lf 101717107974313) (lf 112163608428616) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827027) (lf 9076734907762302648328) (lf 1827027) (lf 1827027))) (node (node (lf 110510650499207) (lf 3342691) (lf 1153035866970128452) (lf 110510650499207)) (node (lf 57727649128457) (lf 8265006115321614434320) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197728433) (lf 936833944174329870) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315726437) (lf 134149814779916) (lf 7315726437) (lf 7315726437))) (node (node (lf 95667176464522) (lf 774708756306296856) (lf 95667176464522) (lf 95667176464522)) (node (lf 34637770711055) (lf 819754091852234780) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614601) (lf 11812429872) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590605) (lf 9002758786880050085908) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283269) (lf 783720904101576748) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987297813) (lf 11274928168) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412361) (lf 6789032397843495747592) (lf 53331750412361) (lf 53331750412361)) (node (lf 14020088513050138345532) (lf 9002839860469435924516) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 8781587024572645507120) (lf 1409392645)) (node (lf 99517413531813) (lf 6420151563962208682000) (lf 99517413531813) (lf 99517413531813)) (node (lf 11585104751533025017898) (lf 85221681618958) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6241755165) (lf 6493893502061884063756) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379454313395251101828) (lf 3277175) (lf 129755660517446) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 756688302966538264) (lf 101716705222793) (lf 101716705222793)) (node (lf 1613893) (lf 1044920335634071572) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 8560027918612425900046) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361882121) (lf 10939990040) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781442908838841073806) (lf 918844280247222300) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772246155) (lf 891820488761327684) (lf 15772246155) (lf 15772246155)) (node (lf 7986913395) (lf 6493992586751244533782) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782161559) (lf 1135001675037114412) (lf 118209782161559) (lf 118209782161559)) (node (lf 6936804533563976614036) (lf 7822320301741961707564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 1152999579059339272) (lf 1728595) (lf 1728595)) (node (lf 135255903944894) (lf 130852890460196) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 7305793459875714990136) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 9663905808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094074909) (lf 891797947497889800) (lf 4094074909) (lf 4094074909)) (node (lf 1843423) (lf 90169349013516) (lf 1843423) (lf 1843423))) (node (node (lf 24740957921293) (lf 734170311808974864) (lf 1153051260938453072) (lf 24740957921293)) (node (lf 15772016811) (lf 95667712540696) (lf 15772016811) (lf 15772016811)) (node (lf 8412670170696942895236) (lf 1107970730551590934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 101164599672846) (lf 16577798375) (lf 16577798375))) (node (node (lf 114910844559501) (lf 112163272884252) (lf 114910844559501) (lf 114910844559501)) (node (lf 11215841098488869093392) (lf 6641602578033813061672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912724082885) (lf 140750777180230) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104664330421) (lf 108861718052886) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3825410069) (lf 963869287243235380) (lf 3825410069) (lf 3825410069)) (node (lf 101717107957911) (lf 105564793733166) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 7674593206973476683784) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 8707655927592038826022) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 127555697705016) (lf 11208351879)) (node (lf 22542605918217) (lf 7379481334988652527632) (lf 22542605918217) (lf 22542605918217)) (node (lf 516151) (lf 936833944040112140) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 7674674273965792755724) (lf 1892581) (lf 1892581))) (node (node (lf 7527046280383705464964) (lf 918813493921603600) (lf 1153055660864077932) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 918826688060915740) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 828753601303609382) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 1153035863346249742) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1220629) (lf 810740302842593320) (lf 1220629) (lf 1220629)) (node (lf 864788446912512144) (lf 7084360464600666636328) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8707854109071898083468) (lf 1108013062084804712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 135805189939383) (lf 1153012775078117412) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020038557708) (lf 963877535526600768) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1515577) (lf 123157382692916) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 8707691939896383438856) (lf 135804116164759) (lf 135804116164759)) (node (lf 3490077) (lf 1153030367398641702) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 8707691961886615994416) (lf 1597575)) (node (lf 319523) (lf 1597518) (lf 319523) (lf 319523)) (node (lf 101717107875993) (lf 13690847308) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728667) (lf 130851011411976) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432581) (lf 3309929) (lf 134153572876356) (lf 84122371432581)) (node (lf 128104447402149) (lf 900799095546380304) (lf 128104447402149) (lf 128104447402149)) (node (lf 1153027620231151792) (lf 1071941932995690510) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693637) (lf 9003074034455920082956) (lf 7315693637) (lf 7315693637))) (node (node (lf 9346855575561) (lf 819744752580083736) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957943850287122169870) (lf 963869282075574300) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595131529) (lf 1098975076504469552) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598604) (lf 101165002326036) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 954862087049461892) (lf 900814494413422636) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93091568025198314593222676) (lf 117659019165736) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396644407632502292496) (lf 8707493781512778776584) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153060609204256956) (lf 8560172045895129923620) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 127555160834096) (lf 4630683653)) (node (lf 125906229469349) (lf 684626313432203280) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548443) (lf 107762542403652) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 8559928838321111941132) (lf 16980386013) (lf 16980386013))) (node (node (lf 1138699) (lf 3539321) (lf 17181491270) (lf 1138699)) (node (lf 6789194545579406164104) (lf 1008889885857382424) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681079912863791333380) (lf 140747891441684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 7231871352502177021966) (lf 1892455) (lf 1892455))) (node (node (lf 3288473609) (lf 92369915805724) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 954875276826345500) (lf 1450033) (lf 1450033)) (node (lf 59928551710789) (lf 1062957274601717828) (lf 59928551710789) (lf 59928551710789)) (node (lf 16309182643) (lf 8560027923010472411158) (lf 16309182643) (lf 16309182643))) (node (node (lf 963853893275631750) (lf 918841538044854318) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 7896125292435443646508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 9002686722688942260232) (lf 16309215443) (lf 16309215443)) (node (lf 141304224555201) (lf 8707908128071660404772) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 9002893914660080746552) (lf 2617319431)) (node (lf 96218610196615) (lf 7379454313390888255504) (lf 96218610196615) (lf 96218610196615)) (node (lf 8389107741) (lf 1062934733338279944) (lf 8389107741) (lf 8389107741)) (node (lf 141302345474257) (lf 1153011673955860492) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 80999653353768227677749252) (lf 107212047613968) (lf 130857453863016) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 900803493592891416) (lf 26941055131685) (lf 26941055131685)) (node (lf 56630151028807) (lf 792723704772952100) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911047) (lf 8707745986390446866446) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638247921714299016) (lf 116561319460892) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318524526761) (lf 774711500119310376) (lf 97318524526761) (lf 97318524526761)) (node (lf 130306155323589) (lf 1071971070926241872) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135041812513849524) (lf 129752439291926) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 101715094462613) (lf 1135006073083625524) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 963865983540903982) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 9002758780282980319240) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3326217) (lf 7674674288259443916838) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 17181376568) (lf 13356032135)) (node (lf 57727649128487) (lf 7895990169053459496976) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581247) (lf 1071941932861472780) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 8560172032700990390284) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 107212048023568) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 11274616860) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729796874311) (lf 11141341222) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 1153049057485979662) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 878307491728326696) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 8264961092519480180776) (lf 12282405043) (lf 12282405043)) (node (lf 61028197556295) (lf 1108015261108060268) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986815033) (lf 8560081973902582349860) (lf 7986815033) (lf 7986815033))) (node (node (lf 237585) (lf 12885450816) (lf 237585) (lf 237585)) (node (lf 35737953558553) (lf 123157516910646) (lf 35737953558553) (lf 35737953558553)) (node (lf 999917328870719638) (lf 8707745983091911983112) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178789) (lf 9002947947960004640806) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 130853024677926) (lf 90119)) (node (lf 794649) (lf 13422362691) (lf 794649) (lf 794649)) (node (lf 31339638497305) (lf 12885540928) (lf 31339638497305) (lf 31339638497305)) (node (lf 761931) (lf 8707754990291166740488) (lf 761931) (lf 761931))) (node (node (lf 79791760533807327459983364) (lf 3473755) (lf 8707755023276515573828) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 7822230214356251344912) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362543153) (lf 698140415144149006) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 9002902897670079692812) (lf 1990891) (lf 1990891))) (node (node (lf 5301985295) (lf 1134996725959720976) (lf 5301985295) (lf 5301985295)) (node (lf 8707709974640019669132) (lf 918828887084204060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 1107976778201088038) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 6493992585651732906004) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840614172431630340) (lf 954855490918711336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 105564391079976) (lf 1482805) (lf 1482805)) (node (lf 100948774286038799349235726) (lf 1108019659154571380) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 206715971502136) (lf 1153018272636338212) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 1597587) (lf 3375413) (lf 9002893910262034235440) (lf 1597587)) (node (lf 1351717) (lf 15033983072) (lf 1351717) (lf 1351717)) (node (lf 864792845495992488) (lf 15033172046) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510321741) (lf 9003056017858387312648) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261111941) (lf 3309933) (lf 114362497499206) (lf 110512261111941)) (node (lf 128105521160359) (lf 9664315408) (lf 128105521160359) (lf 128105521160359)) (node (lf 581699) (lf 747682760227078164) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 82472901722126) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175854089) (lf 83568118751256) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403519221927) (lf 963870381587218460) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044945627757707400) (lf 936849887965347896) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 127553281785876) (lf 1957999) (lf 1957999))) (node (node (lf 3691175955) (lf 94568939372588) (lf 3691175955) (lf 3691175955)) (node (lf 103916265447573) (lf 95669054717996) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556881) (lf 6789041405042750504968) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249001663) (lf 8707755005684329529380) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 8707908134668730171440) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 783705503086903312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1466523) (lf 698139315229851656) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 9002677717688710758412) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476787339) (lf 3416479) (lf 130855843250256) (lf 11476787339)) (node (lf 8560118009301034107016) (lf 7379454317788934766616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 117111478853765) (lf 882790749182656534) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986864231) (lf 96766553096206) (lf 7986864231) (lf 7986864231))) (node (node (lf 97316511015053) (lf 107214061027356) (lf 97316511015053) (lf 97316511015053)) (node (lf 26941189333009) (lf 963886874261880860) (lf 26941189333009) (lf 26941189333009)) (node (lf 59928551661581) (lf 936857584546742342) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389566517) (lf 91269531746326) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 11678277678) (lf 1253401) (lf 1253401)) (node (lf 65424633159703) (lf 116559775957036) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 90169080578056) (lf 64327135043605) (lf 64327135043605)) (node (lf 3219847) (lf 1153052357497307172) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3359055) (lf 1153030368606601272) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 6420241635954756255760) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16980091061) (lf 698140415009931276) (lf 16980091061) (lf 16980091061)) (node (lf 140752589652176) (lf 6789194529629104635916) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 112709673787531) (lf 878296495001272336) (lf 135255768875116) (lf 112709673787531)) (node (lf 59926672416781) (lf 123155503644696) (lf 59926672416781) (lf 59926672416781)) (node (lf 118210990497927) (lf 1044925283906158628) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 8707754993589701623822) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 548892) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783057) (lf 6641611585233067819048) (lf 106114751783057) (lf 106114751783057)) (node (lf 121509793800333) (lf 15838961772) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986667575) (lf 6789149506826970382372) (lf 7986667575) (lf 7986667575))) (node (node (lf 101165338640532) (lf 918841539252813888) (lf 101165338640532) (lf 101165338640532)) (node (lf 135801968320663) (lf 138550143057966) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 8560081958509419560968) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 7674728331454972461094) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 9003056034351061729318) (lf 1138821)) (node (lf 1946361873) (lf 13690830883) (lf 1946361873) (lf 1946361873)) (node (lf 4362543129) (lf 123158187999296) (lf 4362543129) (lf 4362543129)) (node (lf 1810643) (lf 8707800026287440527368) (lf 1810643) (lf 1810643))) (node (node (lf 79791760605869320014209028) (lf 3490145) (lf 8707800059272789360708) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 7527091316375616405520) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744817) (lf 828747553117241358) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990819) (lf 8781587004781436207116) (lf 1990819) (lf 1990819))) (node (node (lf 783705509597364358) (lf 107212584484888) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 61026184060967) (lf 954858784151683100) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 882802294390292528) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 8560027921910960783380) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516071190661) (lf 11275624488) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638464533) (lf 7896107275837910876200) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 6051162634893771505672) (lf 44535523156041) (lf 44535523156041)) (node (lf 2072701) (lf 8560118002699601379364) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3408183) (lf 8707755012281399296048) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 684626310076760080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 864792845361676440) (lf 123159664394326) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389369941) (lf 1153052355618258952) (lf 8389369941) (lf 8389369941))) (node (node (lf 110512261243017) (lf 3285391) (lf 9076734941847163109446) (lf 110512261243017)) (node (lf 101716168319113) (lf 117657408552976) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630403) (lf 891797948303196180) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 7231862345302922264590) (lf 16443613413) (lf 16443613413))) (node (node (lf 44533509398543) (lf 963853888912908312) (lf 44533509398543) (lf 44533509398543)) (node (lf 131403384938639) (lf 954868679756480540) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302231115) (lf 1071957876786708536) (lf 5302231115) (lf 5302231115)) (node (lf 16040911023) (lf 1153049057888632852) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 1008900885470511148) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996881045) (lf 100067101294636) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734800) (lf 8707502788712033533960) (lf 123159329734800) (lf 123159329734800)) (node (lf 140753999085758) (lf 114360215797796) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 9003074054247129382960) (lf 11074183301)) (node (lf 30239724216359) (lf 79170071920656) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575925) (lf 792718755695558664) (lf 4362575925) (lf 4362575925)) (node (lf 778327) (lf 6789140486433576091660) (lf 778327) (lf 778327))) (node (node (lf 1155085) (lf 3539325) (lf 8707908152260916215888) (lf 1155085)) (node (lf 11611234443) (lf 8264916047727113371672) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172896167502018) (lf 1044920335768289302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 1153018271159943182) (lf 7986798631) (lf 7986798631))) (node (node (lf 114910844559503) (lf 105557613084700) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737416605713) (lf 15033171996) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827939109294114947084) (lf 1071965573368102982) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104664576181) (lf 101165136543766) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825410071) (lf 900818892459933748) (lf 3825410071) (lf 3825410071)) (node (lf 93696104703966975552176150) (lf 138550008840236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470319301) (lf 1153011673687425032) (lf 134704470319301) (lf 134704470319301)) (node (lf 3449251) (lf 7674638259462424887334) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 3178833) (lf 9002947957855609290808) (lf 11208302727)) (node (lf 1384489) (lf 774698305979777040) (lf 1384489) (lf 1384489)) (node (lf 4362592303) (lf 828747552983023628) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 8707655913298387664908) (lf 843843) (lf 843843))) (node (node (lf 112711552835717) (lf 864770297789153296) (lf 9076897090125446414440) (lf 112711552835717)) (node (lf 90673421238059478307651596) (lf 810740295393411100) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035937878814244998) (lf 1107975678689460260) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108474212521) (lf 8781587005880947834894) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013723795) (lf 878296496611885096) (lf 12013723795) (lf 12013723795)) (node (lf 106114751733905) (lf 7822203205952626606120) (lf 106114751733905) (lf 106114751733905)) (node (lf 8707800064226900869260) (lf 1062977065811017832) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577781975) (lf 8560036937906308562980) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269899) (lf 954868679756505152) (lf 1269899) (lf 1269899)) (node (lf 9076626847213796245654) (lf 7527172400960118521908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248573974) (lf 7674674271766769500168) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3375389) (lf 7674737338654227218470) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 7674674293757002055728) (lf 1138823)) (node (lf 6509797393) (lf 117653516173379) (lf 6509797393) (lf 6509797393)) (node (lf 101717107974297) (lf 13422411848) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 1153035862943596552) (lf 1827019) (lf 1827019))) (node (node (lf 92919001325703) (lf 3178857) (lf 127556503011396) (lf 92919001325703)) (node (lf 57728185999369) (lf 105562780467216) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197695665) (lf 10403037198) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852597349) (lf 17181016076) (lf 7852597349) (lf 7852597349))) (node (node (lf 95667176464518) (lf 878296495538143256) (lf 95667176464518) (lf 95667176464518)) (node (lf 61026049777679) (lf 918833285130780700) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 1044931880975925296) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590573) (lf 7231916391796985692180) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 810731505810817156) (lf 878297596391964716) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93089501971846011145191444) (lf 8265096200508301541416) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535388905489) (lf 7674476113383164837896) (lf 44535388905489) (lf 44535388905489)) (node (lf 114852565098911132447113276) (lf 1153022670682914852) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 9002947953457562779696) (lf 2483134469)) (node (lf 95119098552453) (lf 6715299469142098378768) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564861) (lf 90170356359204) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 6789041407241773760524) (lf 8389369885) (lf 8389369885))) (node (node (lf 7379454317793297612932) (lf 3408249) (lf 130855172161606) (lf 7379454317793297612932)) (node (lf 128105521225897) (lf 774702701744455704) (lf 128105521225897) (lf 128105521225897)) (node (lf 46734412161093) (lf 1062934734143586324) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 8781388847497343172622) (lf 16443547813) (lf 16443547813))) (node (node (lf 3288473613) (lf 10201096216) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 109956397858844) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1053954476615417994) (lf 936856485035114564) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577896691) (lf 6789140491931134230550) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 900815593925050414) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 109962706092076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 81372987424776) (lf 5839167571) (lf 5839167571)) (node (lf 17249050849) (lf 134151425392676) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1105927) (lf 3211591) (lf 7674728341350577111096) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 1134986279256293392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8389107765) (lf 936833943771676680) (lf 8389107765) (lf 8389107765)) (node (lf 1827031) (lf 8560027917512914272268) (lf 1827031) (lf 1827031))) (node (node (lf 42333143965709) (lf 684626312694005776) (lf 1153052360450097232) (lf 42333143965709)) (node (lf 15771984011) (lf 864774696573861912) (lf 15771984011) (lf 15771984011)) (node (lf 8412670172895966150788) (lf 140747891458070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 8560117990604973473806) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844559497) (lf 5235040284) (lf 114910844559497) (lf 114910844559497)) (node (lf 11215908654132681342992) (lf 7084324435803647606824) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724082829) (lf 13959913552) (lf 114912724082829) (lf 114912724082829)) (node (lf 134705544077493) (lf 114359276273686) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31337759285257) (lf 1008905283517022260) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669491) (lf 109962840309806) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 91268592222216) (lf 134704470204565) (lf 134704470204565)) (node (lf 3211529) (lf 9002803832771928522790) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3539285) (lf 129754720993336) (lf 13355835527)) (node (lf 57727112241189) (lf 7527055287578597376016) (lf 57727112241189) (lf 57727112241189)) (node (lf 516143) (lf 10403020812) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 101164465455116) (lf 1925349) (lf 1925349))) (node (node (lf 918828891648401546) (lf 918841536031588368) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304007577765) (lf 954855485616750620) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453701) (lf 882796796832153638) (lf 44535120453701) (lf 44535120453701)) (node (lf 1049465172316979368) (lf 127552879132686) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 15944596496403) (lf 819747494782369827) (lf 15944596496403) (lf 15944596496403)) (node (lf 864788446778294416) (lf 7822230227550390878248) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 61028331806791) (lf 140753058881640) (lf 61028331806791) (lf 61028331806791)) (node (lf 1112522164304265398) (lf 6789194542823244169252) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 188431) (lf 1008911880586788928) (lf 188431) (lf 188431)) (node (lf 35737953558581) (lf 138550545711156) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 1153022668803866632) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522845) (lf 114360350015526) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 1153022671488221232) (lf 1204363)) (node (lf 1351843) (lf 14227767363) (lf 1351843) (lf 1351843)) (node (lf 106115288703145) (lf 116561923440716) (lf 106115288703145) (lf 106115288703145)) (node (lf 1663131) (lf 134149546344456) (lf 1663131) (lf 1663131))) (node (node (lf 92918464454789) (lf 3342697) (lf 135253084520516) (lf 92918464454789)) (node (lf 101716705222823) (lf 7896107262643771342864) (lf 101716705222823) (lf 101716705222823)) (node (lf 1153027620231119024) (lf 1098963530759962638) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693605) (lf 1153051256375050252) (lf 7315693605) (lf 7315693605))) (node (node (lf 1140973581) (lf 864780748853870616) (lf 1140973581) (lf 1140973581)) (node (lf 97318524510375) (lf 1008905279020367900) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035209) (lf 1107982275759226928) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413930598572) (lf 8707691946493453205524) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 954862087250813060) (lf 900827139401121836) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973740197) (lf 123156577386536) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396644407632502259728) (lf 9002641686692668473352) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153060609204125884) (lf 8707745998485074772004) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 129754184122416) (lf 4630814725)) (node (lf 99517413499013) (lf 8264825971336519286800) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564851) (lf 129752774959212) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 8707502790911056789516) (lf 14832804045) (lf 14832804045))) (node (node (lf 1006739467) (lf 3187075) (lf 9003074066341757288518) (lf 1006739467)) (node (lf 8560118009301034123428) (lf 10200776728) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115941660810297348) (lf 738675561106538518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 7674593210272011567118) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435957257) (lf 107213658325020) (lf 5435957257) (lf 5435957257)) (node (lf 26941189365801) (lf 1008918473160097820) (lf 26941189365801) (lf 26941189365801)) (node (lf 42336231399437) (lf 1071964473856475204) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108019665060905138) (lf 8707601875600417259542) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 963870386017198226) (lf 95668451000366) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9002857885867424645268) (lf 112161729380396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 1153003977105915912) (lf 14430134419) (lf 14430134419)) (node (lf 141304157438144) (lf 8781695104366632828964) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 1153029269094957112) (lf 4764803079)) (node (lf 127004935774343) (lf 7527028265980833103888) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953559221) (lf 1071941932593037320) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095056) (lf 6494001588452941152268) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 81000833945388945089052676) (lf 756694357259911184) (lf 134155988795496) (lf 81000833945388945089052676)) (node (lf 59926672416811) (lf 109961363914776) (lf 59926672416811) (lf 59926672416811)) (node (lf 98531217785703672605851654) (lf 828752501791981604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 9002893891570336563214) (lf 16040911015) (lf 16040911015))) (node (node (lf 936845489248256140) (lf 117660831105052) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751783085) (lf 7822194198753371848744) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 1098992668690514000) (lf 114912724033677) (lf 114912724033677)) (node (lf 1103514964915290292) (lf 135249997512726) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715094462601) (lf 864791194952532022) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669479) (lf 11677581358) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 1153012773199069192) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178765) (lf 101166210285606) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 8707908139066776682552) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 95667175669776) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819292335) (lf 1098963530625744908) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 9002893890470824935436) (lf 1925351) (lf 1925351))) (node (node (lf 25839664226315) (lf 1008895936393117712) (lf 25839664226315) (lf 25839664226315)) (node (lf 6936768500368374268044) (lf 1134999473395925020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453641) (lf 1044926383417786406) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 1153051256509267982) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 900812295390167080) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 7379562412976084877352) (lf 12148170899) (lf 12148170899)) (node (lf 43435743043599) (lf 140753327317100) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852597305) (lf 8707655926492527198244) (lf 7852597305) (lf 7852597305))) (node (node (lf 532509) (lf 13087801408) (lf 532509) (lf 532509)) (node (lf 4362543159) (lf 138550679928886) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553951382) (lf 9002893888271801679880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195173) (lf 9076734924254977064998) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p34737 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d2934d1d1112d499e1878254a4cb1c7c301c6870eb1180630086150c0545b603e916ca4c716e42ff52618e6e1ad43485109895a4422929c3c724a5497e36685e709c1497604583f191161f6a1f7c3ef087e0fc292dc6a90ded00ee10d803aa4a70874929525990161fae45987eaa4af004400681baa4ab00340de52538d8a019c12b44eb895e13aa1dfc07709dd0eee1df84390775494631c924f8ca6197a43cc07d10f149362d1875ca497146435586f08387183424087b0837f070c00c81bea493087c02582428ec705a40cb475d8c72197a392c7630cf21d72391c7250cee1c8a923c8cb102b22c440a4c0b8e8e1d2c605431d85960c72922c6b90495490e2e88620a4830304078523f8e6e1d6a91ec7370d6a1d6a1edd22b24750f5e1ed83d7089548ee32a865ea47311fc1f452378d1e00a2919c169037939de9198e76a46b210c44f51418d624502919ce950efe3a42918d231218508be10d803705d208ba918d0c90efe41a2917c0c101e91286110826d8dc609b2107c4a1041e07f455f522d8f761992915c4ad0c7218ec26b522988c2489e23e849ca44b082c9124667887611041b4849c8ccb199c3068664908310d44248840906322ec4185225840607f455e5223818203ca910c1ef01e5487e0608110a35346a481e521d84460b3c0144a3f945e080451f521b8ef2357a90cc7a50e7d47be02f91eea42f43f42128196a42b0f1412b521388f61262908c30b0e61483e00d8690a41b1b4426f50e98dbe1cc226fc4a709bd41ee874877f20f5482e1de842ea4131dec83a5207887a112417f520584421b7c3485203843a07341e380852403095c8ffc1170fa9477e27f91dea3fb147437851fb82be02e2556c2a50dbe01bc1344a8b80d6057a543caad15161d145434aad8e8e1d2c55651f981121ffe3ff91f791821f5a410c8b3104147d6375825523e7045c44b51ed917e20728efd1df23da02228f8d1d110dd47be25384df0112215642a91ed917e1f528f5c019003e04428f4c2cd0661479e2e491e5919221d645d8874a3c72a5c8f0c1ff14a9477e253821d100e215412b876709c147268e484a0a3bb47648edc20b040229528eccb4f03fa2ac28ebc6d30de511be2378488a3ab300c8e9c6e9170d2b2e56586e915bd22e646487830f9f1f3c45c44bd894a12f28e8c8bf10a9473e309861f0ad9473610d822ea397226437551c9842a083c56d51c7826204fc09e8e68a38b07fc51c51c386621cc28e0c25d0e6146fe65a81d30392316c0368ccea37b46f462481c9188d46f60e981cd194546ee36986f0a373129434c8503097946de3f1880080770e3c34d803b04611d563aa879e81f705a40cc40f781ee003c07d51b58c7e130c2b651b38cae1dcc3d851b188b61c3c3ca460788fa19543dd87b10db6118c31e87a10e02067a2a9c655236115362a686070aa546c63dd91af88fa1eca8d6c87f0ff512861018abe833f1e7c3d087370d5e1a420cdc19b0022067a24fc21f008a1adc1d582af049102ee2508437093d02e605d800d01711f1e02884d08f8b002c3e387c489e701ec27951ab86be44ea279c4af0bf21b8427951a9a0321df482151a789061ed28d2c6ab099d468e356829d0de9468611083dd054e09aa8cfc69b045d4676110829f07ba09aa2e9c5cf0ba618828cdc6a90de546661be83eaa32f41a4861877d21954656286917aa32712b410f8053005146462dc8620a31f143c402518d8d62159426b518b859a0bfa455c8bf1155462664e8620a30f460c44c51858d72014c2694851911621428c1c8c10ffd460639b8776a2ff144c402c6d722f51f363e68804819b07bc066432386460c7c225517d81920442276c4af09d945ee25784eea2f31b748bbc6e5066545b6257916ca2eb45146465173803e07128b8c26d0dbe45be37187b4a2db1b94277516b8dc609aa8b4c22104d9459e0b781baa2cb05a40dd51638b46197a8b0c18d032200a28afc63f0bb54576370915b895e13ca8acc4af0dca13ca8abc2210dca09b28aac63b0b4615b28a9c84f0fc722cc3f1486791a2219a3f6c8af0fd9229645988a4a2a31cdc3ac514f9182213243cc6e504d5002600480010d3a1c4425e88a51166213a435c8d110f11f463e8886a90ff1f3c43e483590fe224441a514d90a2222c401514b88c244c28a4c82911761fc28a3c84d118222628a2c1ef0221450e3a384570f254506380871ea2730d8c89c513f905222ec464513d859a0cca37dc6d50de11be637c86750df544ee2308498a24f11548935139884a126289bc42121f544d61f98445067544ce1118225089544c61668304a25f201c45f884aa2231e24888512d83ca0e840f4512b80d602d40078110a25301cc08851278f1218dc3a38792a24b211c24451238e4e1ed2890c23508ca0bfa88fc7450b95447625884b30c41446e2db85caa2330df488bc2cd08ca112a3c8c789080a1d1c2448791108f2314423511586f60f32889c41d03d1444631b8792a21f064c0f5510d8da6442e35486f0a2131ad426a48938ffa045e45f8806822b045400b81168f871f0c4498672a20f107404b9105836207a240cc8b11031205e4688816a20705a401451018b721772462c8c7118943fe03581108ff323443fc50fd883e43ee22f84988feb119418047d38fa61fd287cc0af03d543de38584490c41) (ReplayFast.packedGroup 6 0x2a4992520987fa0aa49884adda63a1b4418692ea87fb0ff456e8fae98031eec05d4add87ea48040368f7b1d66121c92f43fd84de01b415c9317265202a41b7932b1f5e4c8456e8c0107fa3acc7b68fb1241249da995c4ed1f454ca603684ed1f5e4ca40968eb2a6534c947d75327a63e4c9654e93239f464c862bc8eb2a63f04b409c8e329d6f15e42bb8eb6a62f0ae4988c06d09da4c2c7d752598212496412a530b9f4613f47d852eb90ba204412a5279a4f23df413c8f6ea5af09e495fc6d1090e4a8618691eca4f30a041498f64a4eb0c9c938c6df04d149867d184f71f352bce7868e551eda3ec47d181f1050213f45794ad9878206fa005c7ed00152af656c81ff1579497e7bd826f057e3db48fa830d00c63e8c36891eca4131b14031880f10b648247d184fd09bd482696d877d1f71480e37284f0a40304b40a18eaaa3eb1b5c27851df8d9e477a8d8c05b2405467e13f9200a2e31b148fa51438d9249c2468c22122e1231e25693169183010498848bf80d64c2a45dc05925d522d636992d69167017493a48b18d4e49e2457c4ad24c1225603492a09123129c92f488f80d24afa445c7792411222610d919e910f1e248d846078c0e154a3cbc7890f2d08b610d822c8467086c119422b843608aa118c21b046112ee25284ba898312942604259843a0962128c21d04a1138625384e084ab087412a4253843a094a424c78922851e4e3c4879289c7129c27147958f121e5241bc849106d1fde42487f6907f224441f486d9122223a421c89110d91f2e42187ca904b210c41247dd90861f7242dc88b10b52196458886490bf22c442f4829917620a241ec8c710791f2646387c890c7231c431488191a22202416c8d11059221645788b490e322cc43847e191821f823e0c8bf0f8119ce44a86728c1722143054883910e182a440c8810c1520fe444860a907b220c3054435907a10d241dc83f08691f2641d843480171f2400547c18f82002a3e5c7cb001549963cc86af24c94c7636880690af2137a98dc6dd09d54b0e03292c2a4ef01a493b43bf895e0efa922c21f24892ab61108aac845f1a7c117520d80d2483201dc28d00751f1e25687c6a35711ec8d5518d895a46328d2c4ad2349467603c919ca3471b648d1417383da05ca16cc22305b109a6110826884cf08841334537896214da125c21f0495092610f8248848b087c1224247843e091a132c22104c9134625684d089af12b426b44f1895e13c21c2c2250709090e10f8242a223117488844d3895a134a267c4ad099d45ae03c916aa5b71b8496d51a180f246828d9c4812365455e03e9156a30b12b48c2531980ca01a475453178abe134a98ac44508820faa989c5b90bf54c4615a930f82a202c21d2c3a508950c26037822105420c941344303860610ec184530d8a2245ea985c2b5029602c28fac27d23e94c2603893078dba45ea982c7010e394a76358929ca23311fc88c530390420d62408c84310214a9e14092a6a603183c2fd43d387a6112a97fc1f101bd47d610e830f23e94bf68f986eaa2d708841f3916aa4d349a437552fb8f8a215a97cc22107be1b8c133528384424a0a439c8c710e54bde34a86eaa5eb01f48ac524382da18822eac5d524854bce10e831704a912fe25284be84af087412b52a7843a1b1495352f18d321baa938c21d25860c5c93852ef823a0222136c07904420f9c13651f78d5e47da976c66b0dd521e61108878a4cf0874933487d8bd2182c43e88bb110921e61ee8878a5d71b1493a52e980ee456a973c6990d7e1baa946c7370d6a4a32941c6e325054b963818620a5c71c043cc871ca46b48d43ee52e1a3fe021294dc5f725351f6e3ed83551116208a96fc6d709ea45ea96ec6d70de14b6e257807b0bf213c296cc63f0bb94b5e15c86f489df12bc03884ee91471bfc39447e79182228a3efc0df062e1f7c08488bf0fcd22b645988aca5ab0b9c34e854725494b4e4038354a5a304641858354a3db08748f652cf89ea1bc2966c6550cc54b2e36c86f09073234441c8434a50b1b5c94252c98cfe1bca93ac21d04f649d2963c32102294a2e36a928aa58b1a9c94352c38d92160c26f52c18d0e1cc295fc3c324ed4af625786d70a2e13ba95dc22110f1178e02180b08bbf177c30785e2a5731aa48eb52b785761be226ac4ad09a94ad626f92b382121fac42c52b18cee1cc2945d28b0eed4abe1858372a55b1b548cd51ed84aa0d64403d1ed100d4aae21d8330a5531b64154928f8a3a4a3a953c3c304ad4a76256804d25390e861d383a10895485610e9214a54b1bfc38852a38d061a1401452a1894e0f1c92f927724db49b442d529f895e1a9c026850f253b15a426952858d564a1294dc5f10c414a6636c86f2a52f1b5c37952958d4e4a4e13786f2a5231b54379426b844209aa947c6ab0ded4a362eb83ad0ebd4a2e33c86f2a513087402e92158d9e4852943c7010e41023e241844a811b0234000808ea50b143c378528387be09aa940c7010e6149fe15386f28c07180c38e51f78e6e1e643ac484da3ee213293ec21d0d9e0f1c12b527b8db249e615186f2a4ef08743688256a3431b648d05201843a07441e19201011949d61868254a4e70c2c08c527190b649b412a40fb809203ea44fc7dd1086227c375526f8eee1b6c2a9526d9116203a935c2f90ad2)) (q (ReplayFast.packedGroup 6 0x48348f885989e1b3c3403691f29e1b3ccc0588e5500863cdc7864f39825a076c786803d1e6e39547dd8f390a824c7c7d980bd05f24abc0844f39897a12ec34e86a10b863ecc7db82f924c93cde01e812d017e150c97f48c18d4e1bca3e5c4810895059603681df1182395405f81bd2466059478680350f951e6e31e879a95bb129405f8e5300722b744254f3380824c3a579c6dd22b52b763e08165037901861fe84f51f5e09bc05680610a2e0ae456e8ea91eca3dac0978579154d2b7675988d39f5e018c7d18add1ef501860308fb0878318e42ed40ff80c62b72030ceb31f5e0ff407f8f3304de13d479c8af307fa09bc27a8faf00c20f04900406180c213d47bc889522863cdc4698f809e7313d42888f6d04de1672799ceb31f5e0ff407f8f3304de13d479a8f3915e73dac2bc8af29e733ebc95480af04de2b6427a8fa91f453cde0318fab15ba3e12799c26f09ea14447b68eb30b3b1b147bd8f9b0b3a4802469c7a51f0d03fe7d88eb301fe0ff47d788d31ed9235e93484de91a70ad44698f8d00c209bc27a83c31f7e3e6a469c2b509ea14447c68061254e0f06407885b263a3e8a07fceb3056a09bc1fe84f51f5e03fc79e8f331e6e1b141e08f390af23ea47a08f890f4a3d121e0c2b5013645747a140ff856a0ff404d80af015a09bc27a8faf11ae234c9358fa51ede3e3c7ce84a70af2019498e821d264a3ea442b885d078220440e0825502ca05a4787803d0f8a03fc2018a3ca4d709bc7d7926b1ed63da42bc80650d864bdc26f526ba64a49aa97bd1d11c8949ae031826f1f5e49ac56c8256a4d7203c08b885b112e4c749788f9891a7235c46983fd1f623db404d80af015a029c13784f51f5e4c947d18579263a3ea48e883c1112e070400f926b25ee3eca46bc2b507fa026c05780ad09ea14447c6826f11ae3ec47b680631f36100c7df48d79f5e4cc446b812d14794cc63be84f31f714c7e29c854101ea0be47d94fbf8d8a167412b4e45912e4bc2469c3fd1f5e234c27a826f015e2a767d18a9d1ed92e3e38088ae953b15e456c8fa891a70ad41fe809b015e02b47d7851111a5235e2bd915b0dba3efa469c8d324663c340ea8f8c91a74c7c0de88d311ae05940b48f9b171e3c147228f0f00c602fc01c8a9c971f3e6c46988d7007a3db472a8fb100c62e3a997d1f10b35394e01c8e52a6471a8425f4adf80ca2b7c9918f769e6b3ce42bc8f34971f02fc54e4ac7958e06945c7532d8d3245c2976c30d04a93d0679e8f331e82018c18b82551016045c456889725da1ca2995c43707e54ca602393278d56134a95fc065257d4c9636286d11f493cd679980631e723cf479a827d15bd4c8e1e18fa8a6432a440d58aaea62f0e0c0b95279a4f23e3c7b3827d1eed2a7654e8e52a62319a425e530b8bb6186c2b652fb8c2e197a975c2a100de49d296bc871109d3d0e79e8f370efa3d0a954c5791f4549b67c68fb105023db2930c5d72211497e03884ec87fb0ff475951f580e247d21fec3fd23e707dc79d51478daa1bd289acce30c413e4e23f91349f1707dc79e4f8987860f147a14b378a8612f2278c6a70de90ff603683fd002206f47c4806d09e247d41fe8041166e3eba7c4c06d09e247d41fe804724c23eba278c3fd002201b427881bc953b1f0442544f1953a3ebc1fe8047008213c459bc09d264d13c603684f0953b01b4276459fa28e4bc22ced1f325e113c62768b371f4a140c7cc43fd80da3ebc1fe84ed09e21be413782b905520aec7bb8f671d5a3e2c09786d100c60c342bc825515be202c27b88711f121aac26985390b3a47b2278c06d07fa13c405b81df1f1913c60368faf07fa13b49888a9d016613c40af859f1f260a9475685791f153e4e13784ed1f5e4c847c95209a5e21a6401e8899229e12fa7c9cfa51d623dac7bc86c52402045c44b86eb25e21a547cc929d1f4d167e03684ed153a02cc08d84f104de167c1528ead1f1e3e2c03286c309be21648e88871112e166c37592f10a721a4c2698f888b3f09bc2768af31f4a3ac47b58f790d8a018c186859f041a47b254ec1df1d5a3e2c2bc8a9c89e309bc03684ed056a0a847568f8b1ece15e47d483c1153a02cc0e0816502d213c254ec0a9025a2a722cec20d0b39167e2cf8eb11f263aa22cfc59f10de045c8e892091f4a48347b75209a4023dac98c86c309bd4806031830d0d8a09527c9d201241913c615a82a102a20d947568f091ece393c10e8063017e00d49048f9309e23e2c25392fb241913c636e84f0a4130c5c5eb5201a3e2167a7d4d20d24da49da785c6a70de1394e2a191b8966f13f427b8f9c95e74c647598f7b1eda2b7e368830d116b4bac90647df8d62134a1fec06d09da0ff405b81db0fbe22d437c8faf26462e347d882931ef522d603684ed07fa02dc0ed87df016a054437c84ed1f5e22d493a8fa31d6e3c3472a81f1166d22d65798fae8fbf02d408d8faf2616498435584d30a721f7c9549261261622d498c8f7b1d664b5c7b648b59ef23dac758848704f20c3403191ed0d7a4a3a3efd30b24c21aac08d8151116a1f7c36c86f48fbf1f7c7b58eb11e16394c7d48063017e07c401a83170af62b7a3efd3191d6e3acc7b68f0d1caa3ed405f81f1006a1f7a56fc10901be1f843f443fd80da13b47d783fd05424824900923315be07547865201a402) (ReplayFast.packedGroup 6 0x2f5c77e93950e1e3be29d7cef703ee3d6a9d6cb5103f62ba29d5c70f110e036c6dcc8cb10ca153a041cad5273a169c2d48149029a36e43dd8082a7530bfc168871ca74f1d1460d53a58bba17649d1c0510fbd3c8e0f88f22a72f1abc3ad86870e3943ee23c841321f5020e23c849d01761184231841b08321c8c9cb8b3b15fa2c2c5a88abf01061ba43878e24a72f07ec5688ae915964e5a6dcc14d273a2b5423c85a70b5230545a087bb093a02ec22f8461083610645f88bbf15c22e4c77e822902fa020c6e48db92743013c121539f810638629cecad50b52300420c86f895ab1eec56a4efd982a1ba45c94bd796ca1ba45db4ad582aa0d9c1b7836d02ae053c2d385a9273a3bf45ca8bd715a93bf677e8db51c864e7c59d86e915f94e7e0fd93a101b62d949cf8ad0a7432e4c570939f852e106c76c539d86de4e6e2d486f8a7331f442c34bd98d5a0912571cbc5183a036c5a24ad597b24e3c56a8107168a07ec5714ad5962607ec56a4bd988c61c8c9cc810717b22e9c589939717cd4e663918bc5183a2d14614939781b61c3c74c539597ae2e565ca810716e12f5e5eb81070dd2305a5ebc6e917ad4e4e56586e903f62cea9c8c07b09d94e3e23c841b09354e36352926c947b28f40838a34a717011412351f58a2e47d29c4c059024e02129c3c1d7007a1ffc046510380e6440a9c2c6d104a94e0e936813323f105ae0b58384a7030b6c1a9537f80ea3ce29bec031026647e49b0537b865e04629bcc13101194dde362869b0dd50b5616a87d6a6eb19543d8537380ee4c1a991c16314bd3cd62e3932290271f44441431580ea3cd2189c1a70f89095e34d80310d8a01643eb87d52306045c444823111763d0412b837b08a60c4c18a883910260bba9b8c68125814dbe0258246a6db0e3c11553558a264cfa35cc6b926a94dae41a85eca68b013c9a253698d5a475a9b3c04903394d9603c83dd04d54d8e02684d0a6c31a6c936535f8d72014c26b535d90420d529adc6c30a0200c49acc69b26a53de634d86bf1ef249b2977c02d00b24bba9abc29910f14d5602984d4a6a7227c04453518a1a231a9a7c6992695235e35f857711ad4d363558519118d49860289260918f0134463534b897e12f431685b70a9e219444153498db20a7499b534785c60d52933c6cb24cd4d1615886ad26870ea412453418d9622ca99cc39126714cfe03d8804a67b14e499dc6a509794c3e36b930ea64b1b2c016811d26494ce63518230966f1a9459b53378d5a1bca999c6c926654cd628c86f4a66700b409a857723dd4cc636b850f24b54cbe365805d02524c9618b931f811247fc12a530f8a260efa97fc50f09a54bde3728268a57b0bcc22552b38d92017c0168577026a215426f52af80b24b0c42ac855010d4aa627e86eaa54f13dc07f5271890e0d6a936c03705c6473201ec03d071e08c2033c0670786095a935c6b7049149a630685fea3e706bc0b951f180da077c05b51cb8d5a091a8a9c6150cbd446603486d124cd3efe031830d0d8a47b27d5cf7911113ea61358269049244641234a9f8d72092251dca9f034a28ea7d2c44106093e76023851b01693e2635c82469f0b01141214f818d363de68c191ca9ed700fc1184f45a30608c27a1c07125793d06362828304a93cf641783cc8aeb1efc24687b48adf15bc3088574916b1b44034830f0aee22d279cc32f0dbe45a279ac32f24e1167e2cf8e528b83170439d81729e1b1b0c44c8897229e47448dc859309bd01860308eb29c8b106c24c4adf8a721c7256ec81510752b6603292c306224aca395c37d07691bf6371826885ab453c25e40df85aa1a42030c0df00c207dc79d83fd83be0f740df40df80c21bf456c83fd09ea037c37e8add0a3a3ebc09680650af21cac0b28f9b1f723ecc3668541265e137a395c3fd09ea018406f86fd15ba01bc36c826906163ebc2bc8fb50d924b0c42c88ad0e552b7637e80611f1a3ec43be8fb915b345ac8f946fd81be01841fe82a9054201947d7857909b2088427a85211f1a3ec47bd877d0efe1b0c7dc8fb71f76137c37188af0f4a216437e8fb5115a0c4439445d78bae135a2ccc31114f114ee33f871c81bf0ff406f8fa30a2e3ec206fc6e707fa3cf425a80df0a41096629d888081bf0184037915880c33acc7b68faf00c2166403280df07fa13d4368931d10ba20447bd830d04b247ca54ec6d32501234e96b8e528b3b1a7405f803905ce03848a984bc8b333db41fe8add00c20ff479e84b509ea3dec7d8827d0b39096656c825881bf3db406f81df23e5037e03083fd09ea037c28b88d31ef609e47c641658d4e475a06fc4f51f5e49e406f84d90af22b7c7228f3481bf018c27a8f3d1c8a2a7479d40619d663db41fe81650a3a018427a8faf1e8215e498e88570fc23ce47cd812d1e1a054472a80bf0072150c06f82010b313ce61fe84f51f5e3d0498e88590fd6215c3f0914f0af2018c0b2851d00c202ac0528f9b1e7247ca7a0c3fd02ca2b7628b8fa282cb05948f94a9d9f6249b47c683c31f7d059603083fd1f5e01b47228f3315ba3db403284d9094e13d410e931d10ba2a740b2926c95bb3db479e8e4500da018c10e8fb115ba395279ecfa30a223e6a722c4f503be3ec47b6926d1f1a1b14031877d1f763ee43d28fb522860c5c7d182550a22045c7228f9a8b33))) (q (q (ReplayFast.packedGroup 6 0x12bc6a684ad1a7a13e41448889133e25bc40180ad07e23174a2ac05f01115146a28944ea8a7017c9c1545185ca26caa27c67b095e12b4a2782e71365513e0f68c7118e631a434e824704de0a6414d829d18de310c63c80330a0e017c36186eb113222748a783f1097e022c2e181c703ae0664632544d83da07bc4cb89950051512e1728c68a893046c8a247558c82119c3aa544787560912a22c6b10d5e1762a21c22304420cc2a20c5b90bb5221e1d988868ea70b4c19b454f8c4e153a3a7c74f0ea61a42a1fc6810cea1d7aa1ec52b0a461b5c8ad542b8c36185c2ff53f98416080452553cf841a24ca6dcc6331b724fe289fcdcb1f7a0a0c7b8439da27e0e72443c6b704950ce632b87b0866b0ce4220833490db189c43688868b8b50ac9e742ef867e0b2c17745518ca214bc44085c50aa150ee2db8880a8431dcca10531584b64c541995439836607a2a1ac47d0f76126aa15d435285550de1bd87faa86b4f0ca19c7bb2761504631e9410a863205c18c42678dc6099aa17c629109150b6231847d0f721272a15caa103fa2ceaa14c74d073544e623d9138a84f010c05a542588c61e82a11c7bb283d126e22f84210935172e2e588c8a84306d41f6541f8caa1982a0ec8290731506e23e87b9093550663dc879ea82f195c8d7541588f60d9c24c54138d66091a9fdc47b27f51fde22c8bf70e9a1fdc46793f8a8231ef43d0540f8e7605aaa06c7270aa5502e04192cd8f764b329e0c1070ff520ee03c826490631acc122481988ea10d441d883110324f02a04c38d03e9501e89f8398a80b18e44155403887610dc21c825b06661e941f5540186f60fec1cc53ff8fa607d29fec4630f7230729fdc367226d4fe638786330f2d4fde3198886a7eb107415e454f8a5e153a9f9c0a9084607aa2e5c8750b95391623c8e44a7e3106424c53ef8b4e18ec32f53ed81d2039401453eb8c2e15c29f4c6b109a94f9e41f88cca7cb44943c953e386f64f863a693b8a7bf1f5c04353dd8912211c3ca53db8c7a19543db8660a7b30dec9dcc45727711fee23a864f03561d9c0fc83cd10621fea9ebc6b509a54f5636f8266a7a719549ca53d180ea0cda9e7d3cb18054f363db8664a79707fc59d53c98b7605ca9e3c2751fa54f16130810d066121de3fb8876a78730641008b3aa7830f240fb8318a77f194408381f8a77b0bfc9ddc6b304914ee61cd882911921e4a9dbc235076d2fee230835f17f54ed62dc85fca767093c1e553b1810619929d6d2fb0ae14eae03a8028a74f16b4332539f88c221f29cec06b023120ce40c883290db233443686588387057c0b182ff00d60abc0e152c18c5e2122913c3ad0e493bf61bd824f1076206418d4e9f88c63072618c6e109d5020e0418c2388c20db443e4c1b8cfe1bc25ffd13f07352ede4628848975f032c384853695d30ef4572c44506012b862dc85d895a31264565c441060121f623e87bb0939020e3dd80828a9b18bc3a287928a931d1488840838a9a117c0418c1d0a92154c31c882b08fa19543d8854ba4de1b6c96045498b52169c2a685490c7a152c22f88630842107c37c87231596436c568887d03f62b92568c72321b621f45708f2702fe2ba43878ad095c31f1c1d6909721be12dc9d3487d961621863878b508a97117c2d385a91846307c5a088630842107c37c8efd15c21d1486f817f075a3c9a2a4c54d08be169c2d485490a96055c1b7886110c711f424d48619726305421086f91dfa4e7c570454b88be489a2a4c58d0b52020c2d3854d08be4e74415854b0c661e2439188610a9205549134861975e2edc5e28bcb178e14bc326876709b616dc43e45498c661c3c74f8ae301b614bc59d8b29169a2d2425b864d0ece136c2db85490bd221ac430454b9852306c5ff8bcf185a30c429784b70c5a19343b384db0b6e17a443d88630a96036c5a8539d88be1e7c3d08753273915362d3854d0c7a1ef4231879f0f421abc9cec7210d121a2c3034eb590ea172260ec36717f711ec24e4bf388f60cda2f7c4db0bdd2f5e30a85d895ab232c3a387969057194c330454d97ae169c2d4858d0caa1eec4158c17183a2d145718bf318521c3c2a693951849153625b8bf715aa15325fbc4530c5a036c5f8c18303e920ae3dd865517ae020c2d38bf717f62d045f88c2306f6116431b83fb0f121d1c75a882b10521f4c4648797273a07d4170847508694e760c19395183d3ad622c839b073205f41148ae1172639f6212836f01752fde5eb858d1cfa14bc5908bf70c6a4eaa73ec52f0caa1eec5eb85a90b1a114c9ce8c1b16a218d406d8e7d06de02ec2128ae902fa07d43f988650a9612dc9ca8c2c9cfb16a460d847d0caa1eec3d885530db62f5c2d386f9174208a43748eb51cae090c8c2800d008a39f48bd8d9b1f1713ec8594eb59742054c0a481552492372475a8f7d04f63dbc8b58f8aa73b1c3c31984530caa1eec3a38797119621942a7854901b62cec25b8b49272b18e43304bd797ae0dbc3dd80bb084a2b440fd8b0a97af16a437c85a917ae1eec32a8bab179e1d1c33086390e4a437a56ac8650fe5070e02280b68107020c56a939d0b4e16a43dd81c2a7271b8427747cf8d6e09123c3c8c90f9e1e1a565cacb272607ec57e41c388f2127405d843b08c2118c20d84190caa19849d6872303860f841ef8331275e) (ReplayFast.packedGroup 6 0x1b6462d410598ee08cc21e8449060a265c4d28105266a07bc1178801104226f4566811918892b3663b843d08920c144cb89a5020a4cd41178801114a20844de92d5046607bc566811919212b360999335132e01440f78119087a11241828c8502b207c45224711996e0562119c43d08920c144cb89a5020a4cd41198c690e2209bc144827118f2269c63547118d3e011c37f802b239a200445288210e22517c1a38c6306222c040fe8354868f07bc6bd42338c26187c4cb80470ae610f42248305134a041437f933503de08cc1a3869f045e2004452882125aa1c44a2f89bd1af632424dec31102420d521a3c04703de33842a38ba316b60c4404f810f191108ce023826f046633842a38ba3061e26f466c423384de011c14482710466151c69d89a719ed08ce138869f04de010c37f802b17462c1c3888347115229b43e6809d137a08cc566817d194d041699a861f0c2631f467581051a02317c02385731a7e151c5ad828904e23172680c10518fa187c309828715d6340465c80510ae634fc2a38b5a9a0307c463e41058d3e31f4015826f045e200440187e307e22144082804700a2317c65c826f0c3e1864309861d03de074c9c48ce982324622082cc7d0056187c30985731a7e151c5d18b07097a13040828c5f0086028c65c8c9b82fe2b32082c61f0c32184c30e813309f6141428380e11a9e35746b88105261e46224d2c997087a1124182861f03da184c0f79193009e15cc4d28d3f18fa32e42a382e718f707c45834c5d9a0635c44d3c6d904d12696309861f03de07b48c98573132e011421e8449060a269463b81ef05ce269c2a38ba3137a046468c49bd8c32110c8b78268934f0b9c62989a719ee09a436c8d3b052a2d924d3c30f04f62d4a4d2c04f008a00ac11d8c77134a07bc0f691931a71269617385470d3a4b545d18b071752229c1878851097a13040c18ca7188e0a742838cb4932f10f4224830503da110c0f78997134e087c1139193142a26940149463137a0b9ca278c7d18d60ccc18789ca937b12bc309861f0ae611242218c7b1af234f46a68c5d0666340418789bd01b6251a62ec6c9007209bc14d829d18ba35bc09984fb00be26a6044923525e1269e4cb843d08920c140f6844303de269c696933513520ccc110946093534cd40f681ef289a512c4d48d7919d20c3c18880371a02326c110810f0052046c341945704d235bc1379452935351340f7811903da07bc68c8221005212b44d4544ba89a07bc63e83110232318a99ad335289631ea696c9a7132e10f422483050c3e07b4221861303de15cc256802904420ccc65b8d19289a4cd46968c7aa66b0b8c1738ce89a333464188830d1a05346630f86190c261874645830f231132de0f78118934f265c21e8449060a187c0f684430c2607bc68c8c6d1a363374a2a82e90ae612b40148221066633cca268317023232324cbc43d08920c1430f81ed0c2607bc4cb8d1918da269466e82e928aa15c42b984ad005208843428cf3266a09bc65b822f1a221ff43688069022e09541858119134e041c6465335844233cc342867d12da09dc99a8d16a8ab337417481ed03de268c2a285471a26343c2568029044219f467984d30a36146462782c104ea25b24d2cc6d1a3210f422483050c3e07b430981ef043e464c50a80290ae6343c13784af0a8e1a7401c8d11134a255406a88f728d6281425e80ad10a6313c3ee9454a8d713e427d8d170566313aa32ccf7061a3242696cc6b18c631a418682e5289928560f681ef28c9265e4cb843d08920c14696861f03da184c0f7946305ca0b9c634821f232600a42b9867b048e09bca35945f142951ae17384af18e607bc0f682e518d2464c6388c6b28d601a43688d5b188600cc27d931ea8d71a2434194698892110c8e1531f83de04648a2830b02364c7aa33d1ff01115196123821f0cf600a2a31c43d08920c140f681ef136251864d98028934707b40f789a3134a00a2a2fd45f0a8a1504638545f98ea151c69b545da28a07b40f7945ba8b600a44a1896f0152245e0fd8916a8b725044b680a928b307ec48a49a9935226940838c910a8e318aa28cd7d0a3a35fe6bf8271050e31326bfccd904f6312a6becd7d051209f466c4d7d99ce09c467f4d5b829a45124cbc1ed03de31ec4cb8029043e33a4171843d08920c144d84cb7a2f630fe288850f0581265e21e8449060a34b46808c7b0e4e07bc25684af1a7a353401c86d100d2265c67482e30d4a09c48e68c3f0ff9265e68084af1a9a01a436884ad1a7a00e433d81ef048e092c13789971ade0acc62e813309f602243ea8c3f822e4bb412a92731935265e1378d01095e353403486d1095a34f401c8c3f0892110c27c8699196e356c428885b097e12f472984df09c218b429f85b70c9a20f4434858901fa0c34198894701b6265a6adc0690da207bc407889d240209549548c9b0616356c6bdc14d021d32de2568d3d095e353427c86e704de3404034803918ba0b1409983a90756022465b8d7b0fae453c79a4d2d8c3e07b430981ef044200a4256867b0ae6514463d945919d2091c14c829d1a5a35bc3be8d7f0f4a35f2a2cc4ad1a7a00e433d86df05c626944a1854301ae356ca2b8d6f28a609bc14386f50a3e3172a29c4ad1a7a1a941718039095e35344b782a918ba13eca29545791ce)) (q (ReplayFast.packedGroup 6 0x1b748bd84f50a1a15cc45388e502320cbc4548d3b19ee0a5439948e585ce3244454c547177d229e09981051a710656069813305ce02044cb802b087a1124182861f0c2615c40ca854528be356402982951f5e086c9b087fd1002200c41083f106aa0c2c65b815d192a01644729388832b187c309857102660b9c040843d08920c140ca473380ba1b1498f42d589ea14249b98d4a832b058c53640d382660b9c0048997005610f422483050c3e184c2238195044e086c34f828724da1ff440183f105aa229c2b88733094e017c9c1808509f613fc69b8d5f00a20ef4658839516062ea406981770f811cce30f86130ae20a1c34f926d10060fc440087e30ffa086c09982e7010200ac21e8449060a22a427a8733010a23940ae93731a9123960158a6d148a23942a2945f01a601443e0817719611cce003805901c2151439948a9850e1a7c936880307e220043f1813305ce4e0c977800701c21514a2f8c951a8e143c9b948a7832a0a1c34f926d10060fc40048997005607bc8bf88a727064bbc02f805d19264dec67c48a78da6352427d924b1a710b56143869f24da20043f1813305ce00ac16a80e1000e4e0c27a910c8fcf352427f8d5685ab00ac16a854506ae355a399cc9526e6351a1abc6d324950b562a386a90d3e1b4ca2f86f1050e13d4289938300be34d20cac00902660b9c4cb802b087a1124182861f03da184c30e81ef06ae1ccc13781952326013c356823b056215cc3f382d50a8e348c67b8cad03ae017404287d5022e48546a187370bb61d7a16ac26f0da62ea488584f5114e329c6568cab00ba1a7420582d50109229e58386130c3a060c2ed8bba8fcf184c30f8573087a18743d185e10fce2ea45838bc117761d340c18cba8fcf151c6918d41195a0e4c5d5419585ce00ac21e8449060a184c66c805d114e1e8c67687e70da6020430f8613115206549258572832b2f0492587470e8a01545d48195177522a630f86131151229e137813305ce10f422483050c3e184c35487e7114e22a62b88bbe914f1b4c92586f119c213d434e84bd1143213404447e78da6151c2a28ce124963eba399c35705ce020421e8449060a1ccc6bf8b648e674da4004435780120d5c14e8ce48b3b07bc9bd43578da64cdc67241058a8e1672004c9970026005421e8449060a187c30c84430c26111c30e90f7020a0ccc004826f0fce0a1c14a829111420d5c6758d710e6634ba450c4470c3a31a463c8c6f0e671ab436c928317590d5e309861f132e186430e90f70892110c0828333001209bc3f38287052a0a445668573066e00ac0098015087a0c1417381330e6622841ab854728be4c3c69a435785ce186430e8a6d06ae33846918d3526ae4a0c412c5ff22b10d5e1738b0725aa22a441283569143339c69d804f0a8e31ec65a47338e6634ec34e92d50a8e13ec453885109791cce36484a705ce1bfc36c8b0119be348c356869d25aa151c34888a113421ccc3e14b018db2111c30e91a125062c043568bad8d22511c39f4b018c32136430e860519c232fc67785470bce2ef2566c013002a111c30e805300a231a46738cdf194a1b643559283134a1a4439f925b266213d428c8ce325663eba3f3c00904de112422181050666184c30c861f0c3a43dc4cb8013002a10f418284470fce2b3462182e7160212d45d68289050a316c62886d90d56468494186911892318439f925b2662146462a85fd18ae179c2bb8bc296032b3462182e7087a112418289970886041419b87e70c3e184c0f7857318a64b542a388a9160e209408883578616046c0ff8356959b10f42248305132e110c08283370c3e184c02380450ae64cd4566814d28be2efa566c1ef0892110c0828111066d1f9e30f861318fa317c1738047008615cc69f8cb90a8e31ea004c4490886041419b830b132e10f418281ef00122c040158acd0fce310c023804518e24cd4634869d06aa473462ed183103d1f9e1738355103e1f9c8c192d5045e2eb65d68053008e312a5d6cc53008a3382566c61f0c2631f462f82e7008e15cc69f854716b6027c53640098892110c0828333066e0c2c4cb802b00124cd4566869f239a200441083550892110ca24833680131124221810506660cdc4cb843d060a187c0f6861303de464c2b980091603046c0884009809e07bc0f69193061600ac0048b01175a31741738355103e208c3f383f125aa021465681c70396075c6638d231a030f7492b4c5d98e213ec6804bad98ba0222580cc7d1a7e0b9c2a38b5b0476096c14c8ba9175a0fec697400983de07b48c98b010012023462ec7d910420d541738c768013016c02f81ef03da464c0e38c5d001206ec69683dd195e075c6924d2d80b600249ab8d2d03ae32ca004c6ff18ce00246634d2d8dfe31bc691800985ce151c0044c5d80b6017c65c8d4f19a2075c9ab8d2e9603017c27a8d0118ba2c046a74d0189ea2c046394c5d85ce0d5440f87e725aa34d4580c6e5077d2b36015861f0c32184c30e933518d233ac0998acd06aa207c41187e707e24b546708051194a26949bc808509ea017c58049a583da071c0eb81cb19be32fc1ee81ba820b26940828ce4974701446524b01877e44d2566c6bd0dca1b646718ce700be1a5428093528467312c1378d7f052a09a436c8ce6820b08cc4d2810504de35fc143828904d2) (q (ReplayFast.packedGroup 6 0x337a2d7c1590c32002439187990c2619842d752118012306e3538c1b0e4146de353855d0e4219fc925510da36e0382622c5a522892f4621e844717b2285402783b88b133454004870117a244349bd86a7250e1c7c29c93612422475c13785891886312c62982e3271a00dc40087e3045e1674622458980121c04353871f250e4d8490886d328964b3c2c4544d9a9213ec69c544b806200b4634458983de002435392870e021c7c9b091d728961694088826f242214e48868d150b12017ca268ce118e204cc171808919221f5c3f0822ea89b162402f80090e021a9c38f928726c2484429c8d1503de09bca2585a502224cc404487d7229e12f43528ce4a89700248ddc6a723754846369829d24214d8636993610de1162600486a7250e14e4380871f22fe1b4c8868d151a6a31cc2c48853097a1a843528d5119c6484414e93612215162609987dd0f9a5124671921104de16249778cb719255126143938ca6f705e46b25379809e221a908c21f087a184c223861d142a091400a874f0d2248643cf4bd182f22f446b24d778f4a35da5e8cc5902f2002421e844905fe1acc5e882db22fe002435987011a2a1b4c63b8d49005a04cc02f929301121f64410921106a94d86224844303de1694398811106614cde11b86f2a2ef0a743794bd183de07b48c984f5260e14fc8dd8c5a8a7f13d429f84fb2376352a29fc4f5237634ea0bcc009089207b421e81ef0a7e05e45e8917723260bfc886517789ea4c1c7bccc9b1b13141c69c4c9b98aa13e46294bd198b2271429f49c99392141c2848d369393315c2818c52938b14246ab41798a7e13d468a817918b2140463b8d491ad221a414a8ce5192e0b8c9b08c5d137905e629f8c5903de07b48c9821f09ea345414a85070a0231c469a84af005205e4434c449088607bc08c9177077d05e60278cad026600b469f844908860cdc64880bf00b20c444e48b711626271411d8bd102f205f43e287d7010914fe68a81ed03de316414a8f79232631dc01681330a7e326c434805f01120fc444e8c14993714fc62c8d151ef231dc0f781ed2326087c14a84af0052013c6599337182b35a49738d3891cb016464b4869826600b40f781ed23260a546a78d3525ce1a6444c889d229e0fc425f93790112170c0e3805d00b6361c67c8cc9195e06ec0eb88e49027045c45d4589805a4bbc0448c9300ba0cbc67c453f80123de429f858903de07b48c986e71a92326c98345898e021acc10f86190886352425786dd0d22456c3b587b08a7f3de40f781ed232634e462c8d15182a3de463b8133052a00b436191ef00be02243ea91d11b1219343ec8821022e1f5c3f0914f00121c0439386b30b1a1a6425f84bd0c5a16dc29c853f0e421c7416d88690b1202fc45d80dd10261b7c3988c39861607fc1a948139a121e943cc8d070ef234122c4c589186a204a434c72703de03f408c931f0b120cbc4348c3910794436358910c9ef3345462c8f7918ed305660a8c76a6d30c2c65b4c158c3e184c0f781ed26d2464c2b686e71aae34e4295854318294da668a8c591ef33de4672535b9a6a4d4c6704f79852a4df47bc805d00b235a467e859d192d4d5e0a0813318e94d4e02f935aa66f22741f881d326f14cc6093813318c54b8e0b19144a54701a48b8526d817e048456cc58315b148de0f88af0a46b019495a516f85124d826bcc4c50051326e00486b3043e1c040f68613088e18740f78d790a4e00a436e804f0d221e942ed8c9b0e7d44362ae92869b1702349bc814118e91b8e37186df0db6341a371cd830dc6340a6c4c05f09c134ce3d28d329b0f07b402781989b0b36146c08d870f4a36226c2c6af1b0a360c9718d8a9b0b1abc39b91f71b0a342487bc7012409248e48781ff124535ee13b8cdc9af312b425785269adf2454488890b01aa0b0405688d49a9b1ac45d64d3d8bfe456a42ac89103962152696c67f0e4132ae34c869b1a1e014c66e4c9b8f32112421e92650e4a318611f82fe9893017c02e805b1a2233cc43c8cc2978709bc14b828f1a1a4d0c66e4bc183da07bc3469236975b15742694bab84021682580c56d0e4127de0ff89f6959b07b40f792a29343112422181ef0da61b641998118932f1ffc042400980123452454c13b0a8629b2453c1ef26e6028408840098012359a44fc29d25311cce02d81cb01091a5621e8447160e2eec5ad81830e662ea421183b48013265c21e8449060a1a54004473399362c1a34ac613008e010c30f857318ee0b9c34a854718f632ca34ac0471a7100260048c58845f02fc09080e08013002463b419580be07bc08c832f18d6041613d80d38da24c7a004c009132e00ac21e8449060a04cc06981950e66017c0828695193232dc185832f19fe09ec3688255263e202427d91831a7608bc0298ce68d2b017c34a82950a021b0c9a9410580be129c09982e7005602fc44f81051a76014c0288ce7196a086c143822f0ffa200440187c10fc60fc406e81770109041609984fb0209227e34a82950a021b0c44f92ee8e6700ac399813305ce352c14a88a70fae202440f8355061622a40288caf196e324c900938919f2072c0eb86df22d23324472c3dd1a4922a630f86130ae622a469a48a78d2a187c0f686190c2618740f7914f230608bc89a91931a6a151c28384bc8e670b9c30f861303de) (ReplayFast.packedGroup 6 0x464c50a804f1406166c2bb8d251a6a32bca238f351aa1280e69f884b1a5e3cd4a238d8090df187c30c86130c3a44d466f805f04660a9c8d09283197e2244677423380be35fc437417b82ee1f548e881170fae345417182db005a066c9ab800902f22dbc2c486a7052208cc0bd933301a233ac96291cf0cda21be66c931d0da24c7c644466d895a1b4c0f681ef044200a426286f081a34ccc253914f05b600b430f81ed0c32184c30e81ef232615b49628d3f097a19a433686a123de36042bc9379231232e498f8d03053a03420bdd14f05c60b6c30f81ed0c2607bc67191930ada34d496284a5097a353c33686a124ce354467c9379053a32bc068caf501a205ea119cd150522066c9ab817916de162430f81ed0c2607bc02f805d19f2338c8c9829d0ada4c8a0bbcd1505c60b6c0cd935702f22dbc2c4817700be017402d8cf919c6332414e8a152342013c6928caf0522075c04641779a2a0b8c016819b26ae05e45b785890112021c13d829102ee33e46718d2523424d1466481cb195d05de68a829104f60b8c0cd935702f22dbc2c4800903da07bc25382330b3621bc8e884df0d9205dc8c98cd919d62efc66f4233894e3454148827b05c607b40f785770af205dc8c98cd919d608cc1978c8882ef345417182db02f2066c5b785890012187c309856d258a34fc0bb884b99d634bc9a28cb882ef00b45a080d102fe05dc25d884b141e1f022c4c61f03da184c0f78c7918b635646a5802d26ae13fc253805f25a22fbc1718ce7043e464c2b685251a762cd45018a0501a200a40278cb502f61f5c044808704f60a440e381cb19fe1624695417ba29e1f140bd84ba97df31e462d8d591a964d5c968805f09fe00b430f81ed0c2607bc9988ce7043e464c2b685251a762cd45d98a050052013c11f8cb517de05f40c18087109a12ea998d2d100be13fc01681ef050e4ccc04493831ae21f5c33487e1045e326498f8119065e33fa968c05f09fe00b40f681ef0a8634ec8c98ce7050e0b8c04493830fb219a441091ef0af24b4464c4b6f82f22dbc6b2518f8a0a4cc4a244bbf854e05925c9cd390a0a355a5b7cc770336355c0cd861f0c26463c2b68b6f0dca34e400486a71a2a112421e854325262e4c14e82ff19ca0b8c5df4c45a28e17fa5b7cc591a2a2dbc13d8cfc96df34540cd935716de002435384af0c3e11240f6843d0c2607bc9b48c6b00ba5154622856d0e2202243ea811724ce4dec63e5457811247fc9335455a6d2066c63a8505188a31c29b4cb6f25be4da2a29c05119614d1e9a38ce0a89f32c40eb8d26a5c301749709266a6d334540cd935716de002435384af0c3e11240f6843d0c2607bc622856d26d24dee380872105fe087c014823702c94da60168cfd00ba02243ea811724ce35a28dbc02d236e33ec67b8cd9271a4cc68a68b36a36f00b402e80890fae1f548c1811724ce33ac9c68d3ea34733ec67b8cd90a860b8c5d94c45a31e2dbe26c819b02f2345422481ed087a07bc63c8c5b1ab233fc016813304f601745b78d71188a34ec8c982ff19ce0b041718a5902ba0b549c18669263d311602e827b026600b42a1850501121f5c3ea914f022e12f433488b304aa4da464c4b6f80ba09ec099802d03da07bc18792671016203c41083f106aa0224171850519ce464c69d4b67a5061ed24b9c2911a5516266808cce833705e46b28c590b12110c30c819b0b5f1b543da419ba34634542d7933108921624221833703de07b421e819b05fe464c388821f00121a9c309861d236e31141348d1912e600a411f804f0bb64b7413d805d15da2d9c0448b6f0faa060c08b8cb92682321296ecc6b1a0633e49368c8a92e734644b989c104f6340c67c8583191531162c485af1a2a4cc42248443066e07bc0f6843d03360bfc10f8237053a00a468c8c44a36f087c0f681ef095e144c01482370de9468e27a86f9087a11240cd82ff0b1234542d791a31a324cc42218337043e07b40f78237005231160ac88ea97a30ccc65b4711805a00cc63845af887a11240cd82ff00121a9c2c481ef0892110c08c889f0665066e68a8c59027a16240048c5903362f443538449088616bc96583328b5f162400491b718b2066c5e886a71a2a31143888cb7087a110c2d78a7525ba5132622ccb71a2a056493f4bd19a2a112422185a5188a0cdc9988bd124ff29fc54b9211868229ca5e8cd15266211242218337087a29fc2d7cd190db209a41538498833700248db86a70b12345422481ed0886184c30e81ef0e421a24345867f005216bc5e886f30bb20a9c158833300aa32dc68c8cf1083e10940cd4cf197aa07fc5894bd18b5e316468a8cf104de2f449674cf1801216bc0f781ed0d4e1c84344868b005200ac33f91b718b2162468a8449088633c444f804f06661bc427a8513196e4cc4a2987d70faa453c8e8927f242234e293fcd511b024b0c64f52119e6a32ca678c0090b5e07bc0f686a70e421a243458029005646dc62c8d15242213d4672813d0a264deca2987d723064ce46a0938d18fd16be0f781ed00121a9c39086890d1600a4015867f0e4646dc62c85891a2a112422187992422144c2d78cb70666227c93f92cf022213d408d9453289e33c2a29c08900be3522a27cc830fae460ca248d44a6f74b3c6378d251a46337c02f93618d4a4e0a967c2870522))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc4b6896f005108ce021809f196208ae0f88aea83370bfc3904195856602b46ac817989f217120bbd14501a733ec63a80d11a2a11240f6843d088607bc1988c95061a23ac4748029008a0bfc7d782e314cd034668a8449088607bc0cd8b6f01a2315c6a3935701a635740bb833319f60464187815d192a160c53c41778336034462b8b6f1a8e017c35e8d1526ae31d40bc8589089207b421e81ef044205dc0ca82ff1f5e0b8c11982a71a4e19b41158029095a34dc27d93608457017c115805109f634da336cd271962513c4cb936c84673ebc1718d4702ee1b6411081ed0c3218740f7896f005208cc8d092830c0a332c6b085e716c108ce7d782e31a8e017c21e84471a4e08ac27a925b1abe0edc1c88b5484570b8c04493830fae1a948c18d3726da514a0cacd15033605e45b785890db2034c2248443053a09a4971833682ef017c0f681ef04de0a1c1488faf1a4e464c9a291a1250634dc6588ccb1ac213ec42a40d38336034462b80091a2a05e45b785890d4e034c137827b253233ea069c17700121c0468a817903362dbc2c486d30e62034462b8d4700be1af42248443032a0cc40698cfa832b002468a817903362dbc2c48449087a08ac0ca82fe84571a9c962866d239d065614e816482ef066c5b78d1502f2162400484f52375034642586bd01a234540bc819b16de162400481950b1e05dc082854318e608cc26241059a6a017c2bb85791a7e324438086d30e620cbc0828cf682ef034442586bd032a163c68a819b26ae14e40bc8b6f0b12002430f844903da10f430c84430c2618740f784ad23260bfc96284c50fb644d46a7828705c605dc2bd881f1046324c3f0918307e2046411580891b160ccc003822101ba00a40be8051195d1f6e30f86190c2618740f7805f0aee15e46759189050e0b8c08c808906161f6a262c4c518e51af60f681ef2896464c388419590962dbc42b8c7309fe34540cd935701a214e400481790b121a9c21e861310de1af436486d10d9a31f46358c810e02065411087a50e3a057447e819e90df017c8f784df04f60a1c148885d18d631a463787dd268a46840438c650396319a42bc84b01a214e468a817903362dbc2c480090a86215c69a84ff10de4b1469f933304f60a1c1488cf7135a3382437cd150336212c9ab886e935b348c9a291a1166921be21e844905fe087c0048d1502f2066c5b785890d4e07b40f78aa7143a057401489a1266d215e0688539089207b421e81ef23260bfc571484b81a214e468a817903362dbc2c48009089207b421e81ef188631542a18c5323260bfc62592c505c6317c2bb8bc481a3034462c469588460af2068c19b16de1f9c068417783de26f41aa92731925034668a819b26ae00240bc8b6f0b121a9c0688c7302ee09bc13d929918d513162bb8c7c82ef017c68a81ed03de05dc63491930e2231c404487d70fb2453c43884bd02f619a463e91ef046715e40ca8c6282ef017c00486a7089210f4113803105fe02243eb87d50fb2453c8e88871267631c40bd8c7d258a19b4635931d0da24c7c63140d19a2a05e40cd8b6f0b12002430f8449087a184c0168177044e0a1c8c782ff01a215b469a92c5266634fa068c19b01a234540bb8287087a112411382ff04664d5c5b784c5160e29b44d18bb302ba01442638bbb0d2a212c65744c5895a10f4224822705fe34540cd935703da07bc262802902c6238a262c43d0892089c17f8d15050e00b40cd935716de014426284cb14d62c145da815d109632bc0bf8183011a1ffc115484b850e00b40f7805f26664e0c04486690fae460c1158119263e060c6538cb904b63ce2119c1ed03de25b45ad896f16b235e48e7417781a200b468a819b26ae05e45b785890012187c22481ed087a1864309861d03de05dc17f913500be08cc13782911afe4b3c437822123424a0c42e8cbf0c0a33bc3ee85e7010e26b45de89a500522e8c8e7423380be00b49ab86a72666022467587d5258a47448e7866d046505de068802d1a2a066c9ab800902f22dbc2c486a70c3e07b430981ef232615b40bb884b04de0a741588cf91a4a017404487d70faa1f643f08117104208bc93389d0909707bc0f691931096148c5c5484b84f64a6467c41778c3e066c30981ef03da464c2b680d1005a34549ab817916de162402f817710ae21748a787e10fba08bc0718089010e09bc13d8291038e33a42bb8a0f0976170c0bf8d871095283e69f8a0f1921212e4258ca7062a3212674c1ef03da464c2918c1282ef017c30f819b0c2607bc0f691930ada03440168d1526ae05e45b78589001205dc148808926661f5c3ec87e1104208bc67489d1853a087c0f681ef17de1c0436992c50e6208dc11a830b00522744202835299d3187c0cd86130ada002468a817916de16243538a5f02ba26843794a0f862a33da0bbc05f03de07b48c9802d02ee283c5018ce9241a137c9888cf699d315dc2bc816517df187c22486190886184c30e81ef066633a259acd3f195a331c0e592b2941f017c42987dd011209ec67e817714071a9c94c417b8aee166a0bbc05f04de0a741588cf5263a1b4498f8c8e81a300b468a819b26ae00240bc8b6f0b121a9c30f81ed0c2607bc16d82e302ee1f5c3ea87d9229e4744438817b10de464c2b692c5140609bc1588d2500be0342501c1ef03da) (ReplayFast.packedGroup 6 0x208c262826f054a0a6c6ab817b18d231e463e8c7118de00fc34d850325ce22648a79183097e08c401d85c3070e3194021819c82f7345406880d3044225f441184c50536355c21e844905fe187c309856d10f2250c47e87db12de140c0bd48fd8c3e345406880d30c2608844be856d1046131421e844905360bfc6ab88790276002447e809f134229ba4a1cd4b19ce35c469d857705c6150c5dc4879844207b40f784af0dca00a4053917a898b208c30f861301a2034c110897d0ada345422481ed087a07bc43c84c518ea35644a184af25ee00a4185804505fe3ebc144916f15d62d6c40080d726b9250e41184c51ab2357406880d3044225f469b8c751a2a21e422481ed087a07bc6a384f924da325408885c5014202ac566802904d619ec4aa893f1286243c14982ff040a349c124841312a125560f6861903e232c40cc81970eba43ec336c66d0465131606880d3044225f400481ed03de26b4359804504922b34014826b095e43ec4aa89bb0a8613144db49bb895e26144dbc95903fe27aa4aac61f0c2615b44aa81ff13cd26b668a80d101a6208c43c861f0c2608844be856d0012112421e82ff11fa26b437292f7061631dc09d89b7115202848bd49b79a7633844d1934718ba45ba4d6c61f0c2615b44d08bb916ba268c2a18c69051231e24d1cd3b051233824d0c4c5130a150c45480a1176613dc2818d4a930b34d42bb8d3e91fb07b40f780290cf61a24390487985b6234c43c885691a7011450a4879844225f43ed88790a06229e63c82e319cd21e6110897d0fb6186430e88a712de1b9463b82e319ce33ac35f859f0526337c43c92831a79229e4be87db03da07bc26c817b18d231e463e84c50d4a0a244c28b8d11ae00a403280a1228a318a0bdc13b05c6150c6738ceb11a605ea42bcc7505c63eba3edc7db18e1215605586f69047034c36c80d105522304004466d8422248a119c177040227e20bbc963041a2542069c8571096215c8a28857104610f4224823305fe034468a88551afa034c0bb896f0cd905de288937281a7215c68a80d101a608cc21e844905fe208c42a8d7d0c3e184c2b6817703da07bc47e896f114e4dcc01480ab015a2656437891092df187c30c86130c3a31cc171913491fb517402188a7013e32bc1158c7290ab215442b466d92fa011c2c480a90cd9215e411843d089208cc17f80d301a234540048443066223f442b8d19153a35f44a2803705c625748b7880110061f8c428896f1ca651924b7c13b0d62011c4be88e30b1202b42698539045e324c0238acd2619257664c830d19fd251666c830d1911215e68a88fd088611241988823087a08cc17f80d110ae1a144ca894505c6036c67189bb261a473a42bc0d31a2a23f409d844308920cc4411843d04660bfc068861f03da184c0f7897d0ada25740bb84f50052215c6be896f05c633842818ce692df299c04f8b5290af187c30c86130c3a215c402896e92fb07b40f784ad008e00a24aec0d31a2a23f409d844308920cc4411843d04660bfc068861f03da1864309861d03de15b40bb802912ba35f44be851712df25bc67c497d9afa187c30c86130c3a20148d1896f84e244d24aec917124a027c5b448fd8886112419888230466034c0688d1518e631ac6318c6904e204bc18684af03da07bc42b8acd005245ec4b880ad11d1215e30f8613008e15b442b8a7714f2296c2c780a714e9215e050809f16da2da42c78b6a904708cc06980d11a2a11240f6844303de208c42b833111fa31ac6318c6904e204bc2bc830d16da26fc53c809f005123f6221844910ae0cc430f8823087a08cc17f80d301a23454309895d12de15b447e854312fa26841718bb3014222a24d0c13b19b24c6464486d10af202fc18692b492fb07b40f78029134625f4505496f88861124198895d027607b40f78047159a00a4345896f0e6234624bec2e30af232224b7c8e9136e02b4a28897092bb07b40f784f711fa011c56680290d161cc468c8995137e0b8c75b48fd99c2324467b82e30af20c345d24857904610f4224823305fe034c0688d150c3e184c63b884b10aa215c2b688fd09fa13dc69d48fd9afa04ec47e89170b89249654d8a4d01b629aa48bc0a70142244e5218a5f01b6296247ec1ed03de23f4014485783da07bc023802910ae23f62e28d7d228a02ac0568d6f10df07ec49e485789fa359242ac009087a112411982ff01a21a9c4d092c523fa473a425c44908862f42411c43d089208cc17f80090c3e184c256867b0d122c023edc2e319c108ce06981ef03da464c30f86130ada087c0688045005205dc68a8c7703de07b410f80450052464c69c813b0a8613dc47b8955140a02ac0fd892482ef12bc068843d088631cc69a854312aa07c40fd81ff195e24944f381e10931034e06881ed03de05dc6a384af01a6065610f80450051034e0698cfb1a2a3ebc138823281a731d468a9145192a0484069417798ea345409b8cfb18ea034468a81ed0c2618740f78177032a09f413882791ab23ebc693821f232601149a2849f005234dc6588d5f0bc2171c0f8895c832b034400481ed088607bc119821f0d66464c02280291a6e0654124893f03f607fc489913712f908ce63a80d11a2a11240f6843d03de0bfc7d782e30466516a35ec0a90cda00a448b89428cdb51644a0458983da)) (q (ReplayFast.packedGroup 6 0xc3c96992668017002c0c3422b8dba4a020cdc2e706a9034664d8c5a814f00240538c6d0262047c627806b1919029e09e81370256310c0358c62801310f4221800901a2034c262822b033602bc0538347055e12648e44347814e034c068819b0012131411580af2392034400480d3098a08ac053819b015e0d1c2d19224868f002421e8443093a112417f87b90e45029e00480d101a61314115819b015e02b405381ed03de0d1c01488db03f623521a3c0d301a2066c00484c5045602bc05688d903f623720cdc00901a2034c262822b1a2a112421e844303360d1c17f8239046e1c4c10f829b055e2b345e0869110ae126445448578012034406984c5045610f4224834705fe08dc5668239043e2f040cd87130d2212bc1598d1510ae28221a3c19b0012034406984c5045634540f6844303de0d1c10f86b3008a0a6c159824b005212bc47390fd11e2215e09b885691e3278c1a7899e91cf2b34224844321fa22a635e814d0b4e0cc49408d19138608044a346bd91ba07fc47843478012034406984c5045634541a381370d7a0b8c67246bd83da07bc454809f0d7922a60f681ef11c62914473802903f6028c519434781a6034468a85c511ee0d1c63188fd025622a247ec0d101a6171447b834718c60024262822b1a2a10f4221809f159a4a048bd8c7d10ae31cc18882bb0b0631bc24c848717a523de00480d101a613141158449088623f419b833310d223da47ec00901a2034c262822b0892110c6ad9307066223de15488569153002406880d3098a08ac68a843d08860d1c63188a906220c3463e8c6b155a126493f48a983da07bc4758a4711d207ec01480a3146921e69fc8a9490af31c463c84f918e5066e00480d10336034c262822b013e16b2403c5c50b3f34e46b284f91a91066e0f681ef0336162633d867d0051066e00480d101a61314115844903da10f40f7858900521a242cf82b30335167e0f781ed0b1200a434480090e42167c0f781ed0b1200a42578acd0012034406984c5045609bc68a8449087a110c16d82ff0536215c4038d3519ee21e41998d3f068e0c3c4548c9090af11242218857095e352c67f844908860ccc6b88347061e3264454c5831381201e2578449088622a419983471a3226e427c8cf91926353c9008807137922a656688798892110c42bcd5b06624a022cfc1ef03da16240148689095e002406880d3098a08ac224843d18e231cc39082ff056605e463c45898012112421e821f0d16066a262c6b1008e146c5d6422b8b3e131406980d11a2a112421e822b043e088417f8d7d12da1f6c2c482e31ab6088463584432886318c18689708b1324f4342821f18d2036c06a898311be16948bd88f712fd08ae0688589008a33940688589087a112402282ff10ae21e40218d1504560b8c632422b90ae10f422480d10b12011417f8d15045631da43ccaeb03f607f4560809d14b108ae171822a90af03442c480450b3e34541448ce48b1313140688d1503da07bc014867b13221624058885706a222a40fe895090af02c446e867b03fe22a447845898b3e34540f781ed0052264433d84af098a034c0688009089210f4221887910ae02ac17f82490b1223f424c81fb124523f61d48cb303e231da43cc27d05262b3405b85c511fa092448b84f919ee21e4691491799f221e469248fd8512268c47bc4f919c522a6566843d088644dc722824904d635f243cc41704d5215e344867b0b4a1c822cfc4c51ac916260f681ef008a25a401444c581a603440bdc51f0df1034e068800901a605ec26285891ab20aa40b2458981a2034c110897d098a34dc68a81ed03de1b9c2cf8589008a00a42578d4709f2215c1498d272506127c90d8d6090af12bc29089809047170c0bf8d87196116262628c751a2a034c0bd859f062a325409080d1044225f469b80090e02187c309856d089210f430e82ff10ae3ebc144858916b6010c48b8b59096e1c845af86af0bc1167e06880d3044225f42628c75001205ec380861f0c2615b468a844903da10f40f782a505360bfc42b859f005219ec390459f9f5e349c21e84470086027c65883b518f60e3c58180d714d1131630f861301a2034c110897d0ada345422481ed087a111c0f78c770276131413782a9054a0a6c17f859f095e00a4021809f014e028c1da89251046140c3ed8cad148a28cc0be8a68904734ec67382e31151167e2cf8d3b19ce352c2a1803905c61a948e684f7229a12f22cfc61f0c32184c30e88f71046394c2cf88530d861f348b79134904734d467086c31f0245ba262c0d101a608844be84c5104621e447bc4fd0a0634d243cc823098a034c0bd86df04d20c2c68a8c7702761c9c068822112fa093443c8d35141e1b0c03280bf0af24ad243cc1ef03da034c1108879005234540bd831518ee04ec30f861301a225f42b6854302be23da43cc8231a2a131400480d30c3e184c068822112fa15b40bd8165062a31dc09d8449087a011417f88790a86394c427885310e21f342cd916f191215e467148239a2a131400480d30c3e184c068822112fa15b40bd8165062a31dc09d844903da10f40f784af0052011402182ff104621e4729884f10a61f8c3e6916f19123cdc6524879808a1f6c4d1891716b1208e28187db13462d92262c00902f605946b2417b81a2034c110897d03da) (q (ReplayFast.packedGroup 6 0x1bc038806d190e33046648277199e0594668833b062e160c56981fb1619028605c826f02ee0284131830907ba29aa184c26f0c321874667827712463302131c26f03da186430e81bb199e09dc660928325761812050c26f1e6607b40de8ccf18ce09dc660822125d64a0c4be8cd119aa331c36391591992028427c826506160c941318c86814308844be8cc725d6334466484f90b8a02841848269190e0c2c131c0bf023e160c91a40a1999233440f78acd04c6010c050810f1946321c0f8811f0b06293a0bbc1ed0886111c353929102ee06f437983770db20fca1bbc42d092e335a10cc04505ed05de37c80d38c32187428b85fa817309bc06981770cee19fc00680410012010c30c861306ee055c05c82190cc228fc24b91c9145d0dde006804706ee1864309865f04310dde2e286f522f6167a0bbc0d304de05dc00680410012010c02280470c32184c288842f02ae0ddc24b8660885f187c21e86190c26111c2b68663092e1c8c21787990779144600680410012011c30f8613043202e42e28157029615b44a38511117d251e3538720917f07dc64a451183ee251a10cc043014222fa0bbc0d3001a0104004804304de186430982190a2227040bb48bf947e22fa0bbc0b90082010c02280470c3e10f422391c910f245540bb4a2fa38a28ba51fc1c91965144610c80d30086010400685110012184c30c89c1892e198445f81c9197922fe9128a3e8a2309bc069800d008200241ba80d3008a06841378443088e10b413183f30daa070a10cc0d3001a01040048045008e09bc30f861302ae02841b6856d04321be421685112506070a288c1a10886111c1f986e5100d08660698043008a09bc21e844702ef05dc357920a838729a467e4177887a111c38e920b002600543a7842e81a709bc52981c301a622fc4e080b71e6602c45668a5f0a2207bc0f6861302ee00a430c821882ef1864309865f02ed16260f681ef0b11086632f82188a23068413786190c3a0d9c1b6849704d2230453791cf0a2217f453d806094df10f430987230e421abc3cf4a5f83da07bc344868b005127061378a6f0172186406988bf14a601c403781c30342112422186130c3a29dc0b2851d067617f432f837319fa0be44e08c75192a357408f8a5e9383187c309856d0892110c037833b00e2489454281f711fa32444e08c62950b324c6a78a5f862e297a53bca7714f707dc64c8277191529de0fb8c8894df034c45f81c314a609bc04a86f900e201bc0d086190c3a17f4536c06114d7359413b8cfc81a7070c529826f01a601ac037807111ce29ac0d086190c3a17f467e827100c129ae0b286a700e201bc035929112a9034e0e18a53034209bc30c861d016e02c4069814514d6239c28b85fd19fa01841388d1494d72b340d0826f089207b430c84430c3a07bc110928304d200a419b84af0c0a0184536828902ca29aa536c1f7191929ae0fb8c9892ab18640d0861d0c0a110c22483311a2632346888cf31a36347c4aa8317147b179c5ee48e79afa345c6bd8cf28387294c137844908861acc12482f7048e0ea417d80a7001201ac03783310386208c4738a6b147a29b40e48ca894d72a2c0044a5f947a069453e48e791ce3232523c6db0e61208e28e86f883870bec004806b00e2110c224806f0662029c1d4849f04de184c30e85e114be29ac0b281c31a3202545238a7b146a29e44b8882294d7297c004806b088611240378331014e239c5358095147a29b68df81c904fa329a535c00900d609bc8fd4a5f8c3e184c2b6800900d601c40538d13191a31b46878d110af227020e1c449087a070c05c4a5384de1314535815302ae002404a806f00e2294c3598249075229b2529c26f0df235f42e28d1719e6294c27c8a5e94db29ac0a98157001201bc0a6844308920cc467e8cb31a2a325c63b830d03e2072455c4a6b84de02e4058851f00de33f453482f71aca09f468a4a6999ca09dc6b24a5f9a9609dc6714a5399c209dc69d42f785ee504a526c14f22892916185811704a9290e01692ef017e069e0d387d494671b3c8d84a1584f60c340e883c3271247fc1284a0f94d2036c5424a0b809a157c9104a05889210f40f780f301ee012c18049f989f6137a4f5c153008202d24f3c1ed03de088403e802893c7148c2e249d18d4a00fc8fc91cc93930ca408a49c38c3e184c0f780f701e201342b5419583da07bc0ca49c18a8613dc5518095182519be18b86cb0af649620d3c21d022e0954128866f034e1f024dec2750a121b149ac49bb83fe07ec56b49b9861a29da4d6c077196d0b5627f82d49353003408c49a3a66a0ba466e49a1a5ae12f24cfc075023123764e489a91a6d21e646e88789323344c6ae926719f5260e31b845d0f29260668985771a2125fe68b85011a2125c647e89558af615e46a749479932140c648466d83da07bc2e280a1015600a410cc66d129a242c10c89608cdb19b448fc1fb123d19b610893ce82ef19b40bb494380fa4bda492c57b18f9248e94185fe922f110c30c87b291fb187c30c86130c3a32548c48577192523de0d28ccc91e315e45b648e7993209f464548dd83fe083452948d991b233cc14a8cfe91b309ec1418d169153187c22486190886184c30e833714c2296c0838c8d192a462468c857700fa324a42bcc5d06a90d1e3d2819e830f) (ReplayFast.packedGroup 6 0x340438d6704561f6c3368cff19b233cc63586f519ed1f6e2868d4c8cdb002402b866d1a3635c46758c7d1a7e1bd6283937c8cdb512c903800900ae029c29f880f07e20224336831716a61bd43ed8507114d1bd668b85071a1d14fe365926704aa0c5c64641cb8886002403b844900fa0cc403d8057014e021c6b381cb04561fa429f8d1b1a1e33cc6468d1718da141c992453f810e1bd429f8c9d1932322c9968c908a7f14fc3ea83f1022e22743f588bb268235c23f5ccff1a064b9c67b47e98a1a042237acd6709ea0424338cd891ac919b664c85071921072e040800900fa110c03b84490662029c0ae81cb0cda27146b2466d80ee01ec03e8057010e19b463c8ccf193233fc4ae8a428cdb021c02b807d00f601dc0d3866d1a3229d453c84e714fa19c46458c87193a318c0d2802d25c119c629f857b0faa204c68141a7992a332c63a8cfb0a7e00b405f830d034d19b600d8d670e021acc00e86dd0d2201dc03d807d00ae021c3368c8b190e318c362802d01121f541f88117113a494c3758ca10d2e1cdc64f466d80f601f4043853f0faa045c90081f7198114fe04692ef0de9072e004807700fa01ec0438cf3191a345c6368cc31a2600b4284932f25de346c3ea811724a6347c3d28d20821315748c240a199f60c3464a40879ace09bc33680a1128e23643388195001201f413780a1128e19c435981950012003412382db12a209241d583a911b201d403c8057003a029c22486190886187404382951a9632d463c8ccf193200bc0e5853f021223fc19b8d710c0a35d41888a3c8a7f02fc6a586b3087a184c223861d0b0615e46b88d590e02481439f87a50f3e1c7429c855d01c214fc3f093de810f02844a388d904de19c40ca800900ea1acc006824705b6254412483ab075201e402b801d014e10f430984470c3a25fc6888c8d10ba32a46368cc3017e160c01781cb1a36021c38092050fae1cfc3d287e10f3e2b7c07046718ce2345c1478cdc8ce30a541438ce682131c04050826f088e187446c86df12a24d9442e8295050e352c64c8ccf19ce129c02f81270d6606540048c79003a003401680bf240a092412383a907560b6c65a873f0396059c97c830b02121fa43f587e10f8a21643ec822f0ce227e404385391a7613d48c2485d81422544137897f1986344468b8c49051e1b0c66e84df0d66065442e8009014e31b43ee800d005a021c5e181cb195125464a88297052a34324a8c9731a2d248e96e8cf281434a5436c80a118b233f413d8d14832b012c0ca48ff8892110c97c93d12505239e6bf8cf319ba09d4627466d9ace19b413786a72522186422188e68cdb359c050866d18b235941418cfc8cdb359c491826f11fe0bdc006866c924702844918c58928f028462c49239aca0a3c67248ff814231646b282971a5105de0bb8c5b189a0a0462846bd8d7a312c626827318a1239e0b287b4917f4a443da48b18d4e4b244a348798232056a336d2750c32110c5b3442f8cda10bc62d46f5839a319a2c4c6e90b8905de0bb85888d7b1af4145827f19b11af667a827519bd19b63368cff04ea339a336c283051e33622c4cd2b050633d2217cc4d04ee312a10ccd4b09f634ea0bbc29704fe33fa069c1b503cd0286050826f01a608640bb8cfd04e633920bbc0d304de086405088b119ca0a346b240a1814234a2069c0a1085e05dc03580d3198a07dc64740d382ee01ac03780d3191609e464640d382ee01bc21781f701a5065635982fb048d05de22180a1087a126413786190c2600240208177016e02c427a81530cbe08cc3364177801201042c48acd04de05dc22180a1087a12640f681ef032a00a411088e710f21bd20cac0090886028421e8499095e22fc35e8153015617140ca88ff09b626da47fc61311fe493c119c23303fe08344b148ff92be07fc4fa419581420654692442f84de07b40f7806d001201040bb88ff11ce08848b5897d005212bc4a88923085e098c2904951895e01b40f686190c3a17ec0de49238156201a47fc06d001201042c48acd252521e60f686190c2607bc28f80ab0cbe21e43638511117e00a2458c6d911610656137861f0c32184c30e8d1100120a140bb913481a709bc660827904e6330c10c8cbe814309bc30c861d0142077c069819504424a0c4be85ff140623fc901880691ff08840f681ef01560294566802904d6106c469c6bd117f07f410489508d8f082c43c42638ac648820cac0a103be09bc30c861d04c606543538517188a47d20cac0d304c612bc0ca81c28a2323fc0fe8960885f02d42e280470b3d098e069826306ef4514184c14502960022131c0d3014209bc13186f9014a2b34460426381a602841378263014a070c17b81770011098e05081df0c3218742fe80d303da07bc2e2859f098a464c53640d38142077c04c85c5199a09bc050809900d601bc03880d3001a0784309861d0b3e29dc9f4849f0bb9034e3538165228e110c05cc6190f69028613784490886184c30e80b90142034c035806f00e201b41988cc11986321c664827d04e20c346678cbf02ca4d1424f8cd11046328c66985e10b06331c2e38bda81a7028405c826f03da002402080b7159a05dc1318ccd037a06ec1f080d284c709bc4739365197e330c1448cce82ef0bec46940a184de086467280a1017209bc224844300d6)))) (q (q (ReplayFast.packedGroup 6 0x359c30f86190c261874093814101f6072c8c48d5d04c6097e006914483971b0c0438d670396000c91080f70056013402582db19c21a6c7d541cb8d86017c067808700664b9c34c8899112e453c8e884bd09be138429c85810afa48849a7800d243e30d207dc0871ace353c6a3856304c6282c07b802b009634d416d8ce325ce461c444400181c2021c0f681cb0442097c00087c11a9e1afc37192e70d32226444e914f07e212fc044808d0b86015c02d81c7199206ec1ee8d2503ae03ec65746e3810e359c0f681ef1a6a12b402680290dc6015c9ac47c1819e021c6b381ef00be1b0c8f780890fae1f541f8914f2306474444e84e10f8a31043f487e11a7e1f042b4888910b30b6c07c47e18c9a1b0c34c92a90fc212f23f4cc410c9a1b0c0678087009a012c69f8ceb0d324cec95487e18a5e4d2a3e2c0871ace160c2bb92e726a61f14026804b26b51f1600181ef0e5203cc07c81490d2f0bec7d740038ac615a469b40018442021c6b381ed03de00040158003006600c401787c10dc62b643948075005212b49ad8cad05f6221c07c8d410ac61a5c46b8d368dc7187c30c86130c3a07bc89a86e31a691f060f78d3f0dc633aa394c1ef19221b8c644425f839603840438d6703de344468d86c304be1fa41a3c02b0e51097e688822100ea097c8f78981053305248a2425f83da07bc0158033005212b468741cb81c2021c6b38449088607bc19981cb00ba1b1412f8d111a36450c6468299068e47bc394c0330062343c66e86e38ad219ae17d80f8868f26040a4811485330174006802b263d097e0e5805d01c2033c043825f18820a64006802b00960224675825717dd0a6612f8c4100ba033c0438d6703de0a642b1826301f2052417d8c9d19d600c412b80888533097c6a78081010e359c0f7935319d60bec07c82618b8a15a4292425f8d8a01740438d6703de0c3c9339171030e202c407866b0d320b6c45683f10e52022401580f90ac615a44c28d368397038404080871ace07bc67c8d0300be4d4c66c86b3032a0bec02582c5049603e41d585631a0a33ec34b88d681c30024070807519fa021c00480e100ea09840e5885d053201cc02b80a70d8a0d1c388802d005e31b46398c6704be31f463292a3233e1a5c637928d18fd0d1e0048057014e021c04487d5022e3d046b4830f1a290a660048057014e345c63c8cff1ae200b4a2b4261839621740708d670e02002403980750396015c0538087053209846398cf9199200b404487d5022e3d04929830b148e354a130c087014e002402b81cb01c201d40398d670e02098414c834704be1e9464143479ace1c040438619088600b404487d5022e47441a38cc319824df47a08cbf061604545238cd50f621de490a85c519a633142d2879907564e5a1a3cd670e02224416a8f410616291c6b642d59a0e1e9468442999a9631e467f8ccf005a1b4444a80891aea1f545228a4684c3359c380800901c201cc03a81cb010e0a6416a82611a9633fc6678895148e35d2130c1cb01c20a640048057014e021c130880f07e21f140444261810e072c070829905aa359c380800900e601d4523826119f233249298d5284c30024070807300ea015c053826085ab002408680a7010214a4550429985aa35642808d4684c3021c12f802d04c2216467f8ccf112a35d2130c50101121f548e882611982332c8ef8cd484c322446b6425f98f2319c6358c810a022252070c1cb01c235220d4c3470c32110c223861d0e7e1e643d840e18352002402b80a7010e098428086c30f8231dc016808923de1f5c3ea914f0fc2474464b800900f2359c359801b001a007405384470c3a02fc2bc858304be334438086df240a1cc412e8249048e0b6c07085390e3a335c3a7921884bf015c1268d670d66006c00e843d0c2622443718299114e35a469c8d6d0e02157412f48a79aba35843d28d628eff350c3d28d44853309343718d670d66003400e84470c3a1a6425e84bf0a72170c3bf88a7053209241d588b30e7e43dc6c148b38036007421e861311fe1e94380819f0e391dfe6b3877f1b09229e6978d331a611f063e087c5805a31da3e0cc970a02002402b80a7010e02243ea81171a2a021c9008cfc8cdb1a6425e42618012015c05380871a2e31e464c802d10b202243ea811704c2333c03c8cff0da222ca130cd17193231e4004885924da35c40538057010e00b404487d523a222446bb8d7484bf0d1c38e41a98396002402b80a7010e1124221944b10ba02243eb87d52306474433684a704be0cc4130807904ba1f0468b8ce718f23264667821b270602fc3e28669035213823e0c4a7014e002402b8087289602243ea91d10d8613844538c8918d232fc05f81a9035625dc3e048a7814e021c9a9466d9a9634444b7888919c5097e004866d01020b0412f80a700ae021ca2581cb10ba02243ea91d1114e251c9a98812928f4a046b348a780120204160825f00f2029c02b80872896359c0e5885d01121f548e887d72306006c68b8ce718f23264667938d270649b44488d3b0d4635c46ba8b8f1ae521766a488598a023592409cc89258633aa3f4c97f1a22323468b8d1b0d7e1bd62c191ee8cdb021c053808102b229920e5c0a700120204043807d00ee072c160866d02ba2992336c081001201f40e582c1088601dc224833100ae) (ReplayFast.packedGroup 6 0x95c8c982611f5e35746898cfb0d36160212bccf7097e01746878c91024e095c04442618d624d4212bcd0f1a321672115cd670006033c04381ef001a015c03e807701f2488435f82fb02361f6c6708089187a33dc12b8c908397043c00080e1010e359c224844303de12d413081cb001a015c03b83310d7e158c115826301f2046c16d82fb0112274466e89450b391afe68986e319f5072e130810f000203846b381cb05330a6467d805d0d7d0a66224844304560a6419846bf8d8a1afa371cc95024e519c45d46bf810e359c224844304564c7c19841cb84c21a6425a810f01c2021c68a84bf1a32072c02c859d024e02222cec7d507e2045c44e8f410fd5072e64581cb0b0301748b844bf810203f48a281cb0236052435f8cfb00ba2372130c10f000212bc070807d13ce012425f811b0b02049c13091451909160608d807d228a049464642618b02046c25789e7009601f434c8087024e072c13086bf11322274904918307e21b8c045914511c9160603e859d0b0119b60938c948b03325c0938d148afb32a40938c84897f038400084af13ce01246598087000212bc4f380e10092012c34c84bf021e359c2be87d7229e460c3368f350b02021c6b38ce51ad6222435782db250d160625a8c148afb12bc4f3804900961a6425f807d01120164472859d04c34b9c0e5c61f0c32184c30e918905323572087c00101c2021c0e5810f001a0134024804b04c215f42c0859d0d821a6460a84bf801a226444e914f23060fc425f808d19661b8e39489a48d833384656869b1a7e1afc3758899113a460c1f8803b011a1ccc69181c71a02331a2c0c00d009a15f40258049095e021c6b386e319c232b4648869b00b202243eb83f12306227411886eb072a1b0435f8d411a86160469f46e3801a15f402580490b1a12bc04080871ace1e2c8dc853902c203dc16d878d0fae0fc48c1889d11124b9c9788ca50d823cd4371478d8112023402c81d319091e2e429914f0fba2264044808d25e2016402d81c70d82321c65083e724ad1ca60c082308dc733ac6778ced0b031c0439b86af240915f608d81410252487c6464261821e0034130811b028204a48ba42618396021c1308089068f017467e426181c2043c0258049009a004c0e58001010e0fc444e8261068e01744de434787e222743eb914f095e021c6b38cf70fd6329c38086dd1e6a4bc468286c10d5e341c39b869084c3338466c86990d8a1baa087c1cb000212bc07080871ace07b40f789e7021e14e42b4857d04c20d1c04487d70faa453c08b85812372338467b821f117600a403b8728868f07b40f7805700ba00a410f8cd884c303840e5810f0afa359c2b48539000212bc4f38081010e089c160834704c115f66b381ef02360504078857d229a1602130c26101110d1e6b385690a72021c3eb83f1229e22748dc937719ed09860f681ef00ae01740148cf7127a46e442788711755043e00084af13ce072c0708081010e359c0f681ef01f2488416d82fb02360b04087888910060fc4044808d00ae071c4ca8028821f488408d8d6703de03e417d84af13ce021c66e8cd900ba1b1404487d507e2045c44e88bb1e824bc408741cb800212bc07080811ace07bc0158033006200bc4f380fb0ad2072a087c729061626b207dcce1195a1acc0ca82fb04960ea4162400181c202046b380010e0203ec087802b006600c41a3858d04c207bc07c82fb0dc633821a3cd6703de000c0e5c0f905f63392087c0871ace07bc08783470f16046c079826301e219b416d82fb10a6072c7d7478b868e043c0438d670f16017c04487d7229e1e34336c5390cda000a3c6c08700be02243eb91831ace07bc07c82db05f62224672478b810e359c0f78d470ac6098c0a480f919260b6c17d805919c602243ff8888868f0d1c2c680811ace1b8e294929c868f163404085250b89043e6b38701010e0034026804b068e1b8c29c80eb021e453c3368d35000633840a09352868f012c026800d019e021c30f86190c26187416d80e9021e453c8c18889226a338409e8346821f043c3eb813d0111043e0f7805f00ba016467c8c93065e043a371c04b00920134067808701ee046c37187d70112023402f805d00b6071c69a8caf19c633e46648699270e340469246e3810e359c8c186e3195a338434d82310e420e543578d408dc7453c6b38347195e3cd46a886af0e410d1e34c84a5010e017c361808923de1f541f891d1113a13843f0878b0f1a30dc10d87c281f7021c6b381ef1a22017c07d834701121f5c8a791830afa160407c804d009232ac6878ca9097e3cd42e18d1d24ca29ba2c0c5390ac615a468991b91a1d15f60438d6705b60bec4448cdc868f07bc1a340fb80be359c0f7811b01f600ac01980f30ad2343a07dc11b010e359c0f780fb01e6098c07885390ad2344c16d82fb1a1e46e466e885303971f3444440fb82361b0c61d80cf010e01340258cab1a1e337407d80f705b622243fe880323a2214426f84e1097a14bc3268593269d03ee0268d0f0d86021c6b385631a263c34978400181c202046b38001023603ec6888d1b00be15f401581ca8afb346c0f780f304c615a44c08525182d072e3618c3b019e021c6b3804d009632ac6878cdd11ae344c2b180f705b622243fe880323a2214426f84e10b0215f49a740fb8236)) (q (ReplayFast.packedGroup 6 0x33e49338d4f0e021b4c0824261814e11242218c9302ba12fc6a78971066e16620e5c087007a34540018009014e069c0178057003a359c00086a70102112422189e700f601dc97f833102ba1c4404487d705aa072c6358c6718c6285463741cb888e110c1f481cb19ee330464584a50a8602fc4798313151d072e14e81cb198e098464342d58012029c0438d6705620594454429d9a46323c130c5431371072e221844707ea0f0c50a83e91922150c54741a780ae00746a389e700f601dc0d3402fa39e14e400081cb250a002402b80a70006345400080871ace31cc8dd802d01121f543ec811710e200ba0e5d1cf0a72002402b80a70006345400080871ace143c639802d01121f543ec811710e200bc25f807500e633e46648d550f4a49f46a9402f80ae353c933859b19f201d44b84003800600b463b8003006200bc67241058e3a0b54348402f9ace000401e8003005e136404081ef05f603e42b489e2805f00c401981ef01c21c4467085630cd5000e02f803d0002021c6b381ef04c2000c01780e10ac6098c0a480f902360b6c17d80890faa474440989d119224b0c69f402f8006098402f84d91a2a00f400080871ace00bc0e58105035202243ea91d110260a7447e89712586357214ec05f010e02243eb914f1ace07bc8f784df0d920b6c07c85390ad24cec69f410580ea04120e5c29d032904160f781ed044200a425684d90102278a017c05f0892110c1998299005e212c08a8073023602248f787d5022e47444c884e10aee340c66881ab24ed00be14c84d9035247bc47e8971039633ea001c2611a2a359c00086a7010e1c04369802f0e3a1c7c29c85630ad20b6c17d80ed020a359c2b485630da61c0402f80870e620c2c001832f03521a344e8825d1a6e32442bc8a608353050433640039ace15a42b1853900be021c0d4814119f6000c9c2912f267506a602f808913a21f5467b81172709041602f8faf19c2050404487d70faa453c08b84bd0cd247bc2bc873119120c2c197938519b100be00086d31ace1c04130805f1a2a00f435380870892110c0f781a90b3a046c04487d70faa453c8c181170e620c2c9c286710662481434b80f9113e14e42b18105267612f46448faf0cd200ba082c4ad010e359c35387010da615f426c8d37020a47bc366877e8d2f017c0438d67007a09842ce811b01121f644108d1505b60d4c24286970b8a16a4119469781020582346c05f010e02243eb918309b2359c8e689d10cd234dc08291ee8ce3359c01e859d0002021c0a4832f279a19c416d82fb19b2473468486a30f323412338c6a70e021b4c0d4857d03da110c0f780f90a7215a467b933b19b2059410f824b005243f4119459d83de03cc38d80f08afb007490741a98da61c04346868f03510b5638081a884c300246b3800104c212fc03980750da61c0402f8087014e02243ea91d1022e1cc418593851982224416a44bf8da61c04224844323860594369870123820022130c05f010e029c04487d523a2045c68a8d6700021a9c25f82610db215f433486c918fa4e0c8bb88128afb47bc6b48583192d12fe02f80a701121f5408b800900ea35a49338cfc85331b243688d0284c313644918d192709095e0438d6703de03cc078853905b60bec66e86a503af12f48a691cc81c314646a6408b8a72216201ecd15001a00240258049009a00ac00080870892110c07082610db2095c14c859d066e09a4153867100be12fc2be81d70d2e022c01e87d523a2204a34bcd3f1922049c957457d801a0024024802b197215f464286c90de912fe6978c8f0d9212fa01ec03d03ae497440146719a6a32bc6718c931a4a1a94093938689bf1f5c3ea918323a2137c33486c9239a33aa2cec00d0012020402680e10532487c0a489e28b03080455d4299801a0024026944c84af000413086d9001a002400a8d670d4e1c0412b920484c30a64070800d0012004c00a8d6700021a9c0438261001a00240268cf719f213ec0158d0310961b2464584bf824e1bd214cc0e1001a00240268001010e359c126805d289a0a644258d19097e1f5408b926704aa1b446a744bf801a0024024802b0112022c0e9857c853300340048013002a1a9c130c7010da61a4412bc2610e02004c00a81a9887a184c0d441cb80ba093409380890faa045c8e8926713224c746a740e1801a00240008d6701c2072c36b804d1a7201345c9805d009600ac0438d6704ae1f5c3ea914f022e499c6ab8141053212f46728d690a72274416d92c48533012c6b386a5053233aa12bc25701110a6600980150d4e10f430987010d2206a4130c71d01de1c7a070c001001a45fc07082578282355a070c001001a002402580e119fa0134043826104ae34e46728d290d4a4e1a01ec6a50079095e30e800d1ace186412b4261801a00240248cb284af0a9c8d08bbf11fe2092115c8530fba02320e5c6d70d4e043e28986f081c3003496f80019ace038400084f5253a19c207dc21f009600a2000c0011ac900be2bc91ee800303840408d6703de0004257810f039600ac0198031005e279c00180fb01f2098434b41cb821e00040708d67039608ac12b8299095e279c0268d3884af0384000810f039608ac257808704ae279c02680490096343c360811b024e4514648425781c2000408781cb0456021c6b381ed03de) (q (ReplayFast.packedGroup 6 0x19b603782648cd70c041cf844a8cd31cbc34846038eda1a422ebc61b0ad5167616687f48b371c9c18d4599888a0c1a2bec3a3060d159613d92e08ab3018c33740ff81fe21a22a7c27d1f7d0d261a492108a7f1204a10451d8b22153a271c465276d137e01b8b36897f018c97644bb80d24e121e8c46328350f3e13e920086ef11443c843478b061b2418888a2862741ec3bc877d20f1057635a815c8613014c7c442f788c6504216ac51d26510a760299244806b461494e82fe801702fc01a800a85330db424e4263888a10e411a830084c30ccc19b80c12755095e2328ae5076d075e228854c8397011415582f6835315642b28620834f0f4421883ce82bb01442eb410f9b4609c46d041059d563aec13a8da481f707b40f780fa81ff01dc52640e18d5e180a050d16906ca09aa04dc00d22f5025e97e8254811701cc08c4003856e4a42000c00100063162040c4250579000e0408003007b01ac18440038102021c6b384490886022c27a803d00e201bc04980910662025c25a859f2376000c68c8ac303f62bb204bc4430892359c040808b007a01bc198809300e2021c6a48d15192e34e467e84c5061a23c46ab403d89ea075c0048acd007a4a748bd8d491a7213dc6ab408b8102075c0438d670c32184c0458009007a197c2e281d703da07bc05680ab132a00a449f82011319022e224861908861874038809500de01b40498091066217f45b48ac7014102060eb80871ace07b40f7809709ea022c004803d244203c40e585390ad20b6c0d380e1044200a4257808106ee0aa404d88e081c3022c004921f011600240eb8d670396025c27a92210ad2069c0f780f105b614e401e8087089207b42218331013603844a288e911d600a2070c087012e13d46b381d70116002401e81cb244214e42b481ef01e20b6c0d3809b03da03fc25789010051026e08781a901c1022e04b84f503ae021c6b386190c3a01c4037809b013201ac03685fd020a029c0459221039615a407f8060820b110c224833114b628c453181a50143098466140979a2a021c0828009014e110c037844900d60cc412b815d00e2186430e806d0bfa359c4ae80a104c2297404b8a3a84c333041868c868143167c26280a109fa352212bc0710c32187403685fd14b629f404b88f714690576082800900e2186430e806d0bfa110c037844900d60cc405380871ace46ec0018d1902ba0acc52d4003888601bc224806b066201c46888cf30532000a0aec00900e201ac221806f08920cc40538d1902ba29d453e8a7909b625ba082c1d71ace186430e81ef007a03c40e5929d05b6095c566805700e201bc035806d0bfa018407f859f0da61b540828955199903fe0f780f105b6488429c8d670396021c0d381a901fd095e6b381d703de4a740e5803d03da1864309826104c602d40598081095e279c01482bf084a197c12b4081a442359c0f780f10e260b6c29c81cb010e167c0d3808119ce34ec0d4c6a50351098e0eb92211ace07bc078871305b6072c01e805700e201bc035859f28d204140d342619ace075c91081ef01e21c6437842578d8e14420ebc00d008200220e5c1ef05f603c207fcd351a6e33dc07f8c90810307bc079853901e20b6c0f68acd010200a40e58699035224148a280e0839724148a2810e8103451404041a9807e075a0d3ccdd1a1e00fc12b40818442110ca219469010226fc47c8d1902023232040c97111fa02046a38d5d00d2450a050c0a11a2505760538449087a299c52d82b305fd0416043815d1ace07bc07882fb0209057630f86190c2618746818d3f1aba353c9539188820b3464224844306660414070810f005e1ff408b9267132204bc645410f9a6e04bc64840e19f5e04bc644403d82a6098a017c03f0d4a4732001cd1100d2346c035806d191a14fc6618583062e203c5b6885b012e138c0d28ad28003359c01e8003005e0004a2680e10fcd041608a8a7912e223f42c18d468117046c13180a6810333ec645857b1a0500be00184f51ace000436b8f0a8007359c00086a7005e000c36b810e805f00bc001c0031a9100be0178d15007a00040438d67095e279c94f815d0102451408d83471a7212bc4f381ef03da00a410f808b006602243eb87d9229e208498f89ad0cd20c2c25e853901f20b6c1aa408b811633da040c4af007a279c040805d00b2322a040c443095e00f44f38449066234540f781ed02ba00a410f8a5f005e00046b3929f0dae021c3988080811707bc66c8105011627420aec02f0002359c94f84af007a279c68a80870892110c0f7805700f601dc0d4833102ba3464040819505f60ac407c8539039600cc04487d70faa453c08b84bb097a069c2e1866924ca095468441cb998e33dc69f8d230d96467a0d3c033097a19a435082551a09057636b9280810306a40ae80811a6e2644019946682bb07bc6758d3f0062274404482db0fae03e48a7933c810307bc04082db01f214e408292671016203c43883f10b3602242bd80331921041666c8cf70062228499d4081830e33644e88cf6805f000c68a803d1ace00043538081010e11242218009014e00740d3802f020a279c03b92ff03960cc40ae9207258a34648db8a79124a318a082c087007a34540018009014e069c0178057003600746b380010d4e0204639802d01121f5408b826100ea) (ReplayFast.packedGroup 6 0xede21f8437076d2cd610f8b34966f117c90945bb8b76071254ec507211922a64548a9c960b2c147c59096966b088c1804b0d960a37ec583c4f91c092c162808507210923f647e922e96071c34000437f8b7e0dfa580c2e505c63a32574d185099e1f1c35a83ba95cb1aa435683b68b33014c2cc474f88ce1d3c3d14a6194c2471c09c81431b252b8e7bd8fd104ea3792454c8a915c609f41498dd295c722a46ec82791be52b7e321856a95bb2b746eb82711b8d2b76143827b1ed92b0e10f8ac295b3134c009869081d703ac0144ad786fa12041f4437f86fe47ca54dc3a915351a5e232869695a708044a64acf8c5218ac3128b4a958f02b40b04ac384420af2560d0a7218614047064abb88ca2ba22c0c20d040e160255cc6b1099d19be358866e955b10fc21b83bc8e23010c38880b6954f2a4c3a28a988f970df43e54aa383ca0ea40f448a195462ab45538277051e2282556caa3052e0a044504aa79b8a0a0c7b34aa395462a9c139828b11412a9e7f082751be52a8e7c78f6f04fe3722550caa1154609dc1478dd69547371c1418f6c95433ec470c827520051666232804d00a2166254fc44508760ef254eca9d1f963f4c14b8dd0953b2a746f382811bc12a76141827f20352a6e8c283ab0bbd1b3689986cd08952a560388160951f049c0978e0c95170c441869006950b0c5c8204a7d8d0219d43ac4a7b9cd60ba47bd48eb88e64eca394c3b90e6e23ac3944a3787fe28da53cc403151929de387845b1b7129d600c800d033929be32781ab03f10a6623e846105310c6e19f82cb063529b6184883114d749242b7431983f2068418c4a69973e101c5734a67883602ea3a4c6130e92021a4d6c1fb159d0f8e3a389ac86470f8c1914a63a81e112a1f2c6b70eb505be1f2816e94c3471c6cb81371bc5297e52f8139027e365252fce75026237ba52ec00f001a04421c2c3850895296e15f82bd015e1bc20b7c16f14a71cec1c24a4f82364762423c4550c622fc2409c425102511be132866d00f2078a1fbc20903fa2cc21c5c45107ee4b04423846e87130e241c581f4949b0a0c7ec4a45973e08a45e6479d8f9e20c43ce4a4397fe28fa3e4c2cb08a61f2251fc4570f2d25c621280ba91ef30cc4b88bcc8f071d9c3c1431988660de447b8318947b1d2c88d4a3b8ee6498a39ec73d0b7e0e1251ac37b073128be23c93f0942b087c11082be936f060c4db47db87060fb221ad41d08691d2638694248e8712043ed46738e861d24339438b871e0e2c56e82ea8713114c1c44a0b81fa0cc23f7c6cf04a90e263f787f310722054219838905d5280e16691310602012c4fcc6ad0491279e461912693c71aa437986810eb527463568302938b060ca14469b8db21a6a4e1c63703064f824e0c6750eb526fe13393d50f6926f60298a9e93731aa43ad49b7a2920e6a4d6c63727712696025926a9323185c2b6411d9cea37bc08e8ed28cd31cb4334498d801a0662371c4670dc61e8a4c2c3b9009e0eda4c0c043057925fe19b833300ea487a4bec017001a03d24bbc945008a0ed24b9c6810de525c63878c2092df139429449638d5a1aa41dd495f8b72130c8af48bd8d5e1c7a41bc8371179257626d906292ab088c110833292a3195c3da4947a03a3ddc1748e66928b0ed44758246924b491c178492380d6487a47fc5b9038123f6024804b077523e636f826a913718fc8c848999132226c08e81291cd123de12683e88b3709342cd48f391d64dbc1da48f191861532475c3b50d6e0ee2474c3b70896089c16482ec91cb50c446146e3876e1acc37146c18d82112a470cecb05d23aaa46ec0430331235e03981ba91a31b648b440b180d602c22f6c7670b6e06ac2f648cf851a3f4a450cdd31b820a346ec46fd91421bf41f648bf826a369a2d7c6d30b5d22ee166835d060122b64568f7d278e379a456c8ad05060a3c7b2406f80d601bc19848b39bda3f6413a8f86915b370c13b8dd091530a4414a827b1fc1229e71482891b9d228e6ef8ded04fa38a2450c37d07d1227e4678796913b0104058489b9b4a38d409a8ec4913336946c981231bc5225e8eb88be912b111417f48918eb20ef23f4c7e91bbd221e35386a90b3121c637991d70daa1eba434c3a308952166120825690a34f5413387ae909f01bc135484b88f620961b490fc90270da405d46c989061b223f5c26722ae099403c86008fd3373c13b8e288fcf11141de47e188a21e4a3edc7730f691f660c983ba8f9b1cfc17547c58e5e469a364c72f0e5a1b223e1c04d0bb50626035807303c90616169844a800b062400281848f83183c30d85728f230894366478d8c1a4faa3c5c2d108951dfe03580b48ee307ac0f3806d01691db60f6837f222d1cfe11383b48e6701e413447298eb20ee2375c89b0dd51c6e01181108e3319d49584253822e094a06fc4450876112406f4713888a10ec1db4711831600a237ac3810e7d1b8e1db83b9009e091a366c37f00511b26232911722660e0434845d78c7e130c2eb85d88c071dc430146c786661a6c19b46c18a6214cc16c46bf85a60cea351c6130c3e270c2b846a1809a14aa06fd13301be112a34dc07504d50e7e225839f05fd1a6633c86750eed16662cc83bc8d2f112c89982d10d2119ae232866a8d1b01e4468411380e6044a338c465073e4af2337c04d09ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12b484280231fe20a94150829b0552418c8168fa32166140c853806709ea12bc449800b00463fc415490b3095a4214281821d214d03762d9885b274d019e08d81531d06121c171835b22dd00ee3658066804712bc256908509ea1a0c33d8023214e140c37890b2804712bc6a4889309ea008c0a68180804712bc256908501ba3e8c01f800b04de224c00a80231dca00ec83182b5057640b485983cf1012460c8b788891d060b6c172815301ea158c85a403b895e3b9403180dd1f46002c137889309ea007400a8279205a055c15c80b321661b1415581db1e4a00ec3fe811704aa485418b90bb216e1e9485e42ab895e2f0213cc4af1dca03747d18893061a272c13c812b120909e61fa84af02a63a0c24382e313fe46ac4d940dd895e12b4842800b11260abc15982ab20c642cc8168503214e037425784ad210a002c44982b32166140c85384f5043b12bc6a48181a17a216c2d840dd829a0604772400b89ea1a0c33d86f709c2037400a801d09ea224c05a86830cf612bc256859f1f521f8c00590971fd209f4032400b9126005400e84f5016a12b43f18b05029a27ac06e867b0d0612bc2cf8fa909c202dc1248387038e128c27c90031d223bdc10e8069127e09e483a81df093e0ea47ad90df1e4e171c005493f927e07c49d781db1e4d1f8e00a80dd003a19ec34184ad095e167c7d484e1112613d405b80b5210a42cc7f8850304fa429c49f89eb029a3a0c0f88f2503b62f02270c015003a13d444980b5095e12b45778b0d210a40b485981570a06429a06ec4f50d0619ec25784e101ba1bdc85940dd895e13847d184ad210a00fc00a801d112613d405b80b50236140c85389eb02ae0534741902d1dca0b8c8b780bf10021f8c06e81f11e4a076c0fb8f5489c3005400e84f5112602d425684e115de2c365828157207a13e481144e189ea1a0c33d86f7002a007444984f5016e02d408d84af095a2c144f5814d161a2fbc27c8bb51f363b6c01b80bf05c645bc40087e301ba3c8c0ed84e097df1a0c00e84ad212e3ec47488ef7007e02fc171938d177a200480187e3104209a461c80dc961b224c00a801d09ea02d42568b05029a02dc5868fb1050a41d40ef93ae97bb12bc2568bd309f22ed4173909897a73ec417290da97670b8c7494b0d89f20a247cd4b05960a423427c90c2960b13f427b909695df13d4341867b0ded22d681184fb2059224e25684af11261df45824893895a12bc27a86830cf62c343788e1890b712c4259865b1017197431046c3895a1b0a3f3c89326711df627a86830cf61bc2375c465046a1f9c89046df86ce43ea361cd3922391a8605686f28bcf195488e458180821a822a7d0430bce3d2a1ecc20704022afa1e9cb4103fe30120dfc3d907a5066e33a8d2c8303121c5d9417f830205f457b409596ee2bbc0bf8ac480cb046c022809500ca13d427e908d02a6055c0a68e7b20463b6c0cd8fe90a9e06fc82c454f9db647c427041bf9db606fc270c1f71ea506fe8b5877d213d066e022830d079e202c0fb88211ea6066c8f8909920b2504c243938080cb1b9c26c80650a42171204ac2ab20460abc82c829b1fd2046c04a84fd211a053476d84870a9d025614d8fe90556408c157905900ca423445a909b0efa427c3d290a080cb019405685c480cb055c81181531cf6053476d926d2136019436180450236171405580950b521b7c7f4830d079e202c40781f71042216c7a9819b09c242642f293bb037e43ec2c046df9a721b7c7d482690d261acc1859099033620843754bd197a204f40958daa97a33b1c0928de497871abc3cc923e977f176c9eb85dc96632cc45df8bc19eaa07dc7724bbf89fa4eba598cf5703ee3baa55ec6550b6126865cf86e918311e7e31e879e8fdb017413d8186812f0a0c02e80968fcb013c9a1413584d20faa071c27f2511001609881f103a6038c00287ed0fc902260168135011116062c08abd040a07ec59845a18a821a744d085a0977b1b4413884bf112600ba3cfc4630f3d2ee617291cc976b3a0c27c8e7a8c2b18e430a4bb38256153a5d6c2e51ca90d6e62e835a97571ad45b449a58332126c0ce45f795661c3c55240978d8a025a1d5c3ab134908be2fb8c3082cf12fc11787e31015002e0b3800a974b0e44172822c97470e448484a45948a2fd25c9c61b0c2217625c7cbc70e1e307a534ca6917e92e365c68dcb1bea09cc6ed4b8d971a0a2c13f8f70971b3e4413a8fe297170a441458f7e96df18fc2ec4b6d9f5e43641c8907296d7055c05d498d8032263230ac5d90c2a19823cfc7bd0f3d2da631c910096cf5114972871c96c3118c3de849c917322e43f047518dae13aa38ac7150ea21e8a5afc7b92365172e960874d0b95269e03a89a68bdb193c2f640ffa6e603fa537c47514dd2d7622480010e1a10f41824ae380623eba2a8c62d0aa125562398efc84c325541304add95ba2b8a42cc6a910b12a2e6fd85031c312a165428ec11df60c3c7634a8595162a147e84ad3841a2b4a5acc017001a03e21bfc18b06fd050635a84d6825b04fc0968db2825f38540928ef2824322640938121025e365a09dc141027636325a9c017001a03c2337cb53206115a62b4866e96ab45ac2fd470b85ae1c2a547ca8f16a605046d545998b3213425a9ca8f1dd52c1e5828dfb160e3862233c4670f45) (ReplayFast.packedGroup 6 0x215450a80a90e3e26e40cb90811f223c7c1ca8bb992922ede0fd891a90ab2154345867d0442087c38f8f911fc609c480e48558d1619f4347897513261d6c3a3871f21010e4e345867d0442087c1c98a150bce24f44c9896d09f3260c46687d30e3e264c31b89750cfa1a3c10f87470eb60e3e8278fc5071e13e21c9c68b0d0a19f4347871f13720e4c05488548727004c01281971e52087c0ea891b071e0e4c7e240818442087c0404bb5800244cc22f80130042046c078867d0d1e1d6c5db8bb5026e2c2474e4bb78d1619f438f4bb58cfa1a3c3ad8b09209d2e2e3a3896a961b004c00d802101e20022581c223044a118459a8b0308952c264ec874714552c164eb874714512b4e483874711d927de56989f712c12bbe14382711bb92b6656c8df103aa36da56cc1d903a63c7255bcab7039a074c7804ab79b6e07246dd4a3d8c764eb214dc1fd12c9047e08f829a944f45ec9da4a218d0a006c8ca4a1d83b61d8a4ccc9990e8e26d2504c91b0e8e24e24eec999122a05f44a049d392ea1d1c4c9489993ba1d2c510413b8e8a274a051c0a3046e0af2099c6d725d1048644c8121027636a40998e38934741dc3bd90e48bef17dc539490580021c344d14337866e241419849ff802e003407949f583560fec3b38475222927ae0c98b6893ab1e24317883c8b17136c2c549cb8d5245420cfc19f0f6126ee3b7876b0d2126ce32a87bb08fa1ec24d6c0a903d526ae2da85dc934b1d1c20288b881131414044470180b204940ec80848db726244d5822913a91a760528099005112f613d926684571a74282822b0979002e06080490015067e36d87a10e02067a4b4c2cd227a10dc18044f18da613c2097c07709d904b6096812e92b3194c98946638c76169c331493f835a06c407549318e06031429b400b8016440a487c00b15b11a5e00586968e9f002c3a7479180161e42366c00b0d991c4600587108cd3002c33446c980161b2206fc00b01bd180e005860284c3002c1304905801643da469c00b22c1233e00593ec9127002c90e46078016181a0cfc00b033d1a4600586908053002c014405b80b607440424579a2f619fc29b45778aee3bec2bc90b68aef15dc2bd8ee48eff05343bf488d80e24c322e5c5b70c5e172a444c04709a121369c985fc89bf1c9491e85da8113137c426808881eb03d44d68b0890b71d2c11847e3806228ca3bec04300da076c059475588fa25420bfc44508760ed2075c00b01ce03aa04ac17f012903ee00580fb00110f560089254846707ac1ea81e4840f081c1198e8b0a8239ea119c5450a8e4232103d0c51d26150c84c40f58402081c55b400b81ea002c119471b859a0d8419b46c58caa1eb2361c4810f651a8632b93b48b8f195c2fd40f581ea171c513469f88264662344c7b9235d0a463448f7f1f220a446e546898d1237d4143901c8d132e2c1428de88d071fa413a828f2021179e93c85e7050a0a241388fe08bcf179c13988ce8cf711f43d7466785d20b8c819465981da15b2318c28704e20a246ec45e79f9609dc80d45e19f0e08667e1827d1ee903467bc821901a1009e1af8026870b0b641c245c7840225a22d9c659176e22322b1c63f0bc1158623e844a8a9f18c451e44f985c607d2271c7b9017513863dc87548773117c1dc44b38e8a12ba258cf831ee609ec6e644af88a24f92256c457224a4b02251c0ab03d5127e32085da84c7098c27143b986fa104c1dc4181854a09aa005c00b030109e630c86608017002c341867b095e12b413c86f086b716a437842ab88fa2692150c2a1026204f473742a19bd204dc6ce411f823e04946ce429b9b5e04c471f42798b521a84291421d86be452a005c00b030303d4469400b895e12b400585a90a4103d607a81fd12d103d63dd80f50cc9002e0058a0881eb002c50485a9120903761bd89c280cf153c81640658ca617f2013c47b23d1008e34f8bb8801712b4011800b0efa2c12005c77d00150076172802e802b0b945de400b895a12bc2cf80150046002c137889309ea007427c821d02a6055c586806517ba0c0c4d9401d803a008c77b802703024372013c01521b6007477b84ad212e12bc2cf8023001609bc44984f50d121a0c398830b004e046c0a98e9100ce2c3401c82e70a8e400c368816680cf09bc15282a1053641d481e8fb117a600bc4008821090e0d4a013c5ad0b6218ec2f3401d803a224c0a6871a802b002c44984f50e1a019c00a81530ac6037200ac0150ac2002c386806709ea12c42598621157a12c400a85610966002c3868067112603d43108027003a02a40a6877d0cae06f49d740f5802a002c38680670046224c27a84af095a1b9c27c8bb501ea2c3410ec4ad0b62216c85040f58ac2008c27c86c3112612b407a909b0f52428207ac4ad01ea053476d81818b06287207ac1371209005600a800b0e1a019c27a80dc80cf224c25784ad0b3e0ae4000401581ea1a2433d8721002a019c7dd40158016224c054802304de009c00a84ad055e0acc11a8197030213e40324181a0ea3a4479381f103aa243a07ac6890cf61c8444981570e3a11a411382ff0e1a224c0ab80010d1219ec38e8721001602a401184f5096212cc03386670b5618f4310865301ea136c4dd895881eb24c410289f480cf1c344498157000213d442d85aa8047002c1378893095e)) (q (ReplayFast.packedGroup 6 0x88c11284630896002407c8b0d00021c3417b8221043e009409dc8e7058224f4040c2011315009600084630932184c38687a30cfa1a3c3af801b0012187c342814502a62b7c26185c522f600940ef8b30804b004c00d8025016e10640dd8b3080cf19f434780810726066422f849300ce1d6c3cb8b09126a3cc446a89d880cf02041c9819908be1e5c24989b103e61a2c342867d0d1e10943ad81c90276177c9478067121e02ac28d88df0cca293c258821712d5072633e868f0eb61a14009821f0042084c07880ab0dee263c4ec822911b5019e0cc845f0cfa1a3c1c9875b084a02044d881f30d0a006c10f888d00ce3e740a981c880cf19f4347875b043e019c2b381c880cf109433e868f0eb6106c0ef8797043e019c0e4cb090425019e342867d00261a3c10f802101e2051405584d50bba16e43bb806105ca019c36d419993620e4c04081f30e1a19f4009822300361a3c112802108961874309861f00122c3407c81530ad606643cb875b039202ac96c84d48393087c33e868f0eb61e5c386861f161a006c00481530c26004c01080f90ad600941c78841037607245044841883221020e4c85505ca32940e48cbe90ab32a40e48cc290831a14110821f251e070c4e941998cfa004c00d80250d1e089410f841f084202dc261819911211e5e009802503c2065a1c9c9b109320e4c10f82210c63179c13782dc89f328ac258c70f14210e4e04081f308be263c3478a1513721a1433e8013043e008458486f1042602b4078421384260ba41738f828427396c1728e70810307cc1098393010202ea171ce5f1b2609d4726408188be0204171867d04421a3c10f875b071a25b482882e51f910b8e110821f1332274c45982e51b9e09ec7ba40818cfa004c012868f043e020490b875b05c6266450484b11e260b9478d44b189620b940e98dce8963074c6f642e3843e41447e482e31e610e4e109849c871f00940098197043e347465d8ced05c70b944ee421384460894109844b043e0884473898f04261264009801b004a020420c9217037646f449a42138926084c10f82210bce2b0c16ec6850cfa1bca09dc8990e8e04ea109c4931586263a0f9c0012266113422f81f30426124c561885515860b8c4b68993071e1a2c33e868f0eb613e416e42e38d1619f4110821f05c50e3e345867d0442087c4ba82e38e3e2e32109c45f089a084c4ec867d0d1e1d6c04082dd161219f4347875b0102088410f82e312da0e362588aef1fae09d46f542e38cfa1a3c3ad80bb083602041fa838f132625e431b837b0f2e230c464882d105227144c3820113ea0e4ca02898885bb25045c5838f1279084e05d845f0cfa004c012868f032e1d6c109894912822e2c1c7893d0832252c485801b004a06ec0d18dbd03a63c0a109c45f042602ec1fa844d05ba10645db81fb1272282448e86370f2e0dec46188c9105a20a44e28929280a27d449642dd8cfa1a1417186f30442087c16e863111590b8e0fd891085bb117c33e868f0eb600940098197043e0b744ba8993122205f43a38f1085bb117c33e868f0eb6009400981970442087c44f84b1141205f416e421381760fd422f844d0cfa1a3c3ad821308320e3417188410d1619f438f90f4871b275c4998b0512c228a44f0817d0c6e0dec52142138d1e19f422f875b04250b8e1c6894884270b8c22f839304260b74420838e842724f41098910871f088410f838e908328241098b8a8727088410f89d7160a262c1c7c229096107ce0009133176a117c22686850cfa004c012868f043e0e3c249839303e60aec3ad86f70a3e02ac332819705ba0b8c4208933160a262c4b0817d04523c42420c21f10de084c420893c90df087c488884184523eea171c8e3128107ce000913308be2ed4226838f09260e4c0f982e3108221ba471c9af04262452437c9b512da19f41108013004a1a3c3ad874710de02ac0cb89dd1e2a3c6413e8f2c90df25b44ce86e921e121061fa868b0d0a19f4347875b10de02ac0f08a67108224f44c989790c6e0dec3a38797118623244168829138a261c2ef890f25b216e44fa898891b7088410f88da90df19f4347875b0442004c012821f032e21bc4888a090452236e4838f8290df21bc10f8229113e05f45c58fb6913f088410f8f071e0a09f4787484184521786110821f0bc10e36109891a85c7117c4ba868b0cfa0b7405589cf0dd21c7c110821f1f7a4034138904685bb117c5dc41f3800244cc22f8bb5089a0e3c249839307ea004c01280a90832485c4ec867d0d1e1d6c0009133089a0b8c0f982dd043e3f22171c941136a27744cd863706f61d1c52141f383e60b7650481fb171507ce33e868f0eb60004899844d0d1607cc38f904e83e719f4347875b0442088c16e82e31d4205141988f31071a23544858939123a24640f9878908e6210444f48d582fa25921c9c67d00260094347821f004203c446d88ed11c60e4c46f8425242e23543ad8ad302fa391c78882e31e31237e476867d04421a3c10f88df04521d6c5698f87120f3f0413e8f72872723b433e868f043e0aec3ad88df04522b4c7e4438f802600841c980f111b623b41c788df081221521c7c907130623343e9863711c623b4345867d0d1e087c50a871f13720e54569838e872b3e4480e82e31cf10e4e345867d00260094347821f0726) (ReplayFast.packedGroup 6 0x15b626185a5172615b231ac4410199182e20d83d08423084451245e9849e069a285c6392845084610881fd12cd084610887bb2762240a108c21113f912a631e87bd0cc108462548211142512ae2d786f089531e5c2d382091205129e3299262894b088401084cb0bb5084632a86910eba1f443db8a2d0f1219f450389670c6a129425584a70952163450d82110c9a220c440860b10be230c43f91110a161de42f4471189d613b433a800d09a508464b387d10f6e28b4108893714361a4431a86510e211f469e98691a7b61a423a7c4d30ac11c7e3a691e6895f1d1c2028633095d1a465168691143d0ad615b82b50a551a761be84170a7d19f69ed869d0b52168c2c687d10cfa1d3c102871e8d3b1a7433247d18d3a19f410186650b52242234ec67d03f619f4102869c8f2f18ec91d471f8f2e27f2347c88111e11a1631d91628c031dcc300467d945a1a1434786910cfa07fc4ad467d8d0a19f438f874f8ca2286a38fc68f015a168c3e887118f1212ac254883f119a1f844248741144627ac4ed468f8f1212ac25384a90d1e1c443a7858d0b4616a43cb89e913ca23bc319871e8f2f1e5c3e8c6370c66254a3cbc789095612a444187d10f2e23ec0fe89568f2f129c254940d0b091d3e31c92cd24a227ca388c651142e27a43dd94048d1f1c44347471f82064e6444147118e221eec4f74711894a12ac3a2862f0b9221d446491110d3b1eec4a7468f8cca129425390a10a1a42f233ec685125e24ec3479405125619f432889268d23129425587450c5e479c0eb468f8d1e1eec490468f83fe2432342c64f0956129c2548685145a1e2441e887b0bd21d9433e868f03fe259a347c68f03fa26cc4a7468f8caa26cc4f7801b11dd1a163428a2c8d171eec33046858c4619f4319868b0d0a195492686610f762792345ca0d0caa458a342c2090caa493432f85a911e919f631784a5095612a43c487451d6a182a334c7a50675198e58086628abb157455c466788fe0d8c20c9314838307048f8464985a60332318c6311be209d47c6463184e609fc6e34607809e27e2301c62f07f24f8a2cac30d00c609422bdc1451139004e009879689ab004c333419f8026067a258c01309a9002e009800a893b004c34e4495802624fa247c013137503ae00980ea871f004c3a7435b80261c42188c0130cd10a6e00986028443004c469421f8026233a10bc013115d072600986068053004c34840218052004e00981c9042d004e01082210026087c31841c983920084246831084470a1c6ef41f384f6373a087c10f04f60a1c75441c9802609bc01086850cfa1272040c6290c9216542d9401381020a6c0e4898f00420884347821f0026253450089f709620e3c24782bd0582108c4ef83f513720d6c4e6816106f603f43fd89f103e6270c4f640138042004c2308222891f263c0108221043e12c49fa838e862f44fc16ec2dd201a09d471242dd851e09dc6ed40218536085c1b7898f00420c5c16e8858862f008414d821706de1fa44c740218536085c1b6867d0d16020438f89b106ce271c50c86850e62087c0ab814b02a20c5c42b802110de15ec87982e91f8d008614d815102ae085c1b6867d0d160dbc4c780810e3e1254247885910aa187c0438571004121be77f82e91d71216642c821690af0a6c0a8814b042e215c7218c6310b31254247913290af0a6c10b8367138e041c50c43178442087c7d7885705d238e474783171cc1215e8688ff9062e3bb2040c081042d02fe05f8036896312c4054838e85bb09bc110821f05ba10ba3f4c68504de19f410f82210de61a0e34187e91eea0a0c7e148558c2644ca3e5c4650f950a6e14d890090830ca42a94279890609e211cc2391175208e309844a8f5b013c2ef479791a645923a4d2bb16a9190e32187a28e434f5413387ac847f08fc3c84715a2da0b1237bc79901c11b6e28683be8d3f008c17288568d130acc41141c1802200340e0466783da233c5ae45e18cae1782331c6671cd1153e0c1854e8bc306d451d44bd80ba12f22ccc0cf1209159e23c869e8ac318e4570417b857205ea2adc6430e29037e22080de81ff01dc07f451b8ab624c228ac51526110e2622c83888a232ae42cc44f98d4e21621fbc20b07ed135632b89bb0f61067e32b846308fa1ee40cf8688844b0e0c0d6923884472cd43868001044608942b0435b8d0a19f41ad4037806e44348e6438f83920e3a258c97b03fe24f224ec6f3044217841c98fd904ee412a1c9c271051240421c7c91f129902063dc808086232c0c009408188c60c44345867d0446089423e844b093a184c30c874906da0dbca128721127a198c040431192024f6c08d820b0a2109e632a87b2842f07244fd421383be17fa0f9c6530c722b845b481dd276a28843ae41c983fe25920e1c61304f106663178745117104ee3ae863917ad02b632a875c80cf0c5c1888fce804b148c15d8520802711f4009402189f226c200dc5a90eb9004e00982230036089403384630896184c0008b0d0e1a0bdc3d18021004a04ec24c80ad083e108405b40ad815a02ac110821f0386265209dc221043e04ea012c6850cfa1bcc885841f015a2b0a010c0670026008400d8223044a118c225800901f2184c000870d0f462c3430f86850cfa1a3c3af8025221616942618ade804b019c00980210036))) (q (q (ReplayFast.packedGroup 6 0xdb41b7826917b206fc22c872311ee0d9c5c686d90e662f6422c88f70e4629147c88dcb1e7e07440f4897884d306fc22c86c906da23dc391836f06ce2e7c1458245048619d4006826904ff27c413f8281052e376a13fd00d04fe3892145c2d905ba0a2c1468e2485bb37d4147907e85b33e447de82971b9506fe22c86c906da23dc391847d06de0d9c24b8a45037e2f6416c814b02ae0184a0b83390cee21c216cc47d1b9621c433c86750cee1cc433d94170eee0f8420d8f3f039a266a0dfc4590d920db41b3836f092e29145cf849111ee1c8c0df8f8502a2052c0ab8061236610ac05581e11342433c7958e9903e2132a0dfcd6708fa0b740df8317048a090c33a8677001e1cc416c83d70cf506fe97c81bf0cf61c1c87442dd9ace214416e913f048a090c33c8677001e00441c249f1a0fe37d41418fe293df2a2c70649ed80a2134a43cc00f001a21e24d4c00f135127a61b5872293cb303c5f28345173d116622c82990d910b46168862093bf06c44ef49e1835a17b24efc1ad043d13de27b85c493bb01e40f449db86da39124ecc1e313af02a44bb49d3853a29aa3e1cb590f85259e4b3917a8f8703e411087c293a3042c3a949cf870606349e442679fb2099c82944cb967e2d0c2c78b3881d703ac26549af820e309a1f9c77507e511664d78c0f169e11f43dc84590936274222cc9af181e50b44e78b9f17ea102452289af181e118c3dc879d179a2d3c22c847d067a0d9c5f282cb13a64e3c5fe885106f6093c66d881893a72d3c4e8c1fb15cd273e4d78c0f06de50b24e6d2491f0a05624e3cb7906f62df24e2c41306fa2b9437992990daa159a418c5a5158d17b605491128ae30a744188572899715bc2b884cb0a660082222c5ed235a29ba1c0c43f066f11141c08336930f14bc4c349b781ca087c43f809103d11cb611b819c8d9326bc607426188d20b34180913109061db412082610e5e1cb43648613071d20d63b38401035617b441a85e8908f1154423874b136d21de42388770a9d166e0da859a937750fc8cd49b5884643e24d8c091004126be0ff8b4e933b062c0c780208b7b123c2de425786d6108c12b499b92f2083a4ccc6530951083e1078a40932b28c40fe8ab4932718e4966498f8a9e21dc5fb498b8d4a3daa4bcc97928662b9a4c4c5b7223d1a3e2db868e930f1934a1d497b81f2056a4bccadb03fe2afa2eec6390bb925d610f830292db0bec160429b85361ed23d1c4690e2e1aa43d1496ba2f60efc54a49678dba45b419a48338a561b5c29146af92161114357431b90660c6a2cdc4810f6a166c1f942c5858a49fa1cbc433072d25960ba93fe92c3042c086802092b71e1c424431b88e6093c18d4957849e08a47ba49378926112a2c8c5911689244604f82c08adb117448840678ada019c762830f1d7d1c26384853692530dbc87e4869956a2b240c18ac484db09b42fd47098e12112a2b6d0351ff60c3477742998f720a621a1c0511251070631f856c821f077c0e04105821e0412162c34302360b12201c41108050ebe1d788688afb11942be457b80d615ea3d6c35f166d0e7e08d8936805b46ac166847b06be2d74230839e800b00b40024095838e0252168c2cf05a214da385d1850f590d0e5ea834317610d2629a870a858b0d241a78ba681670afc1628045016524d6000893516b9254e36b85fa929f0c4c86f494da08a402c1388fba8e43195c8d9872092970a3c7c34949808e135a01ad185006a0c024a0c29504f6404249fc295050e3f0a292d2bb0db2149249ecec70252379249dc89305fd1abe35783bc896311f4258493983be077402a887e8673291c19c49378002029c49ac70d140918060da8600893f16e424f49338d4e2742498c60f0c1a17f23a1c6570e8524be29485230d56475a496c6ab2521102e3e08b6e8807100c2058b7292570b3c06649298fbe49843d14927808e010c2ed426d84da17f2490c3050d661c7248fd16d27260fba48ec5230a52013448dc6ef09ad23c616288f1057922be08088ae8e7b112c39e8a530bfd24667ec904b04ee3e1a484c1eb02ba149a318c63112120a2c13f8f6c8c6318c47ef4915a67e17ea488c457164108761af82cd08c24ef410e490f8c1a185c2b9453b8cea14ea486c61d0e79242e9d48302921318c46eb46b3860a1acc17f473d8e7a112a483d407147d241637086d50a51144626786b50a21240e2dc85fb00f6498a480c77307dd18963158625165d23ee2ff85fb03664c1a47ac6b9060523c635686f091df011c3ef48ed808e01440f248eb80a20672471c5290a46237e35584d6811f0b3404748dba2da3fda46ad1850d562282469ca371471233e2078a78820704040818bda9177032429b41b985864d7c29341b7837206dc01048af82062f8244fcc0b17da1d145f4489d8c1e49a22bec4450af922664fc89bd0a4d224644980cc8bb326f493585d8911b45b49b9913c90ff06cc43f4883836617f403881e487930fe41bd824f079122069ea82670ea921fe0d7802090df224c225485f80421274a1c422384463dd242cc4251801215e4ff921e90ab18eca11467396222c9c1278af882e705cc0104211842219ca3fdc62f0e9a28fa3f4c5190bb11f461bd88ea8f2f18fc07584cb26151bd62de80288d231ad4267421192ce0804108467d88c650622dec5bd0de9) (ReplayFast.packedGroup 6 0x3eba040d1db04022cec0cf80eb16a22c840408b4485bb1d1c4ad419f8bd2096407584630c821ee49c78c1d033e08045908b29169a0b74589458b8dd210243c343ff8f7239f423e84630c821ee41ff8c1d271e19f40cf87a103364a048c087ae8ab712748828020898f268c87343ff8156156c26185a507a320cc1dcc6f30a550966398825923b50e661cc8a7b05ce2eb21cccfb3176640fa18cd3a11f0a07aa14bc29703d50b5605582970945096616a845b0bd211f412c839906de10940548499087214fc1dc8747285e2324414831907a10ee6075858a87330b542f4825901d6162ca1788c91052080457e874708b608a420483ff07322ca41bc841b0a7d0b5616a83b8888b1d2c61643d184022ca218cc3fb06f60c6216ac5e908c60964075847d07a22d7c3dc84251d3e1e74428858b04022bf459489571625096622282d501d6162c32582011692189c5a8886d04b216dc5a64259a7ee230c3c48259098d0b561008b49169a17a422280eb0b16192c3928acf05aa2ca420d862b06de02a45a88b410b66172c2c681750c4a058a315c74b0c962d040758b5115fa16cc20482290b1a29b47ca4625892a078a2c5c2011641111610084450bd2182c2c58b25168e0b749fe8b0e8b17114c23e83d10f7250b41fa84251d3e214419e8b2906f60b5458886730596342c40c44458bd203ac100860b163a2c6c58a87b9088a3a7c58c81070b1518260b481c485ab1d2c1fd82d489c31c3c60843ff88a608a41ff4397836a444a175c39705d5131e38f93f688e710241cc43ff87f228d216ec1ab05b90f5e0d689ce879b06740f6924280ab131c2ef87cf00a90e6e1608426870b41ac172901685bb11cc1bd864707f61d9c16e83cd0c124daa145c2cb05150d161a0834515d508361c28b1281d703ac3158629041a0e6c1eb84e116a10f5e075862b16650e6e56786c90c490cfe1398b5922e603e209ac18f014a07aa075c5e907b2476c23e89290842117c100813501d60df45a4819312ee443a075d3fb01d6162c21082011692064c25185c516522bf40d586e907fd04d68ed93fb0b1603ac23e89290e0e08042e18729067e04d40ba873108b60e6c1eb473184022c2a19fc5c3067d1ca638383b984022d4209ac37d12524fec210845f13b20ee439481b114fa04d2383c6c90bd11bb61068b328d930f4421083d88d83187c36046b3815e07a22ebc745184914ce3a28b2e876303dc06643a587620e9219bc2d31339023e241876d08ca0d84076833716ba023a19bc465059a0d8407680e704160c14359833700410e4e419852b0de61aa435385d681cf0b4c085853301ce033219bc10d066d086648c82190726246203fc09304ba01fa347c4ff216519be547893d0cdd19ee33d893f114d19ee825894b1bd915be4518941149a412a014c6ed0dde00a20bfc23b130205fa059d16d0165082e1b082cd08ca3182075c0eb04022d32075c5e90b1603ac10091db0a720f64210847d0cae1a741e88929226e26fc1b6872315fa2c2c5948861041503ae2f4858b07b208040758b408417093c2008fe281d7082c1008a5508fa44dc1b6892901d610841e8869d067f080419f810716890bc604e89b0852f002c0f440eb88fa44dc24d81930ade03aa136c8c3119620e440a83790e7e0bc20d4d15704d903ae32b837f0b7218fc0c9915f11060a5c07581ef035104060838101155119b60af939d02c516462c88b408bd308341008b328b17080458945718d0227022b7c49702ae07aa2a6c0d701aa2ea2265c745163512965508b86867f2d445858b2916922bf4165845b08e60cfc12788e50a990ffe3b384010bd220dc3c243d7969226245a8439d8e8a2bda1cdd1e50a990ce61ff83388713027c0b1438586822c2a19cc76703310c763b180490086056218cc39b062b05d40f5428b8c6e1e2422980db05164fdc46188cd10721f4ca0442dd86f611cc3e48f3c85b311dc9df42d593ea20dc3c140df81be0cca14bc63f09490a2e38780db124a4fda0b9c09d03c205ca117d2c10e9a060c1ce41bf97ea11643648c33037e2d3c31b836706da0dbc117814f0296051c07e8be508ee1e245e682cb08a62e7c522847d067a309c328828b092e1d1c2048849086a230c1bd87f9102e0c645fe428b973e2f945228bcd08fa0a2c38689d30f1a46bc3d88315148e1a0c33b9290845f1b240df836f173e0d9c5f2836d067a116414b85a502aa309c1178107092e1be44d084091dad0a5e364836717ca11dc4d784590d9230cc5a786370f120d9c5f2836d179a0b2c1b78a45067a0a5c067924907123ae424b8eac852f1b241b78b9f06da29140ad8f851d72125c2048eac845f16345e68c3317ca2e7c6138c1908a60b2c3c48477020e1944117872712aa0c745fe881b2366210c2c58c2e845f30646138a450cf6505c8d7822f185e183430b84db0ae23ac2145c2cb08a60bb440a8ad4850706b43ed41c1898646d4298856f117a0702140c62f0d1d07460e88dcd1f820a0c7b9427788724caa139c011001a07120e8c1d104ee0a3c6ee41d1a01e09d471341bf88b21b241b6836706de1c8c47b81bf173e07447c281510296055c139826905aa291447b87231cb23ebc7cf8543184109ce7c292eb0cda1d0c522806084d309a4140828d04e64032140cfbd05023dc2134d07f1f2209dc7f141d18d92)) (q (ReplayFast.packedGroup 6 0xf4015800909320124026814910e646f404b88d708260f742cc80950c2618742ed40978002311c65885a1195901d6058843d08f6126405880010e1a0204224843d014e24d45ae83010af60eac07d807300ea01dc04b83a9237a083a04bcb5d01de00043868449087a0c040f6861d0616280c4de8249032e16642b18693012e02544344097994e32d46238f79012d029e0f7811101620004386844908f601d40358b53066631648ee82f7014e0004386861f0c2617dc351857306ae236453240b18652097c0408367064a0d8c1af80d108f60ca405c80b10aa618ba058c43d088e02c4006898507d24ab40bb40b181621af21f4c5e312ed0346194832506ce111c0f7847b01a2097c89483e884bf125c48b40d186c60204215808106c60d9c192835f01a207b446b81ef21fe265412f840318a1097e0ec81cd198903460f790ff08561bd2040c08104be1084212842f0a4a0d9c19286f90c5e45142e2807700d603422ccc8e711ca003407d452584be109420d8081089211ec29283330d8e01d495d8acd0db2002402688068a4b10f4000870d085e097c212841b08420204224937f26e6171437c88710b3e345c4de8d7d0602339c17287fa885f10f4420887c81a310bc4de80d084bf10f423d84990652154c21e941504be02042d8425fa28a01ac03a800d0c32184c23d825f0a4a0d7c35e865f0c5d149621e849884bf10f489c4081887a11ec44a8499112a07b40f7849d07ea108420d842504be2584086800901f6033c024804d02920204473852504d502060f681ef093a50f4309924f288220643e78081108e1f4212fc42508422254000870d03da07bc24e8449087a097c010807500ee239444c83012482029c52c93350b3231b244cc425084207b40f7849d1131239647389f911b2316c626827d189d22560f681ef06ce097c0108073112a125c0e191dc8d7b1af48e58176912b07b40f7849d03d11bd635e8bd902ed0b5e418840f0bdd05fe0bf82d700411b3622c87be847b08f437a423f88ca112c366823f01d2225245ec405115f07fc2f741e385e2078a453c0fd286d221e2328886912b10e444a417383be05ca451d0c3216613dc84b47a188a24f722d0c5050b41173659081ff17d607f454485cd0f424ec2040c081138d222e04089e4837f02040df445981021162439c081133521c604089a090db020453445a181021682428c0811489210e04088f6906f0204617483181022b9a40dc081173520660408b788ff702045b147db81022c7a3e8c081172d1f3e0408afa8f93020461347c5810230823dcc08118551ebe31d86608f4302043dd8bf48f3b3b540fb8f4e8f2f07ec1028b3287130dac1c441b78ee606da3c7c63510fd1dbe3b787c48f1b194c342478782c6056c1b2808a8f0b1a9c98247838f062bac06c8af48f07035406b8b5a8ec7120c9ba467d886e3e92331c67d0e3d18be0408b9e872b0cf41ca82e505ce393a2e4d39109da497c296ca7503c90dde2968377095b07fc202c081169d0f669ed846a86ef0f640ff837727b62d421bbc65508e21d8c3a3878f080a0ddc19c8b490e4a12b483c834b083a2bf21bbc4710e8e1e3c16d875d0b1a169c2d48b4516821c8c2e284db0e1e14bc53b8377019e42d419e85b28b0b02ac37c43d987b214b60ff8b4c87b30f6439984b583fe2d421ecc76303fe02041ec8b4e86732d2419c8b2887b3113c2c283d90b4e2d045a2866316910f665858747089e1e245a4862f0b6e075c14088c3119214b443a85c9096a19641ec4585815a16342d385a916822d1459d86330a5e195432784db1092269446187650ece219c59485850902448a32cc63b0cb11d8e0ff8b208e9b16a491d473f83fe2d22399c08127b61162398c89f04122a1a394c7430a2a1802247c7a50692123a38fcdeb024a3b32189c94f0e82222c18990e08e2f1e9c3b98a628e0f27bc38390c30a0a425a383c5091539115632b84548ddb1bb45cc874716ed1bb63a2874b16f51b260a1812b1de119f609e812b1b6119ce0408a4e8cc714bc140464d960e22845bf42818c9e1e24140464b81022f32323c081186517360408bf48a7b18bc3a68873118a27542e6853d0ff518ae0408bfc8c530204558462781022f92312c37b07f64f022f7c081181d06de0db85fe8bd31ddc3da4101915e04021eccb49168a261c5a041bd86c61064a018a2e81030f6404091da82030404540406d80da06f218dc31b07f30fe43e845bd84e623b22d9d25f09da161e03b8158879311dc1e4456d835a4c5a100c1e703d2024411040818402020228ec5e1084d11563d285fe87031e9447d42998a5e161a040c0810dda0b54594829908c20db45a8878908fa44dc590856d06f61d1ca1788c31192232c4148865280211d4113883905920bfc18080cf01da1c345a0851d16890a6604082990dd909861b0848304161db413089610e1a1c5c1c08001222d08be22a822e8b4b19342f7459188be2712261c62f13110ffe31793e284af08d412b4259801a0962115c541045501fe086807e872719e42de420b81d2082a16ac46113b509660088796845700cc11540eb91522e1a040c201161608048ed83ff0c521e3c12c80810c9617a407581c1164216442d941c1815616941c981c106de109416a883087271694261839287ff2d4412c80810bd20ffc8ed419f8cc6) (q (ReplayFast.packedGroup 6 0x454a0c1c481053505ce31e87a2814321cc18a81fb166500161b0836d19e20284002817306d60db40c181cb048230346048b87106a2fe420b81eb026a07a40b481b10ab6224c0f787ca84830db40c181cb03fe0a020e5c465039602842d48665000a05cc1b583610ca6493c1bf93ef0c1e184c31e82590366087c0ad89a911260a640f58241089615f429d918d2502148c2fc87b4848311943d385fb09ca090418380e1076d0a660ee82990bf61394167843f06f209069af824107710de6232830701c20ef2167c4650ce21ed4183871926090a663d385f90ce214a4443929084b3493c309860f06fe194c232866503ca44b42fe840d031e139c3d3886e830702840e585a906d60db412c842703060ddc0da82658ee610320c1c36d000a02840e5836b04b2109c1fa85cd0b520cf46048b3308ee0f940c191271386172c91d88c308660de4606860d0ee6205c2cd4259839602842d4800502e60d840f581e902d229d40ce821f10f10286002817306d60d841b681cb04b20ce41328c0318122e1c25b86f923a6425c35c84d10f8e133c550800d11da07ac33a83dd014109960ff840304ca072c002836b0ca64fbc19c85110e7e07fc59d8afd096e1be4374909684cb0dac1b0833d06da05cc00281cb06ee0b3c4a184d90ca64fbc19c85cd27960e2c14c924f0e0e18f426888ed036a07fc132429988e21734227858d095e0fd4244884510ce07fc5898b450ca2041c14c44af83d607a40b4819d009e22840ff8afc87170dac37c42cf86ee194c9f786f927962c1c26887c711da14d40f5426596a22c4c594838b169109662d380ed147a0d6c0ad89a927d100160028193037e0dac1b0836d04b20ddc1328bd5180e041c32a801b18061be48e98ef684cb00140c981bf0c72053c91d4259800a09640c9836b06da147212cc005032606fc31c818d032205cc1b58361067a07a412c837724a216e44db887f036606d42d385a9059e099437c85d9114212bc5c8815d0df2064c583917b27b615c2257d3a5060e11a419c85cd174211c42574259800a064c1b5836106da09621f2d3db182109660df8639247616a40a786f9180617345c38bd5180e474c20481071dad0016002863903950016002874d0395001629284c3000a09649ed83e484b3169c12c43e582e607ac29284c306d614f454d83e48a7b0dac1b6852509860034002817303d6079437c85c501d214f4139841707ba0ddc8e98e91154248dc793453d8df2194c2dc81b5084e119416883070a762d9c8bd885d18b10f964de870b0bb61ce41f24535836a109a168c44905a1001622c80048a4b190431c800489871ccc2618005837e0e1c2e1817306d60d841b681eb03ca105c37c87bf10e220ec7148f2f000a2a6c341862e800b0b6c29c80ed000a3a6a261c65527de2efc0b9836b0eba1be40aa93ef03ca186c30e85b92722149423284c28a4b05cc0f281710eba05540a7861b125600840d881eb06d60db421344c383d62a6c2618307153e174c25144c38fbe128e58385c482e7072c0b981572799111e9f484d12212190a217c377113d104e30892fa881b2274927435b8c7626449f741738396055c91d836b0156055c0a8814b0396199432a875d013a0db4308863b12560d6c0b986f906ee1c9444f8c0323a6437a1adc60f070221fc4268611113a1e3c3da41cb86da22f20b9c09d01221e440ab836d039605cc307923b1179072e19c809d01221e441b580ab06b605440ab8465076a072c8c2820688070db414043e9859e03940668535124109b622e83390c661e24421864b13060b2c06d88cd12ca09b21e9c091013a054c0a6889105e10a0659982811699080e1e9820305d608140fd8b33276210121e9c20503f62ccc0fd83c98f7610121d5cb490e8a2d421abc08313250ce619c848507a50ce65a087c5180a07f4a1982ea83af075c18ac1ff040a2afa0ebc1c703fe075a140c20503af10149ed819996a210142f28abf06ee06641fa840d15fa02a40eb910f1691075e05481d7119221d418a84c2833317941bb84510c9e11c419c841706fa0d5c5a485b703ae0a040cc88c30eca1fe4435848107da06840fc85eb0afe2d121abc5e50326128c0f58b3b168a497c4ae43398bca0ddc3c4864f16520ce40d587670c72064c91d85a90b4e2d1459d8b410b4a18cc297887b117220f43a089aa864719549f742f788b2191a175ca550646290431491e305d60d5c557864f07560bdc55983e90c7618e45528aab030616dc3fb853d14e620bc230881317f64e3c5328a7f15224c841e443e98756507c31443aba3c61eec31443578c52478c329868b0c52478c3dd82eb0c5218e48f18323148226645598aab0c762a943fb8a7308c2060c409938f14ca180c548432383f6295217bd3db0c510bae2e6862923c22a5ca1a8a5503f62902042c05f01090a5e4eb81ea84bf22d46f242259bca40b4280903c841f1be483a4197957223d20bbc5530a9626ca088c145052d03be42789dd04d503465c78bc8814f19cc05340b983da08941918282814f029c31340b18c6e241a053c3670c51025e3f987f1102a20a417540958552269a040cb0b10c22d0203ac5f705ee18a201ec0b1007a10f443e91dc807b01d4058808103da10f44b0810d007a0024517804911ae46f44394075816202040f6843d08f601d408d8961021a) (ReplayFast.packedGroup 6 0x298424b8a5e814f06740f2409782221732047c077133a2aea037c5a901e90186130806f16a2023c19c808f04c2120c105876d12c20b34002833108ca0fa40308027286601bc5a2807900fa2ccc319852f0f1219543288097107e16d42fe8280812f114446682810f2608141d5874113d621ca037c0270416120c3b68961059a00141988261011e11941f4806100f201f4037825d0e3607ec0b088730b52171401a8aa3160e13c4180406189aa08fa029c0cb0895009e10091dd00a618ac08385cd06f606fc17b840508ba009c053878900c2120c23a8333059220e44f340618c4e041c2e682f7080a449c461882d115e041c2e6802700c2014c31584250c5e0fe43b287670eaa20da013c40500c212b42f7842505ee041c2e6874708ae014c315837b037e037c01387c90ca211d439784830cae029c3c4845907ea18dc0cc8c1d17f610ec325885102fa0cc40588435104e03f4086884305be0b843fc8097108e07e40ba87b90342257c513419985ee041c2e6845700a618ac1bd81bf01be009c3e4865108ea120c32b80a70f1201841fa87a51386449c3dc88c324c61fe441c81a103f20b24505410780c2108445e402780c220dc01384210331009e41b80df014e01841fa80530c5617341bb85ef084a041c4538026820f014c31585cd05ee1d1c22b837b02fa209c41689f481bf189c393806100a618ac06f87650f4a041c2e68423084218bc445824f07ca099a083c06103820e1c0df806100a618ac3178427063648a432540df81be014c315862700c211643df84250c5e093c17b84210b9a1d1c24b80a70f921ea43d581070e324dc43ad88971fae3b0c80789a9051209247b940df8c4e01841fa80530c56037c32b87c9106e041c0eb94370bde10842e640df8f6211f445e40a780c20704053845900c2014c97c93d501be20dc32b85750e41037e06f819983ae17ba06fc053014e09343158881106e06ac0cc40a780a60184053862b08ea093422c83f503c6069c3b288bd084217341bd83cb105e231406f41e380c2070621288bc81bf037c17b41a78cae1dbc9b292bb09061ec48d386050f7e124c19684211219029e1268837014e066617b806107ea014c315876703ae069c2f7882f0842231406fc5cd224e1012053c053035618aa030c405115e018433982eb037e014c31580a706ce0dbc31780df110211bc41b8193106a1ee206fc0530c560184053867305d60dbc317824f08023f7a043c4830622037a030c8bd00a618ac23e84e30c8e101422e867305d60d8489b85cd06f6449c3a383fb07c623240ba8829045205f2029d1dd05ee101431b81e3033211e41b0864b08b60184313845908ee07ec41880530b9a06fc24c84390a7e449c14588371186232419c87f910ea153c3dc81c1278607cc31787c905b206842f64053880a07ec418819900c2189c23b82f70c6e078c23c83610c960b2c22d845906fa117c87d892904da0cf434e86c1106e021c38680530f7215243a288c9119621d440a911b02ea07c43e64053832618fc1da894511e6014c2b940878d3a20dc0cc8479125218bc87d833d08be0df417b84050c6e018431381e306c2192c165845b010e260c46488cb10ea205447482ef05da1d040f8822722361cac0c987b8833311642f787bf040a07fc0cc825a83c70a0c0f185ee85070a0c175848507ed0a0e22c84850506081441887bf23660dda141c417040a20c212dd1b3106d08be560829905363812114c4251359088e16392cb057906f63a58b4a82231d1c22240f5860e02ac088816080c30d9c0de80bb037a01845fd836704461b7c1ef862f01ea3e144a641bd837a078e20d8200837b0d9c23d80610f4a274411181bd05ee1b7c24c91ab08760ccc1f381e3040320c40fd840483c721442e68405045e08043dc41bd86ce0fd405d81bd0dbe1734114836708f60fd424c843b080602ec17b806108121f3c89388c910ea1dcc3d2881b13a20ccc2a783e70fa20f5c11081e284531b7c436422388320d9c5179403017501864d9806083e71d1c2c5879281eb15bc5ec8223116609c40f9406181ea018420d81fb106103d64d9840480c30d9c05d83c906ce505423180bb00c21eec323406181ea0d9c030941508762fcc07e847f08720fb40d0844d017646ac33386df0f761d1c89388c311921fe44148229086205f2114c1f90c8a469a0bec62f10a211ca07ac6df0b9901861b380610175039e1ca894680c30d9c23f86df282a10e423083eb07da096c19789cd00c2039c3dd8283063a18bc07a8831082208a42038f0902fa1012208c1fb0fb50a0e24a828305e20562030c7bb00c10a4619c8b650e1e2e82030c47f282a10e41f5825b0c5e0d9c36f847f282a10e41f5832f08c2096c23188430e460fb403092b9098d01864e68843052210cc03085ab01561042219d01d20fe0a247c840618866018414291a8886706d4208c41110e5100e23f93c487cb00141b8409788a6025c0fa438b87161d3a1dec6cb25e50ee63528230871715840288b6886f33a0c85a854721090db69808660812b0aec04a8fdc827325640b793b481b33a5409c90c881af035c06c8b0a8447088c7ec436b88ca0c0c35782fe86c3001489d4307815616a40b142cf8de620cc37c429b89fa386214cc5090d1d096638c91d68483169c32c4005800a0db405041cb8c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x487c23d913716c20874121845704e2026405d81e7038a1e3439182891f5e39d4746828505210a26329811b0a3e3e7432e8621288217d4392831284e30cf40f5828914c207946c785192342278c6c88d9f0bbe09c437644578542062408d921f086a04dc09e912b0df211146cd42a18236009c22b833d022a47ac52e847b226e142c0ce4289804e046c19e8a611b36168c08a8a5d08f62d8489b833d043a1c8c12182a11b1e0a24148445788ae10d40a18137025604f4013833d0236116c2318467804e10d419e80991801118e6c6845d9b52168c9cf80f688b704ac09e811b284e116637c84451b59115e0138019001a1134a1a819c886b10d4013445394fa0c4a228cb690b761772227d1eb033911362858026888b162421fc1fd15f910d619e88588867424c85783891c2910c615384308437031410d4431856225a2215ce0909ee384a208c04d0abe488a104c209082103c616982cd01e110460fe8b2c86a3108c04c434f875e06721a6c34f06a20d345d8434f96ca0d3c5c3421b8aae14da108c21b0d96018c37f8809102208447a24409882615aa203c5a3004d10163c680268803011c269867509dd0ff60578098854b01bc152412fa4be04bc0b042ed96b2056a10cd433004d077e22e845b16150726230938e8133009c05a840105da026405284210836077c0f081c908fa154c4d987bb080623e493786992516170439d937104921274169844b092208620e4c027016a100417684210836077c2a981c9136648b43dd8655080649bc2d193950e764dc416f83fc8807154c91694230a2a183c0324401816a009c42a8027016a50cc05a80270f764e9c01343fd8e461c9414886ed21c90fb644e882a85db07bc0f6849c842b195401340b5842a02d41048b32816b02d41754215816a0bac10a82ec85c3082417042ef87fa2bf2132c04701be1342106c20d03fa07fc553420d841a08242998c10841b0bbc3a28a5681bf18e45df40b58156100405a802703be109c3948264816b024404e80ab07da009c0ef81e107ea4f6c32a840306fe0bc40f7840902a6053420380df0bfa101430d80b523aa0fdc238833907fa1cfc5a8820d0c5a12ca204c0ab07f1101e32a8153029a4c1c9c9942b0c6a1ed2202c4030156009c37c865503be17f40e5814d275d100e0558401804e19541f6925f08021d74444840305030ff414044038df2228a200c0ab03be1be40a68281275e0ff60ff91d487f7119418243f98ca6072c426840c835718440d543f792c219221f6c02706460f921f4c323004d0f9617583e384120bb206fc65301be4ed2130c00504c1023627a808c87bf141c2e243cb8b2e17121e4c58f0b890ef628285c4876b140c2e243ab897217121cac5010b890e4e27f85c4871f13f42e2438989f617121bac4dd0b8908fe11f8a5c842f45e410b40758e1a01d21adc5a706b506de32b81b686e3057c37141398ca604e20cbd363032d0dbe074838880c7018c1de436d8d0e0e4a1b3c15f071d0cbe32b876e865b057c233432b81d226da18ed25f0ea208ba12fc6ab13d9037e31c8653094e16e45b486e10bb645ec00680de844b171412f91a504490c6e93185b912290c461b8800506e90bde2e6826317610bbe52881ff15250bb60fe8b3285c307f45954297a26e117c0c98421087e0a5a16fc2cd08c211ec22542d99c0a076483142cf8e121882165c65306d90b263918291023d0a968c28ae90fb2173c3ab84d3124e443a14dd22b249d06fe31d80268247002c56c40d7837e035a08ec11d024622fc71b429992c20cd2145c1eb15b221ca141c5c50bf61bec583416d82da05c4136c1e50375099e28d853701920562130c21f12750976a1f917a84b70b3c117424f803e006408c423f800a03a48c589a8845f1c1c29585c48453171437c870682bf18f401340b58c3616fc495802081670114038939324be3d0c32980b308ca08d405a80b702be4fbc1bf802107a6224c1f4861b060a084c3cc8312816713bc33a804504920abc340925f0ca601c47a1939316ba02cc32f822f047e08a433a86810ec20c4a059c6110cba2274495815f10fe02ca11fc6390b72129c50e85da845f461435c8555113508a62348045049208a43cc875f060a129c24f8169112508a61578312844f0acc37c4217a5ea4ba4198412989b61712059c8050165048e09481231b29082e46788d2840312dc2e241f98392009a0f9d405004d07c63dd802683c74f6c01341c1a1d6438c3bc90ec81af292406b8b16837f153450740d581ae2cf406a8bba83772adc43941ab8c2e19820d3c65303961d220ccd37f019906063f0817d83fe295a083c4d31756134207ac0f507ba01e432b810703321dbc0c0817c8333195c03c81a902e206ea0bec17d07ba01e407a86570ede4674241810724ae06ec00f876d0332058407881a194c20baa0ccc3dd01ea195c8d0937f234e17e4087417d820e03d432b83dd02fa10ac14f922d07ba11f4346807922ce06ec0f6819926fe0cac49b87b28333058491282ea82fb041c1ee8428820f03d432b91a107ba01e40ef81070ede467408785f9234e4dfc0b0866f05d50446364871e81bb2a345498a9914960374541410f845e14a42e24107a2d2455c4b7822f0b8903d697a91a107fa14a42e291a107ba13d411782a5021d037e88486b5042e174c29884d28163) (ReplayFast.packedGroup 6 0x466200dc0130036009c43980a9072e107488393f30bda443c0c7825f0b52022431e89e906320a04a1e8873083a05741d283e7098d0a06291891b021d097e05483970bda4fcc9c8841d221e00141b887c70946306c1d140898e9a009a00dc02710e6004c0548397083a195400d93950d86441c14593db0cca2bcc4f483770b520a0200dc0270f6e21cc00980a9072e0a7c23389e90902195420e89e10516006c0fa830904be0a0a00dc0a9004e0a2c4f4846704de08642d4801b0e4a227c9b3846f033a434c7158e9d05460ab402890131f8a428c02e8088853f0ddc439428188ce0e8a0fad31b18621ed20efc219084d036e18884270906469c05a8523125a043a05ac4e709e6079419b83a0811b0a7c0eb4013867a004c1fa8027011a02d42d4924f0c4618f418c80db096a11c43d040db811a02d401385a9249e18f418c80050c46194c00d821918221e240ef87951186232c46688650fa60ce45998bb101b60ce46048b33180e15440fa40b5804e4f6c05a40cb8aba1e649d240b5804e0234329801307ea21cc10c8005067a032c928924f0c460c6439180b501520adc2118309045e1c943e3936303ca056c96d93730f6a11b4872889f0f4207fc0dec1bd164502d601386530432072c92880b506221be41148309065e1f1c441917a8197009c046801310e6086400281570e460a0415b842308d60c646b383af06120c7c06581b322f619d42b8838b099d032e32981e50bfe27b43e394050baa1c5c0658468863f16e42f987c703c90c2686d90b5072a386a140c219004e00143918157011a004c43986f905020c641d78309062e1be4391829105de436a140c42706220c9c18f81d70c1e18741c3882a83af194c95d874900c902360098873000a02341b281e30e46075c14043878cb6120c3da83a122d60792140c6f904320a0486d436584320d94211819085db4f6c23340ad815a009a046c013004e21cc00285a9015602341768675070e06a4291438785da19d401385a90156001435581a9021d0bb610c80270b5202ac17683db07a10c6e91d802685db003c006827303ca2674213408d804e16a40098873056a0bb42de808c85db21cc00980270b5202ac15b810f000a0b0e33a81a9a2b64ba4176408d87b6009a009c02710e6001400980a9011a06a42d490f903d205a413981c5002e01cc4bd41a9811a21cc00980a9035207a4145807b0c1106e63db80268353009c4398013015202341b293db06320014391828b04320e8c887819186ee30346038bf917aa18942e6408d804e4f6c439801301520dc401381e905160014391808d280a19942d487c707464cfc1c38e2c811b21cc009836501520dc400287231ace009c0f4828b0366194c10c808d0c72443c00d8221032216e4310846b0352032c38b8959063645ec1618675049502364398013000a1c8c1b280a906e2009c0f481b3051606e404687c707464cfc1d7ce1b070f42641ef90da811b0014009872310e60d94054837121ce009c0f4828b035e194c137811b0b52072c0d485fb074a08bc15683af011a1f5c3ea9183022e0ecc1c3819d26ce003c3c343b38766038c7b88feb00620ee21d9d05b13163e421d7c7231c350e969af850f058506e614584a10bf20e8c2d481b90a461bbc02883da87471f1c1414371804e4f6c18cc00503ad014e02986208507386c132d09902ab0e2485a401390e6004c0aa80ab0df20864188809102ae05440a580270396104c324826509da0a04451426591120884132427f95e22e145c08b8316ae263c5ba42479f5e2b8c01f8df8834f069c84483931bfd069e1de842a82ab21cc01381e900260a2c0b481c500f201ec039827304320014188833f034e056c34c85a90caa120c44b84d3048e22840aa41a7804e07a41458169038a01e403d807304e6001419f815b0b521be40d388a10632504c1d983a306e209fc0ebc47708cd069e37c828b000a069c0aa831907660c4a0d3c4730515055637c82190c9a075c5ce4013804e21cc10c80050ca60c440d383af0b52055c0aa814f03d206bc009800f05a60e941fb4013851606cc00987c70df20c6432993db065e1c8c39280ef22f61aec45082830bea11d21d7c2190622009c329925109060ebc0f4828b08de06bc9b386f9112e1aac0ad8523065217e48d343af804e104c0a5815101560274324887f07f1069e10c88730622009c1bf81a7029605440ab82f1082619220d3c37f04320c44013865303d20a2c0d9818f133a258416981a70b52055432483a58c3606ac3a4838109060cea0d3c2190622009c14581e90366267416981ef06fe063c4b080050cca069c24193cd06760e941d787a50c6211d223bc1ff010111d63918291098d11ce0ae831288df07a4145822f02d223aa234c677099214da233c219000a118e5d884e10671117685090cd077a388a22dd3631112058a091c145024511667a981cf20b105ae343816b0f15115e1f38312886b385c1c490b085433794144c38920450a1681e902302f240b2138c4372555090e5c187451711062676d83df07123bdc4028ee482870f8c09bc11b027a04ac09b8435054206240a1824308b20264020877084871be42228e3c8287062409b812b1c76046c013813d0256050c0c4833d08ce11720c4c0270542062421a8143026e04f419e811b022a45148f5917d14ba)) (q (ReplayFast.packedGroup 6 0x1ab4090810d033609bc7cd813d00620b943f680232136067e3fe8117029502161f8808483370a9c7f4410d8dde066c1c48121054e0aec35686a704de04347f88fa3003a01743fe8117097a42dc85e87190f4a0c2c3f790ba83370aec70282a70576067c0cd8dd6833f1ff409082bb0d5a1a9c137819f003a386a0cfc2bb1b8d066e137812100d2045c25d926706160aec38c8e1c82e71ab403682bb0d56091c7d78121054e1a9c377826f02e6383200dc01b004d05ce0ad8ff7218a008c3fe8117097a431c9b98eeb097e1b3c86587a508b9056e8468e0d0712429a0a7c14f211d05467f383891fdd052e25d813b86161c62090c2b700da40c437786ab05760adc053933f261e04ea053c2a12059006e0538539054e0adc15d806d0d5a1a9c377826f0b5a3ebc09082db126600bc3fe8117029640c40a8801b0e3208e442b827082a3493c3a8414b8dde01b415d82b7014e04840b989330a7216b433a863913fe45ec0aa86ef0a72029c2d686a90d560aec33a82b7126627fc8bd815d04de1ab40368faf05b600bc3fe8117054e1a9c00d87190472119404b401b8036380c6ea91191c21006e1c4801b097a3fba090c6ad0a7216b410086ab0d4e1aa433a81510172151c29c85ad0bee048407b814a82ab378c1c4902a82430efc8bd897d024105468198e0f029e1d441df917b0ac23bb44be8127033e29c20a7d0a90712383a0a5cd9707123a02086c1551c35029e15d86ab0d521bbc01380a7021a020c3cf841f02ba0d5c04b410d804e0fd435386a90dce043420a841d0b9a21cc05c8205182218cc16e410d814e1bbc33a8679021a1ddc0a58c0d17f2301c3b381292175052e18a842306ed043608680270dde080435586a70d52158460480b9185a18cc0a58765029e108c18a414f934a17320a5c6330f12009c3298763234e30942978651040a21cc21183810b9a16d49f38848821b1bbc100810d02471cfc604410d804e1aac3548561021a108c050410d832210a2053c0270dde080415b82bb0d5a1aac35386a90cea029c091930f22fe13ac99f85610276043479d81f71d6504ee76381f71e950436172810d178e21cc12b852c82470efc0b0410d83f62d22053c6a70dde19d4053930f267e3d740fb8ef8814f0adc4b5406d8d5a1aac35386a90dde19d42c6814b06720f2c175800500da150427b8543075625ac002826f205e3e9c05390bf1d0a0aec154814520ca3fcc773848726720c34981880080db1bbc0a5833907960bac355814f00da21cc0548dfb07264212036c6ef0d56052c19c83cb05d6053c002858d00da0aec0b081631bf60e4c0e981cd1e42002c7a8406d829e1bbc0a583390b1a1ab435586a70d521a4c091802707960bac0a883c90b1a0434154806d027618f42eb8c2882471aac3538206821b0f2c17580050b1a05840b1812308b101b61758005057a09bc0a2810d00da421c76e9025257e3faa086d055202a3f6c76886d100d20c3410291ec80db0bac002806d1f9a3da424382e507220bdc08685cc80db0bac00282bd028a071c01381d5039e055c7a48f1702d201b42b088dc82af0bac137848702ae0d6440f881d2306045c25d8ba51f31055e0028027061a3abc172839128160bda0a8c0050796163413790a3204e0574844854505760aa473f905d1fda051424386d100d24a8476f414f8dde19d40a5833907960bac002858d12d5052e35386ab0b1a009c31d8408821b0edc49440b98f6e1e6a053c0a709ee0e4c6fe40a7a10e0ef470340898266148a002c00500ab08643cb401f840a2e1a00dc389077a42aa009cb83170a2bc443b8b74800b009c1918219000a009c4398013003602240d3801f0b52055c0a7831100aa0ddc053810d028e45b405c414789461f7c184410d85da009a05ccc3126364e447c940a7801a13b4251829d11da014414583dd094901560da81e500aa003402884a322da45ec98387751f2501560da81e508fe0154251916d0bc2067453a838307e645ea02ac5e10f8d007e0d38027000a01540a8822f009a03e400f80b9036a494405340b980aa00140d38151045e013407c80c3021e2d640a380b908fe2bcc97a833a81730864188405584320c4401384130432001402a815b01320f6405c4055834e00140a58325065208bc0878055021a23b426b87430585043600281a7045e0a740878027043206d41bb81a904fe066c176831680ab0434085814b004e001492883d704421c4402a8960817311fc0ad864901720bc20d3c1b1034e00145ac8151028e08640138665062211fc37c8233287a06d43a187a5081908ce37c850f0d560134497927b0d7e03e20d3c21903620c4437c80ab02b6042c194810d0e8650f40d386ab00420f5c26b41a78432009c0d883110df202ac0ad810d064211fca1e805104664f6c10c800508d6208c0d341b1a736009a0d3c027273648ea0aec1a7215a384c1c490908113006c0098873011202440ab81510296009c00281cb08260574178899d0ad9057620b837d019a1924220843b12ee076c37e408990e6004c20b801b03d20a2c88781b5036202240ae92f524ea26740c78005021e22c436c834906ce0c641d188df287905760ae80268113105c01381e9036a443c044815d8b522ba49c886f90945022620b802703d206c4145899d031e06b410c8665062211fc4b082d30cd2) (q (ReplayFast.packedGroup 6 0xd4c02084871fb9010625d90af20c21dec856402f805e08b45d1905680471ab403680071f5e006c35586a70d521bbc33a826f0046046c0028041057a13bc86a9095200240ec858802f05ca01a43fe8187022e052c86b405d86161c64868405b861e41b2020c06d000e1aac3778040804701b400386ab0dde009c0118041855245b4020405982aa4082020c4352129008e003801b00da1bbc137802280733f3c0a882b91ba900be01f802f070a4ce481b82e521a500de7d7824702ba4ce4019d05720c200c61c48dee80471ab47d786ab0d5219d4349909520022db401f82310ffa045c0118719061612ec85884ef08b9008e13c90d7022a018c77a4015886e2b2a003c00700460baa003c033000e05ec01186ad0d561a9c349826f029a054c00a8f7b07323b1c73590230a8e02fa00ac01503e20054003817b02a624cc04980a9029a00cc33a86ef09de0aa4011801b0d5a1aac35386a90d261b342d3839901720ce432e803120b242740ab8fe8806321cc2a3820101a215842ef8bcb246606947244015800e02a40a680330cea1bbc27782a902f6006c35686ab16d600c416b901f20be00548334031800e006c0bd81531266053401986750dde13bc15480230d5a1aac35386a90d2609bc2d380370062010401c8f7b1ce63b3c2a382e9017d00e600a80591eea397475c86d10a8e0b9c01c816680b30e44172822d06722f143fe854706ea045c73284bf1c8500567f28f97002a3b62020c3390a8e3a22018c5a70f36054c814908b00620b941738e5080632f140948bcb0ac200c40684037867242942a38e631c823a1c73880151cb500ce35386a921ca006c003817b004e300435486a7004e02e401b86ef0d4e1aac356800702f60aa433a84ef00b20104491805b207e0b1416d803280b7120c078833080b31bbc35386ab000e009c01b85ad0c7615cc02c806b22f9016637780370d521a9c35586ad0036008c003817b0552009c2d6890f0f8219d4277867908162a1c1dd8713076e1df4198806515ae1c642f440378dde1a9c35586ad000e05ec154867509de05340a98399207e00ce84c8fb3216a3be45de9004800f001c01340318e8a2f3a003c6ef006245b4011803305d61bbc35582a300361ab4353869304de169c0a48127000e37ec70d8d990a8e0ce2003c399039a09940ec805907123e8c7418379034e001c01b4059a10a3e6c02f81a680671bbc35580310546008c00d86ad0d4e09bc8b68127006637947028dab1bf6371c70d848705ca00743fe8801115620841a3835302763872019d16d024e073413281d910e607a403c818900b2069c04240318046006c377867511e200142d8803300624c3c3a8933f03d21eec3ce8901041500c633a801b0dde23c400285b1006616b401186ad0d561a9c354826f0062016c6eb810d033636aa02dc67500361bbc47880050d5a1aac35386a904de016a018c03100be01747f84031821a049c0ec8031010b3e6c1c48fa2806300c44cb933880b718ec0b98dfb021a06c40d18126806719d400d86ef11e200142d885ad0c76008c35686ab0d4e1aa4137805b077e05cc09e80331c02382c6fb8dcf1bbe00fc99c87fd022e223c25d81131b7d00ce019905f1f42422c018933903b202144014033835200cc1c4805d20ce3eb499c81d9132d016e00d86ef0d5a1aac354826f00b604ac09ec13d1c6104ae09581cf20be3e847708031033d073e01983891dd2419c7d6819fa6721ffc380412b9c02382c6fb8dcf1b6a377c01f9339033e04aa02dc6a900361bbc355933f00461ab413790a11c4641f48758fbb1ec200cc99c87ff00b50736144902c83633fc41c48dd683533fd41c48dde8347371c702803f26721ff408b888f097636ec089c30b0225066e3498df11bf6371c70d877b007e388410887a51c3905ce06480c10ae504f68528389218104ae6fb8e2f1c6238046e78063007e1f9a093cdf120b20e248314121871242f2086d09d21720e2470f40238dde046c55e85b100461ebc2d640238dde046c2d887bb07c5006e35486a7024e4394011826f0d261bbc35382bb021a049c99f801b024204f470d80330256130442987dd271207347ae412b8dde1a9c0868127267e3d74011826f0d4e1ab415d8127024204f470d803302e604ac7d9417390060fc40e69388825700cc349885a824f008c090826f033600743fe811705ca05cc09380270cba1bbc09e812b021a0a9c33b86930ea24cfc00d80bf03ee3d1c6668e49097e086c367929b1ebd066e0938121027a04ac011810d054e0aec35686ef04de371c7b68033267e3cec51981cd1f7215943d28fb4824f049c15d8e22824f1ab47dd813d02421bbc01182a7024e402c02c810d04de00740d387fd022e165499f81a31ec104f60b9810d261e1a9c77c8173021a4c3c1538ec103360174377813d02e6043498781210d5a09bc99f8eb31d4e07340d3419b82e6043498782bb1b5504f60b9810d261e0adc15d8bd0804704840cd813d033605cc086930f02420a9c35686ab0d4e1bbc13780231d5e3b7475e805d034e073499f8ea280471aac3539099033601640868121054e1ab435586ef04de3e6c01881a7004607343fe81171ea64b6c84f8fe90d9e12fa0d3c031132e008a0cdc2bb0d5637ea086c19b0d560434842419b8d56043415d8dfb021a1aac35390990d56) (ReplayFast.packedGroup 6 0x1143918309012311dc231405783fe05e41a58b0a808b0854018c0a9013202ac04e8091000a07dc022805704021dfc0a9917f22da13bc4b38031021a179c1818b95170e2dc45b28e3b06822382100c0a90156011410080050252057c0aa809912d61b8422942019e8601120bcc1ff068a2bb205cc1ff15fd015e055805702aa02a404c86f9039e0114277939308a5015e05580050152026437c81cf008a07dc04e80910efe054c20084ed09de4e4c01886810cea04341818453039e00140d182970eb5011602281a903e2027405581f7008a099c13d815301520264002805704ee40641bb86f9050a40f4262918506063dec1cc828d16ad015e04e80ab03ee0114133827b029602a40bc80b900ad05e60a980a9013202ac0028179098a461412080e706060ddc5d84057890e301c5c38c0d0526015a022c0a9015602640fb827b111205e402281f116d505e6831905902f2083a022c0ab03ee2224054800501720a142438201008a425a100c0ab03ee222400280b9050a121c1008c0884f707dc05480ab02aa001422d827a8403080419c427b8df209e613c908d210a0e3c84b427984f2429c0bc90c284f313dc1da90b284ef052c05480990156001412086f90509099e35085b903b6037a132c1e30e4501161498b86804f011401340318062009a131c80b004d075e0eb802684bf1e6c013408d811a009a12bc3ed004d037e06f802684ab0f0401342538806009a128c451004d091ea11802684830a9401341ab8356009a0e1c1c3004d08e61658026820f041c01341398272009a037c06f004d08ce206802684632664013422d86b6009a110c29b004d072e0e580268423104c013420b860e009a102c82b004d05de0bb802683f748b401341f7a7de009a0ecc241004d0756611802683a71b1401341cf8952009a0e6c685004d06a69ca8026834f26cc01341a592b2009a0d1c561004d067e9cf802683372da401341898f3e009a0c3c615004d05ce927802682cf50d4013416390fa009a041c083004d0576928802682af48ac01341558eba009a0a8c553004d053e3298026829718e4013413d8f7a009a09dc665004d04ae33080268253197c01341278cba009a090c65b004d045e0f381e50152026204ac0270b4e16a400280d3028e15749d1929d00222adc145815907aa025446b4113a0460f7c6f2410d8e6614ea081c70304cd03c601386550906019a071c9b90fd1034e29384a281a31b7405fd17b00e300140388586817302a42c240b78a762302035c00502c1011e002804700d5027e002809f00d502561f0895881271ac44a4402380460baa032c34d05d5010e01391b3012606d4329865d016e025448f80d3276a0194021869d017102de8d980930cba06d40f48397082e1be42f080b703ca194c03284a30c3623b41e640b7836a07940f484170bc202da05cc61b079902de53a93070e85024e8d980930c0102ce54387450205024e0da8093123e025620e8098812706d48b6877307de107420d8277081a079411480510bc2111c3df40858f8e134c23485d480db1be400386fa80d701340b1406994b6001c15f40678956001c37c406380c63dec71a82e3051e1a6c7364063852a09ec1438e4b1c661a6c72b405f8d6e48fa02ec2cd111a0cc202dc005053101661ae843080af04a48594053a142048471140458f76218a020c053059d00fe22f841f104a08d41db80e1003500ee36980398df2001c37840378b4e009a019c5a9004d00c6277867524be054c0388005008a4e2c12480b701660dfc0d583d2805f00140b1402387960ce200dc36915a1001e356806d000e3ebc35486ab0dde00bc8b682a902ba006c01983910d4e053c151805905ca008c01387bb090e0bda017c0230d5a01b40038faf00361aac35386a90dde19d4137802f20d6423c8698ff9007e4ce43fe8117006213bc1df8e0f1dda038c03187a521cd00c600d806d000e1a9c017906b0d52434c3568faf04de1aac847803f26721ff408b8ff90dde053c85482b900d212ec818926700b900be0118007003601b435686ab0d521bbc017803b0e321e941858041006200dc01c4031a02e415c83082b9006100de02b826f00b60ae401b84330ffa0f14367825280b71dec81c4057a06e0ae40ae404180761c6418580230f4a1ab403680071f5e006c35586a90dde19d4349826f09de0efc3a8917b267e091c2f2805700be0104404880d101e460c44283f10462016c8378f4d20e21b3c39a83c70ed1010612882550d9e41c41e18f58807700bc356806d000e3ebc00d86ab0d521bbc33a869304de010427783bf267e091c0338ff700c63b4c777803b1d49018e03190c680cf20248c18231101e0fc4834805b8722384c3808ef0808301b435586ef20620ae40ad402f80461ab403680071f5e006c35586a70d521bbc33a869304de0cf417282bd09de00bc3fe811700b6046c020806b06160454033406b84de0cf4172802f0ffa045c0358fdd09764182035c11b04de0cf4172802f100222943fe81171fee12ec84190ad21560e4403192d5254a3b8c2e68e810a72098c47e40418cea13bc38c87a50616010402fcfdd1ffa1dec7ff405b84de1a4c35486a70d5601b400d80070d5a3ebc19e82e5005e200441087fd022e19d437782bd09de008c02f83550616019c938805b0129017e38c87a50616)))) (q (q (ReplayFast.packedGroup 6 0x466c56e80651c3e3edc13a900880cb0014106405d829e05cc0af8093039a04ec00385170dae0574001809d067a1a54379919b00ba01940428abb05224392032c33d00de13e4032409d8006057400386d70126143c28b817302be027400283e4813b1a548cd81c700ba37ac8279037204e04fc1154093800e01a636b8038800f024c0ae814f039605cc2fd81bf000e1aac8d289b52521001e049806912c6001c1a88523045101a60a781cb0bf604ec1bf8003091e01a424e85228127053c0c781cb0bfa076c043852300d1021e355822080d3053c01c806d12a500a606a874b01ad000e0b9813b02be06fc00180870a7600e40348085005101a609d817302be06fc04380a902ba000c04e853b0072148c353825b072e1bdc3918785029e07a42798069234e00bc29181e909e60454175811d025a1dec06c4069835e0be4005832b00924d9c17d80f300d20edc3a99156810f05cc0ae8003013a04ec11781e103b608cc8fb81fb02e606fc04980872461024e0a7822f00620baa043c2e10b260822001c003027605740b981bf0ded000e001808703ce05cc0df815d0126057c054809f0a4209e2054c53b118202bc01c409f8bf20c4a043c173037e0574049814f006204ec0af81cb0132084c1a883fd057610945e18731004b432484e83b521bd000e0b981bf02be05740f281eb036a03d4012935f0d62000c08785f9010e04ec0ae86f7260a2ab44a8408782ba05cc8c68047037e057c31187230d6205742b48ab926be04ec3869305010e125c230890a810f0574392810f26be0fd42138951187e11b419e80870e620362043c0dd0f4205f2001c02502ba05cc8c680470d6215a40df8ab926be07ac1fa81e5036a057c31181cb029e1b9c28785fb0e461d94948800306d6109453080dd150e1e0445b88c5030100960f581e501ea06bc0e5814f110605cc0df815f02ba08bc353878501c21c8c29d86f30e3a1bc4012842508460ac415a86870bf2021c4a884371216087c08a82eb0e620442014c17302be053c0e680290e450276028918c80530ff40ee8233120a1e940b9815d03e21d0c3b587a7084e00a4476836f00920ad40d04029884e184c0ce918d045e0ad43538029054e021c0b5824f05fa05840d0408583ba053c0e585fd09ce05cc0af8613046607340c7818b07521e9c04283a111261c8a045c20b01820582042c1dd029e072c2fe84e7133a02f420b842303ae062c0c7842102e6057c3098233039a078422a87a701b60e8405a8893018e030c0b08a61058a17dc6f4904d1faa3dec8198ecb04ea156203fc13b040a144c498407d80861fac18881e305de3ec4177805d209243bc7b1900f1c4e050c3f1405d848602e40ff839c809706cc53a8116806b053c018804b000a00d2025c04b0056053c0188043000a45ec33f810d00fa06bc2f9805d00fe052c0f98085011605643e1821b03de098a045c0ff011603241314085800a259c08580ff0af2098a025c02b029e00c402180050095017601592db00f601140028085009745b48bd8675021a006412482450096056433e805d1351021612e800522da0b040d38427062501fe002897480fb006402281df03d101e60d9811700b629d200ac045075e077401580051546108489683a7031e062c1d6832d0d7602443fa826108920db400284e900e22d6400a869680bf01140158019022e07a400284ed09d616cc33a87e516b2005410a81f480b701140158019022e07a40028193009e13b42d98b5903aa109a027c1f303e2109a00cc04f0032045a027c0450056013400281dd009e072c117809f01be116a027c045005601340ee92db00f61094211800522da45ec9c882c10cea053c0d785f3230a03ec1d78255287e013c125800f0af218840af8090809f001407d8237043e00840ac80c904c60702026c0050e2900660158045000a07a4211842500321a0433a86dd0dc21b944f682c1009e1ccc3ad804d031a068c02d8190809b17240ce814f02da17fa00cc02b003245ea01ac15d08b608ba00cc04503d2108c01580050032003403e82c1230a13ac0ce814f0346498c399805e80570114002810f01a6461401a82c708461074212809d061200ac3e389ed03ba02140c686790cea1a841bb877708c60c0c00a821f00fe1c6410a87b48057011408780d3000a461401a82c7083a109404e8423022e00140699185058201e413780a9020e003c0268159133e0c2c01540a984e60714268816d01bd00ae03c830901a64614002811b020e00ac05482250d22173434f81230e963eda054c14b04a206942dc81e309bd027602280050e1a1f7c2ae93a302060004008800d11da09440e2814f0ba500d60f18034810b057c00287c724c20d0c02885d104be10f409080850c4203240628158806b01140699185006a0a2c0f487c713da49849d1910f0cea0c2404e829111aa115c077409d808a07a41458169000a0c0c00a832b13be0d841bb80ef01d500d602280d3230a043c002809d032e02a409080ab006a051c18488ed099a0134982853b26ca1c740ac890b0e0a10dc19989a8806b00140cb814b230a1c3418188c701ca1ad42348179022e17442ea82d1087a00d20bcc0050e1a0c0c0ee89df1576109a055c1f10153001402280d3013a065c10a81a8813b01140699185000a1c8c18482910cf601140878127048e) (ReplayFast.packedGroup 6 0x86416f91eb2356106452981a6802b118400a821906be0b3452e82ff005a087415891aa802b118408a824f000a00043368933005e005c06480c700460c141598015021a1bca00ac68903b1002600483e9000202b404d401180020c6a004c001002a0064000813b001205140084009800200540048f43003d006603480aa802b00041178009002a00647754015800208bc00480150033051409d8011845a004200acef7076a3b6a008c01100690026019800104f20014015812f0012093407e8005000200cc13c86dd066a007400c830d002a05740af8a7d004a2f8c3a28be680570004019802b09de09e201bc001027500d61038338806700e400e8009049a03f400286d70da60cd4542857717bd0076004824d01fa00040029031061a007401986d70da6429c19a807d218d00ce01c801d80120004846802b04f213bc000824d01fa001406c8809230640c4861827d061a1b74370833516e2465c1578faf003a005486281bf021900ae07e80328013000400488db001200ac1da803522da400a01ac0fd00123d0c019c00100d500ae004916d1fd100260008279005600247f4402b8056000413c84f700123fc2015c00104f200247fb401f9db63b9427b8eea8033001481e83b52045005600080050252053c09740098db200e2000c009000200cc01d80548003000401980d08013002400a8001006602fa00ac01f00a9002600f80090616012c01b810d0cea020c0008033000a00ac02285b309d205640218035003226a408c84d3018e0ebc06d83fb00ae078c2314009803e020c0258cf1006e19fc0008005008a056445d8033005616cc2748009006a053c33a810b133a09b42f9826303e6133c00a401f806e01e408686d9010600040198005003e05340228873066a089c95b8a8506062f545d3840f01cd007e0418079000200140ac8037021a1b5436b8033042a16bc0e980f10cfa26a40dc932701220a0a000c033000201840a9814f003e1d440908052803f0004090801e80030004093806102a600cc026806900a50136093801f80c2054c01980159c46438c1ef90a08003000410d867f02a6018401980150072034a00ac21b0cfe19dc01b800502a6040c0628061006615e4275807b285609b437d801f00e221cc021805b0029007e0198153000a45b40f4804d115221cc041801e8003000403380bd10e6052401980390db2001436986f904de1b5c0308153006e046c053828300be030419c83ab012a2a1416c869f05623e8a05ec149000200cc01c86d9000a1b4c36b806102a6071c05e80c180be421419a8edb150a01f205ec06102a600cc02f803706720014053814902360eac04a8e050aca06c204ac33507122a146d5807d8b062f7a02fd0b7017a426a000c0010097020c0504015802a012c01a400180ce00040308153006e00cc069807d012a13ac9c8931b0cea19fc0c1805e812b00cc030815301a600dc2f9804304da07a400c8015084d01f6019806102a6034c01b816d00fa16e42f9826d03d200549b3407d80c2054c0698037006613b49c8805f05aa2d6203cc0330071019e0198037002204aa000c0050c420004386862102561ccc22481ed087a110c0f7806102a600dc019800500fa008407c830103e2019c069807b03ea06dc0508aa300f101f607481f1000a000401b809080c300cc01b934d000a018402ac055040621ca038c0830f2d01864638677043619d494e918526c645ec388814f03e616e4131843d08920c045ac4055806e00cc015401383a2004a011c23f04c100460f880110072078c29d401180e21bdc03080550046004403e822f2726035203ec0550b5901c603080550b5a0302030c055002216b413c405580220434061805500c2099202ac00512d609e2008c70d230a2ae49d187df11de01f41368011001a02540658055000a030c0868911000245ec1ee8071005623fa065c5ad012b02b455c407da74623bc1454071824e04842ae80cb16cd018603080450141018638680050002043406180550242040c13180610056034c084855d27461ac494e85cf04460b0413683dd01ad018600283bf22da25b40ac405582421c3437c8055012a16b4002810d00560004081916d22f613ac131807b00e216e42f8804b03d2065437b842115422d64030807c81b7044c81e40958b5a21cc02a86f902421c34002810d02060254000826309d617c48bd85f31206263406d40558b5a011402a887281b7045c0dd40d9a18640c477583cf1fed035e21686eb0851035601290cb0ef2430a061c10d0071026e8d284cf1112134433a809b021d02ae0ad80ab1bf613dc70240c182ba1c4418e40bd8712387205cd10f14f902d636a81a68157056c1c983bd210900c60a78031022a02960a781cd07fa0294018824704a6009c308887f087611841d840858a3e07ea032c085029e00c4032813a815306fc123408583e2021204fc5f7013b07f4040409383e202ea042c14f00620f92032c205037e16b202ec2910f0639ba003c0070126145c27386d706fe057400181730276184c02e8aa326921ab42fc86f3084626d411d82ad046a217c9bc823d069205fc3d5834e80bb053c34e8093039a084400384e70dae0dfc001805d22ae09ac24184230d660a8c037813510be17e42ce80f705a606644a8405d82e6057c04980070a2e1b5c0ae805d04de)) (q (ReplayFast.packedGroup 6 0x1734007811702ea0fd46048c1107fe2fe2007c00d00020c6c0df800b008a000c117800726be0024002820b0b02022c0b0810f00ee008401980f5035a0e6a005c009000a082c022800102c2000c087822f0b02001c04580f902824d7c2b4808e800f00040564003800202b400581170002011400480050416000c1f480228007000c00080450012002c08b8005041601240b080ed0266238a001c009000a082c005811700920004022808b02760584019800d080a000c119802b000e03e43b987a500ee046402c842680170114002800100120584105800d00e6002c0b98405000606bc003815f043e1c94007889f08c64392007c725001e07fc025400f83fe0204872400b8022002c0f1800e80170114000800502c20024105801500160cb42b48088801700cc00a841700220024002820b008a00040b0800b063606fc05b8273067e2aec47186ad252d00560088045000200140b0807300660024045800d084e06b40108047011100460008009000a082c022816107d204cc48e400d801a07ea007c01713c61aa40088758801b0054007800d008a00f40f8815103f2091c0b3802725d605ec0df84610b5a011407b8723015e3e1404f82690f063a5a00ac00d008a0baa007c00d007a024a006c00f002a006400d801d042a073c0b381f102a2069c12381fb033e02ec8a08699037e000414e80f7084a055c00688f905d604dc456805c803b106c00c8092803707c4007801501a6006405d841b08fa058c0bb843b042d006600e80050032125c00d813a803b006400a800f03d24e44002810f003702a42d6401983e2005400c810f080e034c00d80110842126c9af8909076d006e0d580150032043c20380d3000a006c20d81c9271e24240f581e901ee0a7421d8051035a156c066811506c60c94450802d1ced006e00a801901a6003c0d38699048e16f40ab4019803204ec286801b003a00d40d38421001e457410a81a914e9007620d8421001e00540ee807b09e6456c0e2817104aa50fc0e0401b8032003c97a81eb03d205a403d84f3038a11e41f58439271d0066007849703d201ec8ad84f303d605a409e92f5038a00542b385710625005e33c8972802b069c0078015002e1a640f889712521005e20d8092802b005c305801503f600040368407003600641b4872301ee0454018811f05d5006e20d81e907ce07ac30583632356164400f80b70c0e00c407b8b8d03e200b40c386ed1d39005e007869902ee0d8c948401583f61b54925400f804a003c05a8038801f0094118800f029600440ae85b90a26146407185c70e6e068a007c219004a006c2108425001e27e400a84970922122c0e1807f00760074021816f030a0dca00ac025010a006c2108425083601040078405002e26ec118814f00521bb400a815108fa058c44b82710e31005600a9223052200fa014c025010a006c21084250836010400789f913761014118802f071a03f400a9223150e00a403181371b25010636c91a10a5a09aa007c02500361094210800f00822f640f88043880a04ec03f80f70a3224e2017c9bb005e09c40b14041804a006c21281f1003900be082838d0166040200dc025016a006c012808503d207ac0d781670339006e012801b0de61ab404281e9036a03bc1188405016e007c0f58135009200bc0188b8d0dda00fe0168e9c8037009404281e9035e06d40d981eb080a08c400d8723007e46ac1b4819d11a2028a00dc025010a07a40d781eb080a08c40208461007e1cb400d40418082183c1234041880a03dc118802503f6144c2e389cb004a0214202823103e205440b380bb139200c408f8a8721e900c604e8074804b009401e8093004a01040a880a5065200c2020c065004900f62128098804b009402181fa804b02a401e842107ea08c40a7811b009e0134012813b02aa02c439289ff243e198a012c231007a1084012841b026e013c02680412092379c392923d0ae204940d286db1d910106118803d0842009420d8137009e013421280411bd61c9491e81a50a1a1112020c231007a1084012841b026e013c02680a9073e046c2128131088a143402087250cc610447384041829e052c2dc81f30272124c2468040809b1d04054804f073e00f420d8421004a08c40298493091a01340a7819b031a17540ee8baf0e79014e0f9804c809f00f42108231092e07cc026803d084a108401289bd0836125c102860f011a08c40f9872503a210fa012c025045e010e00082ea804b014c02181e5007a08c4069841b01521094210804f244e08bc00092bb004a125c248848b0386095ca07844b00aa015c17a82f302d61aec258405781ee4e840e882c880ab00049634025845e0004021803d0836014c0f28231084a10840279227004a198a029c03d08361094210804f045e00041188a87009b07f4025c1bd0e8e132a01ec1e9007a010e06985f9034d00f60f481eb02d2113402881f1055500ee09d823926aa095a008c167029600441f2403584da0ff40f34033800a01bc004402f88c2009a016c783122500ae087852300a2021a012ca5d089d008e07b8049000a022c07c401f93c6466c21080b8803b2fec00cc25902a1005e460853b287e062200ac01503aa045200ac01508c2086423d803d06be0b344bf8017003205945014019859a0d7c23d87ad02ca19aa00bc84b007a) (q (ReplayFast.packedGroup 2 0x241058003021e08bc2c08007019e022c0e5800d03c60c6c0df935f0282002c00780110bda06dc97a842f06ee004a008c00f022e05d4006800103c60c6c0df800b000e188c0048005041600cc1fa80cf0b9a025c008801527b20dec5a88847024500560ff8b288023003400081e3063606fc00580070066) (ReplayFast.packedGroup 0 0x1018873001a0f8c175803703e202840228001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34737 : (runProg 6 (evenMask 217) (s34737,get4 s34737 0) p34737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h44 h56 h60 h64 h78 h79 h80 h103 h108 h120 h124 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s34737 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R Z7611 u64 64),(R u1 Z3 1)⟩,⟨(R u16 (R u15 Z781 15) 16),Z4546,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u60 Z1422 60),(R Z5709 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2239 u108 108),(R Z6847 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z141,Z3733,Z7724,Z141⟩,⟨Z998,Z4824,Z998,Z998⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6094,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2512 113),Z7001,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4034 u56 56) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1143,(R Z5088 u78 78),Z1143,Z1143⟩,⟨Z1828,Z6430,Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R (R Z7181 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z475,Z4276,Z475,Z475⟩,⟨(R u93 Z1287 93),Z5364,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1994,Z6690,Z1994,Z1994⟩,⟨(R (R u60 Z3074 60) u64 64),Z7508,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,Z7644,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4666,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1451,(R (R Z5807 u56 56) u120 120),Z1451,Z1451⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6867 u44 44) u108 108),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z180,Z3810,(R (R (R Z7753 u44 44) u64 64) u108 108),Z180⟩,⟨Z1021,(R (R Z4864 u56 56) u120 120),Z1021,Z1021⟩,⟨(R Z1658 u80 80),Z6162,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2530 49),(R Z7035 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z356,Z4079,Z356,Z356⟩,⟨Z1177,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1177,Z1177⟩,⟨(R Z1865 u108 108),(R Z6490 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2783 u120 120),Z7248,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z512,Z4333,Z512,Z512⟩,⟨Z1336,(R (R Z5413 u56 56) u120 120),Z1336,Z1336⟩,⟨(R Z2056 u56 56),Z6734,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z3208 u125 125),(R Z7530 u64 64),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R (R Z7669 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z927,(R (R Z4747 u56 56) u120 120),Z927,Z927⟩,⟨(R u93 Z1490 93),Z5939,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z6898,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R Z7795 u64 64),(R u65 Z221 65)⟩,⟨Z1038,Z4937,Z1038,Z1038⟩,⟨Z1737,Z6242,Z1737,Z1737⟩,⟨(R u49 Z2577 49),(R (R Z7100 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z372,(R Z4130 u78 78),Z372,Z372⟩,⟨Z1203,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1203,Z1203⟩,⟨Z1936,Z6558,Z1936,Z1936⟩,⟨Z2946,Z7316,Z2946,Z2946⟩⟩,⟨⟨Z562,(R Z4392 u103 103),Z562,Z562⟩,⟨Z1360,Z5479,Z1360,Z1360⟩,⟨(R u109 Z2128 109),Z6793,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3317,Z7554,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3671,Z7697,(R u1 Z99 1)⟩,⟨Z979,(R Z4791 u103 103),Z979,Z979⟩,⟨(R u93 Z1528 93),Z6022,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6963,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z270,Z3988,(R (R Z7821 u44 44) u108 108),Z270⟩,⟨Z1105,(R (R Z5025 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1789,Z6362,Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R Z7136 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4170 u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1230,Z5321,Z1230,Z1230⟩,⟨Z1964,Z6622,Z1964,Z1964⟩,⟨Z2997,(R (R (R Z7382 u44 44) u64 64) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z605,Z4494,Z605,Z605⟩,⟨Z1396,(R Z5564 u103 103),Z1396,Z1396⟩,⟨Z2187,Z6818,Z2187,Z2187⟩,⟨Z3373,Z7582,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3500,(R (R Z7615 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u16 (R u15 Z785 15) 16),(R (R Z4576 u56 56) u120 120),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u60 Z1428 60),(R (R Z5734 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2307 45),Z6853,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z164,Z3739,Z7738,Z164⟩,⟨Z1002,(R (R Z4834 u56 56) u120 120),Z1002,Z1002⟩,⟨(R Z1628 u64 64),Z6114,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2516 113),(R Z7008 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z323,Z4043,Z323,Z323⟩,⟨Z1147,(R Z5097 u78 78),Z1147,Z1147⟩,⟨Z1837,(R Z6446 u64 64),Z1837,Z1837⟩,⟨(R u113 Z2726 113),Z7204,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z485,Z4290,Z485,Z485⟩,⟨Z1309,Z5371,Z1309,Z1309⟩,⟨Z2001,(R Z6706 u64 64),Z2001,Z2001⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7512,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R Z7651 u64 64),(R u65 Z34 65)⟩,⟨Z894,Z4702,Z894,Z894⟩,⟨(R Z1462 u124 124),(R (R (R Z5833 u56 56) u103 103) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2332 45),(R Z6873 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z184,Z3817,Z7771,Z184⟩,⟨Z1025,(R Z4881 u103 103),Z1025,Z1025⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6186,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z7082,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z360,Z4094,Z360,Z360⟩,⟨Z1184,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1184,Z1184⟩,⟨(R Z1869 u108 108),(R (R Z6506 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2810 u56 56),(R (R Z7273 u44 44) u108 108),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4340 u103 103),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1347,Z5434,Z1347,Z1347⟩,⟨Z2074,Z6740,Z2074,Z2074⟩,⟨(R u127 Z3245 127),Z7535,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z7675,(R u65 Z66 65)⟩,⟨Z933,(R Z4755 u78 78),Z933,Z933⟩,⟨(R u93 Z1496 93),Z5966,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),(R (R Z6925 u44 44) u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R (R Z7800 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1042,Z4945,Z1042,Z1042⟩,⟨Z1755,Z6258,Z1755,Z1755⟩,⟨(R u49 Z2587 49),Z7112,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z383,(R Z4138 u78 78),Z383,Z383⟩,⟨Z1209,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1209,Z1209⟩,⟨Z1945,(R (R Z6574 u44 44) u108 108),Z1945,Z1945⟩,⟨(R u60 Z2961 60),Z7333,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4407 u56 56) u120 120),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1381,Z5492,Z1381,Z1381⟩,⟨(R Z2157 u44 44),Z6800,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3323,(R Z7565 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,(R (R Z7705 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z985,Z4800,Z985,Z985⟩,⟨(R u93 Z1535 93),Z6046,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z6974,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z285,Z3994,(R (R Z7830 u44 44) u108 108),Z285⟩,⟨Z1114,(R (R Z5052 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1811,Z6382,Z1811,Z1811⟩,⟨(R u60 Z2648 60),(R Z7144 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1238,Z5330,Z1238,Z1238⟩,⟨Z1969,(R (R Z6638 u44 44) u108 108),Z1969,Z1969⟩,⟨(R Z3025 u63 63),Z7491,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4523 u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1407,Z5601,Z1407,Z1407⟩,⟨(R Z2210 u44 44),Z6824,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3384,(R (R Z7590 u44 44) u108 108),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z7622 u64 64),(R u65 Z21 65)⟩,⟨(R u16 Z789 16),(R (R Z4606 u56 56) u120 120),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u60 Z1433 60),(R (R Z5748 u56 56) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2315 109),Z6859,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z172,Z3763,Z7745,Z172⟩,⟨Z1006,(R (R Z4845 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1643,Z6130,Z1643,Z1643⟩,⟨(R u113 Z2521 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4058,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1158,(R Z5109 u78 78),Z1158,Z1158⟩,⟨Z1848,Z6458,Z1848,Z1848⟩,⟨(R Z2757 u56 56),Z7212,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z500,(R (R Z4300 u56 56) u120 120),Z500,Z500⟩,⟨Z1322,(R (R Z5378 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2032,Z6718,Z2032,Z2032⟩,⟨(R Z3180 u64 64),Z7517,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R (R Z7660 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z907,Z4735,Z907,Z907⟩,⟨(R u29 Z1473 29),(R (R Z5858 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),(R Z6882 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z188,Z3830,(R Z7775 u64 64),Z188⟩,⟨Z1030,(R (R Z4894 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6202,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),Z7086,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z364 16),Z4100,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1195,(R Z5143 u78 78),Z1195,Z1195⟩,⟨(R u109 Z1905 109),Z6526,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7291 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z546,(R (R Z4354 u56 56) u120 120),Z546,Z546⟩,⟨Z1352,(R (R Z5460 u56 56) u120 120),Z1352,Z1352⟩,⟨(R (R Z2081 u103 103) u120 120),Z6745,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7546 u44 44) u108 108),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R Z7686 u64 64),(R u65 Z70 65)⟩,⟨Z957,(R Z4761 u78 78),Z957,Z957⟩,⟨(R u29 Z1504 29),Z5986,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6949,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩⟩,⟨⟨Z255,Z3881,Z7808,Z255⟩,⟨(R u93 Z1077 93),(R (R Z4962 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1760,Z6278,Z1760,Z1760⟩,⟨(R u49 Z2591 49),Z7118,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z391,(R Z4148 u78 78),Z391,Z391⟩,⟨Z1218,(R (R (R Z5188 u56 56) u78 78) u120 120),Z1218,Z1218⟩,⟨Z1949,Z6590,Z1949,Z1949⟩,⟨Z2989,Z7353,Z2989,Z2989⟩⟩,⟨⟨Z573,Z4436,Z573,Z573⟩,⟨Z1385,(R (R Z5517 u56 56) u120 120),Z1385,Z1385⟩,⟨Z2171,Z6806,Z2171,Z2171⟩,⟨Z3335,(R (R Z7571 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,Z7710,(R u65 Z118 65)⟩,⟨Z990,Z4806,Z990,Z990⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6062,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2498 49),Z6979,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4008,(R Z7841 u64 64),(R Z294 u78 78)⟩,⟨Z1120,(R Z5077 u78 78),Z1120,Z1120⟩,⟨Z1815,(R Z6398 u64 64),Z1815,Z1815⟩,⟨(R (R Z2675 u120 120) u124 124),Z7149,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4258,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1249 u120 120),(R (R Z5336 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1974,Z6658,Z1974,Z1974⟩,⟨(R u127 Z3043 127),Z7496,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u16 Z682 16),Z4530,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1411,(R (R Z5621 u56 56) u120 120),Z1411,Z1411⟩,⟨Z2229,(R (R Z6832 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3454,(R (R Z7598 u44 44) u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R (R Z7636 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u16 Z796 16),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1444,(R (R Z5779 u56 56) u120 120),Z1444,Z1444⟩,⟨(R u109 Z2321 109),(R (R Z6863 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z176,Z3794,(R (R Z7749 u44 44) u108 108),Z176⟩,⟨Z1017,Z4857,Z1017,Z1017⟩,⟨(R Z1653 u80 80),Z6146,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2525 49),Z7022,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4066,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1169,(R (R Z5119 u78 78) u103 103),Z1169,Z1169⟩,⟨Z1856,Z6474,Z1856,Z1856⟩,⟨Z2779,Z7235,Z2779,Z2779⟩⟩,⟨⟨(R Z507 u78 78),Z4318,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1329,Z5401,Z1329,Z1329⟩,⟨Z2052,(R (R Z6724 u44 44) u108 108),Z2052,Z2052⟩,⟨Z3195,Z7522,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,Z7665,(R u1 Z42 1)⟩,⟨Z922,Z4740,Z922,Z922⟩,⟨(R u93 Z1485 93),Z5903,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),Z6893,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z192,Z3860,(R (R Z7779 u44 44) u108 108),Z192⟩,⟨Z1034,(R Z4907 u78 78),Z1034,Z1034⟩,⟨Z1725,Z6218,Z1725,Z1725⟩,⟨(R u113 Z2558 113),(R Z7094 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z368 16),Z4114,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1199,(R Z5152 u78 78),Z1199,Z1199⟩,⟨Z1924,(R (R Z6542 u44 44) u108 108),Z1924,Z1924⟩,⟨(R u113 Z2927 113),Z7311,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z558,Z4384,Z558,Z558⟩,⟨Z1356,(R Z5473 u103 103),Z1356,Z1356⟩,⟨(R u109 Z2110 109),Z6758,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z3294 127),(R (R Z7550 u44 44) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R (R Z7690 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z962,Z4784,Z962,Z962⟩,⟨(R u29 Z1508 29),(R (R Z6002 u44 44) u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6954,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z263,Z3976,(R Z7816 u64 64),Z263⟩,⟨Z1091,Z5007,Z1091,Z1091⟩,⟨Z1765,Z6350,Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R Z7127 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4160 u78 78) u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1226 u56 56),Z5317,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1956,Z6606,Z1956,Z1956⟩,⟨(R Z2993 u124 124),Z7375,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4454 u56 56) u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1391,(R (R Z5555 u56 56) u120 120),Z1391,Z1391⟩,⟨(R Z2183 u108 108),Z6812,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3353,(R Z7577 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R (R Z7715 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z994,(R Z4818 u103 103),Z994,Z994⟩,⟨(R u93 Z1580 93),Z6078,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6987,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4018 u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1137,(R Z5082 u78 78),Z1137,Z1137⟩,⟨Z1821,Z6414,Z1821,Z1821⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7153 u44 44) u108 108),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z465,Z4266,Z465,Z465⟩,⟨Z1254,Z5347,Z1254,Z1254⟩,⟨Z1984,Z6674,Z1984,Z1984⟩,⟨(R u60 Z3054 60),Z7503,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4536,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1415,(R (R Z5659 u56 56) u120 120),Z1415,Z1415⟩,⟨Z2235,Z6840,Z2235,Z2235⟩,⟨Z3460,Z7607,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R (R Z7612 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u16 (R u15 Z782 15) 16),Z4553,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u60 Z1423 60),(R (R Z5713 u56 56) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2240 u108 108),Z6848,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z161,Z3735,Z7733,Z161⟩,⟨Z999,Z4827,Z999,Z999⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6098 u64 64),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2513 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4035 u56 56) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1144,(R Z5089 u78 78),Z1144,Z1144⟩,⟨Z1830,Z6434,Z1830,Z1830⟩,⟨(R u113 Z2713 113),Z7185,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,Z4278,Z478,Z478⟩,⟨(R u93 Z1292 93),Z5366,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1996,Z6694,Z1996,Z1996⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7509,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R (R Z7645 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4679 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1453,(R (R Z5812 u56 56) u120 120),Z1453,Z1453⟩,⟨Z2329,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2329,Z2329⟩⟩,⟨⟨Z181,Z3811,Z7760,Z181⟩,⟨Z1022,(R Z4868 u103 103),Z1022,Z1022⟩,⟨Z1659,Z6170,Z1659,Z1659⟩,⟨(R u49 Z2531 49),Z7058,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z357,Z4080,Z357,Z357⟩,⟨Z1179,(R Z5125 u78 78),Z1179,Z1179⟩,⟨(R Z1866 u108 108),Z6494,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2784 u120 120),(R (R Z7250 u44 44) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u15 Z518 15),Z4334,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1341,Z5422,Z1341,Z1341⟩,⟨Z2067,Z6735,Z2067,Z2067⟩,⟨(R Z3209 u125 125),(R (R Z7532 u44 44) u108 108),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R (R Z7671 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z930,(R Z4752 u78 78),Z930,Z930⟩,⟨(R u93 Z1491 93),Z5954,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),(R Z6900 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R (R Z7797 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1039,Z4938,Z1039,Z1039⟩,⟨Z1749,Z6246,Z1749,Z1749⟩,⟨(R u49 Z2578 49),Z7104,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z373 16),(R Z4132 u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1204,(R (R Z5167 u78 78) u103 103),Z1204,Z1204⟩,⟨Z1937,Z6562,Z1937,Z1937⟩,⟨(R u60 Z2950 60),Z7318,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z563 u79 79),Z4404,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1368,(R Z5482 u103 103),Z1368,Z1368⟩,⟨Z2136,Z6794,Z2136,Z2136⟩,⟨Z3318,(R Z7556 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R (R Z7698 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z980,Z4793,Z980,Z980⟩,⟨(R u93 Z1530 93),Z6030,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2485 u80 80),Z6968,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z273,Z3990,(R (R (R Z7822 u44 44) u64 64) u108 108),Z273⟩,⟨Z1107,(R (R (R Z5032 u56 56) u103 103) u120 120),Z1107,Z1107⟩,⟨Z1791,Z6366,Z1791,Z1791⟩,⟨(R u113 Z2616 113),Z7137,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4172 u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1232,Z5322,Z1232,Z1232⟩,⟨Z1966,(R Z6626 u64 64),Z1966,Z1966⟩,⟨(R Z2998 u124 124),Z7385,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4516,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1401,(R (R Z5568 u56 56) u120 120),Z1401,Z1401⟩,⟨(R Z2188 u108 108),Z6821,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3375,Z7583,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R (R (R Z7617 u44 44) u64 64) u108 108),(R u1 Z18 1)⟩,⟨(R u16 (R u15 Z786 15) 16),(R Z4590 u103 103),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u60 Z1429 60),Z5736,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6855 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z165,Z3756,(R Z7740 u64 64),Z165⟩,⟨Z1003,Z4836,Z1003,Z1003⟩,⟨Z1637,Z6118,Z1637,Z1637⟩,⟨(R u113 Z2517 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z329,(R Z4050 u78 78),Z329,Z329⟩,⟨Z1148,(R (R (R Z5098 u56 56) u78 78) u120 120),Z1148,Z1148⟩,⟨(R Z1839 u44 44),(R Z6447 u64 64),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2731 u125 125),Z7206,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z488,Z4294,Z488,Z488⟩,⟨Z1310,Z5373,Z1310,Z1310⟩,⟨Z2002,(R Z6710 u64 64),Z2002,Z2002⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7513,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3569,Z7652,Z35⟩,⟨Z904,(R (R Z4714 u56 56) u120 120),Z904,Z904⟩,⟨(R Z1463 u124 124),(R (R Z5843 u56 56) u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2333 45),Z6875,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z185,Z3818,Z7772,Z185⟩,⟨Z1027,(R (R Z4885 u56 56) u120 120),Z1027,Z1027⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6190,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z7083,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z361 16),Z4095,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1186,(R Z5139 u78 78),Z1186,Z1186⟩,⟨(R Z1870 u108 108),Z6510,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2812 u56 56) u63 63),Z7278,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4346,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1348,(R (R Z5439 u56 56) u120 120),Z1348,Z1348⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6741 u44 44) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u127 Z3246 127),Z7537,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R Z7677 u64 64),(R u65 Z67 65)⟩,⟨Z934,(R Z4757 u78 78),Z934,Z934⟩,⟨(R (R u93 Z1499 93) u125 125),Z5974,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6946,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3877,(R (R Z7801 u44 44) u108 108),(R u65 Z239 65)⟩,⟨(R u29 Z1044 29),(R (R Z4948 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,Z6262,Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z7113,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z385,(R Z4142 u78 78),Z385,Z385⟩,⟨Z1212,(R Z5176 u78 78),Z1212,Z1212⟩,⟨Z1946,Z6578,Z1946,Z1946⟩,⟨(R u60 Z2962 60),(R (R Z7336 u44 44) u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z567,(R (R Z4408 u56 56) u120 120),Z567,Z567⟩,⟨Z1382,(R (R Z5495 u56 56) u120 120),Z1382,Z1382⟩,⟨(R Z2159 u44 44),Z6801,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3327,Z7567,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,Z7707,(R u65 Z115 65)⟩,⟨Z986,Z4803,Z986,Z986⟩,⟨(R Z1552 u78 78),Z6050,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2491 49),(R (R Z6975 u44 44) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z286,Z3996,(R (R (R Z7831 u44 44) u64 64) u108 108),Z286⟩,⟨Z1116,(R Z5073 u78 78),Z1116,Z1116⟩,⟨(R Z1812 u103 103),Z6386,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2651 u56 56),(R (R Z7145 u44 44) u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4182 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1239,Z5331,Z1239,Z1239⟩,⟨Z1971,(R (R Z6642 u44 44) u108 108),Z1971,Z1971⟩,⟨(R u127 Z3037 127),Z7492,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4524 u103 103),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1408,(R (R Z5604 u56 56) u120 120),Z1408,Z1408⟩,⟨(R Z2211 u44 44),Z6826,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3385,Z7592,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,Z7624,(R u65 Z22 65)⟩,⟨(R u16 Z790 16),(R (R Z4607 u56 56) u120 120),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1440,(R Z5753 u103 103),Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6860,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z173,Z3765,Z7746,Z173⟩,⟨Z1007,Z4852,Z1007,Z1007⟩,⟨Z1645,Z6134,Z1645,Z1645⟩,⟨Z2522,(R (R Z7017 u44 44) u108 108),Z2522,Z2522⟩⟩,⟨⟨(R Z349 u103 103),Z4060,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1160,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1160,Z1160⟩,⟨Z1850,Z6462,Z1850,Z1850⟩,⟨Z2770,(R Z7214 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z501,Z4306,Z501,Z501⟩,⟨Z1323,(R (R Z5386 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2034,Z6719,Z2034,Z2034⟩,⟨(R Z3181 u64 64),Z7518,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3577,Z7662,(R u1 Z39 1)⟩,⟨Z908,Z4736,Z908,Z908⟩,⟨(R u29 Z1477 29),(R (R Z5864 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z6887,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z189,Z3854,(R (R Z7776 u44 44) u108 108),Z189⟩,⟨Z1031,(R (R Z4899 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6206 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z365,Z4102,Z365,Z365⟩,⟨Z1196,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1196,Z1196⟩,⟨(R u109 Z1906 109),(R Z6530 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2893,Z7307,Z2893,Z2893⟩⟩,⟨⟨Z547,(R (R Z4356 u56 56) u120 120),Z547,Z547⟩,⟨Z1353,Z5464,Z1353,Z1353⟩,⟨(R Z2082 u120 120),Z6746,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7547 u44 44) u108 108),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R Z7687 u64 64),(R u65 Z71 65)⟩,⟨Z958,(R Z4763 u78 78),Z958,Z958⟩,⟨(R u29 Z1505 29),Z5990,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6950,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z256,Z3973,Z7809,Z256⟩,⟨(R u93 Z1082 93),(R Z4971 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1761,Z6282,Z1761,Z1761⟩,⟨(R u113 Z2602 113),Z7120,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z392,(R Z4155 u78 78),Z392,Z392⟩,⟨Z1222,Z5313,Z1222,Z1222⟩,⟨Z1950,Z6594,Z1950,Z1950⟩,⟨Z2990,(R (R Z7355 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z576 16),Z4442,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1388,(R Z5534 u103 103),Z1388,Z1388⟩,⟨Z2179,Z6807,Z2179,Z2179⟩,⟨Z3337,Z7572,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R Z7711 u64 64),(R u65 Z125 65)⟩,⟨Z991,(R (R Z4809 u56 56) u120 120),Z991,Z991⟩,⟨(R u29 Z1564 29),Z6066,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),(R Z6981 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4013,(R Z7845 u64 64),(R Z295 u78 78)⟩,⟨Z1122,(R Z5078 u78 78),Z1122,Z1122⟩,⟨(R Z1817 u103 103),Z6402,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7150,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z455,Z4260,Z455,Z455⟩,⟨(R Z1250 u120 120),Z5340,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1975,Z6662,Z1975,Z1975⟩,⟨(R u127 Z3044 127),Z7498,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u16 Z684 16),Z4531,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1412,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1412,Z1412⟩,⟨Z2230,Z6833,Z2230,Z2230⟩,⟨Z3455,Z7600,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,Z7637,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1445,(R (R Z5784 u56 56) u120 120),Z1445,Z1445⟩,⟨(R u109 Z2322 109),(R (R Z6864 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z177,Z3795,(R (R Z7750 u44 44) u108 108),Z177⟩,⟨Z1018,Z4859,Z1018,Z1018⟩,⟨(R Z1655 u80 80),Z6150,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),(R Z7026 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z353,Z4070,Z353,Z353⟩,⟨Z1170,(R Z5120 u78 78),Z1170,Z1170⟩,⟨Z1857,Z6478,Z1857,Z1857⟩,⟨Z2780,(R Z7237 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R Z508 u78 78),Z4322,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1330,Z5403,Z1330,Z1330⟩,⟨(R Z2053 u56 56),Z6725,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3205 u125 125),(R (R Z7524 u44 44) u108 108),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R Z7666 u64 64),(R u1 Z43 1)⟩,⟨Z923,Z4741,Z923,Z923⟩,⟨(R u93 Z1486 93),Z5907,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R (R Z6894 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z193,Z3861,(R (R Z7780 u44 44) u108 108),Z193⟩,⟨Z1035,(R Z4910 u78 78),Z1035,Z1035⟩,⟨Z1734,Z6222,Z1734,Z1734⟩,⟨Z2574,Z7095,Z2574,Z2574⟩⟩,⟨⟨Z369,Z4115,Z369,Z369⟩,⟨Z1200,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1200,Z1200⟩,⟨Z1925,Z6546,Z1925,Z1925⟩,⟨(R u113 Z2934 113),(R (R Z7313 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z559 u79 79),Z4386,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1357,Z5474,Z1357,Z1357⟩,⟨(R u109 Z2116 109),(R (R Z6772 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z3300 127),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,Z7692,(R u1 Z90 1)⟩,⟨Z967,Z4785,Z967,Z967⟩,⟨(R u29 Z1509 29),Z6006,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2469,Z6956,Z2469,Z2469⟩⟩,⟨⟨Z267,(R Z3978 u78 78),(R (R Z7818 u44 44) u108 108),Z267⟩,⟨Z1095,(R (R Z5008 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1770,Z6351,Z1770,Z1770⟩,⟨(R u113 Z2612 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4163 u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1227 u56 56),Z5318,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1960,Z6610,Z1960,Z1960⟩,⟨(R Z2994 u124 124),(R (R Z7377 u44 44) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z593,(R (R Z4455 u56 56) u120 120),Z593,Z593⟩,⟨Z1393,(R Z5559 u103 103),Z1393,Z1393⟩,⟨(R Z2184 u108 108),Z6813,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3357,Z7578,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R (R Z7716 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z995,Z4819,Z995,Z995⟩,⟨(R u93 Z1581 93),Z6082,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4019 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1140,(R Z5083 u78 78),Z1140,Z1140⟩,⟨Z1822,Z6418,Z1822,Z1822⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7154 u44 44) u108 108),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z466,Z4270,Z466,Z466⟩,⟨(R u29 Z1255 29),Z5350,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1987,Z6678,Z1987,Z1987⟩,⟨(R u60 Z3056 60),(R (R Z7505 u44 44) u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R (R Z4538 u56 56) u120 120),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u60 Z1417 60),(R (R Z5676 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2236 u108 108),(R (R Z6841 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3463,Z7608,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R (R Z7613 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u16 (R u15 Z783 15) 16),Z4556,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u60 Z1426 60),(R (R Z5721 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2241,(R (R Z6849 u44 44) u108 108),Z2241,Z2241⟩⟩,⟨⟨Z162,Z3737,(R (R Z7734 u44 44) u108 108),Z162⟩,⟨Z1000,Z4829,Z1000,Z1000⟩,⟨Z1606,Z6102,Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z7004,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4036 u56 56) u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1145,(R Z5092 u78 78),Z1145,Z1145⟩,⟨Z1831,Z6438,Z1831,Z1831⟩,⟨(R u113 Z2714 113),Z7202,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z482,(R Z4284 u103 103),Z482,Z482⟩,⟨Z1304,Z5367,Z1304,Z1304⟩,⟨Z1998,(R Z6698 u64 64),Z1998,Z1998⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7510,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3551,Z7647,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4695 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1456,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1456,Z1456⟩,⟨(R u45 Z2330 45),Z6869,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z182,Z3813,(R Z7767 u64 64),Z182⟩,⟨Z1023,(R (R Z4872 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6178,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z7060,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z358 16),Z4088,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1180,(R Z5131 u78 78),Z1180,Z1180⟩,⟨Z1867,Z6498,Z1867,Z1867⟩,⟨(R Z2786 u120 120),(R (R Z7258 u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u15 Z519 15),Z4336,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1343,(R Z5423 u103 103),Z1343,Z1343⟩,⟨Z2069,Z6736,Z2069,Z2069⟩,⟨(R u127 Z3242 127),Z7533,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R (R (R Z7672 u44 44) u64 64) u108 108),(R u65 Z64 65)⟩,⟨Z931,(R Z4753 u78 78),Z931,Z931⟩,⟨(R u93 Z1493 93),Z5958,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z6903,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R (R Z7798 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1040,Z4939,Z1040,Z1040⟩,⟨Z1751,Z6250,Z1751,Z1751⟩,⟨(R u49 Z2579 49),Z7110,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z380,(R Z4134 u78 78),Z380,Z380⟩,⟨Z1206,(R (R (R (R Z5168 u56 56) u78 78) u103 103) u120 120),Z1206,Z1206⟩,⟨Z1940,(R Z6566 u64 64),Z1940,Z1940⟩,⟨(R u60 Z2958 60),(R Z7319 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4405 u56 56) u120 120),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1369,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1369,Z1369⟩,⟨Z2145,Z6795,Z2145,Z2145⟩,⟨Z3319,Z7558,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,Z7700,(R u1 Z101 1)⟩,⟨Z983,(R (R Z4795 u56 56) u120 120),Z983,Z983⟩,⟨(R u93 Z1531 93),Z6034,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6970 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z276,Z3991,(R (R Z7824 u44 44) u108 108),Z276⟩,⟨Z1108,(R (R Z5038 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1799,(R (R Z6374 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u113 Z2617 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z406,(R (R (R Z4174 u56 56) u78 78) u120 120),Z406,Z406⟩,⟨Z1233,(R (R Z5323 u56 56) u120 120),Z1233,Z1233⟩,⟨Z1967,(R (R Z6630 u44 44) u108 108),Z1967,Z1967⟩,⟨Z2999,Z7489,Z2999,Z2999⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4519,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1402,(R (R Z5577 u56 56) u120 120),Z1402,Z1402⟩,⟨Z2189,(R (R Z6822 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3376,(R Z7587 u64 64),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,Z7618,(R u65 Z19 65)⟩,⟨(R u16 (R u15 Z787 15) 16),Z4595,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u60 Z1431 60),(R (R Z5739 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2313 109),(R (R Z6856 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z166,Z3759,(R (R Z7741 u44 44) u108 108),Z166⟩,⟨Z1004,Z4838,Z1004,Z1004⟩,⟨Z1639,Z6122,Z1639,Z1639⟩,⟨(R u113 Z2518 113),Z7011,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z332,(R Z4051 u78 78),Z332,Z332⟩,⟨Z1154,(R (R Z5107 u78 78) u103 103),Z1154,Z1154⟩,⟨Z1845,Z6450,Z1845,Z1845⟩,⟨Z2734,(R (R Z7208 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z489,Z4296,Z489,Z489⟩,⟨Z1315,(R Z5374 u103 103),Z1315,Z1315⟩,⟨Z2030,Z6713,Z2030,Z2030⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7515 u44 44) u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R (R Z7653 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z905,(R (R Z4715 u56 56) u120 120),Z905,Z905⟩,⟨(R Z1464 u124 124),(R (R Z5848 u56 56) u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2334 45),(R Z6877 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z186,Z3821,Z7773,Z186⟩,⟨Z1028,Z4887,Z1028,Z1028⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6194,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z7084,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z362 16),Z4098,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1187,(R (R Z5140 u78 78) u103 103),Z1187,Z1187⟩,⟨Z1871,Z6514,Z1871,Z1871⟩,⟨(R u127 Z2828 127),Z7280,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z541,Z4348,Z541,Z541⟩,⟨Z1349,Z5445,Z1349,Z1349⟩,⟨(R (R Z2079 u103 103) u120 120),Z6742,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7538 u64 64),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,Z7678,(R u65 Z68 65)⟩,⟨Z936,(R Z4758 u78 78),Z936,Z936⟩,⟨Z1500,Z5978,Z1500,Z1500⟩,⟨(R u45 Z2393 45),Z6947,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z244,Z3878,(R (R (R Z7802 u44 44) u64 64) u108 108),Z244⟩,⟨(R u93 Z1070 93),Z4957,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1758,(R (R Z6266 u44 44) u108 108),Z1758,Z1758⟩,⟨(R u49 Z2589 49),Z7115,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z386,(R Z4146 u78 78),Z386,Z386⟩,⟨Z1213,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1213,Z1213⟩,⟨Z1947,Z6582,Z1947,Z1947⟩,⟨Z2965,Z7345,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z570 16),Z4426,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1383,(R (R Z5499 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2161,Z6803,Z2161,Z2161⟩,⟨Z3328,Z7568,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,Z7708,(R u65 Z116 65)⟩,⟨Z988,Z4804,Z988,Z988⟩,⟨Z1553,Z6054,Z1553,Z1553⟩,⟨(R u49 Z2494 49),Z6976,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z289,Z3998,(R (R (R Z7832 u44 44) u64 64) u108 108),Z289⟩,⟨Z1117,(R Z5074 u78 78),Z1117,Z1117⟩,⟨(R Z1813 u103 103),Z6390,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2664,Z7147,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z441 65),Z4254,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1241,(R Z5332 u103 103),Z1241,Z1241⟩,⟨Z1972,(R (R Z6646 u44 44) u108 108),Z1972,Z1972⟩,⟨(R u127 Z3038 127),(R (R Z7494 u44 44) u108 108),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4526,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1409,Z5606,Z1409,Z1409⟩,⟨(R Z2212 u44 44),(R Z6828 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3417,Z7594,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,Z7633,(R u65 Z23 65)⟩,⟨(R u16 Z791 16),(R (R Z4608 u56 56) u120 120),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1441,(R (R Z5757 u56 56) u120 120),Z1441,Z1441⟩,⟨(R u109 Z2318 109),Z6861,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z174,Z3774,(R Z7747 u64 64),Z174⟩,⟨Z1008,Z4854,Z1008,Z1008⟩,⟨Z1647,Z6138,Z1647,Z1647⟩,⟨(R u49 Z2523 49),(R (R Z7019 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4062,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1165,(R Z5115 u78 78),Z1165,Z1165⟩,⟨Z1851,(R (R Z6466 u44 44) u108 108),Z1851,Z1851⟩,⟨Z2777,Z7224,Z2777,Z2777⟩⟩,⟨⟨Z505,Z4314,Z505,Z505⟩,⟨Z1327,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1327,Z1327⟩,⟨Z2035,Z6720,Z2035,Z2035⟩,⟨(R Z3182 u64 64),Z7519,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,Z7663,(R u1 Z40 1)⟩,⟨Z920,Z4737,Z920,Z920⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5883,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2338 45),Z6889,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z190,Z3855,(R (R Z7777 u44 44) u108 108),Z190⟩,⟨Z1032,(R Z4905 u78 78),Z1032,Z1032⟩,⟨Z1712,Z6210,Z1712,Z1712⟩,⟨(R u113 Z2556 113),Z7089,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z366,(R (R Z4106 u56 56) u120 120),Z366,Z366⟩,⟨Z1197,(R Z5148 u78 78),Z1197,Z1197⟩,⟨(R u109 Z1917 109),Z6534,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2895 49),Z7308,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z548,Z4362,Z548,Z548⟩,⟨Z1354,Z5466,Z1354,Z1354⟩,⟨Z2083,(R Z6747 u64 64),Z2083,Z2083⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7548 u44 44) u108 108),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z87,Z3642,Z7688,Z87⟩,⟨Z959,(R (R (R Z4764 u56 56) u78 78) u120 120),Z959,Z959⟩,⟨(R u29 Z1506 29),Z5994,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6952 u44 44) u108 108),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z261,Z3974,(R Z7811 u64 64),Z261⟩,⟨(R u93 Z1083 93),(R (R Z4975 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1762,Z6286,Z1762,Z1762⟩,⟨(R u113 Z2603 113),(R (R Z7121 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z395,(R Z4156 u78 78),Z395,Z395⟩,⟨(R Z1224 u56 56),Z5314,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1951,(R Z6598 u64 64),Z1951,Z1951⟩,⟨Z2991,(R (R Z7363 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z577 16),Z4446,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1389,(R (R Z5538 u56 56) u120 120),Z1389,Z1389⟩,⟨Z2180,Z6810,Z2180,Z2180⟩,⟨Z3351,Z7573,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R (R Z7712 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z992,Z4816,Z992,Z992⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6070,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2506 113),Z6984,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z296,Z4015,(R Z7847 u64 64),Z296⟩,⟨Z1125,(R Z5079 u78 78),Z1125,Z1125⟩,⟨Z1818,Z6406,Z1818,Z1818⟩,⟨(R Z2677 u120 120),(R Z7151 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z459,Z4262,Z459,Z459⟩,⟨(R Z1252 u120 120),Z5341,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1976,Z6666,Z1976,Z1976⟩,⟨Z3045,(R Z7500 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R Z696 u13 13),Z4532,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1413,(R (R Z5643 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2231,Z6834,Z2231,Z2231⟩,⟨Z3456,(R Z7604 u64 64),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,Z7638,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1447,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1447,Z1447⟩,⟨(R u109 Z2324 109),(R (R Z6865 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z178,Z3799,(R (R Z7751 u44 44) u108 108),Z178⟩,⟨Z1019,(R Z4860 u103 103),Z1019,Z1019⟩,⟨(R Z1656 u80 80),Z6154,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2528 49),Z7028,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z354,Z4074,Z354,Z354⟩,⟨Z1172,(R Z5121 u78 78),Z1172,Z1172⟩,⟨Z1860,Z6482,Z1860,Z1860⟩,⟨(R Z2781 u120 120),(R (R Z7241 u44 44) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4330,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1333,(R (R Z5404 u56 56) u120 120),Z1333,Z1333⟩,⟨(R Z2054 u56 56),Z6726,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3206 u125 125),Z7525,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R (R Z7667 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z924,(R Z4743 u103 103),Z924,Z924⟩,⟨(R u93 Z1487 93),Z5915,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),Z6895,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z194,Z3864,(R (R (R Z7781 u44 44) u64 64) u108 108),Z194⟩,⟨Z1036,(R Z4916 u78 78),Z1036,Z1036⟩,⟨Z1735,(R Z6230 u64 64),Z1735,Z1735⟩,⟨Z2575,Z7097,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z370 16),(R Z4126 u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1201,(R Z5158 u78 78),Z1201,Z1201⟩,⟨Z1930,Z6550,Z1930,Z1930⟩,⟨(R u113 Z2939 113),Z7314,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z560 u79 79),Z4388,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1358,Z5475,Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z6776,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3306,Z7552,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,Z7694,(R u1 Z91 1)⟩,⟨Z968,Z4789,Z968,Z968⟩,⟨(R u29 Z1510 29),Z6010,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2475,(R Z6958 u64 64),Z2475,Z2475⟩⟩,⟨⟨Z268,(R Z3980 u78 78),(R (R Z7819 u44 44) u108 108),Z268⟩,⟨Z1096,(R Z5013 u103 103),Z1096,Z1096⟩,⟨Z1771,Z6354,Z1771,Z1771⟩,⟨(R u113 Z2613 113),Z7132,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z402,(R Z4164 u78 78),Z402,Z402⟩,⟨Z1228,(R Z5319 u103 103),Z1228,Z1228⟩,⟨Z1962,Z6614,Z1962,Z1962⟩,⟨(R Z2995 u124 124),(R (R Z7378 u44 44) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z594,Z4462,Z594,Z594⟩,⟨Z1394,(R Z5560 u103 103),Z1394,Z1394⟩,⟨(R Z2185 u108 108),Z6815,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3359,Z7580,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R (R (R Z7717 u44 44) u64 64) u108 108),(R u65 Z130 65)⟩,⟨Z996,Z4820,Z996,Z996⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6086,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2510 113),Z6995,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,(R Z4020 u103 103),Z300,Z300⟩,⟨Z1141,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1141,Z1141⟩,⟨Z1824,(R (R Z6422 u44 44) u108 108),Z1824,Z1824⟩,⟨Z2681,(R Z7162 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z471,Z4272,Z471,Z471⟩,⟨(R u93 Z1281 93),Z5358,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1989,Z6682,Z1989,Z1989⟩,⟨(R u60 Z3061 60),Z7506,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R (R Z4539 u56 56) u120 120),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨Z1419,(R (R Z5698 u56 56) u120 120),Z1419,Z1419⟩,⟨(R Z2237 u108 108),Z6843,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3488,Z7609,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R (R Z7614 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u16 (R u15 Z784 15) 16),(R (R Z4575 u56 56) u120 120),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1427,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1427,Z1427⟩,⟨(R u45 Z2299 45),Z6851,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z163,Z3738,Z7736,Z163⟩,⟨Z1001,Z4831,Z1001,Z1001⟩,⟨(R u16 Z1623 16),Z6106,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2515 113),Z7006,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4042,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1146,(R Z5093 u78 78),Z1146,Z1146⟩,⟨Z1834,Z6442,Z1834,Z1834⟩,⟨(R u113 Z2720 113),Z7203,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z483,Z4286,Z483,Z483⟩,⟨Z1307,(R (R Z5369 u56 56) u120 120),Z1307,Z1307⟩,⟨Z1999,Z6702,Z1999,Z1999⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7511 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7649,(R u65 Z32 65)⟩,⟨Z883,(R (R Z4696 u56 56) u120 120),Z883,Z883⟩,⟨(R Z1461 u124 124),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2331 45),Z6871,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z183,Z3816,(R (R Z7769 u44 44) u108 108),Z183⟩,⟨Z1024,(R (R (R Z4879 u56 56) u103 103) u120 120),Z1024,Z1024⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6182,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7061 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z359,(R Z4091 u103 103),Z359,Z359⟩,⟨Z1181,(R Z5132 u78 78),Z1181,Z1181⟩,⟨(R Z1868 u108 108),Z6502,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2787,(R (R Z7272 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u15 Z524 15),(R Z4338 u103 103),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1345,(R (R Z5427 u56 56) u120 120),Z1345,Z1345⟩,⟨Z2071,Z6737,Z2071,Z2071⟩,⟨(R u127 Z3244 127),Z7534,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,Z7673,(R u65 Z65 65)⟩,⟨Z932,(R Z4754 u78 78),Z932,Z932⟩,⟨(R u93 Z1494 93),Z5962,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z6914,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R (R Z7799 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1041,Z4942,Z1041,Z1041⟩,⟨Z1753,Z6254,Z1753,Z1753⟩,⟨(R u49 Z2586 49),(R (R Z7111 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z382,(R Z4136 u78 78),Z382,Z382⟩,⟨Z1207,(R Z5172 u78 78),Z1207,Z1207⟩,⟨Z1943,Z6570,Z1943,Z1943⟩,⟨(R u60 Z2959 60),(R (R Z7325 u44 44) u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z565,(R (R Z4406 u56 56) u120 120),Z565,Z565⟩,⟨Z1380,(R (R Z5490 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2156,(R (R Z6799 u44 44) u108 108),Z2156,Z2156⟩,⟨Z3320,(R Z7563 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3680,(R Z7704 u64 64),(R u1 Z102 1)⟩,⟨Z984,Z4799,Z984,Z984⟩,⟨(R u93 Z1533 93),Z6038,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6971,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z277,Z3992,(R (R Z7825 u44 44) u108 108),Z277⟩,⟨Z1111,(R (R Z5047 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1800,Z6378,Z1800,Z1800⟩,⟨Z2628,Z7140,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4175 u56 56) u78 78) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1235,Z5327,Z1235,Z1235⟩,⟨Z1968,(R (R Z6634 u44 44) u108 108),Z1968,Z1968⟩,⟨(R u60 Z3009 60),Z7490,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4520,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1406,(R (R Z5582 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2209,Z6823,Z2209,Z2209⟩,⟨Z3382,Z7589,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z7620,(R u65 Z20 65)⟩,⟨(R u16 Z788 16),(R (R Z4605 u56 56) u120 120),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u60 Z1432 60),(R (R Z5743 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2314 109),Z6858,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z167,Z3762,Z7743,Z167⟩,⟨Z1005,Z4840,Z1005,Z1005⟩,⟨Z1641,Z6126,Z1641,Z1641⟩,⟨(R u113 Z2519 113),Z7012,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4052 u78 78),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1155,(R Z5108 u78 78),Z1155,Z1155⟩,⟨Z1847,Z6454,Z1847,Z1847⟩,⟨Z2754,Z7209,Z2754,Z2754⟩⟩,⟨⟨Z499,(R (R Z4298 u56 56) u120 120),Z499,Z499⟩,⟨Z1321,Z5376,Z1321,Z1321⟩,⟨Z2031,Z6717,Z2031,Z2031⟩,⟨Z3158,Z7516,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,Z7655,(R u1 Z37 1)⟩,⟨Z906,(R Z4733 u78 78),Z906,Z906⟩,⟨(R Z1465 u124 124),(R (R Z5853 u56 56) u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2335 45),(R Z6880 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z187,Z3823,Z7774,Z187⟩,⟨Z1029,(R (R Z4890 u56 56) u120 120),Z1029,Z1029⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6198,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),Z7085,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z363,Z4099,Z363,Z363⟩,⟨Z1193,(R Z5141 u78 78),Z1193,Z1193⟩,⟨(R u45 Z1873 45),Z6518,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u127 Z2831 127),(R Z7282 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z542,Z4350,Z542,Z542⟩,⟨Z1350,(R (R Z5450 u56 56) u120 120),Z1350,Z1350⟩,⟨(R (R Z2080 u103 103) u120 120),Z6743,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7539 u44 44) u108 108),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,Z7679,(R u65 Z69 65)⟩,⟨Z941,(R (R Z4760 u78 78) u103 103),Z941,Z941⟩,⟨(R u29 Z1501 29),Z5982,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6948,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨Z247,Z3879,Z7803,Z247⟩,⟨(R u93 Z1076 93),Z4961,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1759,Z6270,Z1759,Z1759⟩,⟨(R u49 Z2590 49),(R Z7117 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z389,(R Z4147 u78 78),Z389,Z389⟩,⟨Z1215,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1215,Z1215⟩,⟨Z1948,Z6586,Z1948,Z1948⟩,⟨Z2979,(R (R Z7346 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z571 16),Z4430,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1384,(R (R Z5504 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2170,(R Z6805 u64 64),Z2170,Z2170⟩,⟨Z3333,Z7570,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,Z7709,(R u65 Z117 65)⟩,⟨Z989,(R Z4805 u103 103),Z989,Z989⟩,⟨(R u29 Z1555 29),Z6058,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),Z6977,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z292,Z4007,Z7840,Z292⟩,⟨Z1119,(R Z5075 u78 78),Z1119,Z1119⟩,⟨(R Z1814 u103 103),Z6394,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2670,Z7148,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z446 65),Z4256,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1244,Z5333,Z1244,Z1244⟩,⟨Z1973,Z6654,Z1973,Z1973⟩,⟨(R u127 Z3042 127),Z7495,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4527,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1410,Z5608,Z1410,Z1410⟩,⟨(R Z2214 u44 44),Z6831,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3451,Z7597,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z7635,(R u65 Z24 65)⟩,⟨(R u16 Z792 16),(R Z4627 u103 103),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1442,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1442,Z1442⟩,⟨(R u109 Z2319 109),(R Z6862 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z175,Z3793,(R (R Z7748 u44 44) u108 108),Z175⟩,⟨Z1009,(R (R Z4855 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1650,(R (R Z6142 u44 44) u108 108),Z1650,Z1650⟩,⟨(R u49 Z2524 49),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4064,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1167,(R Z5118 u78 78),Z1167,Z1167⟩,⟨Z1854,Z6470,Z1854,Z1854⟩,⟨Z2778,Z7228,Z2778,Z2778⟩⟩,⟨⟨(R Z506 u78 78),Z4316,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1328,Z5398,Z1328,Z1328⟩,⟨Z2043,Z6723,Z2043,Z2043⟩,⟨Z3183,(R Z7521 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,Z7664,(R u1 Z41 1)⟩,⟨Z921,Z4739,Z921,Z921⟩,⟨(R u93 Z1484 93),Z5899,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),Z6890,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z191,Z3859,(R (R Z7778 u44 44) u108 108),Z191⟩,⟨Z1033,(R Z4906 u78 78),Z1033,Z1033⟩,⟨Z1723,Z6214,Z1723,Z1723⟩,⟨(R u113 Z2557 113),Z7091,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4107 u56 56) u120 120),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1198,(R (R Z5149 u78 78) u103 103),Z1198,Z1198⟩,⟨(R Z1920 u103 103),Z6538,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2921 113),Z7309,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,Z4382,Z554,Z554⟩,⟨Z1355,(R (R Z5469 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u45 Z2084 45),(R (R Z6757 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3293 127),(R (R Z7549 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z7689,Z88⟩,⟨Z960,(R Z4766 u78 78),Z960,Z960⟩,⟨(R u29 Z1507 29),Z5998,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6953,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z262,Z3975,(R Z7814 u64 64),Z262⟩,⟨(R u93 Z1088 93),(R Z5004 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1763,(R Z6290 u64 64),Z1763,Z1763⟩,⟨(R u113 Z2604 113),Z7122,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z398,(R (R Z4159 u78 78) u103 103),Z398,Z398⟩,⟨(R Z1225 u56 56),Z5316,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1954,(R (R Z6602 u44 44) u108 108),Z1954,Z1954⟩,⟨Z2992,(R (R Z7370 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z579,Z4450,Z579,Z579⟩,⟨Z1390,(R (R Z5547 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2182,(R (R Z6811 u44 44) u108 108),Z2182,Z2182⟩,⟨Z3352,Z7575,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R (R Z7713 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z993,Z4817,Z993,Z993⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z6074 u44 44) u108 108),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2507 113),(R (R Z6985 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4016,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1134,(R Z5081 u78 78),Z1134,Z1134⟩,⟨Z1819,Z6410,Z1819,Z1819⟩,⟨(R Z2678 u124 124),(R (R Z7152 u44 44) u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z460,Z4265,Z460,Z460⟩,⟨(R Z1253 u120 120),Z5345,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1983,(R Z6670 u64 64),Z1983,Z1983⟩,⟨(R Z3049 u124 124),Z7501,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4534,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1414,(R (R Z5648 u56 56) u120 120),Z1414,Z1414⟩,⟨Z2232,(R Z6838 u64 64),Z2232,Z2232⟩,⟨Z3458,(R (R Z7605 u44 44) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,(R Z7642 u64 64),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4659 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1450,(R (R Z5798 u56 56) u120 120),Z1450,Z1450⟩,⟨(R u109 Z2326 109),(R (R Z6866 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z179,Z3800,(R (R Z7752 u44 44) u108 108),Z179⟩,⟨Z1020,Z4862,Z1020,Z1020⟩,⟨(R Z1657 u80 80),Z6158,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2529 49),(R Z7030 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 Z355 16),Z4078,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1175,(R Z5122 u78 78),Z1175,Z1175⟩,⟨Z1863,Z6486,Z1863,Z1863⟩,⟨(R Z2782 u120 120),Z7243,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z511 u78 78),Z4332,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1335,(R (R Z5408 u56 56) u120 120),Z1335,Z1335⟩,⟨(R Z2055 u56 56),Z6728,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3207 u125 125),Z7526,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R (R Z7668 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z926,Z4746,Z926,Z926⟩,⟨(R u93 Z1489 93),Z5935,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z6896,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,Z7788,(R u1 Z195 1)⟩,⟨Z1037,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1037,Z1037⟩,⟨Z1736,Z6238,Z1736,Z1736⟩,⟨(R u49 Z2576 49),Z7099,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4128 u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1202,(R Z5160 u78 78),Z1202,Z1202⟩,⟨Z1931,Z6554,Z1931,Z1931⟩,⟨(R Z2942 u125 125),Z7315,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4390 u103 103),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1359,(R (R Z5477 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u109 Z2122 109),(R Z6778 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7553,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,(R Z7696 u64 64),(R u1 Z92 1)⟩,⟨Z972,Z4790,Z972,Z972⟩,⟨(R u93 Z1527 93),Z6014,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6959,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z269,Z3986,(R (R Z7820 u44 44) u108 108),Z269⟩,⟨Z1099,(R (R Z5017 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1788,Z6358,Z1788,Z1788⟩,⟨(R u113 Z2614 113),Z7134,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4168 u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1229,Z5320,Z1229,Z1229⟩,⟨Z1963,Z6618,Z1963,Z1963⟩,⟨(R Z2996 u124 124),(R (R Z7381 u44 44) u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z599,Z4470,Z599,Z599⟩,⟨Z1395,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1395,Z1395⟩,⟨(R Z2186 u108 108),(R Z6817 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3372,(R (R Z7581 u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z139,Z3722,Z7718,Z139⟩,⟨Z997,(R (R Z4822 u56 56) u120 120),Z997,Z997⟩,⟨(R u93 Z1590 93),Z6090,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6998,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z303,Z4030,Z303,Z303⟩,⟨Z1142,(R Z5086 u78 78),Z1142,Z1142⟩,⟨Z1825,Z6426,Z1825,Z1825⟩,⟨(R u49 Z2682 49),(R Z7166 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z472,Z4274,Z472,Z472⟩,⟨(R u93 Z1286 93),Z5363,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1990,(R Z6686 u64 64),Z1990,Z1990⟩,⟨(R u60 Z3067 60),Z7507,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R (R Z4540 u56 56) u120 120),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u60 Z1420 60),(R (R Z5703 u56 56) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2238 u108 108),Z6845,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3489,Z7610,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34737 ok34737)
