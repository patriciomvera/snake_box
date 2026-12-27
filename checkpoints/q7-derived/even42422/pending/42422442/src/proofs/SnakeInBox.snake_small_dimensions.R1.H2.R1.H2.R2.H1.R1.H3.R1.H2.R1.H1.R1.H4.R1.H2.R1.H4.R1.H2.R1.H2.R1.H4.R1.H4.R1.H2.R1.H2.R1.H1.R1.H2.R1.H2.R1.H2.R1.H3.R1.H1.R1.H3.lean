import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s37712 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1108019665060905138) (lf 8781623039076013375510) (lf 57349)) (node (lf 7896026205551489900690) (lf 819749693805658147) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 6936804533563976614036) (lf 7379508364282998194206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933395) (lf 891802896575283236) (lf 5704933395) (lf 5704933395))) (node (node (lf 7305658333200028598407) (lf 3227913) (lf 135254426697816) (lf 7305658333200028598407)) (node (lf 999886538786652302) (lf 14362632278) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 94905178124558540946620442) (lf 11543363628) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348821) (lf 7305586267904576503816) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 112711552835717) (lf 3391803) (lf 8781713118765142343716) (lf 112711552835717)) (node (lf 1044936280432214152) (lf 105562780467216) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1614019) (lf 112162400469046) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 127552744914956) (lf 14832738461) (lf 14832738461))) (node (node (lf 1220629) (lf 684626310546522128) (lf 7969885260326791331908) (lf 1220629)) (node (lf 8781505959783715651726) (lf 8265105198911463276568) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668906181) (lf 747682759690207244) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927751) (lf 118757188632596) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 1335435) (lf 16577781943) (lf 17181212708) (lf 1335435)) (node (lf 10330573028832560988168) (lf 864786796906020910) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93696104730989123407855638) (lf 900806792127774750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974708232082422267924) (lf 828759098861748272) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 13490004103) (lf 3277079) (lf 17181884534) (lf 13490004103)) (node (lf 10773348927599370608674) (lf 7895891089861657165840) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4094074925) (lf 8265006131814288850990) (lf 4094074925) (lf 4094074925)) (node (lf 6510288921) (lf 8707610875103090622472) (lf 6510288921) (lf 6510288921))) (node (node (lf 43433863667727) (lf 3293509) (lf 9002839867066505691184) (lf 43433863667727)) (node (lf 59926672416781) (lf 7379400274593406222360) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377247941) (lf 12885540928) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490649) (lf 7231952416195958210572) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 117108525670547) (lf 9663963152) (lf 8707908146763358076998) (lf 117108525670547)) (node (lf 106114751783085) (lf 7527046286976412385308) (lf 106114751783085) (lf 106114751783085)) (node (lf 1679437) (lf 891797947900542990) (lf 1679437) (lf 1679437)) (node (lf 860263) (lf 7969786154746709934100) (lf 860263) (lf 860263)))) (node (node (node (lf 9463472261) (lf 1693418338057388088) (lf 129754184122416) (lf 9463472261)) (node (lf 972878684850667656) (lf 864791194952532022) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653868811560468630) (lf 6715398563727063498796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 1098979472403497016) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 9597722763) (lf 3195173) (lf 8707655926492527198244) (lf 9597722763)) (node (lf 10847144912192639614982) (lf 8264852992934283558928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4228243487) (lf 8264961099116549947444) (lf 4228243487) (lf 4228243487)) (node (lf 1008925627771322520) (lf 8560181037701221892104) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 783713206245908614) (lf 3424599) (lf 8781623053369664536624) (lf 783713206245908614)) (node (lf 130304812884133) (lf 7895990173451506008088) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035945575462789314) (lf 954875276826361932) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876131) (lf 127552879132686) (lf 1876131) (lf 1876131))) (node (node (lf 7822230220957683957892) (lf 878296495806578716) (lf 8781713156148537688168) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 819740899323330588) (lf 12148170899) (lf 12148170899)) (node (lf 1062962225558880396) (lf 10067337238) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693613) (lf 108861718052886) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1543626759) (lf 3162371) (lf 127556503011396) (lf 1543626759)) (node (lf 103914386137229) (lf 112161125417036) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526455) (lf 8264961094718503436332) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415315) (lf 1071986461069115419) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 81000833945388945089052676) (lf 3408175) (lf 1153029267752779812) (lf 81000833945388945089052676)) (node (lf 15637733513) (lf 6715425569931664982032) (lf 15637733513) (lf 15637733513)) (node (lf 1441187619047669808) (lf 954862082686828596) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1728715) (lf 6051171644292049518604) (lf 1728715) (lf 1728715))) (node (node (lf 792713258540826760) (lf 3162467) (lf 8560181064089500958776) (lf 792713258540826760)) (node (lf 91276186993368266130636814) (lf 864774696573861912) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5973286981) (lf 698134917183275016) (lf 5973286981) (lf 5973286981)) (node (lf 7852564549) (lf 1153011674090078222) (lf 7852564549) (lf 7852564549))) (node (node (lf 118207768879251) (lf 819744752982736926) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025198314593222676) (lf 10469621788) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5302198289) (lf 13288824902) (lf 5302198289) (lf 5302198289)) (node (lf 909421) (lf 6494001593950499291158) (lf 909421) (lf 909421))))) (node (node (node (node (lf 155659) (lf 134705544077493) (lf 1153051257046138902) (lf 155659)) (node (lf 1253401) (lf 900827139401121836) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 7896017198347805163550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 1098968479434702884) (lf 16309215443) (lf 16309215443))) (node (node (lf 40133852274697) (lf 3178765) (lf 134155988795496) (lf 40133852274697)) (node (lf 303139) (lf 15033172035) (lf 303139) (lf 303139)) (node (lf 1548443) (lf 117659287601196) (lf 1548443) (lf 1548443)) (node (lf 6510288983) (lf 96766150443016) (lf 6510288983) (lf 6510288983))) (node (node (lf 7527046280383705464964) (lf 3522875) (lf 9076590809066900946982) (lf 7527046280383705464964)) (node (lf 11745468587) (lf 7896107262643771342864) (lf 11745468587) (lf 11745468587)) (node (lf 1613893) (lf 117659958689846) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 135249326424076) (lf 6376054863) (lf 6376054863))) (node (node (lf 15944596496389) (lf 878288798419763216) (lf 9076689904751377694788) (lf 15944596496389)) (node (lf 35737416622125) (lf 6641539521041959993372) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044953874296258756) (lf 972862741059141644) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 6912794663) (lf 134150351650836) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 7158066364012550996100) (lf 7986913385) (lf 118758396592166) (lf 7158066364012550996100)) (node (lf 119307280507029) (lf 107214061289518) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802102669491) (lf 109961766567966) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307530389) (lf 972874286937866288) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 10268778629) (lf 3375389) (lf 7305658340891777351716) (lf 10268778629)) (node (lf 12148121765) (lf 6641530507245635469328) (lf 12148121765) (lf 12148121765)) (node (lf 12953559213) (lf 918829986730311726) (lf 12953559213) (lf 12953559213)) (node (lf 119311441764505) (lf 7231952413996934955016) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 81605370723245044590043142) (lf 3227975) (lf 7969876242132420296752) (lf 81605370723245044590043142)) (node (lf 90673421238059478307651620) (lf 7895918115857467949080) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7822338331541218279556) (lf 123158187999296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564942040) (lf 8707836057283482812428) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 117108525703317) (lf 734172511369134104) (lf 1153049061244076102) (lf 117108525703317)) (node (lf 106114751783057) (lf 7084333436405832597532) (lf 106114751783057) (lf 106114751783057)) (node (lf 5167947789) (lf 9933119508) (lf 5167947789) (lf 5167947789)) (node (lf 15638241481) (lf 9002893894868871446548) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 10000375941) (lf 17249001711) (lf 17181311024) (lf 10000375941)) (node (lf 221203) (lf 12886237248) (lf 221203) (lf 221203)) (node (lf 3825655861) (lf 8264925065921484406828) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834291348) (lf 1071964473856475204) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 13624270987) (lf 3326245) (lf 1153018272636338212) (lf 13624270987)) (node (lf 12282290311) (lf 7084324422609508073488) (lf 12282290311) (lf 12282290311)) (node (lf 1581247) (lf 864790089736650804) (lf 1581247) (lf 1581247)) (node (lf 1007709) (lf 1153030365385375752) (lf 1007709) (lf 1007709))) (node (node (lf 26939175854093) (lf 3391835) (lf 1153049059767681072) (lf 26939175854093)) (node (lf 8707709976289488486564) (lf 7379508360984463310872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575395639430) (lf 7896161338824648720460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892515) (lf 135249460641806) (lf 1892515) (lf 1892515))) (node (node (lf 17044108140551) (lf 864780749122306076) (lf 1153055660864077932) (lf 17044108140551)) (node (lf 16308920467) (lf 864776895597117468) (lf 16308920467) (lf 16308920467)) (node (lf 5302214727) (lf 891797948437413910) (lf 5302214727) (lf 5302214727)) (node (lf 130307833233612) (lf 130851950936086) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 4764917767) (lf 3227907) (lf 135253084520516) (lf 4764917767)) (node (lf 990895282651873428) (lf 13691543628) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288703129) (lf 7896071249239915102252) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441649815) (lf 6789032397843495747592) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 112709673787531) (lf 3375413) (lf 8781541981979301953572) (lf 112709673787531)) (node (lf 12416491657) (lf 810727102998806544) (lf 12416491657) (lf 12416491657)) (node (lf 141300197728441) (lf 116560312827956) (lf 141300197728441) (lf 141300197728441)) (node (lf 1810525) (lf 7231790286609372577804) (lf 1810525) (lf 1810525))) (node (node (lf 96766755192968) (lf 3482023) (lf 8707836081472738623544) (lf 96766755192968)) (node (lf 97318524477583) (lf 900803493592891416) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933166948361) (lf 747682759421771784) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 1153030365788028942) (lf 16443580645) (lf 16443580645))) (node (node (lf 100615582834823) (lf 918841536971112478) (lf 100615582834823) (lf 100615582834823)) (node (lf 99517816152213) (lf 6420241643651337650206) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510190665) (lf 15973179502) (lf 6510190665) (lf 6510190665)) (node (lf 909361) (lf 7305703369191469744150) (lf 909361) (lf 909361))))) (node (node (node (node (lf 1204357) (lf 1103514964915290292) (lf 107763145932836) (lf 1204357)) (node (lf 31337759301641) (lf 107213927071788) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638441930791) (lf 8264961087021922041886) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 882796796832153638) (lf 1744981) (lf 1744981))) (node (node (lf 9740205143286557491204) (lf 3211535) (lf 134156257230956) (lf 9740205143286557491204)) (node (lf 1351843) (lf 6346364587667236257808) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 7379517380278345973806) (lf 1466539) (lf 1466539)) (node (lf 5973401625) (lf 118756383326216) (lf 5973401625) (lf 5973401625))) (node (node (lf 1171471) (lf 3440961) (lf 1153029267886997542) (lf 1171471)) (node (lf 15772016811) (lf 954842291477528592) (lf 15772016811) (lf 15772016811)) (node (lf 97926090784102505085681668) (lf 7896107289032050409536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843423) (lf 6789140486433576091660) (lf 1843423) (lf 1843423))) (node (node (lf 29139004465157) (lf 783715955024183312) (lf 9002983993249698086980) (lf 29139004465157)) (node (lf 4362477615) (lf 7822131141761518780444) (lf 4362477615) (lf 4362477615)) (node (lf 1044953874296258696) (lf 698139315632504846) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257831) (lf 6493992585651732906004) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 2483101701) (lf 7986815033) (lf 134151559610406) (lf 2483101701)) (node (lf 101715094446217) (lf 819754099167117364) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669463) (lf 112160789856286) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237781) (lf 1071953476592713776) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 110511187435657) (lf 3522845) (lf 8781397866791225835556) (lf 110511187435657)) (node (lf 15369412773) (lf 7822122127965194256400) (lf 15369412773) (lf 15369412773)) (node (lf 12684992669) (lf 963865983540903982) (lf 12684992669) (lf 12684992669)) (node (lf 123709622493385) (lf 9002839845076273135624) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 96216999387271) (lf 3178833) (lf 1153029268558086192) (lf 96216999387271)) (node (lf 130303739125925) (lf 7084324427007554584600) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630279) (lf 963880277192065096) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 1153051256375050252) (lf 843877) (lf 843877))) (node (node (lf 99516339626117) (lf 864780748853870616) (lf 8707908156658962727000) (lf 99516339626117)) (node (lf 12953460881) (lf 7822203199355556839452) (lf 12953460881) (lf 12953460881)) (node (lf 112713566560397) (lf 828747553519894548) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 8707908119275567382548) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 13221666949) (lf 16040845503) (lf 127555697705016) (lf 13221666949)) (node (lf 1269907) (lf 918844288233209928) (lf 1269907) (lf 1269907)) (node (lf 35737953542169) (lf 7379508371979579588652) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254343) (lf 1044943975603830854) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 24740152582155) (lf 3260711) (lf 8560118002699601379364) (lf 24740152582155)) (node (lf 12416508069) (lf 7822194185559232315408) (lf 12416508069) (lf 12416508069)) (node (lf 12819226783) (lf 7527172400960118521908) (lf 12819226783) (lf 12819226783)) (node (lf 104576584825608356753915930) (lf 1153040260990173192) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 3288473615) (lf 3539291) (lf 1153055656837546032) (lf 3288473615)) (node (lf 8707709976289488437388) (lf 7084369463003828371480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259987013) (lf 963886874261880910) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 6789140487533087719438) (lf 1990851) (lf 1990851))) (node (node (lf 30238650327059) (lf 954852741669879836) (lf 30238650327059) (lf 30238650327059)) (node (lf 64324987412517) (lf 900805692616146972) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232104501263) (lf 1107970730551590934) (lf 52232104501263) (lf 52232104501263)) (node (lf 1067481769849749676) (lf 6493992586751244533782) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 129755660517446) (lf 11208302727)) (node (lf 10551816850382935736334) (lf 117653516173379) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516157) (lf 900814488709169196) (lf 516157) (lf 516157)) (node (lf 135804116066455) (lf 6789041405042750504968) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 86321394720901) (lf 3522869) (lf 8560262117887677497380) (lf 86321394720901)) (node (lf 15637881009) (lf 7527091316375616405520) (lf 15637881009) (lf 15637881009)) (node (lf 1153027620231151800) (lf 864791189248278582) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6241820749) (lf 9002686724887965515788) (lf 6241820749) (lf 6241820749))) (node (node (lf 82814444134824463330082835) (lf 3424633) (lf 8781695115361749106744) (lf 82814444134824463330082835)) (node (lf 96218744414351) (lf 109961363914776) (lf 96218744414351) (lf 96218744414351)) (node (lf 7047028745) (lf 891797947497889800) (lf 7047028745) (lf 7047028745)) (node (lf 15906676933) (lf 82473304375316) (lf 15906676933) (lf 15906676933))) (node (node (lf 118208171532435) (lf 10940039198) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702859493557) (lf 7527046288075924013086) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510190609) (lf 16509788278) (lf 6510190609) (lf 6510190609)) (node (lf 860209) (lf 9076590800270807924758) (lf 860209) (lf 860209))))) (node (node (node (node (lf 1204359) (lf 7986667575) (lf 129753378816036) (lf 1204359)) (node (lf 48929945329673) (lf 810743601377476654) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638307581975) (lf 7896071241543333707806) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327403610133) (lf 1071947981182058534) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 9731907719) (lf 3178773) (lf 135255903092846) (lf 9731907719)) (node (lf 1351717) (lf 7379382255796850196496) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 100067235512366) (lf 1548349) (lf 1548349)) (node (lf 48933972287513) (lf 134149546344456) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 43433863553039) (lf 3547567) (lf 7231952435987167510576) (lf 43433863553039)) (node (lf 26941055131661) (lf 117657408552976) (lf 26941055131661) (lf 26941055131661)) (node (lf 117111747322053) (lf 7822338327135587500096) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 8781388846397831544844) (lf 1826975) (lf 1826975))) (node (node (lf 86321931657363) (lf 918813493921341456) (lf 8707836089169320017990) (lf 86321931657363)) (node (lf 3288702993) (lf 6420241642551826022428) (lf 3288702993) (lf 3288702993)) (node (lf 15772262603) (lf 747682759824424974) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 8560027921910960783380) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 4630618117) (lf 7852466233) (lf 107763951239216) (lf 4630618117)) (node (lf 828746454143238280) (lf 954862087988478004) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 116558836432926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 972878684984377400) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 1138699) (lf 3473695) (lf 7231916400593078714404) (lf 1138699)) (node (lf 56628540203047) (lf 6715326490739862650896) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592303) (lf 117659421818926) (lf 4362592303) (lf 4362592303)) (node (lf 1008925627905638600) (lf 8707745983091911983112) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 6420178585566483398790) (lf 3490133) (lf 9002902917461288992816) (lf 6420178585566483398790)) (node (lf 103915728511117) (lf 94568200896536) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821732469624815622) (lf 116561655005256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 90169483231246) (lf 1892581) (lf 1892581))) (node (node (lf 6641530511650192507012) (lf 10201096216) (lf 8781713147352444665944) (lf 6641530511650192507012)) (node (lf 3557187603) (lf 7379508363183486566428) (lf 3557187603) (lf 3557187603)) (node (lf 130305886822541) (lf 1044920335634071572) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 90170020102166) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 1006706695) (lf 140753462083774) (lf 135252279214136) (lf 1006706695)) (node (lf 10478164980977407000588) (lf 13423108168) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11511056563710617616408) (lf 98967589650476) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 103366625961301253300994070) (lf 1044953871208480856) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 42333143965709) (lf 3391789) (lf 1153022670682914852) (lf 42333143965709)) (node (lf 11879637129) (lf 7527055287578597376016) (lf 11879637129) (lf 11879637129)) (node (lf 11806208975238779568176) (lf 109963242962996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810587) (lf 1153049057083326472) (lf 1810587) (lf 1810587))) (node (node (lf 3288473609) (lf 3440993) (lf 8560172056890246201400) (lf 3288473609)) (node (lf 61026184060967) (lf 7896026202248525037592) (lf 61026184060967) (lf 61026184060967)) (node (lf 4899528713) (lf 8265105231896812109908) (lf 4899528713) (lf 4899528713)) (node (lf 7047258181) (lf 8560027918612425900046) (lf 7047258181) (lf 7047258181))) (node (node (lf 84022336846697872777953286) (lf 10469531676) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 64324987297813) (lf 7822338307344378200092) (lf 64324987297813) (lf 64324987297813)) (node (lf 647245) (lf 12348489755) (lf 647245) (lf 647245)) (node (lf 16040943791) (lf 8781388851895389683734) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 17181491270) (lf 13355835527)) (node (lf 86441664369572064459407374) (lf 14228414548) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516139) (lf 7822338316140471222316) (lf 516139) (lf 516139)) (node (lf 9076770979996205891734) (lf 7305577260705321746440) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 112710479126669) (lf 3506487) (lf 1153040262869221412) (lf 112710479126669)) (node (lf 1044936280432230564) (lf 100065222246416) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 565315) (lf 7896107283534492270646) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 101164465455116) (lf 15101305037) (lf 15101305037))) (node (node (lf 12013723795) (lf 3187075) (lf 9003074058645175894072) (lf 12013723795)) (node (lf 131403384938639) (lf 10201186328) (lf 131403384938639) (lf 131403384938639)) (node (lf 110514274869385) (lf 698139315498287116) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 96766955749396) (lf 15369543845) (lf 15369543845))) (node (node (lf 118209782210711) (lf 783720904101576748) (lf 118209782210711) (lf 118209782210711)) (node (lf 103915996881045) (lf 7084333437505344225310) (lf 103915996881045) (lf 103915996881045)) (node (lf 598033) (lf 747687708499165220) (lf 598033) (lf 598033)) (node (lf 16443662515) (lf 7305793441184017317910) (lf 16443662515) (lf 16443662515)))))) (node (node (node (node (node (lf 90119) (lf 2007157) (lf 8707908120375079010326) (lf 90119)) (node (lf 7896026202252887867526) (lf 878301994438541356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759972) (lf 7527082316872943042590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 972867689868099620) (lf 14430150867) (lf 14430150867))) (node (node (lf 1122313) (lf 3293449) (lf 17181638744) (lf 1122313)) (node (lf 999903581552459926) (lf 14362001475) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564861) (lf 7896161321232462676012) (lf 1564861) (lf 1564861)) (node (lf 48934106603593) (lf 9002686722688942260232) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 112711552966797) (lf 3440955) (lf 1153055656032239652) (lf 112711552966797)) (node (lf 1400875) (lf 7527172381168909221904) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 12214452278) (lf 1630403) (lf 1630403)) (node (lf 6510338135) (lf 129751768203276) (lf 6510338135) (lf 6510338135))) (node (node (lf 15944596496403) (lf 734170311808974864) (lf 8560181070686570725444) (lf 15944596496403)) (node (lf 8781505959783715618958) (lf 117657945423896) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119310502109321) (lf 828747552983023628) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 127553281785876) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 1597579) (lf 16577650871) (lf 96768163708966) (lf 1597579)) (node (lf 10330573028832560971784) (lf 900815593925050414) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104703966975552176150) (lf 7822320294045380313118) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400518164) (lf 882802294390292528) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 84122371432581) (lf 3408153) (lf 6494001601647080685604) (lf 84122371432581)) (node (lf 10773348923200854310916) (lf 83572547584016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4094074909) (lf 105564793733166) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 6789194527430081380360) (lf 5973286937) (lf 5973286937))) (node (node (lf 81604190059559036492267526) (lf 3342661) (lf 9076626843361478115376) (lf 81604190059559036492267526)) (node (lf 59927477723173) (lf 702645109988229144) (lf 59927477723173) (lf 59927477723173)) (node (lf 117111747289221) (lf 116561118134336) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345474265) (lf 8707691942095406694412) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 117110136283283) (lf 10939924496) (lf 8781695123058330501190) (lf 117110136283283)) (node (lf 97318524526737) (lf 774704903049543708) (lf 97318524526737) (lf 97318524526737)) (node (lf 5167996997) (lf 1044920335231418382) (lf 5167996997) (lf 5167996997)) (node (lf 860261) (lf 1153018271562596372) (lf 860261) (lf 860261)))) (node (node (node (lf 10000343173) (lf 1693417238545760312) (lf 130853695766576) (lf 10000343173)) (node (lf 972878684850651272) (lf 107214598160438) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1515577) (lf 7084333445201925619756) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 891820488761327684) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 11476770955) (lf 3227941) (lf 8781442902787499622436) (lf 11476770955)) (node (lf 12282355879) (lf 86871082516496) (lf 12282355879) (lf 12282355879)) (node (lf 12953575607) (lf 100067638165556) (lf 12953575607) (lf 12953575607)) (node (lf 778333) (lf 8707754990291166740488) (lf 778333) (lf 778333))) (node (node (lf 783713206178758790) (lf 3490135) (lf 9076770958549554233392) (lf 783713206178758790)) (node (lf 130303739076749) (lf 95667712540696) (lf 130303739076749) (lf 130303739076749)) (node (lf 963880284776317062) (lf 963882476215320652) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925351) (lf 129751902421006) (lf 1925351) (lf 1925351))) (node (node (lf 7822230220957885309060) (lf 783715955829489692) (lf 9003074085033454960744) (lf 7822230220957885309060)) (node (lf 16308936883) (lf 100066027552796) (lf 16308936883) (lf 16308936883)) (node (lf 1062970472097464460) (lf 747682760361295894) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7315497005) (lf 118757322850326) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 129755526299716) (lf 2617368583)) (node (lf 121506572181645) (lf 112163272900684) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719513) (lf 100067101294636) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441748119) (lf 1071986461941547116) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 81000834017446539126980612) (lf 3457327) (lf 7969885242734605287460) (lf 81000834017446539126980612)) (node (lf 12416589989) (lf 7084360451406527102992) (lf 12416589989) (lf 12416589989)) (node (lf 1441187618913452080) (lf 963869282075787316) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1728667) (lf 6789041407241773760524) (lf 1728667) (lf 1728667))) (node (node (lf 79724123619464) (lf 3309923) (lf 9002902921859335503928) (lf 79724123619464)) (node (lf 91277957943850287122169894) (lf 7822284261949826400280) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7047028805) (lf 10402988040) (lf 7047028805) (lf 7047028805)) (node (lf 7852564517) (lf 7969786151448175050766) (lf 7852564517) (lf 7852564517))) (node (node (lf 87421443301511) (lf 864780749256523806) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973740197) (lf 116558702215196) (lf 101716973740197) (lf 101716973740197)) (node (lf 794703) (lf 14496784472) (lf 794703) (lf 794703)) (node (lf 7449976881) (lf 7305658333195195957270) (lf 7449976881) (lf 7449976881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 134706416615636) (lf 91270471270436) (lf 77978150488493595035746308)) (node (lf 13745439023113) (lf 918828892922937388) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 98966650126366) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 792724804284579878) (lf 14430134419) (lf 14430134419))) (node (node (lf 9739988966106397196292) (lf 3195149) (lf 135255500439656) (lf 9739988966106397196292)) (node (lf 319523) (lf 15033983072) (lf 319523) (lf 319523)) (node (lf 1564851) (lf 123156845821996) (lf 1564851) (lf 1564851)) (node (lf 53332287348761) (lf 101164197019656) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 7527046286980976582794) (lf 3350935) (lf 7305793449980110340134) (lf 7527046286980976582794)) (node (lf 11611234443) (lf 8265042144118633463824) (lf 11611234443) (lf 11611234443)) (node (lf 46734412161093) (lf 123157516910646) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 17181016076) (lf 6376054815) (lf 6376054815))) (node (node (lf 29139004497941) (lf 774708755769425936) (lf 8560262135479863541828) (lf 29139004497941)) (node (lf 26941189365777) (lf 7379409283991684235292) (lf 26941189365777) (lf 26941189365777)) (node (lf 972888033719779464) (lf 1044920335097200652) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040927463) (lf 135249863294996) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 1089541) (lf 7986913369) (lf 127554489745446) (lf 1089541)) (node (lf 101715094462601) (lf 11678277678) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 918821190637289502) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470319301) (lf 1044931880975925296) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 110511187370117) (lf 3391773) (lf 7969741127546529169444) (lf 110511187370117)) (node (lf 11611185285) (lf 7379400270195359711248) (lf 11611185285) (lf 11611185285)) (node (lf 12953559197) (lf 7822338317239982850094) (lf 12953559197) (lf 12953559197)) (node (lf 123709622509769) (lf 7305739390291907379208) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 87420906365067) (lf 3293511) (lf 8560172052492199690288) (lf 87420906365067)) (node (lf 90673421238059478307651596) (lf 8264852997332330070040) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412634141899923931268) (lf 918844280381472840) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140752589668572) (lf 1153040261258608652) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 99516071190661) (lf 774708756306296856) (lf 1153051260267364422) (lf 99516071190661)) (node (lf 12953460909) (lf 7379481341585722294300) (lf 12953460909) (lf 12953460909)) (node (lf 7315496973) (lf 738675560972320788) (lf 7315496973) (lf 7315496973)) (node (lf 128108541542600) (lf 7969885233938512265236) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 11074117765) (lf 17249001663) (lf 107764488110136) (lf 11074117765)) (node (lf 221195) (lf 12885450816) (lf 221195) (lf 221195)) (node (lf 35737953558553) (lf 95669054717996) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761367) (lf 1098986071620747332) (lf 1761367) (lf 1761367))) (node (node (lf 13624500363) (lf 3162407) (lf 7231952429390097743908) (lf 13624500363)) (node (lf 100617059360903) (lf 7379472327789397770256) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 7822284277342989189172) (lf 12819292335) (lf 12819292335)) (node (lf 778323) (lf 8560262102494514708488) (lf 778323) (lf 778323))) (node (node (lf 1140973581) (lf 3440987) (lf 9003074054247129382960) (lf 1140973581)) (node (lf 8707655931444491223180) (lf 810731501045317656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1646665) (lf 116561923440716) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 17181032462) (lf 1990891) (lf 1990891))) (node (node (lf 30238650343447) (lf 900809546141335580) (lf 1153055660998295662) (lf 30238650343447)) (node (lf 8929043885775664726162) (lf 7822284264148849655836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449731143) (lf 972862741730230294) (lf 7449731143) (lf 7449731143)) (node (lf 130307833233580) (lf 135249997512726) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 17181474884) (lf 4765048839)) (node (lf 990895282651873420) (lf 13690830915) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416622745) (lf 8265006130714777223212) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415255) (lf 8707493781512778776584) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 95118293049483) (lf 3391797) (lf 9002902910864219226148) (lf 95118293049483)) (node (lf 15637880997) (lf 7822230214356251344912) (lf 15637880997) (lf 15637880997)) (node (lf 141300197695665) (lf 117659824472116) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321749) (lf 8707529812508821061644) (lf 6510321749) (lf 6510321749))) (node (node (lf 96766755176584) (lf 3252619) (lf 9002983986652628320312) (lf 96766755176584)) (node (lf 131403519221927) (lf 7822320290746845429784) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729259970569) (lf 792718755695558664) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 8560262105793049591822) (lf 15638241477) (lf 15638241477))) (node (node (lf 118207768879239) (lf 89620801503262) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702322573477) (lf 6641602572536254922782) (lf 134702322573477) (lf 134702322573477)) (node (lf 630857) (lf 16375832692) (lf 630857) (lf 630857)) (node (lf 893033) (lf 7969786155846221561878) (lf 893033) (lf 893033))))) (node (node (node (node (lf 1335429) (lf 1103514964915290292) (lf 108862657576996) (lf 1335429)) (node (lf 48929945346057) (lf 11543085091) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772698647) (lf 100066161770526) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 891803996086911014) (lf 64327135158341) (lf 64327135158341))) (node (node (lf 9740205143287027277830) (lf 3244303) (lf 135255768875116) (lf 9740205143287027277830)) (node (lf 1368227) (lf 6420151563962208682000) (lf 1368227) (lf 1368227)) (node (lf 1466523) (lf 819750794927980590) (lf 1466523) (lf 1466523)) (node (lf 6510288981) (lf 127552476479496) (lf 6510288981) (lf 6510288981))) (node (node (lf 25839664226315) (lf 3473729) (lf 7969885243834116915238) (lf 25839664226315)) (node (lf 15771984011) (lf 9664315408) (lf 15771984011) (lf 15771984011)) (node (lf 97926681079912863791333380) (lf 8265042170506912530496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321375) (lf 7305649320498383061004) (lf 15101321375) (lf 15101321375))) (node (node (lf 46732801187861) (lf 878297594512916496) (lf 8707908145663846449220) (lf 46732801187861)) (node (lf 3288719377) (lf 7895918118056491204636) (lf 3288719377) (lf 3288719377)) (node (lf 1044953874296242312) (lf 698140415144149006) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16577847527) (lf 6789140490831622602772) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 4630585349) (lf 7986683961) (lf 135251071254566) (lf 4630585349)) (node (lf 119307280490633) (lf 864790095440904244) (lf 119307280490633) (lf 119307280490633)) (node (lf 135801968418967) (lf 954849988058923038) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704738771141) (lf 1107982275759226928) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 13490069641) (lf 3359007) (lf 9076545771971115532324) (lf 13490069641)) (node (lf 99517413499013) (lf 85771570872336) (lf 99517413499013) (lf 99517413499013)) (node (lf 864795044384964764) (lf 11677581358) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123709622493337) (lf 7305793433487435923464) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 96217938927759) (lf 3391829) (lf 7969885249331675054128) (lf 96217938927759)) (node (lf 130303739125901) (lf 7379472332187444281368) (lf 130303739125901) (lf 130303739125901)) (node (lf 47834058006599) (lf 1008916274136858696) (lf 47834058006599) (lf 47834058006599)) (node (lf 827427) (lf 6051198666989325418510) (lf 827427) (lf 827427))) (node (node (lf 117108525670533) (lf 918841536568459288) (lf 8781695132953935151192) (lf 117108525670533)) (node (lf 864788446912544912) (lf 7895990175650529263644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886871693) (lf 882790749048438804) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 9003074038853966594068) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 13221798021) (lf 140753999085790) (lf 129754720993336) (lf 13221798021)) (node (lf 1269899) (lf 109956397858851) (lf 1269899) (lf 1269899)) (node (lf 4362543157) (lf 7527082324569524437036) (lf 4362543157) (lf 4362543157)) (node (lf 48934106488855) (lf 1071965573368102982) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 24740957888523) (lf 3309863) (lf 8707691955289546227748) (lf 24740957888523)) (node (lf 11208532105) (lf 94567664025616) (lf 11208532105) (lf 11208532105)) (node (lf 1564847) (lf 900818886755680308) (lf 1564847) (lf 1564847)) (node (lf 1827037) (lf 8707908112678497615880) (lf 1827037) (lf 1827037))) (node (node (lf 26939175837705) (lf 3318163) (lf 1153056756349190192) (lf 26939175837705)) (node (lf 1433647) (lf 7379517368183718068248) (lf 1433647) (lf 1433647)) (node (lf 40136939708425) (lf 14227767374) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 7231862345302922264590) (lf 1990819) (lf 1990819))) (node (node (lf 47830836371475) (lf 954870333855924252) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339638464533) (lf 7822320292945868685340) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028197523471) (lf 11007123492) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307430383788) (lf 6789140491931134230550) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 13355786375) (lf 3326211) (lf 130855172161606) (lf 13355786375)) (node (lf 10551960965571011592206) (lf 1335374) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499763) (lf 7822320301741961707564) (lf 499763) (lf 499763)) (node (lf 9076798002144061571270) (lf 8707502788712033533960) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 95117487743109) (lf 3359031) (lf 8707836070477622345764) (lf 95117487743109)) (node (lf 15637815433) (lf 819734302253563920) (lf 15637815433) (lf 15637815433)) (node (lf 1153027620231151792) (lf 8265006136212335362102) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6241820701) (lf 90169349013516) (lf 6241820701) (lf 6241820701))) (node (node (lf 10134659219) (lf 3449251) (lf 9003056044246666379320) (lf 10134659219)) (node (lf 131403384971431) (lf 112160387203096) (lf 131403384971431) (lf 131403384971431)) (node (lf 57730333745161) (lf 1044920334828765192) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 6493929535256949604372) (lf 15906676901) (lf 15906676901))) (node (node (lf 118209782145171) (lf 10603749406) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973625493) (lf 7822194193255813709854) (lf 101716973625493) (lf 101716973625493)) (node (lf 630801) (lf 2097179) (lf 630801) (lf 630801)) (node (lf 1657385143260479536) (lf 1153018271696814102) (lf 1657385143260479536) (lf 1657385143260479536))))) (node (node (node (node (lf 1335431) (lf 16577880279) (lf 130852890460196) (lf 1335431)) (node (lf 48932092846101) (lf 878300895061114926) (lf 48932092846101) (lf 48932092846101)) (node (lf 65424633159703) (lf 8265006123018195828766) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 1098969578946330662) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 110510650499207) (lf 3195157) (lf 17181818990) (lf 110510650499207)) (node (lf 29140078338053) (lf 7526956208386795044880) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575925) (lf 864786791201767470) (lf 4362575925) (lf 4362575925)) (node (lf 5973385241) (lf 135249057988616) (lf 5973385241) (lf 5973385241))) (node (node (lf 25840603750411) (lf 3178821) (lf 7969822198936891752496) (lf 25840603750411)) (node (lf 59926403964965) (lf 123154966773776) (lf 59926403964965) (lf 59926403964965)) (node (lf 125907840344261) (lf 112163071557696) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 9076536751577721241612) (lf 1843297) (lf 1843297))) (node (node (lf 99516071190675) (lf 918841536031588368) (lf 8781623065464292442182) (lf 99516071190675)) (node (lf 4362477585) (lf 6641602571436743295004) (lf 4362477585) (lf 4362477585)) (node (lf 13758980235) (lf 792718756098211854) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 9002749779680795328532) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 2483200005) (lf 7047159865) (lf 108863462883376) (lf 2483200005)) (node (lf 972861642219094152) (lf 12080930868) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651925142) (lf 8265105202209998159902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 1071957873766367259) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 1006739467) (lf 3490079) (lf 7305703376888051138596) (lf 1006739467)) (node (lf 10846928735012479320070) (lf 7379409277394614468624) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362592287) (lf 123156980039726) (lf 4362592287) (lf 4362592287)) (node (lf 1008925627905638552) (lf 9002893888271801679880) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 711647915559436422) (lf 3539285) (lf 9076689893756261417008) (lf 711647915559436422)) (node (lf 130304812916909) (lf 7084333434206809341976) (lf 130304812916909) (lf 130304812916909)) (node (lf 98531217821735768159698950) (lf 8265105225299742343240) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925349) (lf 91268994875406) (lf 1925349) (lf 1925349))) (node (node (lf 7822122132367603810436) (lf 13087473688) (lf 9003074076237361938520) (lf 7822122132367603810436)) (node (lf 7717953587) (lf 7527082315773431414812) (lf 7717953587) (lf 7717953587)) (node (lf 130306960629901) (lf 1071941933398343700) (lf 130306960629901) (lf 130306960629901)) (node (lf 1071986469458493610) (lf 96767089967126) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 1543577607) (lf 135255903944894) (lf 17181376568) (lf 1543577607)) (node (lf 10478164998020038606868) (lf 13422362691) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288719541) (lf 819749695416352812) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215151126) (lf 1071975468972752984) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 42334217707533) (lf 3440941) (lf 7305793448880598712356) (lf 42334217707533)) (node (lf 15637815463) (lf 783705505234534416) (lf 15637815463) (lf 15637815463)) (node (lf 11806208975238779568176) (lf 918833285265195060) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827027) (lf 8781713103371979554824) (lf 1827027) (lf 1827027))) (node (node (lf 79724190736521) (lf 3490145) (lf 8707746009480191049784) (lf 79724190736521)) (node (lf 61026184060943) (lf 8264961083723387158552) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745223) (lf 117661971955796) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 8781388847497343172622) (lf 7047258149) (lf 7047258149))) (node (node (lf 84023517546404981246148614) (lf 13087506460) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93089501971846011145191444) (lf 112160655638556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5302231057) (lf 12349300792) (lf 5302231057) (lf 5302231057)) (node (lf 16040911023) (lf 9002749780780306956310) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 127557845188696) (lf 11208417415)) (node (lf 105014031999119) (lf 14227767363) (lf 105014031999119) (lf 105014031999119)) (node (lf 1007679) (lf 112161729380396) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061472918) (lf 9002677715489687502856) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 112711552868493) (lf 3522871) (lf 8707908128071660404772) (lf 112711552868493)) (node (lf 1044931881714614408) (lf 7379562399781945344016) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 581699) (lf 8265042165009354391606) (lf 581699) (lf 581699)) (node (lf 15101304989) (lf 107761535320076) (lf 15101304989) (lf 15101304989))) (node (node (lf 14161207443) (lf 3219847) (lf 1153051259327840312) (lf 14161207443)) (node (lf 7010555477762724118670) (lf 7896161310237346398232) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906183) (lf 698140415009931276) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274567) (lf 101165002326036) (lf 7047274567) (lf 7047274567))) (node (node (lf 118209782145159) (lf 878297596391964716) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702859460773) (lf 7527055295275178770462) (lf 134702859460773) (lf 134702859460773)) (node (lf 794641) (lf 792723704772952100) (lf 794641) (lf 794641)) (node (lf 16577880275) (lf 9002893895968383074326) (lf 16577880275) (lf 16577880275)))))) (node (node (node (node (node (lf 286727) (lf 7852433461) (lf 8781713111068560949270) (lf 286727)) (node (lf 7896026205551489900678) (lf 864785697394393132) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424759956) (lf 810734799580200990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 1044925283906158628) (lf 16309199059) (lf 16309199059))) (node (node (lf 13745036271623) (lf 3326217) (lf 129757942218856) (lf 13745036271623)) (node (lf 999903581552459918) (lf 14362894422) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548467) (lf 116559775957036) (lf 1548467) (lf 1548467)) (node (lf 5973401685) (lf 1153003977105915912) (lf 5973401685) (lf 5973401685))) (node (node (lf 6346382602072256233604) (lf 3473723) (lf 6789194543922755797030) (lf 6346382602072256233604)) (node (lf 3154485291) (lf 900799095546380304) (lf 3154485291) (lf 3154485291)) (node (lf 1663171) (lf 116560447045686) (lf 1663171) (lf 1663171)) (node (lf 6510338127) (lf 130851279847436) (lf 6510338127) (lf 6510338127))) (node (node (lf 29139004465171) (lf 684626312694005776) (lf 8707755023276515573828) (lf 29139004465171)) (node (lf 8781505959233624260750) (lf 123155503644696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595131529) (lf 882790748511567884) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798663) (lf 129752305074196) (lf 7986798663) (lf 7986798663)))) (node (node (node (lf 1335443) (lf 135805189939383) (lf 101166210285606) (lf 1335443)) (node (lf 84122774184073) (lf 918829992434565166) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407757334) (lf 7896107270340352737310) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530437) (lf 882802292242808880) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 9731907717) (lf 3424537) (lf 6789149506826970382372) (lf 9731907717)) (node (lf 10773348927598900822020) (lf 5829873768000938803216) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4094009373) (lf 900815588220796974) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509781) (lf 8707655911099364409352) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 81605370651179753903570950) (lf 3162439) (lf 1153022671488221232) (lf 81605370651179753903570950)) (node (lf 59926403915789) (lf 7895909108658213191704) (lf 59926403915789) (lf 59926403915789)) (node (lf 125907840311429) (lf 8265105220901695832128) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564942040) (lf 1153022669072302092) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 86321931657349) (lf 9664225296) (lf 9003056051943247773766) (lf 86321931657349)) (node (lf 12953460911) (lf 7895981168451274506268) (lf 12953460911) (lf 12953460911)) (node (lf 5167996941) (lf 1071941932995690510) (lf 5167996941) (lf 5167996941)) (node (lf 860233) (lf 9002839851673342902292) (lf 860233) (lf 860233)))) (node (node (node (lf 11074084997) (lf 1007731) (lf 134152230699056) (lf 11074084997)) (node (lf 237595) (lf 12215148598) (lf 237595) (lf 237595)) (node (lf 35737953558581) (lf 783720898397323308) (lf 35737953558581) (lf 35737953558581)) (node (lf 9002984002601856041108) (lf 972885282054144068) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 13624254603) (lf 3260709) (lf 9002803831672416895012) (lf 13624254603)) (node (lf 11745419399) (lf 6420241635954756255760) (lf 11745419399) (lf 11745419399)) (node (lf 12953575599) (lf 7379562419573154644020) (lf 12953575599) (lf 12953575599)) (node (lf 761939) (lf 9002902895471056437256) (lf 761939) (lf 761939))) (node (node (lf 1187857) (lf 3539287) (lf 1153040263674527792) (lf 1187857)) (node (lf 130304812884109) (lf 6715425574329711493144) (lf 130304812884109) (lf 130304812884109)) (node (lf 1035937878814244998) (lf 1008918473160114252) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990887) (lf 130851414065166) (lf 1990887) (lf 1990887))) (node (node (lf 1237015) (lf 878297595318222876) (lf 9076897090125446414440) (lf 1237015)) (node (lf 12282388627) (lf 7379562406379015110684) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 792718756635082774) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 127553416003606) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 4764852231) (lf 3195139) (lf 130855037943876) (lf 4764852231)) (node (lf 846763051944411276) (lf 954875284275494988) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416639129) (lf 864785691690139692) (lf 12416639129) (lf 12416639129)) (node (lf 122610110881943) (lf 1108016360619688046) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 86321394720907) (lf 3506479) (lf 8560181053094384680996) (lf 86321394720907)) (node (lf 11879620745) (lf 7379508356586416799760) (lf 11879620745) (lf 11879620745)) (node (lf 141300197744825) (lf 1008905279020580916) (lf 141300197744825) (lf 141300197744825)) (node (lf 1663131) (lf 81373255860236) (lf 1663131) (lf 1663131))) (node (node (lf 792713258540826760) (lf 3285391) (lf 1153030368606601272) (lf 792713258540826760)) (node (lf 91277957943850287122169870) (lf 7896071238244798824472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 4899512329) (lf 738675560167014408) (lf 4899512329) (lf 4899512329)) (node (lf 6778560549) (lf 9002803819577788989454) (lf 6778560549) (lf 6778560549))) (node (node (lf 100615985504407) (lf 900827138461597726) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973740181) (lf 117658213859356) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510206993) (lf 15570526312) (lf 6510206993) (lf 6510206993)) (node (lf 909417) (lf 9002758787979561713686) (lf 909417) (lf 909417))))) (node (node (node (node (lf 1106053) (lf 134706416615604) (lf 96768029491236) (lf 1106053)) (node (lf 31337759301653) (lf 918841537910636588) (lf 31337759301653) (lf 31337759301653)) (node (lf 1499191) (lf 7379517371482252951582) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 792724802137096230) (lf 16309182611) (lf 16309182611))) (node (node (lf 79791760533807327459983364) (lf 3244301) (lf 17181769832) (lf 79791760533807327459983364)) (node (lf 352291) (lf 5756068777307456864272) (lf 352291) (lf 352291)) (node (lf 1564843) (lf 7896017207143898185774) (lf 1564843) (lf 1564843)) (node (lf 5973401673) (lf 107761266884616) (lf 5973401673) (lf 5973401673))) (node (node (lf 7527046286980775231620) (lf 3375425) (lf 8560172046994641551398) (lf 7527046286980775231620)) (node (lf 15772000427) (lf 109960827043856) (lf 15772000427) (lf 15772000427)) (node (lf 55531042086981) (lf 900825483825446976) (lf 55531042086981) (lf 55531042086981)) (node (lf 6375989279) (lf 6125057699778824273932) (lf 6375989279) (lf 6375989279))) (node (node (lf 46731190542357) (lf 774698305241579536) (lf 8707836088069808390212) (lf 46731190542357)) (node (lf 3288719405) (lf 7526983236581629083676) (lf 3288719405) (lf 3288719405)) (node (lf 1044945627757707400) (lf 1071941932861472780) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577798375) (lf 17181081620) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 872488965) (lf 7986913337) (lf 129753513033766) (lf 872488965)) (node (lf 119307280507017) (lf 11677491246) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802505339063) (lf 7822338308443889827870) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 1062946277337956400) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 13490004101) (lf 3440925) (lf 8560036937906308562980) (lf 13490004101)) (node (lf 15369347237) (lf 7526974222785304559632) (lf 15369347237) (lf 15369347237)) (node (lf 12685058221) (lf 112161863598126) (lf 12685058221) (lf 12685058221)) (node (lf 123709622509721) (lf 8560117987306438590472) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 96216999387275) (lf 3342663) (lf 8781532981377116962864) (lf 96216999387275)) (node (lf 97318390292621) (lf 86871619387416) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670170696942895236) (lf 112163608428616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140752589668568) (lf 8707908114877520871436) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 117108257235077) (lf 810737553325326360) (lf 1153052359779008582) (lf 117108257235077)) (node (lf 11879686289) (lf 7527055294175667142684) (lf 11879686289) (lf 11879686289)) (node (lf 100344827939107644646129676) (lf 747682760227078164) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 8560181044298291658772) (lf 1925227) (lf 1925227)))) (node (node (node (lf 13221601413) (lf 17248936159) (lf 108863999754296) (lf 13221601413)) (node (lf 1286299) (lf 13087801408) (lf 1286299) (lf 1286299)) (node (lf 4362543159) (lf 6715425585324827770924) (lf 4362543159) (lf 4362543159)) (node (lf 48934106587207) (lf 1107993270875504708) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 7453250302387237781643) (lf 3211559) (lf 7305739405685070168100) (lf 7453250302387237781643)) (node (lf 127005338427527) (lf 7527046280379342618640) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819292319) (lf 8265006135112823734324) (lf 12819292319) (lf 12819292319)) (node (lf 680011) (lf 8707836055084459556872) (lf 680011) (lf 680011))) (node (node (lf 26939175854089) (lf 3473755) (lf 1153051258790969392) (lf 26939175854089)) (node (lf 8707709976289488486540) (lf 7896017195049270280216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 4899528773) (lf 117661435084876) (lf 4899528773) (lf 4899528773)) (node (lf 1925315) (lf 6125057700878335901710) (lf 1925315) (lf 1925315))) (node (node (lf 47830836387863) (lf 918841536836894748) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482805) (lf 105563585773596) (lf 1482805) (lf 1482805)) (node (lf 5302181903) (lf 1071941933532561430) (lf 5302181903) (lf 5302181903)) (node (lf 1067481769849749676) (lf 17181098006) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 9597689991) (lf 3260675) (lf 118760544075846) (lf 9597689991)) (node (lf 8117414155484147122316) (lf 13691805772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953526425) (lf 105564659515436) (lf 12953526425) (lf 12953526425)) (node (lf 135804116164759) (lf 9076428662987640897544) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 112710479093899) (lf 3424565) (lf 9076689887159191650340) (lf 112710479093899)) (node (lf 15637717129) (lf 8264952072126085890064) (lf 15637717129) (lf 15637717129)) (node (lf 869299194305118384) (lf 123157382692916) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510321741) (lf 82472767504396) (lf 6510321741) (lf 6510321741))) (node (node (lf 1204243) (lf 3375481) (lf 9076770962947600744504) (lf 1204243)) (node (lf 131404458762415) (lf 7896107267041817853976) (lf 131404458762415) (lf 131404458762415)) (node (lf 7047159881) (lf 792708309462679560) (lf 7047159881) (lf 7047159881)) (node (lf 15638241445) (lf 8707908115977032499214) (lf 15638241445) (lf 15638241445))) (node (node (lf 118209782161559) (lf 107212987547678) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702322573461) (lf 6715389548831227346974) (lf 134702322573461) (lf 134702322573461)) (node (lf 5167980561) (lf 16509747227) (lf 5167980561) (lf 5167980561)) (node (lf 7315726385) (lf 8707655918795945803798) (lf 7315726385) (lf 7315726385))))) (node (node (node (node (lf 1597573) (lf 134705476960436) (lf 118758262374436) (lf 1597573)) (node (lf 48932092846103) (lf 11544059948) (lf 48932092846103) (lf 48932092846103)) (node (lf 65424767508519) (lf 7527136360068471586846) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610181) (lf 972868789379727398) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 9740205143287027277828) (lf 3490067) (lf 17181802604) (lf 9740205143287027277828)) (node (lf 1400995) (lf 6641512492847125954576) (lf 1400995) (lf 1400995)) (node (lf 1400987) (lf 7822239238048180518958) (lf 1400987) (lf 1400987)) (node (lf 53332287332377) (lf 129751499767816) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 25840603766799) (lf 3506497) (lf 8707908129171172032550) (lf 25840603766799)) (node (lf 8633859947400709554314) (lf 8265096187314162008080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 109964048269376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827031) (lf 7969732107153134878732) (lf 1827031) (lf 1827031))) (node (node (lf 83417800140907063963435012) (lf 878301992559493136) (lf 9003074065242245660740) (lf 83417800140907063963435012)) (node (lf 35737416605713) (lf 8264852999531353325596) (lf 35737416605713) (lf 35737416605713)) (node (lf 1663051) (lf 10403037198) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 7305649324896429572116) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 1409392645) (lf 7852597337) (lf 17181229094) (lf 1409392645)) (node (lf 119309428007061) (lf 918841538447507508) (lf 119309428007061) (lf 119309428007061)) (node (lf 135801968320663) (lf 10603839518) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 882806692436803640) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 13490135177) (lf 3408159) (lf 1153012775078117412) (lf 13490135177)) (node (lf 8412526040113556504708) (lf 6346391609265000529936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 7896161322331974303790) (lf 1564735) (lf 1564735)) (node (lf 119311307448473) (lf 7969876220142187741192) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 96217938911371) (lf 3424597) (lf 8707755012281399296048) (lf 96217938911371)) (node (lf 97318390243469) (lf 7527046284777389129752) (lf 97318390243469) (lf 97318390243469)) (node (lf 98530627489893313900199942) (lf 13422411848) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843843) (lf 82472901722126) (lf 843843) (lf 843843))) (node (node (lf 117110136348821) (lf 954852741401444376) (lf 9003056061838852423768) (lf 117110136348821)) (node (lf 1466419) (lf 95667980976156) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 891797948303196180) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 1153051256911921172) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 7231862348606289805445) (lf 140753999085758) (lf 130854232637496) (lf 7231862348606289805445)) (node (lf 1286173) (lf 109962102161480) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 810742496161595436) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254295) (lf 1107994370387132486) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 42334217674763) (lf 3326247) (lf 8781478931584518651940) (lf 42334217674763)) (node (lf 15637733541) (lf 7084333429808762830864) (lf 15637733541) (lf 15637733541)) (node (lf 1564831) (lf 7822320306140008218676) (lf 1564831) (lf 1564831)) (node (lf 1810643) (lf 9003056017858387312648) (lf 1810643) (lf 1810643))) (node (node (lf 1140957193) (lf 3375457) (lf 7305793459875714990136) (lf 1140957193)) (node (lf 26941189349415) (lf 819738700300075032) (lf 26941189349415) (lf 26941189349415)) (node (lf 5973286983) (lf 14362001486) (lf 5973286983) (lf 5973286983)) (node (lf 8929278100447367282850) (lf 7305649321597894688782) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 30238650327047) (lf 963859940924637212) (lf 30238650327047) (lf 30238650327047)) (node (lf 64325255864357) (lf 109961632350236) (lf 64325255864357) (lf 64325255864357)) (node (lf 5302231113) (lf 11141341222) (lf 5302231113) (lf 5302231113)) (node (lf 1957999) (lf 7305649325995941199894) (lf 1957999) (lf 1957999)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 134153707094086) (lf 10134610055)) (node (lf 10551960982613777399830) (lf 639043) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499755) (lf 109962706092076) (lf 499755) (lf 499755)) (node (lf 8191327264458147414166) (lf 81372987424776) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 112709673787525) (lf 3408183) (lf 8781623046772594769956) (lf 112709673787525)) (node (lf 15637880969) (lf 7822239221555506102288) (lf 15637880969) (lf 15637880969)) (node (lf 1153027620231119024) (lf 105565330604086) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241755165) (lf 91268860657676) (lf 6241755165) (lf 6241755165))) (node (node (lf 12013707411) (lf 3506553) (lf 9076843020541638803512) (lf 12013707411)) (node (lf 131403384971407) (lf 954846689524039704) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502125765) (lf 1071941932593037320) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 90169885884436) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615985488007) (lf 13087522846) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702591025317) (lf 8264916051025648255006) (lf 134702591025317) (lf 134702591025317)) (node (lf 794697) (lf 2097307) (lf 794697) (lf 794697)) (node (lf 16577896691) (lf 7969822184643240591382) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1597575) (lf 16577880247) (lf 134151425392676) (lf 1597575)) (node (lf 48932092846089) (lf 819750800632234030) (lf 48932092846089) (lf 48932092846089)) (node (lf 93694038668630720082395158) (lf 105563719991326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 1107976778201088038) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 10268778631) (lf 3277077) (lf 135256305746036) (lf 10268778631)) (node (lf 55528894341157) (lf 684626313432203280) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575917) (lf 7822284274044454305838) (lf 4362575917) (lf 4362575917)) (node (lf 6510288969) (lf 17180983304) (lf 6510288969) (lf 6510288969))) (node (node (lf 43433863536651) (lf 3195205) (lf 8560118009296671146032) (lf 43433863536651)) (node (lf 26941055082509) (lf 5829873772398985314328) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713432342661) (lf 954868679756595264) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510321753) (lf 1153011673955860492) (lf 6510321753) (lf 6510321753))) (node (node (lf 117108257235091) (lf 89619861979152) (lf 9002983994349209714758) (lf 117108257235091)) (node (lf 11215908654132681342992) (lf 6715389547731715719196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15772246155) (lf 828747553117241358) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 9002758786880050085908) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 4630683653) (lf 1693418338862825528) (lf 118759067680816) (lf 4630683653)) (node (lf 972878684850667668) (lf 12080144436) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076626847213796245654) (lf 117658348077086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 1071957876786708536) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 2885787659) (lf 3522847) (lf 7969786163542802956324) (lf 2885787659)) (node (lf 10847144912193109418018) (lf 7526983229984559317008) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4228309039) (lf 7084369478396991160372) (lf 4228309039) (lf 4228309039)) (node (lf 977398781112287384) (lf 9076680864566774104072) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 783705509597364358) (lf 3359063) (lf 8560262124484747264048) (lf 783705509597364358)) (node (lf 130304007577741) (lf 783709903281045528) (lf 130304007577741) (lf 130304007577741)) (node (lf 127008023060679) (lf 117661166649416) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 96766553096206) (lf 1990885) (lf 1990885))) (node (node (lf 7822230220957885309074) (lf 734173611149213724) (lf 9076897081329353392216) (lf 7822230220957885309074)) (node (lf 7717969971) (lf 7822230220953321111580) (lf 7717969971) (lf 7717969971)) (node (lf 1062970472097464516) (lf 1098959681194197012) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 101165136543766) (lf 1941613) (lf 1941613)))) (node (node (node (lf 2617319431) (lf 17248821441) (lf 108864805060676) (lf 2617319431)) (node (lf 10478164998020038606860) (lf 13423370312) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12416639157) (lf 7822239236948668891180) (lf 12416639157) (lf 12416639157)) (node (lf 103367511405016791359471638) (lf 1071984265065775208) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 24740957888517) (lf 3457325) (lf 7969876235535350530084) (lf 24740957888517)) (node (lf 12416508041) (lf 7895990169053459496976) (lf 12416508041) (lf 12416508041)) (node (lf 1441187619047702584) (lf 7896125296833490157620) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827019) (lf 1153051256106614792) (lf 1827019) (lf 1827019))) (node (node (lf 97316511015053) (lf 3514795) (lf 9002893914660080746552) (lf 97316511015053)) (node (lf 25841409253391) (lf 100065759117336) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933166964745) (lf 123159530176596) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693637) (lf 9002749776382260445198) (lf 7315693637) (lf 7315693637))) (node (node (lf 87421443301523) (lf 783715955963707422) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025198314593337380) (lf 954848888547295260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510207049) (lf 12349038648) (lf 6510207049) (lf 6510207049)) (node (lf 131407344877742) (lf 9076536757075279380502) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 13355901063) (lf 3178761) (lf 129756868477016) (lf 13355901063)) (node (lf 122606218043535) (lf 14228676692) (lf 122606218043535) (lf 122606218043535)) (node (lf 417835) (lf 954857684640317484) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 82472499068936) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 95118293049477) (lf 3277113) (lf 9076843009546522525732) (lf 95118293049477)) (node (lf 1044936279761125512) (lf 864770298527350800) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 614467) (lf 109963377180726) (lf 614467) (lf 614467)) (node (lf 14832804045) (lf 108861046964236) (lf 14832804045) (lf 14832804045))) (node (node (lf 14161436819) (lf 3416479) (lf 9076897063737167347768) (lf 14161436819)) (node (lf 8781505959783715651750) (lf 8265096191712208519192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119310502125705) (lf 10403020812) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274535) (lf 107762072190996) (lf 7047274535) (lf 7047274535))) (node (node (lf 6715326495144419672198) (lf 810742494416699427) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702859460757) (lf 783713201815928862) (lf 134702859460757) (lf 134702859460757)) (node (lf 12396644405983100600336) (lf 828752501791981604) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16577880243) (lf 1153030366324899862) (lf 16577880243) (lf 16577880243)))))) (node (node (node (node (node (lf 548871) (lf 134706483601589) (lf 9003074039953478221846) (lf 548871)) (node (lf 7896026205551422750854) (lf 900814494413422636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002839869819446395028) (lf 7822230222052832739358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 1071946881670430756) (lf 14295916691) (lf 14295916691))) (node (node (lf 13745036271621) (lf 3457291) (lf 130857453863016) (lf 13745036271621)) (node (lf 8191210140077751713934) (lf 15033720928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548459) (lf 8265105209906579554348) (lf 1548459) (lf 1548459)) (node (lf 48934106603545) (lf 90169080578056) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 7526974222789667537028) (lf 3506491) (lf 9002803832771928522790) (lf 7526974222789667537028)) (node (lf 3020251147) (lf 7822320286348798918672) (lf 3020251147) (lf 3020251147)) (node (lf 1728707) (lf 8265105215404137693238) (lf 1728707) (lf 1728707)) (node (lf 6510338079) (lf 134149814779916) (lf 6510338079) (lf 6510338079))) (node (node (lf 46731190509587) (lf 734173610343907344) (lf 9002902928456405270596) (lf 46731190509587)) (node (lf 1450033) (lf 6346391615862070296604) (lf 1450033) (lf 1450033)) (node (lf 128107668906121) (lf 891797947766325260) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798631) (lf 130851816718356) (lf 7986798631) (lf 7986798631)))) (node (node (node (lf 1597587) (lf 1112522164304265398) (lf 107763280150566) (lf 1597587)) (node (lf 101715094462613) (lf 95668451000366) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 8265042151815214858270) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771155) (lf 891809493645049904) (lf 134704738771155) (lf 134704738771155))) (node (node (lf 110510650499205) (lf 3490073) (lf 7231871364596804927524) (lf 110510650499205)) (node (lf 88255274414894044026257412) (lf 6346382602065745772560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 109962840309806) (lf 12953559221) (lf 12953559221)) (node (lf 119311441764553) (lf 1153018270757289992) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 81605370723237347941498886) (lf 3211591) (lf 7305793455477668479024) (lf 81605370723237347941498886)) (node (lf 90671650296583557193433100) (lf 85772107743256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412670172896167502018) (lf 117660629778496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709958095064) (lf 8560181039900245147660) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 99516339658901) (lf 13087408144) (lf 9076843028238220197958) (lf 99516339658901)) (node (lf 11879702673) (lf 94568469331996) (lf 11879702673) (lf 11879702673)) (node (lf 7315497029) (lf 10403086356) (lf 7315497029) (lf 7315497029)) (node (lf 15638257865) (lf 7305793440084505690132) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 13221568645) (lf 1007723) (lf 135251742343216) (lf 13221568645)) (node (lf 253979) (lf 13087719478) (lf 253979) (lf 253979)) (node (lf 31339772813337) (lf 7822203208151649861676) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002017000365523092) (lf 1044942876092203076) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 11476787339) (lf 3309861) (lf 9076590807967389319204) (lf 11476787339)) (node (lf 15503581351) (lf 6641602564839673528336) (lf 15503581351) (lf 15503581351)) (node (lf 12953575583) (lf 7527136372163099492404) (lf 12953575583) (lf 12953575583)) (node (lf 761931) (lf 9076689871766028861448) (lf 761931) (lf 761931))) (node (node (lf 9346855575561) (lf 3359067) (lf 9076843016143592292400) (lf 9346855575561)) (node (lf 6936768500368374268044) (lf 7084360455804573614104) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466154191170060422) (lf 13690847308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892547) (lf 134149948997646) (lf 1892547) (lf 1892547))) (node (node (lf 17044108140563) (lf 810737553593761820) (lf 1153055660595642472) (lf 17044108140563)) (node (lf 16308953267) (lf 7527136358968959959068) (lf 16308953267) (lf 16308953267)) (node (lf 1062970472097415308) (lf 882790749182656534) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307497500845) (lf 129752439291926) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 134153572876356) (lf 2617434119)) (node (lf 990878240020267148) (lf 963882483530252364) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526453) (lf 7822284272944942678060) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415303) (lf 76974940848136) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 95117487743115) (lf 3244337) (lf 8707755005684329529380) (lf 95117487743115)) (node (lf 15637815461) (lf 7527082309176361648144) (lf 15637815461) (lf 15637815461)) (node (lf 141300197744817) (lf 12080234548) (lf 141300197744817) (lf 141300197744817)) (node (lf 999920077649821850) (lf 6051198665889813790732) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 96766755192972) (lf 3441009) (lf 8560262128882793775160) (lf 96766755192972)) (node (lf 97318524510351) (lf 105563317338136) (lf 97318524510351) (lf 97318524510351)) (node (lf 57730333745221) (lf 738665113934135304) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 7969876223440722624526) (lf 15906709733) (lf 15906709733))) (node (node (lf 118208171548823) (lf 918823944785068062) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025331) (lf 123155772080156) (lf 134702591025331) (lf 134702591025331)) (node (lf 647185) (lf 15838961772) (lf 647185) (lf 647185)) (node (lf 7449944113) (lf 6789194535126662774806) (lf 7449944113) (lf 7449944113))))) (node (node (node (node (lf 1138821) (lf 134706416484532) (lf 101166076067876) (lf 1138821)) (node (lf 48929945346069) (lf 94568939372588) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772796967) (lf 7527091324072197799966) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 828753601303609382) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 9740205138888510980100) (lf 3162383) (lf 130857722298476) (lf 9740205138888510980100)) (node (lf 417827) (lf 5829855753602429288464) (lf 417827) (lf 417827)) (node (lf 1564827) (lf 98967723868206) (lf 1564827) (lf 1564827)) (node (lf 48934106505241) (lf 108860778528776) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 7527046286980976582788) (lf 3408193) (lf 8707745999584586399782) (lf 7527046286980976582788)) (node (lf 11745452171) (lf 112159850332176) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943860034904130) (lf 7822320312737077985344) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321431) (lf 6493992581253686394892) (lf 15101321431) (lf 15101321431))) (node (node (lf 46732801155093) (lf 878296495001272336) (lf 8781623064364780814404) (lf 46732801155093)) (node (lf 35737416622097) (lf 711654508266242076) (lf 35737416622097) (lf 35737416622097)) (node (lf 8560262138234951729288) (lf 1098963530625744908) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 6125057704176870785044) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 1409359877) (lf 7986815065) (lf 130853024677926) (lf 1409359877)) (node (lf 119309428007063) (lf 13087653934) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107859607) (lf 7896125284738862252062) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007239381) (lf 1071953478740197424) (lf 134705007239381) (lf 134705007239381))) (node (node (lf 10268844169) (lf 3473693) (lf 8707610890496253411364) (lf 10268844169)) (node (lf 12148056197) (lf 702640711941718032) (lf 12148056197) (lf 12148056197)) (node (lf 12685058205) (lf 954858784151945262) (lf 12685058205) (lf 12685058205)) (node (lf 119311441666201) (lf 8707691939896383438856) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 87420906365063) (lf 3457357) (lf 9002893910262034235440) (lf 87420906365063)) (node (lf 130304007577771) (lf 6420241640352802766872) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172895966150788) (lf 954873077803106376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140752589652184) (lf 1153049057351761932) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 117110136316053) (lf 819744752580083736) (lf 1153055658313941062) (lf 117110136316053)) (node (lf 106114751766673) (lf 783712102304301084) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886871749) (lf 792718756500865044) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 9002983966861419020308) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 11074183301) (lf 17248936127) (lf 118759604551736) (lf 11074183301)) (node (lf 1302683) (lf 918844280247222307) (lf 1302683) (lf 1302683)) (node (lf 3825655833) (lf 7084360466799689891884) (lf 3825655833) (lf 3825655833)) (node (lf 52232775721031) (lf 972886381565771846) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 1155085) (lf 3227943) (lf 7969822192339821985828) (lf 1155085)) (node (lf 8486322024707295297670) (lf 774698305979777040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564855) (lf 105565196386356) (lf 1564855) (lf 1564855)) (node (lf 1007699) (lf 9002983960264349253640) (lf 1007699) (lf 1007699))) (node (node (lf 1140973577) (lf 3490139) (lf 9076897059339120836656) (lf 1140973577)) (node (lf 8707709974640019669132) (lf 98966247473176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166964805) (lf 123158993305676) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925283) (lf 6493992582353198022670) (lf 1925283) (lf 1925283))) (node (node (lf 47832447000599) (lf 107212853329948) (lf 47832447000599) (lf 47832447000599)) (node (lf 29140480991253) (lf 7527172387765978988572) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449731087) (lf 1098960780705824790) (lf 7449731087) (lf 7449731087)) (node (lf 130307833036972) (lf 6125057705276382412822) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 127556637229126) (lf 10134560903)) (node (lf 1302559) (lf 116553870327843) (lf 1302559) (lf 1302559)) (node (lf 864792845495992472) (lf 7527172396562072010796) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804653068439) (lf 78074452492296) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 112711552835723) (lf 3506485) (lf 1153030367264423972) (lf 112711552835723)) (node (lf 12416589961) (lf 98965710602256) (lf 12416589961) (lf 12416589961)) (node (lf 9445602264933595545776) (lf 7379562420672666271798) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510321693) (lf 8707538819708075819020) (lf 6510321693) (lf 6510321693))) (node (node (lf 1543675923) (lf 3408249) (lf 8707908139066776682552) (lf 1543675923)) (node (lf 131403519221903) (lf 8265042148516679974936) (lf 131403519221903) (lf 131403519221903)) (node (lf 5973286921) (lf 882790748243132424) (lf 5973286921) (lf 5973286921)) (node (lf 16443613413) (lf 1153049057485979662) (lf 16443613413) (lf 16443613413))) (node (node (lf 100615985488019) (lf 10603487262) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916265447573) (lf 7084324430306089467934) (lf 103916265447573) (lf 103916265447573)) (node (lf 794701) (lf 16510050422) (lf 794701) (lf 794701)) (node (lf 892977) (lf 9002803823975835500566) (lf 892977) (lf 892977))))) (node (node (node (node (lf 1138823) (lf 2023543) (lf 127554355527716) (lf 1138823)) (node (lf 31337759285257) (lf 11543273516) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424767508503) (lf 864777995108745246) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972254741) (lf 1044926383417786406) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 84122371432583) (lf 3522835) (lf 134156391448686) (lf 84122371432583)) (node (lf 1466531) (lf 6715299469142098378768) (lf 1466531) (lf 1466531)) (node (lf 855787295240175770) (lf 7896026214343152943150) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 5973385289) (lf 130851011411976) (lf 5973385289) (lf 5973385289))) (node (node (lf 43432789811215) (lf 3522881) (lf 8781713119864653971494) (lf 43432789811215)) (node (lf 1417261) (lf 116557896908816) (lf 1417261) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 918839882334961728) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14967038111) (lf 8560027917512914272268) (lf 14967038111) (lf 14967038111))) (node (node (lf 83418980840614172431630340) (lf 864780748316999696) (lf 8560262136579375169606) (lf 83418980840614172431630340)) (node (lf 4362477613) (lf 86871887822876) (lf 4362477613) (lf 4362477613)) (node (lf 5302231115) (lf 738675560569667598) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 7969732111551181389844) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 2483134469) (lf 7852597305) (lf 101166881374256) (lf 2483134469)) (node (lf 119309428007049) (lf 98966985883700) (lf 119309428007049) (lf 119309428007049)) (node (lf 7010591510958326464662) (lf 7896161313535881281566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771093) (lf 891813891691561016) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 7379382255801213173892) (lf 3440927) (lf 6789194542823244169252) (lf 7379382255801213173892)) (node (lf 1368103) (lf 6420178585559972954128) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 116559910174766) (lf 4362592311) (lf 4362592311)) (node (lf 123709622395033) (lf 8560172030501967134728) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 96217938911367) (lf 3473749) (lf 8781541988576371720240) (lf 96217938911367)) (node (lf 130304007577765) (lf 7895981166252251250712) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217785703672605851654) (lf 8265096218100487585864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 6051207674188580175886) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117110136283269) (lf 10939990040) (lf 9076843038133824847960) (lf 117110136283269)) (node (lf 3691421747) (lf 7084360458003596869660) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 972862741596012564) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 9076897043945958047764) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1105927) (lf 140753998954686) (lf 134152767569976) (lf 1105927)) (node (lf 10478020865789331144716) (lf 109964249645128) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362543129) (lf 7822230229749414133804) (lf 4362543129) (lf 4362543129)) (node (lf 65426780905495) (lf 140750777180230) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 24740957921293) (lf 3375405) (lf 9076626836764408348708) (lf 24740957921293)) (node (lf 12416589991) (lf 7379481334988652527632) (lf 12416589991) (lf 12416589991)) (node (lf 1581121) (lf 8265042163909842763828) (lf 1581121) (lf 1581121)) (node (lf 1810635) (lf 9076842994153359736840) (lf 1810635) (lf 1810635))) (node (node (lf 3288473613) (lf 3408225) (lf 7969876246530466807864) (lf 3288473613)) (node (lf 26941189316623) (lf 7822239225953552613400) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047028807) (lf 15033172046) (lf 7047028807) (lf 7047028807)) (node (lf 1876069) (lf 7969732108252646506510) (lf 1876069) (lf 1876069))) (node (node (lf 47832447049751) (lf 10940022812) (lf 47832447049751) (lf 47832447049751)) (node (lf 64325255864341) (lf 918820091125661724) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510207053) (lf 11812429872) (lf 6510207053) (lf 6510207053)) (node (lf 7449731119) (lf 8560027923010472411158) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 135253218738246) (lf 11208351879)) (node (lf 10551960982613777399822) (lf 1597518) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516147) (lf 918828887218683948) (lf 516147) (lf 516147)) (node (lf 9076798002144061571222) (lf 7231790284410349322248) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 95118293082253) (lf 3424567) (lf 9076770951952484466724) (lf 95118293082253)) (node (lf 828759099600830600) (lf 8264961079325340647440) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1153027620096901296) (lf 900819986267308086) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101305045) (lf 96766418878476) (lf 15101305045) (lf 15101305045))) (node (node (lf 14161191059) (lf 3539321) (lf 8781713129760258621496) (lf 14161191059)) (node (lf 105015105872015) (lf 963853888912998424) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595147973) (lf 698136016963354636) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 91269397528596) (lf 16443547813) (lf 16443547813))) (node (node (lf 118208171532423) (lf 783720896249823267) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702591025301) (lf 94568603549726) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510157841) (lf 2097275) (lf 6510157841) (lf 6510157841)) (node (lf 16443662547) (lf 9002839852772854530070) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1204363) (lf 16577781975) (lf 135250937036836) (lf 1204363)) (node (lf 10330573028832560988180) (lf 878301994572759086) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730989123407855654) (lf 7527172388865490616350) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 140748629696550) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 110511187370119) (lf 3162391) (lf 17181868148) (lf 110511187370119)) (node (lf 10773132750418740527108) (lf 7822104113566684741648) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362575901) (lf 7896071250339426730030) (lf 4362575901) (lf 4362575901)) (node (lf 53332287234073) (lf 7305658325498614562824) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 25840603750407) (lf 3227973) (lf 8707691961886615994416) (lf 25840603750407)) (node (lf 59926672416805) (lf 7084252369413516525592) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111478853765) (lf 963875879145553984) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 1153018271025725452) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 99516339626131) (lf 107212048023568) (lf 9076770970644182138950) (lf 99516339626131)) (node (lf 11879702701) (lf 7379472334386467536924) (lf 11879702701) (lf 11879702701)) (node (lf 1053954476615417994) (lf 882790748645785614) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908841) (lf 6789194534027151147028) (lf 1908841) (lf 1908841)))) (node (node (node (lf 4630814725) (lf 1693418338862694456) (lf 127555160834096) (lf 4630814725)) (node (lf 7969822186296669536392) (lf 13087703092) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651826838) (lf 123155906297886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 1071957874639224888) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 80396297311661228071944203) (lf 3178789) (lf 8560081973902582349860) (lf 80396297311661228071944203)) (node (lf 10847144907794593103878) (lf 711647911196475408) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228309023) (lf 7379517383576880857140) (lf 4228309023) (lf 4228309023)) (node (lf 1008925627905540248) (lf 7969885227341442498568) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 783713206245908618) (lf 3408215) (lf 8707836077074692112432) (lf 783713206245908618)) (node (lf 103915460010125) (lf 7822203197156533583896) (lf 103915460010125) (lf 103915460010125)) (node (lf 118210990497927) (lf 123158724870216) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 101164599672846) (lf 1876163) (lf 1876163))) (node (node (lf 7822230218758660702340) (lf 878288799225069596) (lf 1153055659521900632) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 98966515908636) (lf 12282405043) (lf 12282405043)) (node (lf 990904631520952460) (lf 10403102742) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315742765) (lf 107762206408726) (lf 7315742765) (lf 7315742765)))) (node (node (node (lf 4764803079) (lf 17248813248) (lf 118760409858116) (lf 4764803079)) (node (lf 85837127663780156267462668) (lf 112155421147171) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717107974297) (lf 7896026213243641315372) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441748167) (lf 1099005862830047336) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 42334217805837) (lf 3359023) (lf 8560172045895129923620) (lf 42334217805837)) (node (lf 15637880999) (lf 95667175669776) (lf 15637880999) (lf 15637880999)) (node (lf 1441187619047702576) (lf 112162266251316) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1826971) (lf 78074720927756) (lf 1826971) (lf 1826971))) (node (node (lf 97316511015049) (lf 3539297) (lf 7969885253729721565240) (lf 97316511015049)) (node (lf 61026049777679) (lf 7379562404179991855128) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259986953) (lf 123159664394326) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 9076536752677232869390) (lf 7315693605) (lf 7315693605))) (node (node (lf 100615582834835) (lf 810737553727979550) (lf 100615582834835) (lf 100615582834835)) (node (lf 93091568025198314593337364) (lf 963856087936253980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 647241) (lf 13154607172) (lf 647241) (lf 647241)) (node (lf 7449976937) (lf 1153011674626949142) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 13356032135) (lf 3211529) (lf 134154915053656) (lf 13356032135)) (node (lf 855771350710796430) (lf 14362001443) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1007667) (lf 963864884029276204) (lf 1007667) (lf 1007667)) (node (lf 1777753) (lf 6124994647185017716744) (lf 1777753) (lf 1777753))) (node (node (lf 112710479093893) (lf 3359035) (lf 1153049058962374692) (lf 112710479093893)) (node (lf 1044936280432230536) (lf 8265006115321614434320) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 680003) (lf 918834384776822838) (lf 680003) (lf 680003)) (node (lf 14832803997) (lf 118756651761676) (lf 14832803997) (lf 14832803997))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 1153055657374416952) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 116558433779736) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595147913) (lf 738675560435449868) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986864231) (lf 108861583835156) (lf 7986864231) (lf 7986864231))) (node (node (lf 7895918115861830975622) (lf 810742501865848876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 95668115193886) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 882795697320525860) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 8707836062781040951318) (lf 16309182643) (lf 16309182643)))))))
set_option maxRecDepth 524288 in
private def p37712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x231c3f88f0f16b30a2415143eb8ede0d0424b87f907d6203254bc3170b420d1c24284ad0952203440a885f0e8a1d4430886370d661a94358923d0fba1504976800d002200ac02a92f105f20b0c1bc8203050e1d143a8854125ea2d6496b87f11f8a2a5c7c152f59e7e414481b904d02a217342ab8b04a5e311bc16e840d25e241bc815901720c2422c27d828b0f0e01ac3b2851724520b02978d2f10f4a2c32978d2f109f6155c97a8efb02ae40e297ac7590a2e248443888c70fe2179c8068a5305454bc677e815720754bb6976846f05860bec22092ef80de02da976c2f906020b1405b4b59a08e20c481f4a97841a2a3a2ddc84d07da1dbc3e487cb23b20cf408083430b6603bc2dd8345152e1b9c96d862710152a5e12892ed0ea21d4c54b802895430dec3ee4a978e8a213c424884d25e62a5c04e82f705f611ac236923d0d6e217a54bc7450dc6124c12892ef102a06ec8ef840110be117497882fb0f5615ec3558b58951f2a8454b81d7151d4bc60378073014219f435e52ef900e4bbc17c82f70b0e48f2977c6e309264bbc17d806f25e2110442e846ea5e70b143ee52f180de01cc050867d0d7d4bbe31b82df247a0bd42bd86b10d4e217c2308b5984a2093c1008def1b4e36fc6ea8d631bc2106c105865716b14bb6249880b101a18dc200846710be1ac497392eb8f161eaa974c6b308d2217a973cdd70fe237921f6c76f0f921f2c8ec884d109e0fb412884890db21b8c37287270b7e217c19e810109da477c40a864125cb11b40dc52df9bde378c4178de487db213c426876f0f961f241f6833d0b6616ec19983450e4e1b9c24b885f0fee13b41f3880c87db213c426876f0f921f2c1f687450ff24b7c37c86fd10be20542548497065e477a971c4f90eb2158c28952e18fe2411a96fc84f109a1c9c42f84a90fba0c2424b43ed8ede202c40686fd095a1c9c2df885f0dc219041fb83ed09da0cbc24b462b8ede16bc2da884d0dce1fdc315880aa5bb0fd41a352db8fee1b9a96cc3d30eb600ec15252d782ae054476f52d582e606ea969c4d525854b460f38717050d043e38c84d510b1042e085800f021d47e626691f8a58f4b1c38f52cf8dfa14642df52cd8e2a208c42b52cb848e12fc0e58274a593091c260812104ed4b1e26f92c592b6257448a52c3849e0a0a960c71110ba13de26488588387196c92b88b6837b06f400881c289eb13dc24184f4a57f0144294486790fe2196005886710c94af63da859e8a9301f42a452bb874248da452c9731149152628186710f32152295cc4d310b54ade3b58526a56b1d6c15152b38cce151a31cc62b0c721b9a958c3c7092d4abe37e85c2a55b0efc21c52ab80a206fa954c01f03fd4a9e0b9820291fb259447e52a58a020a440298028a547180c37352a18aee4a5294fc7710b6a14ba44dc97b11354a766d286e6a5371de4029852aa533254c490529792f6230294ac78f25114a4e0ba8496a523013c1ff81bea51f21d4464528d8052033612980cca517032409d45438a06150a944c5030a894a1e3ca879d06f94a0e2819282a4f30aac01448b3a4f222ca1b4c36905f94a1616787970f36216a941c79d0a894a0614982cea4ff05e40fe527d82e607f28ebc6fb23ad49ee2588268a4f325fc4aa41a1836606840145277833a06b401452758e962032134c6ff04d149ce37e8640a4e305e424b526f8f3249b62818548a4d711b4934c3ab09d9499e281879d0a91494e1269252a4cb0a4c3ce82cea4c712ac279526192d62232928c24d24a122764b2889ca4bf1bec5ed525d8fea202a478c6f90b7d21e643c88f0a4b725ec48e493d92fe24f292cc8ab12ad23664be88d8928725744a1525790ee250292ac94312ba23e2929c70124a312ac1354007874a13ba002c007000a00043b28513054a493e4908953118d4936254922ca3b31c048ec524b91da25cc456524983ce0902923c24f04a604ea922c7af0f9548d61d29234a4870c241be52418f1a1eaa91fc3090f8e0ab41a4523d8ed220343a287aaa47748ec41a8837209d48ee828883920f548e682b907f1076422291bc4a909d948d623684eca3bb11a48ee523389220e12918c0ff04d548be14a8297092d48b6184834ca45704441c25229919625e448d52278b361b9a912c82b105241ea911c90f09b9488625b91fea43f243c455c97d1155487615484ad068d486e24e8c74a43305ec1415217921e23ae4be88eaa42b141428386e6a4270edc1ef52118d0a17fc30f520f8bfe196a906c39b09bd482e24f8bd4a413045c8f25207861212b424b52058862216a901c4af034e138a648c26b04ce12bc0df48df897212dc648487b921a21ec46f88f324030d9423e8420a3ff0edc21051fd88ca09028fdc1af048547e612781e5050547de3b487aaa3eb1dd429651f3917e05064bc88ca827f04fc00b8140922f21e448b496190c6258439b51f188ca02740f4824091c725a447151ef92fe237a8f6c173005147ae1278284a3d3180c32151e7855e0bf28f2c247073612ec26f827723c724348f0c97f116522ee4ae88baa3bf119c8eec4a709d9476e2568348a3b3093408191d7896209aa134c24d035209a28eac74b0e86093c14181e703ca209a271c24d04d11386271847109c1474e12286ef093e096a8e8c2470e0e12ec13a51cf816a090a8e6c5990b79) (ReplayFast.packedGroup 6 0x4d3c49553818a061d9c026857726ff16e4295537d8b6e16c437353778ed64dda959c5030f1a15ec959432f86ce0cbc0638314a6f703040ae813ca6f30a2c02e91478f0e451a04ac7af0f99024e26984968003024c0008094a6ef15dc3d5537589f200cc28a53738f5e1f72953c227254d4dc616187dca6c314049b0536fa68a1f229b6c8ab1169247618884968b7716ec48e467b806619ea9b5c28b0f0e106c16053698f1e4d9e281857b0a894d860289360a6cb0a2c3c482c0a6c7135438c8856a6c31604296492185160844209892101254d7e1ab82bea6bb24ac9a782bea6b713ec3c286510a714d6626a93578e324b0a9aac00d003a1dd4319852c867318d40dd432d86720cb424b5353a4b6249a9a8c8270f264b029a7c95311a54d3619e85b902114d2e33286638cc61b9a9a4c359057d4d1e3e593458e96202a33dc4f90ec2185428a46798cf21b6c33d528380fe4a0a9a1c6a92683180c33b533f8fea1dd43aa533d8eea18cc0c151f58a0247d299dc7850cae14e299cc0911107254c441443f8f3201cc2a3443d887a122c21f53378082056c97452d985124b6299ac80b0786203a994c28b26514cce26491dc92d7233c449c96b11254cc63348546a65f004400681fca65b00340ff532b85160afc4738090a6531df403382c08a83140c2a04965851605bc10684130582076c46888a192ca2282205c0790a89101e2058485080d4c9e37b93258e1e1c9a991c1e70e2e19da990c1a90dfe190a98fc6670a814c763b587aaa637333c98cc49b093a316298bc6d3262b133c42b4205840a3dec10c904e840b085c10e8f808403081400c8200a627427c81083d91f194c4673a8e9907b23a1a987c4bb0e0e4b1a986c1730371205637b86b10e4d203e40a873d101d1f4e00f80ed19211f3e3e9873b0f9d23764b488dca6172014691530984ce05cc6485307860a0d92982c77905694c0e21a843105f118b631686e6a603030408252ff8fea2032142c48909061c4c142442d8e5e4bea214c42d0852125a167c4cd09a20b3a97ec6fb25f71c4439352f9899610da97bc75300514bd60b981fe9a8b179c2fd85f31a894bc63b8924485470a2401b832505454bb60b981bea5d303040845219849e486437352e585264b7e3cd82cea4e32174396472f8a021bdc37c852e850749c4141472d8e5e1b4c39649098902246448448f792e623da135c24d04d54b763898726a4d3030408351bd84a60934083517d818204ea8b6c295061600a21f6c05f07d9459e8ef92e4a28f10541604ee9898a13b2736c3530fb938863c4853789f614da688cd11106e20d48b64d11a2fa20ec8de4b5f90fe023a5a9c4fb00d614e254bc3bf092d25c6416882b22cd24d62448495068d24c602881ba924b0a4c3cb875492430b04473c14110f9237e0bd86630c1d23262c287aa9183055c0ac8e6c911b2bbc4028b168fe7023c315c8c10b7725ec43f451392d6239a1fac86312610fb627d853707cf023c19dc92512f221f219bc019003e04ea153c30906f50a364b98934830714042c180470a5902f638d885e800b1dbc3e487cb000a16e42da884d1092213c315828d017a1c9c319881510161d1424484951bde20c40c1834707ea1fc47104183873e1f7205ec76f0f921f2c00285b9109a2124427862b051a122424a849310be0a9c05e818309da0cdc200863d11190a9e3cf88150c664b7a146c5b50b721dbc14688150a3218cc91e92de851b1dbc146885f0e4e18cc405874503123792146c4ad092a060c93441898b021eaa0c1c4a907ea13ac1a340bd89520e8496e92ba800b1dbc3e487cb23b2168440187bd0faa0fb44268849109e16ec287818906760cdc197922f092e0ed43fc880b101a18bc31b83cd07ce0efc90a87550fb61e2c3ca83ab070e0c5c42f86b1000a41bc83090510a9a02f4464400590be1ac4352867f0f4a1e8c46480bd0fe6001428940bd889e115c6774005851a3be4807904b1ef600d405e82a709f200140c1800b117e25e443048c990be1ac435286b316a625c45b68819089a4162289c5131a2233bc40c8871889e4162289c24508ae127c46f84e11bba0fae240890d12fe23fa0c4c76f0f9216ec287884f10920fb43e591d9062e168440187bd0faa0fac243849106120cc43ee87450f161e5c3ca880b101a18dc1e684011192248443891df10be1ac454b83911ef240e4806903f031213e43ac85630a260a2492782a6952f34542ef8d2090e3477c42f86b1194e1e94438497190be1ac45af49678972136a490d2e91686477c22e885f16ce2d7435286b107222e0c5b888190f4a451a465c4b909b92326221867f23be217c35887f290ef21dc4b847f391922f543d2884312e221dc4b387f30722177c5d748c99792177c5e2488d90161d143ee487589f2144a435c037007e3ba2431c9791249143e36c86e50b7d0fae2dd884f109221341f6876f0f921f2c18b85a107d60d1c54b84ad095205140b58167101a205442f806d0e8a1d4430886370d4a1ac42a3923d0fba0d4c1bc887110c63bec772850f1df9218e3f8900d006e1d6c14488630546409c46492e310ea248a431c77d05161d6c01b82a3117e230c431886b1196223415f80038006038a438cf0120de40ac80b906121160a2c3c3806b006e1d9415191f3057d143e2ab84fb0eb200f4287892110e2)) (q (ReplayFast.packedGroup 6 0x16e43f790d2a17f01bc68690bf2826506c2a193832475507e06285b12579507692d8514a83701bca09941b05ba43443f890b6a837150ca01541385de403a85fc06f0a86343491c822d016e504c1778543217e059a5b6c6890d422db2a0cc77b0a6d4f0603193c0a82f1df415f54158f2a151aa09d0d10aae43329fdcf590aae3d5285fd0bf24761fc49fd854d26fe437a85fd0bb0aae42faa07cf590ac63d4a4b5cf570ada3d62094c06306ae0afc4b581289a1b01bc2a18d0d281e08b49fc80b6a69f38849a79364a7f30bcc79c9013201a059c2e693f90a9a40449bf87ef203150463b387aa8247048c4b582baa81f343403785431e724e64a06d013281317349fcc2f305c2500a686c06f0a8650249fc822d1a1a02daa05c5a925c5343679c9013202e01942e6877b16d24ff429b82d9076224b48058d0d11aa112c9b2540980de501e2a1939ea80b155c2a690dea8073ce4809900b201a0194a00c78906ae4a169428e20a7ff1dc429553fda02e1fc480650fd906643f29fdc7f10fde43ea9fcd0151076405a9fbc4cb0871224685d8f5521523e54789828b06ae018c01a80bb024e224444988cf05760afc2068735040605b4432539fa02e155c8095399a02a155480950fd907643f29c1c5cd1e9e1fc47ac535d81ca00a299fd3f30f120d5c942533b8e2647aa995c6fb04cd4c262e685cb1eb54ad6093896b057d48e691c90e30aae43c2942c92d11aa0afa91fd23f21c6153486e523f8ac2155486d523ba1761fc487252398ada155487252318f3a151a910c78f0a8d324608d886492ff0174995497d849a4c224bdc24d192125e63c0935c92e701ac9cc40058f5e00124b8c293250925a691d923892c701749af473380ce1cca4aec501267d256e035938292a713ec99d495180d64e7a4a6c82912e1252e14492b484b7091412d4271848e09c213bc24704ed2526380923085430a24150429f85120a7a152c28905490976122825c84bf091412f4257848a095a12cc24504b1144627c85108a2f13e428b4947888a488213cc24704f109d6123827484e7091c13942bb85160aea29cc4fb0a710afe14582be857b0a2c15e4919873e48fa29ac4fb0a6914ee27d853a82e324640b848fb923223ea45ec919117922c648c88b090db2574436493992ba256a485c95d1271229e4ae88a690e7242c439488592162212437c95310dd24ae4a9892a817f25a405f492f92d224ba476c97311d924064be8900910f25f4443490392fe240a479c97f11e5222e4bd888a90c325e4430473792c61cda368c9510da1241e4a586d0920b25343684903928e1b42480c9490da112064838480912f240c2404895920a1202443c901090105c644b817090db22540b840bf910e02fa005c86d001521a6434800a90c32184005486f90de002a439c87300154d1e3b79346a7eb1d2c3e553f38f1201ac2e68536a72309349c853f18f2a15029d1c06527454fbe37d92dca7db1a94993536580d64d9221fc503087d102e281840a859f0a4c167530585224c12151c75f0545237e28388de9c4301ac710486b807621aa968c24f25a14af628292bca5931c3496452bf8a024afa95dc4c525754a7e280929ea56f140495b51d7849a475a92fc6f924bd05fe128817e862b0a5418a459f8a0a167a132c24d04c9099e126826684db093413642b585220ad2294c5010a5114be280852e8a8f140c2a343cb852e0f2a307c5070c1d0a061278280850f093c143427f849e09fa295c5010a55149e2808526a7671e649d9432f852a0cba966c4cf2599499603f9264a537140494d53eb80ca01ac7a653e98922123421c53e78c0619ca9f2c1dd00510d46095802886970d2c2438350a7c7060411e53e18af24a229e8c07324d9253e368848127a2253a9efc345092d4f7600f8104a7b71e5494453d98afa140c333843ea7af4d4c29b53d58c6e4f1a9bfc77126fd4f4e38986bea7a3257448353cf879a06fa46ac90b11a94f362cd85c2a797007c09e47d38e021f4a98fc799263d24ce4be8932a787487c26c526789f64f0a31dc07f24cd18b631d862c8a2b13e428a42c185160b029c5c28b0efa4e2a197c7b3065d4d7614593a306be4d729e4c147011d4b7e03d8293086a4b7a9e3c76f24b94f16017821901214f0e3298538a6930a2c9a449418da225044b9894aa7831df49af53bf80f249b29dec07504054eee3d787c8a773239c04553b78f1e152c944533180fa4cc29dac6290dcd4ece281807d0ce2151a4b2c06712c94ec637e8642a75f1e3c2a2c50300e61512447c979111d4e261179388a75b007c0a153618ed64d829d5c54b0f554ea6388872aa6c318d49b053a78f221eaa47fc97f11fe12020c4c76b03114dde3c79376a6bf0a2c9af53998ca64e629d2c7dd0e96209a04ac76701294e8e3c085d30a6d4e863a587dca73313ec3c49399273f104c9b2539d8992477a324c5030f1e15fc2a246458c8a1b54324539b87ae2a528a3c06b228d14b6280852ca7334d3c29c53978a6e4e56093889312514e4e269837ca7231bfc133538f8e761f729c6c6e10dba19ca44fc979113d1cce39987312717104c160537f8a0201349bf53898cd610c410043e587de0f9424b5147a6b64d3c145914683b705bc0ed53318f1e140c2bd9330a70f1d1c3a48028a70b0d4c09e538389f6106c99d9365269f) (q (ReplayFast.packedGroup 6 0x43d2092c2ef0246028405a854b07ae224c4c18929130a049485490dd214d04961458125130213e486d49859e263c3403289791e3220c478d88491e39260605d80632706049486d8039130124a62a580b51126160c41d89289307433485281251e2124a687190ab024a3c52449d0e5215a3c5c092c0630176052c2e693f3269e24a42068893040209bc09243d785de048c05080b5016602b42be857907ad26067eb891b02822184160816d0bef103410143d78a060f5c2fb817325ea080c266926d0a9247ac3a493e90dba4a322fbcf75201e086c80a43d79e1e140c4c183d703fe080c01484cd0a9247ac9f486dd01990f5e4c0898502da05cc0bd901107ae3e3c7738f9900c602ec01c8f5287af40444c08985007a0f5c8558f1521e2018c68643d7a022185c54f86410dfa504c54d4123984a2bec61282e1024617dc1eb8c251dc201c49188d3120254ff60d1817e9faf00e4a054fd1909243ba770cfd705b21fc47e84c25984a3ce2698c5cd1a622da267cc7610a2930961eb8ee1280e5024a039012981b303461281cb19f130360e781cd181934c669881cf039a33dca138c20a7f7073c29c4ee19dc23ce29fcc6350a593b86a1283d71dc2500c7ecc5cd24753e5e3f890a295e73f542e68af29dc350941eb81231dc13cce206934e9dc30bbc7704d0d81763d4a5a5cfd70fca3f621ebcd0d07ae3d34038923105c24fea1ebc1231a1a3cdc2fb8f9727f2501ca1193611e664cf47ae8f550f120bd47a88407041a0f5c4b2853316954fe69fd8f59281e10fc99e8f5f10523d729cfc4830881334e6698126a737011c91cc76b0a5534360919425273e0bcc2fb8f9724724fe4686523982a24032686cfb905ea343499e9361080e403c7ba923920394e6636e872aa7071df43c490e4a47308349cd412982a204a27cbd425273117de2fb8f3895f70b8457d8f5895fb176497145f795fa50942fb8123281a3e5c16c93fc9f2f08dc770d0130b9a3ee480788912015339625584e295fb3ce4a1285f728592bce7e780631faa50047e8496b90763d5a448c413269d1dee1e0817e8bef3b843bd8041112225ac9fd8f550ed615542968f570d6608cc11b933d1e663d447ae840707ae2bcc98485f695e71dac975496b80e648844b54891a84a22441199398912350943bd8041112208dc99e8407273e1dac29686b320263dd4807901d0b9a0f5c2fbcce50bee02bc5744ae595d2114c57e4891a84a048c11e82f524711dee3bd8f3890e71c04133477b9de6048c572877b04663b84787942520223ee405d80390b524e0c27c80611a62294c52a8b0514ae028c04b8af31842074c809886110e6246c49688909ea7506ca054ee1a84a3436809854d2021334e44988688ef72b940918d0d1f2e3b847a98f371eae334c7aa80690ca61dec7ac8d0d285d1dee01c877b28164d4c29c4cd380e648846698f58a86b1904a19c6e10b7d3e5e80a8f97280e2b94686812328663ee29ebc719050148fe36e8726a1bb1dec2e6806500724f5ca054f97a84a2b9468681231f723e5c11890dd247e405286ec06121b6439478990cd0072502c48d8141271642a416c923a9f2f048c5728d0d284a3ee4030943321c643748788f151f2e13ec2e68039281602ec0b78a53283550ce809923f8b9a194c6984fdd9fae3f4c4188fdc9a1b48fc03992211a1a43742b190f095cb2b9479c542f9eae048c79b94071eaa194c7878b0905e6059a669c43f105e3d7a572cae5284a50bc1198237267a101c80985cd19a650cc8074af385021b6c57954339eea0f5c80e542fa84a50baa18c713050150be572942d8246404c2e68d31202640543298fb8a857173c2e690e8a85318f48fa542580e6150a87ed0fd21ae20bc8684ae595ca3ce2a03c07324412b9604e939f05c24e7c910876b0246501ca128233046e4cf49758f0f02ce49045724af384fe0a04245848d0dba05fc9464ae5887a101c807900b15ca247c2e68af2a84b50949cf5427899a09fa572cf131f2a43a4875814b0b9e2b92a12d2212731501e179939fa80e01cc9cf496b9eb225ac11b933d1ea220dc7ae54058b3603329e9ce010dcd2b961eb8ae8923f104c20a8fdc919f16a443a489190ea1cc429b412380de233c0089405040610340ff826f123e488402082f305c2224409185cd1e71048e7aa8f13217642a40a881229123247c17082f3119e02940378011280a080c20693d32442010c0208891269e2b947a648919eaa3c4c0a58890a80b4f4c037891f2442233c0209404a7a701bc48f9221119e011c008923f045a07fc10184cd27a647aa091c0bb00c60d5c09154239eaa15347a954218fe23d3aa0dc8611235504e2d48ef2a80b028c7878b051e724e0e2e690129e1f3ce40a58ef2923f233c02080470056004403780a904061034a02891f1eb23d547708f532816246c0a093651e9a2bee3f882d91e9d247ea02806f119e011c02080110152080c2069383014a010c48f85cd269e2b96582815102963c3c16c8f0c923f00ac8728f1321b63e540a580bb0b52502c54c891f24c203840c58ae508ba0efc20090cd094e115c57d540580de150a9c1c543217f5014872856321b534362b6856121bd233e0378d0d0a8642fc17982e105ea42dc8528f51219a05443c4806306ae173415f9401119e153444990cb024e1dac05d852b1e22) (ReplayFast.packedGroup 6 0x24419d85389f1f1d947c7538b844a4bd29c2c059029a022a9c1c2171ec218ac00042638092070412682630dcd4d263b692eaa3db01d48f6533f82b20002977c789057d4b8e7c781530fe54af64418000a52305d41e5528d856a040c0de526780ee3c4a92ac637252148ee03a93ad040d43e63ad803110fe21f494b814112960a94a0b84a1060a43e28a3c03102a61fcc86b50fd82aa000287cc77d00ba505c16083b7097a22561b288e3112943de3888856a1eb01e49ed50f3809605aa67cc61b19f107460e888649cdb39b415f4c918e8a4e8244fc5cd07d91cd601785691ea1076643e889f028221fc1458f5d082605bc39a82bb19220762878c3d3053d430e3bc90c2a1df495432d50ed8aee4baa875c8d30a96220c04750e98ec60f6404590e78c560a9278cc7651e31437e38b91eaa1bb013429450db8aea4fe286bc75b1f1d43563bc80530a5d434626191dca19f031495e50cd8f6e0c52865c0330121431e01680592791430e029852c918b231415250c18c6a4afa85ec7651ea142ee3b2887516b2168418b92e8a1730144a1450b78ed63f42859c783269142c618e80e2a15b01fc95050a387aa428a855c07d2529429e2d090a58eca21d2851c7630549233e3b288cea0271e0401681550b960fb27efc3bf08753f763c7840a918b23140cb4fd98f0601740a7835f1fa7023c47382be9fa315dc2954fcf80b24e8c19d808c9f3308b49774f978986477a7cac54d02493e4e036815b01823c527c8c06d02b608b405b4f8f806e0c745ac4f61807a3d7e1e982a49ebb019c20982c09eb70a344834f598da619da7abc1e102fd3d5636d87269ea7248c94782a49ea3185c28a4f4f8eca2d64927851495772c2454c81cd157521a693088689e9b4a5c22482a49e6f00fc15248c5913a2312799c1a7095e3c7638084e29e370dbc9bd4f19807e14541528611279d0f3e43f887d252e05041528b59057e0b0425083cf060a12f444388f591ea10822e3c05d2789139642f84e510b517062e086d70b8d17de0a08f1526ca007c2fb4f178f1201ac1ac85cb2509256e01e895a9e2b1e240358141270a0afa789c3790f2e4a021a8c17306a24bd2788c60d0ffa05fa318c631276907660b7820d03b13c3e03492668f67118c276433386661ecc0614f0d898613ba773c06527460d6c9ca4ee182e64aaa698c3bf080125ae18887548227044c16e811305c2403c80b883112d5343631e852e984b0d6c56d4b4b8e861f22579c7b70187030c18a4985898e13ca4c1c78b26e526062d392e292d7407c81088490fca406a4adc6170a21247e2678496912722ac8e94891890e09aa213c42704050f5e033938a82471e5493641138246152c05981130b0e15fc17987a705ea0f5c85290a3215620cc85990b510921fa485843d787ae3d447ab8f55107220cc7ae8f5f1ec21fd4424882726123cca1ebc06307ae438c99f90bc87af0f5c0a88357024a4334419889321de2124425942b07062b6a1ebd0bb216e451c48f88928227044c80b41298dee1902092c063267d044e08981230a9604a40928f4d1e9e22447aa895b07ad22462be8f57105e0f5e7af8f610fce21247ad41258246044c09483d71f2e048c3f880610a9642ec4ad897911260494861412982265084091811305f20f5c2a58af31f2e3f642a580b51122018c3be80a112d61034953820104de04a485d90bd1f224fcc4bc8583124e430c85c925b0eb200f428a87eb0c3643248608005218925ae2a5934f247522463be882f112208041378893123e04a42e785cd1309247e03190bb219225e442490c29127018c876933f218d2246206930321da17349a743d78afa0f5c3f890bc87af20bc3f287f12186431c092c8492191044e09180a10a960bbc08981251eb242b486883d721ca15f448f90f087af1734448412582260bbc091854b07ae3d347a88413112604947aa43d78226048c1eb82ef18490f5e03082ef0a960f5c4b590cd12b625e486b90d5109243624b5c0a10afa433c48fd26f21f90f5e030854b2716234c49593f310760f5c2be88310fca2612089c2ef024602d42a581131e6e3d347ac8f51024a3d54686889390623d7c9a7930910923d82092c57d12d5044e17781230a96044c7e78fd3024a3f542e6934f1696247c4248fde824b0bbc050926f1fb9044e1778123014202d405980ad0a96049444989810b12260c87290ad21a2437c27d85cd00ca4fcc1459383269e249c496840d11aa080c15f816d02e63e6401e88650226113c54e49839306309685287e5106242c485a88492165260e9c18983219a432c2e693f30eb24d3c493840d24b6080c00f81730fd63e4c869803d067a30924c1c0631a62080c20682c111a6260c49593f310621fac876883721ce4f548754d3180c605cc4c182c11a1b103457d8200984b21d42d0810895f7135454dc71923d526168768fd121d1260e46688d324b624ac9f990db1f2a1d6401e88310fd61454876883721ce18449e390ea9303224c0928123202e0bbc05080b5016602b42a58981219a42942e6934f081a080c00f934d0fd6434a4c0c583130220ec85549818b06028405a80b3015a152c41d90e30b9a4d3c2068203003e4d343f590f291270bbc091857d1126433c2a490fc9127224c80b49298df216f2449c83b1062152487b43d7906243dc87c88490fca)))) (q (q (ReplayFast.packedGroup 6 0x94424486d904a655b42df8e1526cf1ebc3e68347052249e270ac02d0a060944129956f052200a40278e1500ba023c43f887d24b605048598e491b7616a44ad93691cb53856ab7825304a2140c1488029009e00b43c78e111b5a16a4ab9887f24b6256c9b38e14aae70004aa282191b864cc470a556f805a55bc7088df92ae33e3c92788ceaadf00b402e808f10fe21f494b81412166381c7c78e48aadb4a84ab1d5611bae09441298d8b1ae6385cab6805d02a600b42d48565011e21fc43e925b028221d43988963057e558c6d1556d9c8e4a9417d556b8f1a216a773cd811c32384c7738d98aa5f0df4a974ad5805a00cc6c24ac995aa0e441c68ac8a4eb49d43e54ad5958a0e5c56a55698f020fb2a1ec767287a1f32ab3c031005a35faab2c76725d5538602794e0aac70d4ca975559aab2371a773c0bb0292174c77355618fe2375aaafc7730f91557602f8538aab70ffc0e049258f5e2492aacc251049e19a40ff555785660d1a97bc25104a61d4497b555580be554e10e8090aaa316fc3e6538784a2094c9c3554f892a123c129824f0f161e441be8142aa9b0aac3e6554b8c56022aa9ed53d0545551eaa38dd6aa93055c2d48accaa8f1fbc6f3554580b6082c0454b35891209342498ba118f2064c59a8c5308d6100259acb351741550e05d814901c5550602f8253049e050c1bc8d812a7f1e247e9553d918e220c87e553b8ab215bc727553990ea54de2dd808eaa6b1c1ca7c41db80b6082c0ed553382864a7259ac18d166954c6a98835b06ae3862a98c6e50dbe1b643718d9906b24a72a97c253049e050aa96ce1106ae367aa95c495091e2a827e9c253049e050c9238353028a3f4a506c49f141712ec26e4a0984a2094c5058a0d0051263e1288253131e54ac0148a11141a1754504552b941e282c2ea8a06931f0944129952b0052284450680b30bb6263aa95ca0f141602cc2ed898aaa5315e42bb82faaa4f0734139552581be0972a91c2c308ca0bfaa90c1af08d608faa8fc4b7083a1374a8ec8f71221546e3da86e6aa330a54149837aaa2f1bfc06486e6aa2b1bbca20551383e207dc01455118c061a9c32054e187fe5382a87c30f0701543628085050b79542e266871703f24b0aa84c7450e722042a83c5930b161e3c93655058dde53caa81c71703ce0a02a80c71703ce4b0aa7fc4cd03ea09faa7ec6ef29e6496438f54fb81fe09b2a7cc27729ef22cc38f54f58d52534aa79c4a501ae0972a78c54d0aca3aaaa77c2c9087953b63d8859ea9d70264a74c3a702d1539e2ff86870c3d236e22988daa9cb069c20354e3890e120ca2dc2c528b553863bb82b4a9bf0b1417b54dd88ca0b2417b46cd8d9a168c30e43838e2a215a1bfc383091a0dfaa6dc1a9272152a625794a8a9b302bc18054d7858610f2a6ac82f22d152c641194b0997f114c2268cbea9a706a432054d185864fa69f4837ca99f07ac12054cd8eda0ad2a27c453289d532e2698858a99312741cb84daa98f1bec90154c581f2099aa61c70f0d5a1c9aa60c8051a7152de264885d296d52fe9338168a97b182c0bf54bb895648d62629234a973178c58254b7894e11a427854b5871a0c143e180df065552ce182812106c952c60f6843aa8171acca0554af8e221ca2a56c5e317a152ae47683dca953069c132549b898a526a3fdc7fb0c1d529e37d93a8a94b1ff494854a3894e13c29d4c85d275152861b288bb11c9501e37b9406a93f121c241848505860df44248438a93b03e4929549b87524772a45c305071a0caa46dc805093a522c48784db08f211dc19583df11da236aa45c8d911d6522aa4cc4652241525e057949588d6090aa49c0af047152462ff86850cb5523e387872aa91b1dbc408874b0f99522e195847d07bd522640b8440a90f1c4442d548590321082a41c2cb25f11ece26187b2a9031184276547d89520eaca3e547f85520f04200547d899213b2a3bc4ad28ed51ee37c8726a8eb03cca3a547986120e8c2698380a8ef0efc1548400a8eb039c0145473875a0aa417b5471877e1012a37c59b0b8616fca36c7710a5924ee40c894690f321e449d546b8dc2170aa34c0fb02d5519e37d91d709c6012407581990051519647b88b6a8c71dd4295540b8e22502aa30c6fb09c5517e269837a9ecb04fc7b2545589625152a2ec60702fd516e098837a916322c449d545989b6515e48b8976a8ab1bec9fc54538e1a048413c526b8952132493554518c0619d2a27c805107d513638786ad0e51512e91f85c2a76b1cf49da5449895250baa23c06d02850fde1fb880ea88b1c4c8fc540d89a25032a21c7990a8151060c5825aa87f1d9c3e4943d8e861eaaa1dc7b90b3d50e6301863ea86f12341a4542f89922174279542da5821bdca0384c90e22215c9d0d3510f264e82a15c1b509c550a61d484c509e5509e26283808c4f189c37354238df63392a10c31b110d506e0e78420a8270edc47f54078e1e501aa07c4a10de2037c12fc19304bd5036099933aa8171bdc394540988da0ec427a54078d4a1ca2a01c7990a8950062cf86e6a7f303dc13548a39156228a9eac347279f0c343e453c98ede20349dac74b0f914eb631b880e9fc70b0c1bd4e9f8df609aa740c07d0a8539fe7f18e8100d601a473f4e819fc63a7c0338e809fc7016c02e805f1fc54e5602e855d0f12) (q (ReplayFast.packedGroup 6 0x4fac6cb87890b9a02ec1ab9396941309441298029141235945304c73891e12541bd8c4502ae09441298047270e00a43a78c730fba54c26b2c31d0b9a365a639c9910166288a622c25104a615345038047270e00a43a787dd2a6227e4513831d2611281e6ff8d9f1c220c742e683571889232659a8489092a266c1a3839d1bae551c37286d91afa2e844648c730b7e281c2ab8d618a9a391a503c157049a281c05680a515972c0c55580df1595281e1288253140e00a2639c25104a6011c0148c73140f281c0599246940f281c18e8dd298e71224249854b0aae1554a368e051cb218cc31a831d1cbe36e420483d913fd2326aa38489092a266c1a3839d0ece553c04a88c90a1d2e8624a848f2a5d2e7e3f88d8a966b122424a899b068e551c37286d90a021cfc3a69550949f0c746ff499b84a6094495286e50db216fc148839d008a00a451a8dd71afa094c1288291008a00a49528ddf02ae16a42a6899b0166294251ac5031bc121a63c483ec8a27390c02f85cb0b9a39246cf87af0f161f741bc953f1c210e761ce8513146a17644344a3584a2094cab392a515a921a62898869146a361c2ac8dd702b20e742d095472ac2293c3b383ed0f024eec6c64a359bae55844348a4f073a16a451a85a12a8e1d9c6eb87e92776392251ac513005a375c0ac839d0b4255844348a4f2a8e1254128848904a64a941a380950fd217ac7038e5300be0fb439892e28a270e742d08dd72ac221a45279547092a094424482531ac216a46b792a5068e02549b3439daa8e375cab08869149e1b9412886d904a60e742898d65254a16fc9b3898d8ece4eea289c39d0a25220623582f68a27375c9b38489092a0a641a38dd72a8e55844348a4f07cf1d9c922439daa8e375cab08869149e1d9c1ce854b0ab21fa49758e52873b375c0ac956110d2293c1ce8d8700be375c128825307ce35fc9528ad51b0a023c43f925b10ea1fa43988d8d07da1734aa08d7687cf017caa387671bae1254244829900620d1c047887f10fa496c43190a51b0a1fa46c680952ae236049f987891fa635da1cecdd72ac221a452795470dca125424486d9005a0e7414c898d068e0f9c2df8e43012a404c72443e79ae6375c1ce8489092a0a641a3815910d209342898ba1159a2824637816500a2147c63c8b3507ce36d2289c5010912125414c83471bae056412882530a2600a40b5898a8a27122424a8299068e375c016815910d20934028851d0a462b2c5cf8c7302ca0f9c6da818d03260004315829e87cf00b4129824f00be404c971808f0e6221fc94b829f02863f4c0c98dad1b760b0c789439d9bae55844348a4f2a8e1b9424a84890dbe1b64371839d068e4f4c02f802d02b21d9c809808f1c0e21f404a88630a1e55c470a439d9ae600b46eb81592a8e55844348a4f0dca094436c8253254a16fc1f382d505d6384c71b805d011e21fc43e888111160504289954321660e721f3c02d1bae056402f83e700be1b9436c825304a24a942df8d73005a375c0ac956110d2293caa38e0f011e404c43f88811116144caa1839d85aa0a4412882531cba1ebc3c580950fba0aac1548353005228d4229839c9c1f00b47074e5d8dca125436f848f0db21b8c129824f06fa54ca707c05f05aa0bac70793f30f123f4c6ce4e1580be55ca6b9cd7310fa218c0a0887f1bae0c7418b802d02b2551cab08869149e1d9c70a8e5d2026558c70380950a1e55c4ab9cdf927e61e247e98d96aae314043c5825104a60a4c014851d0f55558e809925b062e00b437282510dbe1b643718253254a16fc04a8e4910ea1cc41f685cd253a3f4c16a8e189cbb0c7418b86e504a21b641298e01254a16fc04a8e5321660b547094e159bae55844348e15149d35ce6eb831d2ac221a45278d731c2b017c02e8e1305aa38026b9cdd719a300b45afc159011d293e3728251049a1b641298d8b1ae6394401681590ab213ec02f8e1519a20c747028291254a16fc2c68e47179e293c52880d30052013c6dc8b5f24b621940c3851099a3362c6b98e5102b2385402f8559005a1b94128824d0db2094c72e8e0505224a942df858d1c8e2f3c6378a510052013c1598db919a2062c0c9808d2a9b16ec2884e5d9c2a017c2ac802d04a6093c809808f25c6397443f87311116550c6d18fd302860de470b4e1580be1564016825104a616a472392a51c0a4b8c39885d907d921a6ab08dd72ac621a43f48e5c90d3375cab095631ae6362c12982510a06385414980290056551c37286d910d216fc723898d1c0a1ebc3b9954c931b1594ab84869aa8e1ebcab095631b16094c12885031c2a0a4c0148dd7092a12243b892a5068e3814144831d0f9a01446dc8d7302b2362c015824d0b42147429190f502ca368c5688aa7131a016405d9543030e21a2ab6c56f0aca3912ab1c6e50db24a842df95471c2a125424482d5068e1f3a70ad5630a061b9412886d904a63854ab692a50b7e55caab6d5472ac638543d787670dca125424486d9068e4ddcaa84e159c2a375c9b3c7e91ae938566eb81592ac6551c3b385030dca125412884890db2094c70a8d8100ba55d4ab685bf15aa023c43e814121664d9c6c655759c2a1594ab68d849c2b558c9db8e14a77301749dc90b2aae7551c3b3849504a2122412993669c2b375c0ac95632a8e1d9c28186e5092a) (ReplayFast.packedGroup 6 0x5043ee835325de370c4a98e1c95431e2c3d78495091e2a843c587af25e60e726c6c05f0292023c43e88630282375c9738e1f1b5e36ec39887811b1a4b8c16a93a29b771b9436f86d90dc60fb42e585cd253936c63c087891c3136be2988ee72a624bba6d5cde9216637526c8cde7049a094c08381050b420c5c1a18dfb0eca2e8643a924f16b12d7e2d0952e92c71d9c9d547359bae00341ce804b0092013401592e70e6a2d7c5d089631b620b7c700805f1b56364410b8daf0122380c43e8863274536be7248d9f029a3f3a6c8c00d073a01240158dbb1b5e36443c093e09b5738f46ce87811b55380e6db82172672231a700ce431b6a38046d08e370eca05349c14dfd90fe21f494b88630a6e1cc43c08b591c0d36c6006839d248e03cc07a8db09b67172cab44db18f9e379a5d0d2e7001a0e746d98de696bf2d7c39a800d073a379c97387671b6200341ce804d1c22384c2a9802b1c322e843c08d991b5705349f04b5f8e6a00341ce8de725ce1d9c4b18db116bd36963c4928496bf0adc015800d17422d7c6d08f171b492d7e02e814d011e21f40a0886321664fcc7294963801a0e74026895b8aca15647214735801a0e74973895b26d201743c7804b009201340158013001a00546f387672ada258c39a8dab02b2023c707887f10fa0c5c92d8141214a42cc2d080951b751cd6026956d00ba012c0158de716be21fc43e925b028242cc0ac8dfd0e6a21d47018e5b0b42383c18b80949bfb012c6f387651c0e36ce3b38db18f5e1f2408087ca92c755b402e8de71b6637fc722954702b24f149dc90e910fa392472581410f5e1d543fa8e4d0f0e258c7e98d9e92b70564973800d073a012c9db8dd52a9201340158db105be38e410c800110fe496c94b895b1c6a42f46fe495b801a0e7402680490096122424984010dc61b64320802b1bce553c6ff8cf912b638242d093c8aa9f379c6db90f121460c5c9a38e4a9c7339147018e391ec31d949c14db78eca3d82546ca8d152a06345544a8d8326063c5464db1a5ce00341ce93b71baa0124aa48db72a9e0b7c6d8554f801a0e7402580491b5601346d9876500564b9c6f3821d000221fc92d9297214a2d642d08317012a00341ce80490fd236eaaa4c00d26d1551e10c95471c894ede00693b725cd551e104820b2ab15506148804b005154fe0a6808e9b5f36bc0a68d90aa6716e46ef552f862e043270fc39d092a123c03b837d0106093c0b5813e9c3b38744248e1eaa5b1d6443a53eb8f12258a9d1cd972746381a9f0c5d307d94f4e411867ca72f1e0c85982bf06be366a773cee71c154d9e03e8672a613050c0b1433980a20ce296cc82308810dae3cb836b26e54ad63cb93729ba3491c6e5c15b02be0e72548c6df092a123c1c286e30cea372c6c98dc31b9237346e8865106be2a426b0cd611ca123261288253119138ce12882530e9a1d3c0144c6f8dbe0714371867d091e12541bd8d9b1c4e382c7178e3318de0d7c32b8cb0a54b1e4c3ee50d78a96023a809c63d2ab523163b183d911893e3e1ab821108264e1447382ba9e2718ac96c4ae7958e037c5734e5fa3e62d6272ec4950912093412981070216012c1a44e598aa614da70ac25104a60a4c03f80289c1f1d9401f87f38fe62d626dcc36f027d36b602e808e8b9f0d7c3c185cf2569362e35b86ad0a8136169c392889aff17346f04ad986ae2b626b9c00d0285359603b814298e7478c26e4b35966a31be2e785cd1ca5311646e8912973f173c6c64b358dca1b7c36c86e3253a172c6d0468f8d1e07346e5433984a2093419c4acb8ab2404a553c79526e52a462e98cb092e715744b94a618426194c9ca4149873a375c6be814902a636540368d62940f00fc3b28a071f1d263e2768ac88af3263c2bc85510ace393a4c7ce431c8e156c72245798af23942464c73f0e8200a22bcc54f1cb10e7637286d9073a15e41498a610b7e375c24a8251091209342498253131e055c17082dd05a60d1c59a85030052010c05280ad015210045658b9f0ac623246d98aa71522062c5634b9f9c8e381418e9548966b1fc47238e051ca2293e2d48039063a1d945ac854d140f493c43a499b8aae158c721498f873a15e46eb82e1173d23265278d848af3281c5d08a07248e281c464839d131e37842bc90f4931f281c6eb839d1336122424a834711921b9436c85bf131e282405990f494131b9436f86d90dc6361c18e93d2931f02944c74a079192122424a899b068e0e746eb9547091e0dec5048a072a62260c5128037063a28d486b88c3118e498494c8b351fae54b259ac1570ee2011c530898b016614ac2d095431b42011c9c393e0946b368c1ab8e16944b37e41ab8d96940f375c504848f092a0dec464848913360d1c1ce824d140e1d244fc89c3063a037c7008a2527c2143a503cdd71412055c247849506f623241ce825104a628d4503802894c309441298501008e00a2504c48f092a0dec464839d1bae361c6c08d7702a20d5c281825104a6281c9c38029251202cc4c84a078dca1b6402385bf014a2b6456d85d5015a2b5a464c39d1bae1254128848f04a62cd4464837b140e36046bb81510b9a0d5c5138adb014a00a2503c48f092a23241bd86e5166a12244cd8347073a375c36c8c4518e616fc50385a91412298418e8c6f014e5522530c1571bf2))) (q (ReplayFast.packedGroup 6 0x4e1c02b807300e201b4037867502262b542bc878b0f1a144c6378a9095ab094c1268105062e46f42d08de7166a263c5508ad4926b379c5788253049a04148de87c726fe2cd42498935160a4bdc05b8b3d0a06385417c846b101a37ac6f288351bc52cf68de8de704a6093408283170b422cd42498579131e1fc47028e4715431d945504b0595e246f46f38253049a04143e28317166a124c02b807300e201b42bc952b0a26263a49acde715e246f4129824d020a1f1c3d547358eca00fc39a4493926a124c039857d15e2361256cc0fb0f91124e0e88d6309262b646f38af1160a0e749bf899b1bc229542e68dd11b292956128825314aa295c0144b0589262b643f8848f00e21254036837b049e389c6cd85570b9a32946108099022a2c12249c4931bc92b66249825104a6152c49a858315e22b647158e51167a2d7c70b8293005237446d181510b9a02cc4cf4b5f967a04946e88da2967b01c40368e17024a368a578c00d00820e7256ccad901662bc259ac24d04a62cd2578cde7049a094c5788b358686041256ccad915e302841ce4ad98a9602cc3f8898e95ab390c70881251b3d2b160358da4954300fc5d0498f9bf6388c01f8d9092f301ac4bc473599f20f647a944938e6a124a4b1c78900d60504736473583a2161c6b144939bce1d9c9d38de70ece4bac6f3876703a21254247837d0e6a124c49a806d2a62258c4c780991333052424a8489158a0bb41a3498f82921224247831701320bd44c749638926003449a824d04a6258c18b80990209258e6f38493001a07443b3873500ae24d49bf806d0132144e4b18de7049a094c08283430a25258e37286df0db21b8c70c8e491ca63e5494e4513aa621254247837d0a26254c4ad85d3117e050485981511b31256e0a88d9e92a705446cb493583a2358a2e9c03f0eca2d62249c1d11bce1d9c39a839d26fe174c02084928ba7379c3b385d28e6b1254247837d1ad6389c7058db10a1e0e7402085d3a70e1eaa287ce2700d638bc127806d00de366c9cb8dc50ba60d7c4698bfd1256027429d81cd1679124e6b88d751ade35a42a68f1683a3379c0e892e709261e444b144939bce4b9c0e8854b2aca0744249953b126a375c28783591bce0744249850f092a123c1be854b1bae4b9c041895b26fe4d841ce814900ae144c0b2807512a6234c4418735005a00bc6bc4953a16624d62ac8e128e6b15646da95451b91144e127813f166a2b6a287c5591ca5124e0e8854b1bce4b9c3c7941083a307442898de083a3074439a92e71bce140c70a9381126a143c923814512a6377c2818e1504a60944014829109260934019808f10fe496c7e9873110ea168408683171b5d124e2498e1092a701746ea450f8a061cd470a850f00ba01646cc450f891e140c39a8e15092a0dec6eb825304a224d401482911c6607449738de727021e3c3ee850e892709341298df909262d7c707493583a24b9c6f393810a061cd470a8dd7092a0934247825300ae01f403c815906f624d4a98850f06860bac08685a1133200cc047887f10fa496c0a0851112a618449a349999b8e38447248e350f0624824a9c03310ea1cc43b082bf1c3524d63c793728a1f05643f4824d04a6381c72480311c1e023c18b887f021a496c85344939bf238440189537214907466eb87351bce4b9c3b38083092a123c1ce8149003a143c2498e1500f23f440e8837b02ca24d404a95312ade2b6c5cf8d768927375c289839d0292143c02b8de725ce1d9c0418d87005a023c43e8141092601dc70990b32776394a249c149092a123c6d081651542394c59a83811849074639a8dd7073a05242878057003a379c9738767010612542478e1500fa01e47e8837b02ca2b54047887f05d607446c08d7b1aee3e3c6c141d18926123c21b824f12a638446e18d9909f216a405d8999157a074457849539b12254c6e38ad91b25362671a8d9d15b316a456c4953891e124c22184131f1e10dc6cf85a915e1143e28792e71b124ddc2898dd725ce379cab289529b13143c1ce80570292144c6eb92e71bce15dc6c3802d011e21f40a08953154201dc03a8e131b92395c424936b1ca9254e3f48e528a271cd49738251049a144c016802f12a62b54ab38d7926c20bac6c48d831b1e07041ff8d8c9b1f4b9c4a98513005a00bc6bc8ad526c23624ab382eb1b0618f46c6c8391b1d254e28980311ba6379c39a85130066093412983432a660432289c5131b1a017c2988dd70e6a4b9c6d582d512a60564047887d10c64e8c59a805f011e21fc92d8de7049a094c1f68dfd0f020c5c08685a10b724294724495380be094c127807725ee45f40a18145011e21f44318dbb07da14d43c0864b12a536ee2e58de892a709441278dbb1cca254c6e682c3040d36ee3c882c3104d36ae02f8495091e093c1be8dbb027e0514047887d028236aa6ddcdb10a62056459a83ec8a2736346eb8de725ce1d9c3d7878b0f921f2c2d085b9062e0d0c6dd8de70b721e2c3d787dd06a637fc0ac82c50a2537fe6f385b902b2017c0478e0f10fa38440a092ee9b77017c6ff8159011e21fc43e925b028221d439883ed0b9a1f746cb835306f24bbc6fc4daf9c1e374a289c05f011e21fc94b85311bce2d6470787310a260fb26c6c39d1bce4b9c6c68aa100ea01dc3c587af00be0524047887d10c6) (q (ReplayFast.packedGroup 6 0x1082a0bc1c52585384e37f8e12a823217c82453f990be416a4b8c71909aa25c2900c719021e4d8c96191eb0faa205c0e2811124014f96411885aa7c3243427053d18bce355a9e4c7a510854f166ee8dd9110d2aee86d8abaa76f013408253af855e10029d3c2af080d4e8e26987db06fa1e6c70a539b822a47929cbd2c91aad4e3e16181e4a71706ac2005383893e2aea9c0c22f25854dbe25d8e18a6d307ac29f8678a6bf244c26c534d835e0f049795339852e39b298fc6e924054c561868496a60b078c9f24e598206396297bc90f09bd429638590a4a5e70774a2e52ef8d52180c99052e384a20f0490352d78d5e090294ec67f04813d4609b8f50a51b217c9b15285836253ea927c11509823812923c8dd115d48c68f580c11c5d481638c91f8a3b7202c20251bd833e06c401450f19016101a876d1e304e143a6248837ca1b7487c26f4e1d8dfa387285ed1e309bd429e25d845718e62c22852c4df2057478c13b4fe38f5e0d227e9c59b1c5d25c64b8807715353f4639c938e9f9f073c10f4f95892e0c343ee4f8f8922121c24a896a96572e040eb8b2a9ea304d40144c11a58648641014b5b96b6341c0e68c109e9f0f0c4004ee7914e2452736c3c10051399637e85191bd218fa72dd2c90982528272cc70104d9382e4108e0a9caf067c0144e5589a6208440e896a9ca701342c9496ba45e25ac24b4e51897612dc6084e4f8e3248149614e4d80964c02725c4af1c9309ac271804925d1391e90f84e09c8b40ac81988292061390e96b8ef702963cf271ec1551ded38e61e184969c6f1cf439c882687c712b41f14e3580f625c2719cc73259538be96191eb00ea04f2715d1e309b138a6026852e9c4f007c1014e2380da4f5a70fc59327a2162270ec5190b79386e06383149c33045c38682769c2f4d8c952810e87c70d241f184969c2b1c6426a885a9c2706d41364e118fb61d52705c81d0ea9343637f8d0c9c130a948f982c09c0f1ad4a694e058e1609da700c4bb04ed37fe0e582709bfb133424b4dfb838a52126c7c4af1b1d37e60eb870b04e937a637085bc9bcb12b40da810304d9378e15883009bab0c248ed43638faa0d8a6e8c5190c89373625784e29b970aa418041d980ce07626e4c0492519173e01d90e880c7018c2e74dc780ba3e3a366c24d2a2d1b1e36386cc9b8b0174aa94dc38aba5552490c05d12411f4e00787d2960b131c5824af18e062bc249ac763126935863b590ec9337266c6b04dbb80be39626dac4cf296136c604e94dc9b5f180ca7a4dab826253aa6d2c70b2a4d368e01795449b43128ca2045c78ae6171a467c03b21e100de01b88ce9b3f00fc7a74d9d807a3d42213c179084d2db6026934c90db1a745b6424980c64d7a0b8c24902e1092e124886c817f092c05f4d77873e35da6bac4a51ae9366e01f90a49b3301ac9774d97874e538a33dc5690cf5364e037938a9b2312c49fc4d8f8dfe50aa6c6c05121b53626281931e9b0f131c99d4d119a2220a4418882f22d5252612689489b0b12ac13445b58ee616d252ac77514a9360e2818e149b0316149cd4d7f80fe48c26bdc053260935e626395009aef134c3ed82c7248535d637a95249ae31bd49e195249adf1bd426e921f2a4935ae37784a30d421c7c92c95149ad34a6c9bf83469a1b138c13580c1034133e6164806d05f5329616192f898df1c4498a4c25893a0e5426c4c218de653ca55dc6f515752ff62589466974303dca544b9f81f2536a5afc85f021d2cf638186ef0e3d070e0e18274966b12bc1344b098e16073413a4b05875e13ca578c681241d2b762658fe28da3165c37886d083cb0794266843695af0144316946c95ab1c041354abb81b209722dac04b06860ad2212c5af0b6a1b9a211c42508ee108a167c2cf25852ade02e94169523496c94b8f1894ab01446864a358b0a4eba512c03f0eca1452511c06f02e608941014a098d461a843488d3a933309441299540931f1dbc9b7495b9afa051c6ca4953874e4a0249ac3d905491b7e92d952c8d1f0034944457980ea050a249c3a7028507460e884931ac5143e23682f68927143c249851380da372a249c50f0926379c28980990a962bc41ce938726fe4a246ef8de30a9e3782289c50f15e2094412980990166365428980290a0635fc52a45139bae365424782932a32288c1ab8dd48a1f2bc46f3825104a6144c1ce91bd0b72143c14980290a060b8459e450f8a260e74127917d0a260e745788de7166a143c2a591bd0b72263c129824d020a0c5c2d0849504a2123c1bd85790d1e28944c8899300511a3e287854b1bce2bc4289839d166a46f42d085b904a609340828317131e2b54550857f0fe2391a2bcc95b1542254a289c0a10a1f124c36f86e30a260e740a4807300de19d428785791c56389c6e28e290d1e194c58445798926144c1ce8149091e01c424a806d06f615e428780730dbe1b8c0378675049e28d43478935013a2aea49acdc306ae364a347c5570ada393a2bcc0730dbe1b8c0378675049e2b5c56e8ab7013a1a3c549450f8a260e7403986df0dc6124c03786751bce559428782ed0af1143e2478071092a01b41bd80731c4e382c6d8850e8af30e74039806d091e01c424a837b029254c44cc8ad715ba2b6c2998a088a272bc42498de7049a1b7c3718253020a2cd49bf8317126a) (ReplayFast.packedGroup 6 0x59d60a5814f1ccd3b7e76f81551cdd56aead58f3ca9ef1c1ca7b8274ace7036c06b8b8cace312ec8154b7b8d121a4c5bd491f877e247ab37c7030e3d59b611d83f3048159ae33592c2acd3055c0ac8e669c7b38f474453e1a3c24f82b33c07500ee54c2b32c1151441598e24e8a14acc312bc1268e6da45e39b424b565f80e605a21adc35b06ae40ba583c6930d3a2c1ab2ec7450e72202aa8bc291052e545a56ac0f915a9545e3a987412a2d596e6398276acb31304a9a5657889a2fb2b2ac78312c9594e25c957917ed5946376964f8dd6352aa7cc707097653e2abac4050fea476eaba91da9c4f005c713564d8ea21d1c413564b8dfe3642b24c019001a070290fcd75243e55e2408c7510e7e2042a74c0af29d1581e4029606ac8f1a440e695771611586e401961aac8b07a4165843cac87203cafb915096b7529424b4b2b96562d6aa15c4bf2855528e26494a2ac834c6c8f255f7abee33b26d7c6ff1b5d380e0198e02ac7f0244b1ec62b16b158ee37f826aaad7118423383ca987701d40ff4139827255aa595cc3b1655519e1559466ac7303f40d28264ac6f11bc82d5635886211bab13c4332c4d570625b95c0ac6708ac9615631801e003409d4139803e006409c562f852e009400d81ff088158b6010813aac570be417b80b50f5558a638a94caac4f05e4b11562588d60abc05482f6ac471ff41e55465897e519212fc4a30de6097a5cac245048e2e52b0fc701034a587aae8c1df2ba1528e23394a29cb312c472c441d83961072b10c1c525f10c1e24d83de81a30c1c068832aac3f03fc133561d867a0eca7e9c6dd1fa550ae45b88f72855221e18284a1110d50ae1db84472855586e0c083deac33003c00f81be87a3236444383d10651585e16d843cac2b353c3e18c8aac2731cc70c5611876e12dcade951d083d04061558100aa33008400d9518ac1f1ad48e7560d88a61382b05c1931f11570622295c0aabf0d1c3d7955eac0f128cb035609a082410c3ef903eac0f56c4adf56058d86096ab01c021003604e2b00c8190d0a20faaffc01f003204f2afec447084157ee39d880cabf31bf437385b10c8d57de4028d5ca82712f4a094fcf8d223f3a925d24b1b41576e4119342820304041a34ccdabee576c66655f788a6112467955f5878e10e2af9c39f0586132c921460d8c1a2002af8cef902ae40daa8fc3b7088a547aaf7c3c9092d57b600f8011020d57ae00f8106a903130ca404abb893e2aeaadbc3b7088a56daaf4c8ab2b7d579e148829305f156c60c995b0abcb0104083443b878a10eaa55c55d0f1225fa44bd4ab112d369608b8da4abc7062c12b53e5899e4f92af0c4c308c213baaefc193100a0f7aaeec685289d576e2268cc0abb3114c26c55d785862b741bf837389220dcaaead5d515b943a613981c529ae329442490e8883b12fc47991e1083a09c415b811106f557562488ca49caf395c45655d388a61372ae8c3c51949573e1b783b2ab9b12dc61255cb892e43361ba90ccab93043c9b191d52549571e33f8220a4eb1dbc93a55c58eda0d2aae1d5970dc24b3aae0c9472a3a1362adfc4a30de6064c12d55bd896e13726fcc4bf1bf156ee455825aab7322b447683daa8cb075c385842128ca09d2adbc4d9242e0f72adac769101956ce26283a109dd56c692583deab5f00840098106ab5b1b742df55ab829e3a22a69c49d065138463ec8e10a7174e2ca698108ab531274195538f88d64e3aad3c00d0375569602182f6ab471814373538b802e00340845273855e4e2a5becafb09a22df42794d378a4606dc9394d338bce17e46994b7d86de043a5b7c54b1b351a5e34b86a30d3634da34bcb7d0d2e2dbaad0c7cf2129567e29e8590ab3b1db43b484069877073c0e58c3aab371d2c3a18826ab331a9c30195978a3249caacac76f0f95564e47d8976ab23532c42a87150f36209a1b9c84906e5563e38a885aaa3304eca8c558d80da45f21b9c3730871562e30186a70dfa146431f55898e861f2aac3c1f503de00a29c7c3bf271d561625f8e18ab0701240258406ab0320a481f52a38dfa4a8aabfc7191c5d433606390cc9ab31a6c6ac557d9c4602da942c701095e4a12a0dc819283555ee30586e6a75f12bc0d893aeaaf3127426f4363856e0d8aabbc8b71caf229410f49499b1e12bc12687011e6625243e98e571b9955d62008777080955ce2668438aae312bc0d88407009609926fec3bf1bf955be1828e5aaa671c2c3439532aadb010c0dd5247a48e0caa9d3c1ab274d55ae03a81fcaad31e449405441877e5102ab3c5a71b35559626391eaaac71bf42de4e5b8fae396a433c867012155860aa8e70aab71c6490a55598f1655aaaaac39b09c1554e90f84dcaaa320642ff81c38e16070aaa7c309073e0d22451c8a30445551e3799546aa931bcc24f9547831a096aaa2c06d00e20deaa41c1e9290550dea1b84eeaa830634a73553b802a009c0dd5537898e13c2a99c5ff038554c61df84369c4701bc711552f8e3254ae961807523d5549e8118f3d06be410aa92c3592131545e4058402aa2b12441a354fb808202da6f2c6ff1bc953d630786e6a9d70fa424b54e391e622a2a6ec06f0405534e0088202a9630eac8ef54a1898e477a8a0d141227a1f7c89f548588ae40daa33c0fd068d483e343920ea88307e421d542b8396))))) (q (q (q (ReplayFast.packedGroup 6 0x556a4f6c7050e0e27b290ac24d0e024852bc5c4cf0e324b0c9b1843109e913c622d84f0af13062c10f57878992125a514c2771c32045451452118de62014908461fab7e22c430f55cb8796572abc2c74d0e7e1414280870101f217146c887caaf0703e470957818c2a3e029cec3b1273952861d894a0aeff1c0407c826caefb134c9214f0d88b63c32bbdc6ff0c8d19f638a867caef31f7470a57778e8e1d44bbac8272a031354a8057738e321b9aa62c70129895dc62a98e92a8cb0edc224881928c95dbe0588242aedb0efc22d84c3086d2996532818d13650056280801520d529f653e818d137500560138015037629f430d8f8c932741fc82783d5202926264c4899f2592264a2dec74d0e7e141428085bd0b7e0cf43e55769838a4742af8c13d15f5008ebb487470e7e140c00a850100461c446f0872d0e4e217437c87ab0b1602cc17982f5016a041c4d395f1149a115c4dd4de1849a3782926c3a124995d36ba68a5caed72174a575769ae9a140c280858914b93cd608b8f34aecf18647e15143a28644ca86fc4c721bd0a9e26282a6abaf133caeb56afad5e15742b9856923055d9638a86e6aec7153c2ad8eb6947f29f44028a3eaec3159c760575fa0be41b42a98e90aebb07347b8575b8df25d6654585e314ed5d5e26891eaaeab178c4e7574f8bb2273aa86c6f92a19378637d973c9bbf140c6ef974f0a9a3782ba7d74f0a0a141cba687212ea71c8c373574d8a065d34b984ddf8a061404835905d1bbe1554ba3905eaea3140c280975120ba155c83057518a9a158c837574f8a061404835854d20f15d362a587470e7e1eaaba5c67f0e3d5aae22f96aaae930eb4154834aae8f1c8c3909214ae8b22b4146861cae87129c27957418b56418ab9fc5e30bde298ab9ec71124295cee37095629ca70104729563f8ebe58fa8a1d1430cae3faa15ec41506b20af2b9cc059029e15c4047573780b65cda9fdc14110c64fec16047f380be00c43f957378062084404857358e261ca2b99c4ab1a19281e2d48a06ae635cc483d855720d9186630c8fc10caa41da30cc6530ca23f2a30ac6191efa18547c446198c32185c8334d2b8bde178c69557198ebe5c62b98c56d0aaa41bab97c6f70e4d24863c4855902b22482b96c03f0a295cae03285cd28315ca62ff8f5b29cd288e206864b14455c9e02f802f042e0242865c05b0422432ab92c03313015c8e1ff85b4ae4316d40b5571f8eb215ac9ba4cbf997e33bc2248cc4a5d30574974501382e608a4101405380a6404ab8ec02d02aa023a865c56b21955c6e3348e80ae330c7c5ac57178eea47a2b8ac7c3161d5c4e2558264ae231e2c3cb82faa8671bf4a198646ae1f486ca2a920aae1b063472b9546ae1712e41c884df08ea0d92ab7c1212add5c2622695bcae0f1c4c26392c2ae0b072c96584472aed5c0e019875d0a2958fe18f963e9f2b12b49038f948007000c045570181f21702b7fc5990b855bf603680b6adf700c40474b538f122d4ab7cc3251d295bdea0687dca1b7436c8e956f58df21ca2b1dc4ab2c755bce37086d70c7d5bc625396c309dd569e00c95a6a86f12a4a1b56ef839612fca7b51e98dee1a948f456eda6da09d2b75cda126da2c22b74c3972af15b9e268871915f64b0c0ee8f50adcb111426d56e3928625d2b70c78f0a81574e24d95d2adab1c0c344871e9cb7048472d4e078dfe381a6e1c0311b851f4e12687d2aba3127cb6a53a788ca5742979c46b274d2c160ce92f2926b00ec49a460d89522c121e4c3c90c19125624a81d10f7a12241a643cf80760f3a2fbc0750bed42ee01f90ba86a301d41a84d71894a35c2b6fc51f27fa00a2b68c49f2da157be12895ee8a8f19a42a356ddadb20432b6dceb50ac63b2ab6cc01f0375276e37789daadaf129412e56d5894a31b2b69c017001a0432b68d55304b93d5e0cd8f56ad9f1dd42975659822a5962b66c4bb16115b2e03d92f4ad930f0c40388008a8f01f42a3568f802e003408255ab8e0e22a48f0815104ed38a62dc8e289cdf56acb4781591cdd1eee18987baad635abc75a96b11d955b1e37086d70c855b16252825aad87122c2418402ad83069c12156bf803e004408456b385225aca774c4a71dd15af60638496ad771bbc5594e13895e384a9fec60727f937f61278dfc9adf12946b756b9a37a138ab5bc0cf2d6b127c12e56afad5e462c2a99196ad670a541a456b18aa23afab57c55f0ad64602b56c7bd03a14cd63ba93349eaf182c7ab56ab83da54c29a2d29b0a4e4afc3ba84068fa31dbc9a287d0ad531dac29656a78dd6348ab52d1e32af12f6637786ed0dd62f62b51c6890d2630dab34c6ed0dd6299271ed6691c795a862579339080a100c14891bcac1f0714a7b479b88d606bcb0742cf8f364b7c167568185225a02b4fc0d9170d5a761578054ad375a6c4c8838913155a6e1ca838f13f15a6607a8028ad2f0efcb4ac4cf086d4ff61e093fc9eaf0f047ab5693840205fab48c4bb09bd5a3e0a895aa8c5f1bbc3768bda8c4f18bc313568d9c2a13549d992c2ad1716ec6e256898dde5a1e3758be2ad0b02cc0b45683893e1a245f2568185260bdab3fd00f064a414ab3ec7710a4d38a63b88e28acf7122c2418408abeb133c40e95f4acf306ac02a5677893e12745d356759e7e052c77c4edfacea3b7a5bdc6a116f5) (q (ReplayFast.packedGroup 6 0x12400a5513a3d653ce241826aa9830e5472394f2a9570c249218483069151e602c953e8b771d944fa85bb2e5951d603c8542a7cf1ebc3ca8754a7a73d240a78e9aa6bf1bac38f521989aa48629aec51d01fe16fa99cc70f27cd4cb637c872a8eff077c0f4873e857b1dfc15e5305923e209a97bc7b1018a167a8f6c559267d005600a91eca4f30054b995277802a5b9a90ac0152dbd46f600a96b8a2db0054b504f91802a4ce2736c0151cd93e3e00a96609ea300548de4f4d802a561a782c0152609384600a8e10929300544a44ee1802a3d424b5c01512d5395600a8f8e9c1700547054e07802a3952686c0151a19249600a892497fb00545fe4ddf802a544a695c01524ed068600a81a095170054a3a4351802a0d42542c01522d91d5600a8754805300540144a638aca559a526c77d00ba00c452682c114c6113c0484a638eb63d3443f4a4d80ba1d6c01888cd11a64a5c44182a508aa0242523c33d25d1290e94487430b3d28fe02e90f9138928be25c88e326bd28a68379075106e413244fc14f113d287e50f8e8f0a9e3a3250fc5690aba417250dc63504523b82501c0411f2127ee023852893eb00c402d809093db05cc1128043152127a6a01867493cb337c3e18c5893b70874a5549d38ece1f2a01bc0370b765c724e2c05d2df52706443890e937f49f422e930c934f15643f9499f808601bc11280b69337530466c499982ee486424184e28cc7093c37d93ef0cc64b0a4cac4bb093e1bbc12e88ab2b564bda4c4c4512f1918fe30186a50c7d09660c68258902300541a68349018249e21cec30915ba132c24b8ca503a201d43de839d06911d46264958e8e8f124424384008e7f005407496988a0f0054078935c873b00544cc839c8a0b00ccaa6808e8a03004499640278bea34aa011c0152bea384200ac99b13ea008c545899f00462a2c38389a70976298c28080150dde127ca7c8a85258e5c2426e8111038a0e1c22180270a0a141cb7495d51405141e4d396e913f514162829479145d009e4d380231516298c00ec6ef09761c1c24f8391258d005600a850114c6008c54589a72f3e270400e89db29f1007600a899b0a0a0444a3c89bf1389005600a8751003a1b4c9018023102227b442f8a3f213d007600e802313da141442f80268a03008c545870714c600542808507122a24e438f86ef149a5d547038b9f13d1007639f89a7089a007239fca6300462a2c38a80152f2a1aa44e989e50e0e1c7c4af89170a0a269ca7c811127a6290c2f281212f3e265450f94791405007638a80152f2a1aa44e989e5150a071400e881714c6008c54587070e3e257c48b895511e6269c25d864b09ba1384239849b0e7e107c523473f870e298c0118a8b0e2a0054bca86a913a62794383871f12aa478428289a729f2044425d87470e7e1abc3d5899b056e0d5c1bf8a1b14522624057846b05fd279600a97950d5e008c545899b0bea2792542ca6300462a2c53b89a693a7008c5459669242a274a53bc4bb29ed298e00a867f2f265d3252ec65720d929360118a8b2cd25e144e940238046377c52e49bb893e5c224cdca630029008e00a86b700451d466c780150e7e1d44406899a802b00542f38a76934f27b45264015802a269a449c81715e119f644989568a071c444294015802a29743a380150e7e1eacba8401581660054782953a803b140c283867c802b008c35586b10e7e1d44405801d0e221cac37d8014804f216442984cf2c9900760119747004e007412781ff137627d45428dbeaa77152c0a285050a06140484d906b20f23a740198db2aa1b1c54a284f0d8e2a19ca782c9ed10bd0d6e088835a94cf130c5334de188b64ab21afd03321320d7c7a449cf895248d24dfc9bf0242273a1adc35b2a4d29f607b834694db1294aa34a6788b63f7a532cf0520360c948474a638a0a385438c977694af1a24a7e49ed93da5d62528c4ab0f65001e262800694230ec40b549ed8a0a4b024a0c0fb0b7d240e4a0920e802b005484f46c78bfe0634363890293d327a453185e914ad27a62eb85dd14a1273671596cc9367129c786499b8a02141c0d4977a8b7b04ccbab45058b7a2a2c282973e8e9b16a42d38f028a0b5e542de874d13362a2c33f85050a0226ccbad85bf019e03ec4f686ef0e3e255c455825d094a178c50849b38b7a5e444cdc99f15151d362de8a8b133e16f4545874d2f0a5d523a6c5bd2e7e2a2a2decde10b7a1d34ba789cc8b7b16f4a86474d8e9a5e54536899b0d621aac6f0953b0a0216f44d98a7d1efa169c7c249b3804e00740ff89e914ca26ccbae8a6693375e545368de10a061404aad85eb13362994a9d8f7d0a9a3dfaaadca510bb2295a536c7470e7e1adc3d5975114b9266e3a3873f0a06140437b87ab13365cf23a6c74d0e8e556cb7b86f9134e17cc53645bd8e9a1cfc3de87c90df216f40e8973caf3f12ecb74579d876211b4bcb579b856a0bf2bc8c74d0e8e5e42bccc3ab1b955e4e28185012f250a9e1d082a6af2f12ac276579580462a2c28185012e9a162c059899eaf2702d42c5520d8976127c90657918fba5e3e0998afaaf1b5b348f18a0a950b0734542499f8bc617ec4cf49d38dde1bac4e948a3aa8e063445152c5a58a13729e9c7150a06141c9e94a478a06141c5428a470e2a4f4e0f693d2aeef47e4bbb555b849e) (ReplayFast.packedGroup 6 0x84082916d14760a4414982f70026008408287df071611623efc24d0e921d043a982970522132c1d28a4908a6403c4b583d90dbf09847bd4429899e10a231bc0130042041478e810888b30a4c14883b305ed10a62148087028e05143a0829300261d4c14b82910042103421c84370dbe04147798ef51df2202c30884590c6e18cc7728efb10d61d946db88bf118e050494c93650a2a3bf42a593b288b3051c0a28013004210a436f81051afa0a543a98741081a021c14b8293087210dc24b880b1df23bd41488ef31dfe1f7c77283d3043626dc0f691cf048610fc77e9365119a234441d929711fa3c04467845905e60e5477b47df8c220ff431e930d1df6089401f87651cce15a4b4593748dbf0a4c043829708721d040098295003600847c792fe885300840098087003605140a38f07020a45b41c5905708521b7c26596031e8e1f7c229966513c51f7e4ef811514311b7e0108013003645b4148901d20ae37ac14a8297092e09847c483d3147510a60108013003645b41c58291203a415c6f58293052a0a5c26681e5092e09847c483d31466115c4d64087828e05143a08753081a11742308465010e10a440686df2a1613344ad82f105de422474c87df029e3d1a3efc74f0e82376c1b787cb212e1f7c848495b852240740a280130042041414a824d052e125c1308f89007641141499031052240743a787490e82006c936907526ca233494b97192f251b7e3a0875308ba203421481450042118400d86df099604ec14a82931e8e0dec177814f1d311b7e1499031028a580c7a386df0766411236fd69b06ae2882214c45d08ca05140098021081a051c2308087020a042450a8a3b08ca26dc401824d08c20a442068805149229e41ca842912b60bc4267922f04c21b7c9888f75202e082c4148fb90862407a36fc5a105260a6c1ec8e751eee3e0c02e80890efa29641608519119a1b7c7be495b849a0a4480683d91ef20984267922e8853093414a829105de0bd4806903f07b220a47bc904704c210a2043ca150e821d4c4068f07136e270c519895b072a021c77b82ef1ccd270e1498ef505223bcc009802507b23b940df8a49072a3bdc17882ef1e02399c3be883500ba02241608eff119a18d45488efa92b70a4c77a82911de628cc1ca8ef705e20bbc7808e670eb61df402e8e0890e74a2c1c2438b849a5e420a3ce4f13aa035c4e480cf028a133c4ad922f028e270c2558a211bb62bec4ee84bb184a24348f08e19144d051e4e48e4f13aa035c06d81450716376c57d814708c221cc4e5c115137b04644f54873828a272a0a3cafb099e033c149801b004a0a5c21c84371e7e208c0a3811503fe3a2c4de887313cd376e00d80210279256e0a2824f2c0605246ed895b05de358a727c4cb13aa1d0414982950522393c190924506f93a1e98989c69c9f27544e4874f0e820a4472781470f9659fc1778e869c9f05144e489d52c5a132c00d8291004259fcb38813b06de393ab38cf39064a3d0a507d67109c127562f38a0e9393272450a49ab9356115c50249c993922754b168295052e0a44bca96f9092d0c861909019063a4102190c32506424032bcacdd3064a379ab7cc0d713ae12bc25589b714761144524562d8e9e1d043e54e87adf23a1a4eac0cf028a130c26684cb2c060ecc72149cb87663cf24e4c44305265e544e5969701ae0a4c14b81e5137a051414881c503da275438589c9080206bc11289d12d025e840a38273116e495cb168439102e5242bd0cd63245e58b626184cb0765272606b84a7139212ec1ca96a504e9272ebca80d70522271cb1680b513965e8411281ed045a2754346901507a63e02bd0c44305260a5cb4a562daf2a035c4e397a50526110c14b81e50e9e5e84192962d1d32565474a562d828a051c3a787412c5a1f2c7a1562d803658b2bd0c14500360a4401097a0af4b0a441ea81551d0d5e5606794a929b65e54bd1ca3b100a29e2bd0ce87028e04ec79c487385260a5c380887304d608942418436af2b033ca5487410ea6536c409874f0522407419297938f964242bc8c4c3095648baafec3b72bf95e167708afaaef71e3c9df54b98bea52e28bcc2c3255945a6bbd9169105645e2bbdc82d106646eab8ad71515a52a762fd85e315390e061c0892506f55ddebb18eb2aebb005c0068106a3ff075c2248819097e47faaa8c6852aa131ce6398274ae67005c0069732aeb71bd406c96d0aeb34164827882f20a15d5e389932caeab12e41c4921eaea3134499d574f839a1a2ca7b574d89a204cc13f574789a2559ab9fc1c504e15cf61c48966ae671c4c782812f05015cb63b4925cadf713141d291deadcf1a2c38f56df825600526c3c4ab0df63a7c6c384e2ad7347aca958d0cad431c0c9af5699803e00648b65669903e206c3aa56618d162cf2a6ed4dd00223e626c3d7072a76361aa73c1a908dd4426a7391091611593634d84572e1956ae388885d0992215aac3c2231dce1372abbd1e123a1214e38a8852aacf1c4c99d80152585556e25d9553aaee09d2aa6c49f08ae54feaa99546a95f1beca57461f8de6064c30f5533839a54ca884c28d116d397e2b280369b5b00c402e8e5f05810cc61988341092d0cee3c4955d067636b220bc417082644227f0cff1082a3f8204fc0ab013e00a2a9cc0330aca0174a9c553b8182))) (q (ReplayFast.packedGroup 6 0x20540e049a98d5a1d043a9880d12d10cae4eb8a1d095a247c3568a150656264e37c92fa923f2a044eb891f132626a451b8a790d0a290251bc7110d6651ea4d4c993123e28ec3a08753101a2a044eb8013004a26dc0dc89a9031628dc52086b11ba1290651d97a314f217fc30f4a378e921d0452c87ab0f4a3e0a4c9c91f1476275c53486f51326368451b89b69327275c540891f147629044f889930906114c38888a9115a23cc4528c25136e26a40c59417043d309651d8453288a29149ab84b7076e37ea520ca690dea114c24f84bb2dd626dc51b88ab121e282a51bd5bf14f228ce37b8a1f8d664bea4c9ca6908a6256c4f884bb28ca2914267922f132635bc50a4993893e264c455890f09b20e1cb5696b2923f2a044eb8a37095a256c4f884bb0e16247c4c988a923c25b346fc8275136e29140e28a1e932729a437a849f0e9e1d0414a829104ba033c4c9491f946e12b414a8291123e03ec1d68346923f28dc256895b13e212ec54089d7093e0a5400d802513460e6c51989b703fe5b340e691e11b7e243448f84d908962912519c95b13e22a0438584bb143a110c22f8a3318e528de4eb8a15065629044db845713ae28541cb84e1121e22acaa48a790e22205451b48dd9346179c53948af88ba45e2195c397093e29a46ba80df243e22bc23c88dd13860caa520c71128f628e635b8a3794b2177c5394a3383ae2912518c7132585287614b82911439289e37c92dc87fb004c01285192b2e5bcc1fe81b894431d3c3a4940d2ef1287e14982970522117ca988483143b10040d7951694331aac3964a0581661eaa4ffc2910e921d04149962a93f312dc25c89d506ae28724f5c691103220fa4adc24f12b5279e0eb955093c7127ca9f41f9899a0a4c14b81f925b12786382871e93bf1a4c9af49dd8e0e1bbc26e96d1121a033c8f08277022205924eac4bb096e27821c5c6910715274634d970c86af0a4c14a84d106ad0fae18283ea9397035c12b49c98d2a4d7a4e3c58b05ea16224dec7490e820a4c009801b052202dc4dac7ab05f526a64db86911501256e26a922e873b0e744d489b4873b0e744ad8a38932f1374a2b88409317265c1cd83971315265e4cb8399140904ee09d8a31148211444d749b1936227e41cb8a2093630e341c88a04882f26c420b8fe11fcd105e20d8417220926c689184171fe10c8626483208a1f270c50a43218642143c4de8a151392129c25589cb138e26c44db49cb88da26f24e4ca1506420a5414b84970522374c18f8dd6938f004c0128231037126f650a89bd09d926c61488a3b1362275a4e1c7c314d126f62878321095626f24d8c18b136126f6af387bd0e921d0400980210f8629a43d580b30b0a04142e0450f8642143c1488a1520920c7c81049b19ef20c7c7ba450f86420a5414b850f092e0a446e98dd7063e2852287c4e92d010d5e099837a86430744917850f0956129c4d8874f0526004c14a875305220084af383212b6a274c082815b2082414c80c902d21220dec7a183d506ae28624d8c4ab094e004c01284e922ce28ec3a08753101a0a44989450f8956129c3a08293002600943a9829105ee143c2749167101a26c41488e86936326dc51d874f0e82062c3e58f848a1f0a4c148850e86431d3c4e9875305223c0c8299019064256d44ff83d5212126b614a829709525accb568496935326b40c989a893571d3c3a08295052256bc4c9c7c9069d25ae80c83d92121256e0c589d090d70a4c00d8025052e07fcab982028fbf287cbaf46df8e26006c01094312586134409e469989620422336c6f9289518de3a7874123b212c43e496b288b30a4c14b93f6888f02bcb40442989a654621cec18d031e271a1c5c70b039a556a0f2c1e50ab215947d341e59cf2153473b41478d32228a09dc13b088e11144d8413b935a112c5194113873e0e72043c1450e9e1d04149801300360a5c1488021028e021c21488030716133c21b8113080645b420384a7020a08947798ef90f963c0c4d5831f1dee0bcc41b8f008227044c2f38a3682270e2c2148803010e051c0a28013004a0a4401083cd027602d40f2810502121c040898459132619b42418637037e1464a1c466d849a0a4c14b8439086e48bc336866f0e020934401826126fa544430a8a7888b30a4c0098025052e1a9c0df8637090610e433584368227051400980210522051c043842903ca04141c5813b016a006c012845903fe133443585872bce1f7c126801b0522008409e811307aa0f6436f922e90d7051400980210522051c043842903ca0414012801b071604ec05a845903fe200c4c993ef27a21a844db4459828a021c214829105260a5c21b92f9099a21aa0f2cef307aa3be209dc38b010e0514149801300360a5c01080b703ca04ec0438297052610a41c581450026006c05b81e512b63e6422c84cb10060a541bd82f312d1116614881452c06116447ec9cb11fa27724adc08705260a5c1c581450026006c05b81e508520a4497c886bac061164435811511fb045c513486b8522021c214814505260a5c97c960308b226f44ee44599e7e0f5479c438b810e0a4c14b969505220a4c04382fd0852051c00d840d07163bcc77a8ef91cce1d8c1ea8031054a22fc463814111064d949bc8efd1e124acc9d98eff0a9637121c5c145010e10a440180130036) (q (ReplayFast.packedGroup 6 0xc5c04a9092824b0924834800920ee1fb409287e721260d4c5539098849309241504871a6fe424a124c00926ee41da092c05d0ad62adc0a08f928013049400485591d35002609280090a9a41a2004c1250a960a843c4806b008e36043b5852d0b4218447cc81450aaa420499e9361213a3e2c01d8935117e230c0a0926104920b047a4815b1e120c740718009118a0bd44384f9985421dac092854b008e14b4308855521023e6417a933d26c23f2c82c909d1f1600ec0b7820d11893c5e9759098824b3c5c0928e9aa1e3260c84c4f1780620a843c4806b1e2e056484c89c50f1621fc43e929702825c6415f909306a64dca85dc07526b13e4e018875b10fa22fc047839916b1288e9a3909c824b0494150c7f1211504960928f4914463c240208f9302b622fc48d90bb20d216149bf909305ea1d7cb8c831f20b200ec1508f8b07aa42e484e4a239e2e426450390690b0a1fc4845878b140e4c7483449ed8f1201ac4f688cd124e0b045118b5291cf05644e288e71ced436e3349080a16720ec840507585de20ec82c502b806e380c784901daa763e2a80dc00d0a853f86140827f0da653ca7e7c6351c513ee6008800d04053e9e1d694689e8f12a4a144f4584a22a2c24a4f43893e4b1a79dc4d310ad3ce622983ee9cf31c5473c4f1d893e243448791e111564744107825a9ba3126c6e84d95893636521b9c4cf06e53bf638c92189deb1c049ae49e7897e279a4c4c49b1311096637982589de7064c9084ee58aba5d8a743c38d2add334602e8cd09cf307b4aed4e7780ba42ca733c6a52671395625495b29c9f0044b4c4de18986378231fc6f70c7d38262ab972a8ed31da497f4dfb891a39526f5c5b325ed376e25e920087a312841e84c11aa5630426e9c05d21f1374622296109b2b12dcadb4d7d89a65642612ce27271529f625791bc94f30a4cb174a1d893657024fcc49b2a3d275e227941a935b113c7e749ab8e325a32337c46b24e5144e38a966910ad116642f92cc882b4d5cb6f8afa87df4b1438f4221815e05aa089ca15022612a41c381b9ad661ef40e8813b852a0a5cbc34113822629241c88a2a8227044c50a89ad1491044e50a841513560a541488387088e275c1c38291052a111c24f81130276282c486890f122a47844558939136e0cac377870723a2474c107871e82770d5c4f84113870e110c1488295088e0d5c26b87410526004c00d8025052e579cb408113027606e456e845925f208840ad851325fe07fc33586450c060d2c33784251b01044e2218297095a044c1f74415942a0e1c4d5841505220a5422389d6882b0e1c4d58357082a291422689f9093e0a4414a8447015e0cac4ee89f093570e6c4d144e788d62872223c4b114f91056232844686db075c7e6435b86da426c148836d20360a4c2418295082a131c26284e706420d1c53c83170c6e5accb0189ab0b723d142d0906506b62a842fc8990882b0db4149902f0906006c01284d5099e212c84c8c25148a105420d90551f9207f411384e30df6217a612c85f15b307e4524436d909e0db253cc74f0e820a54148834715b25aca1b6c36d14f24234148902109061d3c3a48741052a309418b83472d661f242dc85a120d64eac5504c25a0920c8426989b094f3120c3a7874106da412453c87cb0fda425253cc29120421d3c3a08295062e0d1cb5987c90b721684835856315410db63a7874906da1f72534c6b725b9296638989b50e4d0d661ad95271e8a0d6479d4a418eca54e24dac7490e820a4c14880af0d6e26d2502c7490e82579c502968093ff11141db830693c7127c25d870709be052c81543fd828a580c14a82970e0e04549cd8d951e7a3d2c24c83fd092d26b626283a11359275624f90da935f12749cd46df844e1b7a4d4c5c10b3d247e307940090271e944cb43fd89ce217a1cec74f0e8247643e4432b83f22a1a110ca3b004a004c0e089d72f461d043a988132c1629e20fcc013004a247c19581f90d4a06ec110839d0d4a5e8c3a0875310163e22110c32b123e07e43528221088626a44eb43ef88ae11344d742218e82004c0128753052206ec87841f987de0cac48f89d7052e0a444db81f908ae0ff411084010302127c149829709ba243448791e11156096c3618a7312b627c496592c918e62914b108a2a8443275c48f832b07de26dc22b83fd05260a5c24184ad142a0884522882308710ff64db8741002600943a9880d037228ec8f4818b2f463e92110c489065626dc22b891f03f20fbc38789d7093e1d2400d95bd1ade278c4888a6914f2229437c86030dce0ff49448a5928a219cc35181c5102e265c110855f22bd26a64db81f913c629e21f7c3ef08860cac48f89d70e82004c0128753136e07e44f189a914f220340dc91e883f312ec25b89f103f229124d4c45d0e1e110c4db89e314f2180c33b86f7052a006c01281fd049e256c26a86e707ca0fc4b6343ef88860cac48f89d7093e004c01289b7135206040dc83ef1046256c52289d513e2072c4dd8c73121e1b0cadd49a9888626dc4d48a790e821d4c8f4880d07e226dc24f882312b629144ea89f1039631cc3868a729353278c25b882314890cae48f89d7065611ac22189a914f2127c51d95bf2c0e22ac23b922293531ab4993432b8656247c356874113fe1c3c3a48013004a26a43d582f30486) (ReplayFast.packedGroup 6 0x1fe43fb842510a20cc2046c0031f9e02322e7c08306aa1e7c33f859086d71f9484c87eb06d6424a1e7c3cf0b8f1f9484c43cf86aa15d48408003079e18f42e743cf86aa15d484085cf0f3a000c0288def0eea29543f59093124a4a7c2d792db0e2a49b2124c63504910d5600190b9213a092400180510c6a51b44734249906a420201dc77d0062269a001c03b20b2000c845812506aa092483b803b20b20f3c001908b1f164cf43198e9b2186157cb938f13203d0d561249077007641641e7800321163e2c2a585831d36017cb93887d10c6506441b85cb213a428484c800511cd092601d9059079e000c84585750492407c861863302490a8eb8d8fca84930f3c01d90590006422c15182491d350a8e01d90590006422c151903310d22932151c3cf0aea4a0a01dc355208e000c845890506aa411c4618f8b0b8e407c46789651d36017451a800f001a0134784803b213a24d445f88c70282220c15f89c5218e0d4c0a2813d1e9100ee51a804d1e12171c80f88cf12ca3a6c02e971d079e18cc001908b1f1600ec43f929712960a8c18b9347212528d62e3901f0006422c46789651d3601747c5803b079e0d546f68df1146a3c24549909d0eea18cc296857520ee2b2c2e48dd32e392a4e02e8f8b126a231c441971c946b171c80f80032116233c4b28e9b00ba0d548238f8b146a427449a88bf118e050444182bf138a0d4c0a290a109d658744734a358006422c7c5803b079e1dd4319852d0aea41dc4d3c6490b923d224b2c35505de411a467c355208e21a41778e9a90d3000c2b8908a8b8f0d541719046879f0d5482388cf20b22314001908b06aa411c4679059120a42044348e9b1f1600bc6f68df10eb62594819805d0b8e0f3c43f887d038a4a5c0a0823b054a0b041e6840d08de13ac850496586aa411c46782d720b124163be88c2919f000c859908a918b0b8c80f48c385ae40ca44fc15f1c123d22434c869210121c683a904690d30d54823800320ea422a327c13d04f65af22e7c83521390d5600182a083b30de495a408d8fda424a001cf8b00063d24046904703b241dc51a8e9b005e42b48198009203e4a8403e8fcb1b8e02fa0ecc08d208e0764170903300120bb480f41d99f16023482380031e9205442e68e9b005e1564434903305be4164b9385c910fe1cc494b82df05aa41647af901e811b0d547c58003011a3d240a7802f00b20bc417382db20b2407c8198aa707a6022c43f81d9252e3f2c15293310e6241dc2e4c559113d0236046835585e63a6a046d08100063d247c5808300b200bc10c82f105ce4164121901f07a64f4c2b7808d00ee21fc83b92970aee0a9454c875f10e2058a03bc059011a21f443193f305b640ca001c00300ea01b403c80771f963a6c83b9033118a407c18e8921017f0bac82c40038ed63e2c001901f05aa40cc05f90810b020b9c82382ed05d63a6c82c802f154e05649dc8f16817f000c80f92a120ee02fc18ec2e7208d02fe001901f05da3a6c16a90331f160864017805d0cfe37b46f88a61272a15747e5864b0c9e1934048887d028239dc84c805d012221f44318e2102824d942068d9906a648ec13e827b06aa13ec1c3828b022217241758243040617dc0b6816b10ce033ca0f80bf18221ba4482429f85be4162001cf8b12ca40cc16d904700761dac4d388cf210216041708e9b02b20b7c82c8aa707a6173c31985270a5a16840268f09063a0a7c46188c724c2220c00145cf9f1641641e98e9b0532427420385cf152a017c11c933120ed233e7c589652066269c16d9047119e3c5433f808302b215bc10c8a9905be090a467c67f1f16269c16d90470076152c2c285771d3641dc0ac821923da36cc43f9099252e0de416f91cf20b22a4c1c688ce934f0b6c823803b0ed605144d390811b02152c2c285771d3605ac83b821900be36ccb1f909921261ebc2dc87c89b030b6c4d39081208e360478ac2e11d3536060a2803b010615bc10c816b00024dfc43f9093252e5c624d3c145208e16041708e9b02d64dfc856909320ee1d7c18f89a692cb002482382f31d363c5483b8577244243d432590990f060bc482c8d8112ca15bc86d8fca9e2b00ec51f4e0f85e2416251fc009208e0bcc74d8a3f0ab205140ae89c51b663c2443f9099252e0dbc4c182a321252316004904705e63a6c018876b001a01d403c8fcb20ee2984840858126c24d542968f8b213a1844105816f118928fe00490470c92422c1798e9b05e2416451f854b0ab215bc83b9081244243d49b086690c9642647c596551f9528fe324908b0012411c1798e9b05e24164553803100ba024443f887d252e050443190a3213a383c7c590b90aee41dc78a8d991c42030451f4e0f8c92422c004904705e241641798e9b00620174553809110fa218c43f929707a60a94398875f12fe424c1a9937720ee38842e590f09b03002482382f31d3600c402e8aa7012221f4431864b16a64a8483b4aa7843a085c84093611f1528fe1a985cb1e124264a9e89832125192600490470c923c24060815d16da239e3f590928c9304440048ded1be2192474d857102aa1f9451f46498012411c177905910764204124d33d024b20dc84e4009824a3a6c004907700e61fc4324908a824b09248348565024a422c12490690eca01740ac88e72a72383c84c85a10b4e)))) (q (q (ReplayFast.packedGroup 6 0x25692d92971b3628942e985a10c220c5c3e8400980120b64819408d878a52f2004c009203e0b94029d047007700dc1504009806e422c0049047007641dc02988cd05de41d482c908107ae0a8a029c00320d200fc01b908b0eb2014a03bc00320d200fc01b908b0eb2249c029d25b252e54b4512894b054a168430883170f860f344029093291a427201dc009208e000c834803f006e422c3ac82ef20b200ec493892d252e2354152844926c900ee0049047006e422c44f8b530c9600dc845806b28320024823800320d241d484082ef20b200fc01d88cd24b62bf201dc03721164d941eb840d1f9608b4a6e4037806e3a6c01d8053206500de01b9059007640cc03b901f00120bc48234077817e00de01d903300ba000c83480331bda37c401b901f011a01dc46688d324b6220c4958dc501224204104821704223e2c7e581732662495483b909d16a638843b0870910ea4dd42cb86f10c26240a03bc03b206601740019069006601dc48d892310c622146e28091011e42041048211028a04747e5933120ee2d4c32585f680ef00dc80f803b206601740019069006601dc83b80951f964cc4840867b213a0384398875d057e02e484940e1800641a443a8d9d0b4e16a47c590932e463c2204ac03b2066017400190690066104c7ae873305761e0c43a83532132260c2d3909280ef00dc80f803b206601740019069006637bc4a88d9926ca3f2c1a9840d012a24b44428dc500ee024404790811f1608240a2804f02e6495484e876126ea18440df83e907f2038408ec037203e3d240a6831c81c301d43278138812b00ec8199365081e10346cc835312a23f2c01b901f16a6388432580952126260c1af8e1524750256384805d000641a4019828b1bda37c43ae970310ea17fc3788597012a241c43f92571b8a196a05cc353007640cc17389832a4a411a04ac5970e123f2c148800320d213e46f68df10bfe1434378890724ae196c6ce8f8b012a013c43280b9023a00547a44037807640cc02e800320d202347018f8b01c221fc92d92970ba60c5c01b40e38bfe1c242cb894e812b18040b886d0806f000c8348d9b0b4200ec8198009208e0174019803714c63c248498049012a291c84c8fd91e91038601d903300ba000c834808d1c063e2c221803301063714b9b8091011e42047e5820902e64cc483b93d32056004c4358a910c96249c5a9408d80061594834403b800641a41708e9b0aca000c83482e11d3600cc16f905905b6411c16a901f007621fc92d9297144a5c642e990a30c22424c18b8a22807700ec7c5800320d20b8474d803305be416416d904705aa407c14994792e6e3d247e5953b140e3c2201dc00320d20b8474d82df20b20b5480f803b0aca3d8203bc5532e4d00ee74d81590249000e0018e9b0076422c03b82e1206501de01d908b00063a6c029c2f305da411c004901e8077000c74d83550b0642043f88870800700ec84580771f96000c83b807d2541000e001803b2116014c80f82eb20b237bc02880771f960b54819805d051605cc9b09081043a0a440c08ded1be213ec2ae808d1e9201d4a9d80151e1202e4064802d21fa219c4ed939510fe21f4325864d111605049b2840d0822103c103824b04fa18b486a85a102aa038407184a5060a1202046c053203e00ec845800305aa40cc9b090810aba0bac82c821d063a4fac0a692bd11a501de001803b21164d848408053203e0bac82c807720ee25cc16a903280ef000c01d908b26c2014c80f82eb210241642bb90b910724272029c0030076422c9b0908100a641dc2bb90ab1f96084c001803b2116014c83b90ad20660024823805d0aee42e484e803126c242042b7809110fe4a5c8518e0e80a7000c01d908b26c242042ae805f0a6200c4046903300a63f2c30c8213012221fc43e929710c63c3c29a8781213201dc2e68f48824b0b6c823407785b60de482389832e32424a029c08d20660a4c001803b21164d84840855d00be014c2d08031010601440b982df00f64164014821d1b8602e443f887d11164a5c44781251e924f4c2e685c900ee049c3989047071a2d62092c29305b654ec8238f09118242c2046c031000600ec8459361011a4202029c031000600ec84593612102014485b907700a640cc046ca610f123f2c2e48f4900ea28fa029c0030076422c9b0908100a242dc83b8a55213a0a7c3b180311b860f54873403b807640cc1b592e080770d5401d8519011a21f40a08ab706a6014c041800300a2049480f83f305c635ec82391d91f4e4f040e0964927963d22092c03b011a21f40a08ab706a621fc94b805301060024018894b0c92411c18b87eb2142424c27585b902c60eca01dc3550006295484e8835210218d42ba90d520ee00ec80f408d86aa152c041808d203e271432493d2811b014c1aa854b00061de41f982e3208e3344784808d0a323724104933e811b000c52a90d504924272029c3550a96000c82c808d149a411c80f8053079e3c2419a94e10249014e001887d02820f5c41b8fcb213a05cc52a94e123b2014a1e7c05d0a965c72046c79f01060e1c0468f0905fe0d542a583cf20ee017c8a3863d203d02362e7808d079f01fc1e745cf870e1e7c04182fe811b173c04690808c7b0dac82380031bde1de416890590fca42643f69093124a20dc84e8a5529c2) (q (ReplayFast.packedGroup 6 0x3352009c0131e890fa6009851287af004c20a43d5802654ea1e7c0132e65027e009809e873b004c3bf436b80264f9a1afc0132cd10d6e009974686af004cab3435580265e121a8c0132d710d3e0098d86866b004c408432d8026141a195c0130e7d008e0098022802b004c00a4321802649e218fc01324ed0c7600992148637004c53e42a380263d42150c0131e990a7e0098f04852f004c708429580262522149c0131dc10a460098e0a84fb004c686424b8026377a0d0c0131a5505c600981a08277004c545412580262ff2089c01306a102fe009895c8173004c3aa4029802600a2043ca250eca3d4a012c06726d5008636992c28037083c10d8fe68027021c14a829102e202fc00988dd088e0d5c4d88171003602fc38d80872821006e00d801302e2008405f8087052a0a442238357136100860b880bf02260c5c4c5401b950e05c400987130df6021c3a4874105260a4400d8a592c561b7c271848327024fba00dc171002602fc043895b26b212bc00d8a05144210c4125401b8e821d4c0b880130df61c4c043895b095e20349ac8afb049a1d24149801b004a0a444de854b27de014c09d88150c1e4cac09297a326fa168489790c5220e366c936891b0bee44e2009c7410e9e021c14a817105220a5c22387cb053e004c07c850f2081004e0b880b9052e09f437d80870e221c9c3a0874f052a0a4422387cb049a004c0128021265625ec31a89a90c6109f613e8170853f02e40b8829f04fb021c14a8291052e111c05f827c853f021c14a8291052e111c05f87490e820a4c009801b00421bec38889b109a60df47c7837b140a11bc15082fb0f561cac029829e85431c4437d8013004a056c4bd872b27da0a7e4248a78852f02fc04382970c6e262a14bc087052e580c79e88fd133a261c0908990852f021c214427d8e9e1d043e5885f052d02e60b8827d017e021c3a4874105261d4c14886372c56217c05c84650df6203414f97a30542262c4da92fa85432914a618293010e441c3a4801b004a1d4c10388271fde106c8a7427d84fa49ec3a0874f0f960a5a13ec7410ea602e440680870e9e0a44bd186370f964724881827d22a10a7e37d86b303523d543214297810e0a4484a9049204209f618f811283731beca614171810e06e45248ad9010e217c0b8904883730c8425481b884971c6426a808706ae1d3c3a48753140a1f74237977510b507e637b86bc82e30e5c089415f82be2bea04ac4af15a9021e04383b11492092c4db8095010e0e1c13e81f928aa598c4f884bb09be24348f08a730e1a12ec149829725924b2cb6682751456291454081c509a64b6204ac171010e1d3c3a48741052229cc543832b2dee503404a8afb14561f2c50a815d0fae29920b8c0870e9e1d2438d978f02e1092e125827d950e178c539424b8e22021c3a787410ea607e4a638095049220343e597a30496143c848424b8e82004c07c866d298a5c0409d852c84931bec50f41718fba2d7a04ac39d012905363a68efa812b0a5414880f7012904ee0098025102a1adc0df41398e9a5d02092c6fb0026008427186992655021e4d181251492021c2fd832a810f0494524813909a6268c1c3874f0e82004c14a801b052200841268f8f245e28ec24c84b10f9628540a68087148a12dc1db844509b6243c42f813a829b049409c84d3049a48bc2588499052a008400d80131f1e268c5248a3b08a61d043a9880d0df628543a787cb070e0a4404384e1121e05344b5909120a63e14a7397a2829b28ec52283b7149212dc2298711070e270c0a6831b278a11bc51c8726829b29145248a3b08a60a446ca900f2f4628dc237413b9be640846fb9421212904e609289a3070e006c01081392be22a1c5158a4907fa27c209cc125076628ac524829703f2475c126832d06b61f5c5394125934604942fd8a86824b0e943a787490fba4b0208ec8df0dcd038642f9094817f12ac126813a817312bc273409589620d3a03bc6030d4a19da02dc2ad2a9d014e3559324808b0acc7c8403b85fe011417c403782de0184430400980c202ec6694003806e422c00190690ac6000c83480372116014c74d80330076411c004887f24b654b4b928fd70b42424c784833d0f9d002601b800300a600242c9858d20d23a6c019908b2e723d2403c807700ba40cc3ce805a80ef00dc004800300a616342c98e9b00ee4164834908b21963f2c33480332e723d24048971d0412085c784886b203901de0298e9b006e000c01d9047017e41a4019908b0fca1fac84c909300ee21fc92d971f012a231203bc0370012000c029858d0076411c8348e9b0066023cb8e93d31e1201e478d405b80b649b43348fca80a7014c01b908b11ce0b9480f80b921320b648198077006e422c00190690012038484e88350e6a42047c5857d20ee38244f68f4902be4d646dc40e18f5e000c834876f248a1f2418b85a1154102e601b87e52115025694b800320d200dc8458759054a201404a909c801300dc845800320d2002474d80330172496ca9685a12e3e4a5c3ac87f10b521f944c090471e12426484990a1067a1ebc00287cd213a1dcc40282a5203d02fe02e88c2817321fc01b908b0f4202e483b85c7000641a40048e9b006600dc84590f52e723d2205cc92710fe000c83480091d3600cc02f8dbb0bce023a004c00900a5) (ReplayFast.packedGroup 6 0x1dac29740938612024a544c4bb2ba52a1e58985d7161d2a1642f90829507385487a93d694eb1ed4539c0c90b3d141e53a850714e52a0617e90d50b1d29f6952885894eb141c53a41fb83f607cc0144a7b8e36217c966963694f31c1c6154a7588ae114c5a24a7396a2115465e4a71a616333a535c69315e91f1e3e38dae94cb1b547ac46c18d82420a3e3d46325dd1f163e387c50171296652c802894c31bac58b4a5b8b7e2b5c2e1428789a20a1a52cca852809293636b80cc94930c241cf8a48900318244004a4b803e182ca004a498962519a51dc46b073e0aa404e94de853b07ac51d40eb81d60a72523c1eb0cea01cc11d4a458d421a4c5ba4a3f8d5e4da251ec5e3157d28ee0f0802894731abc014809f299d28de1a3834b0ece4f3a51ac6931a4528b6a019340837f006400681be94572dec6ac8b8093e71c344f94a2588ae288e7239548944320144214a1788ae114c5a64a15822e283a492cb7b124928163498c828e6f1bac3768d48853b03f4014429b85360a7439b49f591565ada4f9c49d241127c6161969693db3a1c68f49e3831e087a4edc7d7260d0c1e402818f060d2766251825c938726ac18f49bd8e7a4fd24dcc6b728f526de359972e936b113446549b18a3a17024d5c4b12c7126a6b0f831e934f0eac1a6486f81da494a39bc86f0e6d26969b6950493471d143a59778933b069c11e499994da356a4cacb190bce355223dc17f00510d6e37d835a806f11ec01b400988f60022005c47b0015218623d88608e6f11ec39b496188f62582437c47b10dd219623d886493234f740ff498b84263f324c3c5890f32387a4c0c7670e6525ee86e92bf265525ce25e95fc92d71c146aa4965901e41fa4aec4672f31256e71c930492a30eaca1b494f889638ca0abc99502ae278a4a4c2c32bae044487449438d425bba49ac4cd082a030499d492d89861184bcb492ba8564b2a492c6bb2105241e25d83892d4a4b22482c6fd0656148ca1a49038f32240a461c8c3017111ee53a85e308f513f635a84fc920749b42a488fd80f24f5a473c78323d5237635a80b10a32164a46ac49f03ae1c2c63948cf899e207442d48c589765b42461c6091e9d230638681210722283a45ec3b70892581a44fc7d7098252ca448c18b08aa484a445c0c50051204626387171022437a438d21713fd21ae30185192b2e162c0d6819d0a7e00a4195859b259d21a624d970881db03b407f802890cf1464b7985be87af13541eb427f84d2536c242848301e2039413f4753a98a03e4380961f03321d4a428c1a71eae52a419681eb012e08ea41ac7f1207520461ea92c2901b135441194408ef7182c0f8819f0ef51fdea4987d183be07a4196427f960a1e0c14f827e8f9b1e0c7f0475384d6120c3c1827f2a26078c3a9829e8f0704bc09580288eff1344149827e8ef30a7c9ac47638eb2133437f827f23d607bc36e832d029a1d523acc12f29fd0d4638c83508e531ca457d447b88f62a223aac17127211d4e36e814c8e5304bc39443518956131c1a8474f898e0084672473f831e1cfa3a6c6f7275107960c581e48e931be49d447418b3202e239fc8050a691cceaac87aa8e632bec87a89aa88f711ec2ef8a748e5304ac0b894c480ef1c3c03b467b834200a429186408cb315042a18739001a14aa327c52b0c7d188e33a879908150d6e25891d701d6138c07e835a8b9f3d6c30e447b88f6296a27fc6fb0962475c07584e301fa13541ab44fba03614a227cc39b157511ee23d89f30c9e1c4440a85bd26b2071433d85cf0cfe1adc327862309f2515427f84fb14ea28b454189b9142e12e438484572992196436fc943122913e627c89d88cf71c4440a86ab2a02188c23d8a7b0cf626e434d84f994f613e44dc46998df612c48eb83d509c519ee4f993ef13b1193e23d89f3134a193c2f98a2714d5197617882ef0b25193e33f86b10d6e193c32e89b88c3f201430f465d8c4629ec27cc4f909fe1bcc0c697452a91193e4d286b70d6219fc311847b13e6276437d935914f626e40e284570736138448888a5043e06040c78dcd147919361bc84408c930efc22f8db48c7b0e3c4b346239496188c9d486fb13b118de45895468c4756ac40b885d0e2211ec27c84ff09f627ccb8393a9102a1cb40e286e914f619fc35586b7150626e432e818d127e24cc30e46218d621ca2309c9172f3d180637d87268bef02c411d447b94ea1c4423d45c7904619e223dc47b0b8d173e53a85c78e4e1be42ec8a6a89fb02c411f447b8d6e26e435585cf150619fc38585c7128a22f4b66847b0dd24ea4525447b8e16171c4a288bd048e13f423d8b088b9f1aac2e7870d0e1629c22e7c93f0cfe2a0c2e3c4ff09f6073432c45bb8e2e51422bac4a7152d14d631086c50c450e164248384850f0a4c1434513a7a22c6a287cda129c657f227ec4fd09fe2402286c4cb29a1141e226844f08922d1a273d6c32a6105361968891019904e609c814c89030664196444780d6153c9ad9353144910a602495eb037510661cf8adc882b1c4c15092c281c71e243b280330b7627d443f887d24b64a5c0a088631b36174c15293651b3255746dd86f109420c141db841901c5021e01f8086882709344cc86e68823122c919440f89a60e8c92143fd87fa103c590819316d5103e0c5818f17a50ff65dc8b49031a))) (q (ReplayFast.packedGroup 6 0x503496095ab10ba1e4c648882707625e2a881cd6505f5376e4b3890d23de23cc6ed50fd921e43e64998ef2a1e329d470a50e9a3de439e57d8111260d432e865948aa1b704340b14841a8b22102598c391071a2cc2865cc451499198642c885719221e4c95288270cc2546a2d6c0cf0b59190e37b8642a18b12bc6e6819f065a09aa4e0c4b9088a0edc4e08a4ca173206450e4add874e2b72844c44511a920be001922520fe20bc84450878fd2421a5b1d2890816597a5a3d6b12d5e5dda58fcb1f16c6064c5a34b5596aa11345b04409997a12442044b73a1722dca1b6c20106d942e62ec8b78a16f0e9c82050b3838a208c03b50b1849a12c40494e078866381a363c6c71b41395e72b8da0a15b42b45874febaa3a251a579d09d0d8a5bba18ac31515e63faa707d3590eb22bec0f7832d1c1e1e0a524c24d01260f1452443d18936265c41f87eb07a10d8e267885b06c61102856c5e51a8d42862f78bdaa13b12fc40c81c2a13317946a05069a0d222a272bc18b08aa395a845c45109361362840c0492db941de4869075a3de4c1a2e7d1e3149916962d485a50b9d41a649e920ea0b30eacaf0428d91520a344564f9592b612447ca4763895650a2363c18b1cad05c63ac8763025609f43aa8171090a03c419682a128b90a3614682450d8d168e2d19728a08f322470f8cb8a0670e6c5894c438e065b9a564cc43159140ae22e9530a03f0e5c5f44a8596f61aec542501d88ba51c255cd2a50fba1e5c6f04973839e20644b943a5839e073455c400789920e944a48006924b1c6c4924fef8bb230d27f5d59b1c293f9e7c58c1c9fc704ec00983c501253f8615093589fb31e4c4ad4fd7861e2a5a524ca49052610627e7c0f7075a1174154921d0e8e0c2c1518099059251ca7e5c491090e10127d0c88d107d196e0e788190cb53e6626380f71b220ebcb8986d32f2e54ac95392c2925b0ec44964f93900a339a7c5c4c12e9d29e63828a789c8f180cbb24c0f896e12ec607420d893e1bbc38384bb1c8e1c7c1f7820d29ed3d861cb84e09ebb1f0c1cb8f5c9ebf0abc1804f5d893a487c23c8f1c9eb702cc0b54f5988ce001a55ac2c305f92a5e2658a96954b2a9406f8ab49ea712c407b83a3245a3d4c3e44bed872e2fb27a9c4b1061203dc3b94f5190c221f27a7c12d026200a25ced79f1739391e24f8f4f1c8e282c45482152aed3d3e8e9849f1c8e086c5054f4daf3e2e6a7a4c49d170d35ae3838d6a9cef116c73b48e5927223927a2c4e9092d3cf60e5844f2aa53c766ba80df248d3c6e05282fa9e2f17bc78ac5e31a8d30ae2f18c2a9e27036cb4f47b98f72167a787c7c317ed3c263e18c629e0b0ec48ef4d9d9b3a19ca77dc4552f111ee63dc849696d71a8434e869316d5307eb359082967f1a4c59f467d8bea307a106c20d0cf90c1e22b830691ab12fc46a48678dfa219a723c6ef1e3901a60348e4698870e6c6214a838cd22a0a448c4a311213ba62fd8a8687f30fe4a75499d88d22672770c4ad28fd3a6e34096a08e7f1a6c39f4575898615d220ac4cd082910661848418915f132c4574e7787423ba26f6c1451bd93976233880e9bb713546ed4c73897631ca331c70f0cc5391e3c493fa93d7113c4f54db38ab236ca5fdc4b909762fea719c6ef093e0fba68bc5e3179122762f185ef1a2d002e44e800a9c3f12e41c495789393272492c95489c231274b844b4581e6039c5a24ccb831a332a526c49d2e791f363e195a88ef704ec90e42818e2e1dec3e680f101ca1e0c12582808f9b1c5c3bd8e0f0f9a092c3c18a4c9c1f12bc0d8826498870e4c1cc8c429c1712dc25c8c98949b47ac2468a4d2a251eee2ce87ba82a7054c7454bf9acee2fe498d4def8e2a4f944118dee9c131a9c9a04e038f1e19ca6fbcd11236913c626184f09ad3011c297491992321f721a4d29b1ad20d226f9c0ad1be314742c644098ede102248cc30d1fc50e0e9528382820311b417f40ef861204041848919058a0a5caf780ee9bdf0de421e4ded83a205243de8e5c9bd3302c4028c388b8f07b42e34ddfaaea299a6e9c7672b89372636a86d30ce9371e38a93e49b8b0c2c0664dc385fe36e6aac8aa69b3b4b7c33a4d958a7e02026c3c34d0ee61f226c0c58b0b2201343d4852e811b07cc0464aa785fe2a9c17b4d5985fe4d2417b4d0da65e5d746864d2b855a0bea669c11519a53436af581fc99ab42ac3394205840a39d4745821b1d212d2e39c8b4a8c375e0483f861b20bd334e08b8cb299a309449494cbda7aa0d2a649cfa1223608347f54773869a1dcc1a34c83a5621f125fcc4a317990a1e38b81e7050d2aee5fc8abb182d2fe608b811917f12ff636a8de8953f2a7c9b1466f8cde03ba5e9c1af2b312ee68358d9f20411e363cc878d0b21214e1af885296a3068cacb4b4daa4202d4a0146cb8d96277a5a4c4b70972324a5a2c24b26b12c863c78678960b1a4c5f14afd8bc617ec5894af58d260fba575c5fb29712b66430888895af1bbc5e64acb8dde1bac5e54abb822a326a558cafb0c47079c38b862326452a9e3b687aa9507199c5414a9f8cd64d6254cc51f0b1d2a5602393fe8abf157c54a85512ee12a56837856b1d1d157e82e90610abe3a32549c2512af529660238051047503be52c80ef00512a365468ab1153e062c5754a9187fa3e32545c5910b16) (q (ReplayFast.packedGroup 6 0x17bc656466f89761c1c7998bb50dde38cc7a194f9088611341cb81111932312c1df80af28e60b24256866e967f2cfc647504799465e7c6254b3f967e37969ce939495e707343508af298831bac65b4b3f87062bf478b871b10be31046518b3f1bca4d7a59fcb4317fe411c256977f03022cfc5ff870708ae0e2caad8cb903964b3464c4c4198825e0c651935f97fe2d0c823c20d1769310638d885f167e328c5ff8b43196e12ec38386eb26be5bbcba7895f122e31049669046a72f12741cb86eb261d2ebe2f18bae965f0e5c5974b99872e2e62620d79f18812cfe3508b3e9937178c64d5059895241629cac5fb15bd276e1c689da94231c6426a952b065628429c5c5e319914dd62f18ce087070e0c9b6c5e319cd1ffe3ff83caa6d755a417b536981b2035c629535da3b23c5a9adc5e519914d5e5df94fd18b14cd62639796a64b101cb3c86332669240e48181231c29386e57d871909aa386c86691d51c291e6e3cd8aeaa54b17ec5594f959a4217945804c4d8bca34721c1c38315fa528455cc5e31a41101623384048aeb2ae43db857490231c04672881104d50e0e2f1838319cd2f761c8870316f71a247a149c9889a313234ac5ef19bd0e0e57e869507063c5a4ccc91512725b5465c438393320e0a3a0c71b23d90e0e04a8bb50706127c26b871b10be1d045bd8bdd12ae22ac7ca91d28e83043c9b187930dde2724648937317ba255c455825d019e1d027cacb43031a32da1c1c80d09aa1c5c26b824f0e36217c0878383168632dc64c84b72a9932c66488a7529e92f76377871f167a1c1465849c996861a2c65c469595fa1a544ccc71b09ae47b234ac6951e2d1a7e2f18bdc8d2b1a7c34a809509ae1c6c42f810f26c61e4c26a824f133212b47ca499989720e44992469589ae1c6c42f810f012a1a7c38c84d5049e26641c186948d3f3c5c26a84d7049e1c6c42f810f26c61e4c34f84ad1f2a266607d9363021e1e4c40d87c52e911a7e26b871b10be4d8c08789c9259a1e4c25c839113324a949b9869f0f6a38724e4c4d70e36217c9b1810f0f264e9426b871b10be043c38c84d5049e0e0c25c89c90e0a2de4aa68d52a6ab02940b54383a54616641c15325964e2f94381868b264a1ca44b5c5e317c11a56b44967709720e445938be30d2a4b1c3828be08d3f1a7c381896a8d3f12e424f84df122a24e43779353258e598434f8d3c9333127c26f890f11562dec7a18703191226645c149b1825e1e0c19589b093934d244e493538bc62de29a4c5e31aa5203622e880ca6871794659533f8dde2efa99cc3911e852d3634489948b77079c38b86a926862d342dd53318bca2f82436c71b10da4c9e35f9082a64b59dcb4492c6a647127459c4f438dde3d0a98ec7d5260d0f761ee83df0532060418082430f3e19fc42149cd8976273247ac3b7097a221c47a531b8982514a989d1ff2b2658023bdd4db03521dea985cdfb06f919ee37e867a873b0e74950832a88f7028c118847aa1cf0ec48735245a6e61ce492250e7a1ce34a221dc1df0875219e28c8867259d439e6768453075a4c2cbc78c8b2616126c1c38cbb0972259c48691ef21ce355a985c49b070e30fc25d84db121a478498583a3272e32ea985cc3f09760e1c24d84db121a47bc9858c8b070e355c986c12113b54c2e1d38cba90cf16642e0959510cd1d062e092af0a421d02982ceb72db54bde242939ea5df00440068206a5c312cc24b4eb78ac215b42b78eb6a5b341f474a82191f093dc603a92a90af139d67c08f71042639d296bc0510a5535ce0078d728137029c04d8028a58b0eb43e7517fabee45fa0aec15d15f528ae1048a2aa57b12342488465086d4ad611e823901621ae245cd2c9024222e48f088e3121a1f5cb8550bd872242f2959c45712cd4a861e2819d28b94a4e549832aa4f30cac919527781621ad41214a218d362882939c0af23f94986a83807d0b1549660578162a4ab1294a5a525387625202923c0b302c924ae965892b2e0a22d4415924693a3072c22789d094571a44515524791d622424a7c4b7129d21e67798879241d204e3468812a477324446750e78fae439a919c5c10b86148c917c59b00514896057823aa447119421e521f936a54748ff5217a42e09da90cc275242f478448696e8a42b121c56e5213819e453a1c5c457071531161828e1f188a534a865c49d219536c66d8830b14750f0e05892d6870312441e18380a36b503c0c995b88b9f173c964512388be46d2770c3a72245066e235819a935712c44d580f704ca453c0cc8f4e84cf0694133477b8fa208e20cdc77b03363b82908c0e702760a7404b8240a41f128caef425f8946097c40295b09163097c4588ef2a1f343e44b7520988d6473a900d74d026607740f1813b229d47ae05783ad23d547b642f91bca3d735dc23282c32a4657cc55387a90045478e9b9885a9c9f52a472796c12ae203948efc097005146f638c84d52b9146d659a83bf2406069c2579575262d45e6971877b87460c243bd516d8d7208f24ffc19313fd459e4798946a29f02bc1d38160a28f245c89cc4532991236e1cb88daa25f0444b9f823a9197114c4654a3b833606ac01449ff900a27fa3bdca3b0ef5448e23295d49ea30a5ca6541d583aa3d446d148d5889a235288dc5ff0d0a187a883c00b032d3cde3b28f36a20b) (ReplayFast.packedGroup 6 0x1dcc1c0802880cb0714449403d8bc630ca01ccf17079a030c57e83a7188600e44368afd079a030c772803d16d6019404c81b703461a742f193c480cb00e457e803d18862dac1e680c31dca3a746d5856f036e068c7c6821916e100f61e680c31886412401c886d0c9637d457e8ee50e36420c36086110dfa180c1bb8dab036e4ff40d1866b0cca19a49a58f8d000641e42cc8785007a280c3f8908d05ea0bb4ace84070f9618cc2e0403d9bea3d2c0b385cd00ca4df42d9853b20d64254493875d0a9a00f4a0e4377988600e4436871b15fa0f3406186c10c0618448418df5028a168474e8169026205ac19593fd0cca19a49be907920d61564282403995fa0f3406183a715fa0f340618ee51c9a00e433f8a450677181c5a840399886412484180390b0e1fc48464039879a030c57e8ee51c9a0064621854b028a00e41a98e9d02d20cec26582c3115e40ac22e90350a9207cc97a905b20f23e3410b8789005e25fa19dd08300721c6c19d86bb04024ff219dce9d2106152c1e680c30c960fcc1bb85810af641ac83c80331b660cec84d837920690fce8418fcd0cd6199479d4377a11a0f046fa81c5297a0fcc17d830106ee0dc41f243f387e60ffc82d8837213d3b96187812d0b3603a40664e4d813605a40b5813106550e060988380836f0cac0148523036e0294b4e42cd875204c41664e1d97ca37e45e1481f8fb6207c3a84c3b9c6e1f2a547c33718750e961d28a8e9bf71c043e9831a859b509c1bf82cd1bf5384eadd8956968f5ac45a396af1dca5d82323d73b0c8d34de94393be92b715648cb49258daa51aa2bac0a51ebd14467c682171d39021e25286ef04b500e61e680c315f604cc77483cd0186310c57d8137026615d432585a1021e240c4ad87d90fb60de425784ad10da249483c90350a961464308896320d6246c0438511204200e47268f0a96131e9c3d480b892b71344127810f26c60dd43ed895a8c0b0a5c3028b0898871c6c54e885e983f450460f87e30fce46c260fd1b90fda46ca5bac2af2b4a1d1a584c8492d920a5a579c7192ac915d62ba8a9d879a5bec06142c7858e479a533c4a71eb122ce1d18309095a555a38ec07d120515d62ba83cd2f1e030a2baca9d079a030c4ca871b10be15d2345c6031a6d15d638b84d126c61a8460f44f185460992106c4a51e39030e0618a6f041a13c42ba871d0d1622ccb6a471d8dde2c9a345d34301860e0c9914575925a2a72278c0c314de0e0c5968b5d04db37e40eb91e112aa5b54362871d2139070e25384f0818729bc106934307063c5c34584a70c964e9426081cd1f161b1437781c3102e09b42618fdf14ce3784280807b03fe007c1288e6d0186130c2ba885b0dba25ac70997830666387457540c388b60efc25386e92d123964061426da74a3e2c377826d1b1e2bcc5e1426d9f161bac5798d04818709b48ed874b01850836537934307062c241068b6716ea12e438183910d123d0c5934b7596ce363c59685e318861a045ba4c4396fe1bacb2c8a771546075c7e78b5c841b310c9ae8fe7041a25aa7f3c68b0e0612e41c88f43172d310e9ae8ad71fcd2c26537934307062c246218b3116ce12e4b3b84df121a4784991cb2d25922de2621cb0918854ab62fa8d149887310c37793cf15ae2e9c1c884c12d4a5b32621cf8b18852c265848b31255a13045b393231b1e2dfa991c7030dd61a0499192c696134ab46c784c1161247844aa890d1f163a6cb538e1f19094ab65968c431b1e441a621cbef1886257c48b96531839141602f85049fbf060426087030c963e2c0e686c52aa6070c22188171fbe5b2c95654218bc63552a0fcba51d0e2f7aa0dcf57034e52a407280f1065a0a7404b823894df29bc9ce8afca83354d4a0bc6ef12d529162f18a44a81f028c8ef4c418d5e3104058904702d24fee1ea8240a7ef1a4c63e4d9da4ca36729fac44304714fce9648d1ca7d7048408a8b12a7cf1a7469a53e58d263212568c69315a14f760908c80a7734ee42f28a60a7ab1a7468a53d395ae13049d553cf8dde2e5a9e5c167288e05aa7a4d2c71e863d229e0c6ef0dd62e429cfc49f13aa137c0c08027121a02c48f09769047d441e3758c3894ff03ec1a54a6fa6862bf49cf93c114de347c26087070bc60e44883968309be243448791e1115609dc8e8811b023e2f7c377820d13aa5ad40b780350d26065c44c8a7f10c1441e3838f4317c9347e2f18d1e94df4d0c9e08afd273e2ae426087070bc60e44883896b0dde083424f89d509be17bc2fa890d121e4784455827723a25ad408d811f02de00d40c08693032e29bc44c886114be4f16acc8d34a20f0e442f184c10e0e3d0c5f04a6f94de441a9e0c38327494ee63758d52a75754d40908d20a74b178c61a539f812a3c5a5f7c391071a2fba60bc5e3182d41d6486811120e94e562f18b10947b17ec51e53438cde323a823c0b102d5379605794728fef069c3fb94a895b32b64aa14c418d5e5dba337cde50cdd2e8651d8242967f00d4883499988860fba337c66f13321a2465c499987062cfc3378bff0e0e328c65c84bb13322ed446a8b3d1e8638cc64c8957072e110c4558c4b23a612b415481811a6126669a18adf166a2e846208999208d2f4e0eb909c8cdf2cfc1c18bff0cde1a743498ca7196e2f4c9af466f99463d5c9ca866f26bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54d408f811b024206bc09b861108be0f3401c82091746574412d825d14262cfa22fce1f27a506be1e6800714de1a241e68039094e04dc6c2800714de192c0d786ef0c66494c37793312d7506be1e6803908d204dc003866f098206bca7b81c529260f34003866f098254d40909659162504de1e68007070600e409b845f172e3ccc2f78c3088bf0f340038a6f007220fc344866508be0f34003866f098204dc537870300721c7ca7b895f03ae245c33e87f719ea387c631467d974e387c5e6466588be0f340038a6f0e06192c337867d169a199233ec86d2d4e26bc5304665879a001c3378a6f08be1c0c38f965912be2c0448b8e1f15a5117e1e6800714de1a2433283cd007220fc003866f098204dca9a94f70242071438d83cd14de192c22f81a717c119961e68039107e001c537867d0cc920fe98f96888cfb192c5a64665879a00e423480070cde130409b8a6f0c961c6cb2c94f7156607140d3899d06ee02d435c4137879a001c537864b070619bc33296a3167a257c48b8bf71c3e30749ce81368ccb0f340038a6f0d1219941e680070cde130409b86ef14de192c01c871b2a6a2cf4a7b812112ae257c0e288ab122e5b1470f818108be3482332c3cd000e29bc32586c50cde130437793dd2a69117e23492b4826f0f340038a6f0e06192c1c181372d46117ca7e8ac288bf0f34003838317ed04de37783cd000e29bc325866f0072130409b83bf08be199433e8b4d167a53dc4ab895f038a22ac48b96c51c3e060458084a71bbd19f64d2924e8ccb1bbc32586c52cb22b4a09bc4c10dde192c09b8b4d29ee075c57c41378dde1a24b2c4007807219f442886650cfa20fc26b8007026e1c6c42f803908d60e9c609844d072e449241fc007007204dc33e949b1839199600386648c672f0c1368be48c2702bca9043f387e6349a11fc5f52959001e01c80070cfa2cd4a4d81af08d602bc3198851107e223c30984bb0e0e5ba448691e123a238740e286ef2e9608fa447c7070b76224c8e881c5047e19fc38f895f122e223a428c3a708d60efc16193a729065894014812d061e2b7241fcad7107e5b54693483f907e349c0eb8cf48c6700e433e80af08d6001c59a81af0d5218cc11f81c510a212ec8e891e1121a5ba4449d1e1121a223e5d389bb18c5214601c867d2936001c38d885f0c061aa40d7885127622272428c809100e1c547a8483f8e0e25548f091d1112609d23cdc5ef18f50fce34483f319e919f601c879b000d10963de81d10849019625b8c12800f00e4003883f12fe135c03281370e36217c33e87f708d60e9c82d90492cae38445f6467d8072069ca6289151272223c42886af0bde19f2447d1072d4659bc61e483f826e019451e428788d612bc1df93a7050e520c9d7802886ef090c11c867f2c1d019601c80070e36134c032867f06ee135c42f883f2406214489186d310ae38dc92e846b1c9d20fe01c800700ca0ddc4478b4d007211ac0d38649107d223e33f86c527ee21442f28ad0907f127433f87070bf62c1c05a823f038a31cc2268a6a86ef0194b7d8a3480cb1c1c01c8007034e1c6c41f806509ae12ec1bb849d10be223c90190830dd21ae4a7b83ef016207149fa488f80ca26841bbc06509ae20fc383800700721c6c436885f0e3e25548f0912318c637e464440658072001c0d3871b00ca2264a4d94c510be1f3c68d87c32129019641f8039111e1c1c436871f12aa24f48f08039132a0ddc23596fb00ca319a41fc707000e00e44bf84bb107e12744d0920328361ba44cc49a1a7721dca41fc97f09ae1c5401c864909a61c1c003871b10da217c38f962910ae25643ec881710ee0d7c41f880308d60ac4a72483f98c6113441f497f8072001c0d388992936531444e4899adf63e52449c4bf19e9223ea4d8c6c86ef5bec1bb47f788be1fda436c6eb19091b163448a04824f055c37784bb0e0e0e5cb7485e313aa243448791e11156474413b96d700c205bc06e80d3032e049c44788988c67132c3194187894a1bbc1cb930e800f001c0c38665826e2fda0c3c007007217ec569949b18da12ec5d395d10e0e5a249f29419261e53dc1f78111070e0714221844d2baa318a003c007026e4e92003c6652d121c1c38f895f122e17ec01c80071566526cbcf8bcc800f1994b4487070e3e257c48b8957115625548f085fb06a600e4b6b96c501ba1b1458b89a1030e5e7c58084a708d2001c57c84bf29ee54d42f180088d8b1b143b9c7070e3e184e309895e8d8b00e4a4d8ab88d8302d412046658d264d22319c2c32d5501961df88af00ca32922ddc6ef174d14ee789967317e11416312842487e712fc0eb8bd30d8a53da1c0cd0326de2be21bbcd211602561467a436983ae31ca143c2531fad04de57d8039026e0da4054828686d304dc7118039026a28ec38d96fb251a0b1c38c84d12c664e3c0548e37053e0a4c1bb8f1124ba209c2038fcb05ca4e8a163c22d26b104de01c846b00720b1c57d8135026e2e82163c039240a1c6cb7d928d0e32134401c938115f60da418f92f30fea209caac82c686d316ec14382af25e64974b9683691bc50a1e7ab828686ef4d3414f8029013a54820dbc4d325c612b41d180fb036e12540494039879a030c38d8a9d10be00e426992e31e2e12b46fa809315fa06de2568309074603ec77288b3069a) (ReplayFast.packedGroup 6 0x1c1c25d871f29ee257c48b95d30cfe2f6438f895f122e07140518007029a5ba47a18e3307224d0c77089c8863f061c5ec867f0146117c18f83ef0e3e17bc53c445f800e05345f58f5d1805061e0c38acb0cfe028c60b87070e3e25544ab91e11156117c32395bf0cf64fcc64e467b8cfe061c56580a3182e1c1c38f89571156117c323921313b1191e33f87070e3e25548f080070c8e4d0c9648cc88c8f19fc383871f12ae22ac0038c4f24265b5a22fc67f030e2b2c0518c170e0e1c7c4aa91e129d22ea49648bc8830f19fc0c3845f0c8b12ec383864508a638ca322d6870179188e267844088bf117c0c345238e3e1c142fd8c3288bf028c33f831f07de2cf42fd8c370bea1abc61143ef92ae257c45589172b7e2fcc1cb960c863f028c5c8831f1d3617d45c986af17150c7e05186cb170d061e33f831f09761c1c2d080a3000e05343778f4329f21c7ca7b895700c222ac8e996b502de00d405d818713fa2b6218fc0a3000e2e2460393c117d60c7c74d85f518121abc600431f92ae257c45589172d6a387c067914f268502f625d870709364c3c38f94f707de257c0e28445122e02f20a6c007177a2e6c9cb8b88817b06bc7708b9c8147028c77480bd26b2077438c84d52a562bec9028d79029a028c311824f000e117c23b86e10a460c7c98092af248a38548ea8c3a8a471b840d685230c8a49d4ab1445fa6b2053437e84d50e32028c127822908be3f4c91886e70c4e1894a19445f817a4d64114871909aa4e040a686b5058e35e457d92050dfa001c18f852308be475471b92ff0f96191a22fce1506f20dbc6ac40bd829a028c00380bd08be2bea311d4db135248c205ec0a3029a001c05e871b15d6146435a898716be1da41f38e64817b02f49b144778dfa1b9c2cd867a88bf117c35486030e2e079c33a862300f204f4ac5859b018249d4957445f8d52180c38b81e70cea1344968862300f204d40d0959684cf001c5df40a3829a028c13394208713178c63f40a3814648141c485ef1a010e26bc7814d04fe4d641c181c5071225ac3a082450d9d0e26bc7935f0147053490284d50e3254ac9ac81dd2f1e2bec09581a1053e028c291832b00aa0a6423b8c990712284422f43898712178c62d43898dfa0e2462287bd24f111de23b87418bc6320223bc741048a5e3c9ac81c5070611dc367c4bd076e1c0c2248689103223d421086cf21dd11de0a6827f2f1e135438c952b15f64d640e281dd070604ac14f81a1014611dc5088c9a8e83053413f978f09aa1c64a958afb26b207140ee838302560a7c0d080a308ee284468b44778e0612dc22284771c6619fc482447788ee1a062f18ba288ef12dc40c8feb2271099ea81812f025606840f386a90bee099a1c7c1c522cd099e3018ab0829b11dc0a6871b10da0e3c1338b16829b11dc9ac81dd15f61e0c0d284d50e3254ac1969713029a1d021c7c71b08ee21b49029501111e386c340899526b2135438c824f000e48c41c784ab2e26125c948962713450e3e1c78a868d031c6c447847726b2077457d8783034a135438c952b065a5c4c8f6438f8d021c0c375800726be17946909319071e2d24963488f88ee4d640e295012f1e2654a5d871b251a205c578925712b23a6a436d35903ba135438c952b2a02093c3a9870113523f4c07686e724a21fec94642678be242620a6c5bd2e9a04cc36986dd03c60774196814d04ce00a22ddc453298111de23b8c850b7611dc4368b17111e26546bc8c4c911f16ec23b8b170e06295c5f1486d88ee16ec0039395112621b42f28c7c90db1bbc2f294c108a63382365c4530c3f257c48b8f6088ef16ec447889308ee17ec4364477912611dc1c185fbab7e22ac4ab86930c3d11de449888f0b762bec2fd84768c3f1b2c30f4477893e079c49e95bf115a22ac476890f08a6137423b920e927b1bac0038ac715d21c14349871f12be245cb848ae1072e13842218dee911f16ec003888f1126265438186811d36255c45595bf26ad224e2dd92a4907f201441f488f8b76001c58c8e9b12ae22ac55995bf15dd21b60038d7926b62b8a33ec46529ad16ee44785bb0cfa21b22ddc88f2a0216ec2f18d508b7724f4447978f0706540490285bb2f1e0e0c902897f1126266463e97551a8126664cc85d718f1266625c870307122dea449cc47192a224c655497f8e065e3c57d812b26b20a7c05195010e3a25fc25c83910bc617d47a18d2f0cfe14742c5497f8bc632ba49ec88f17c5226648691ef13b5223ebc783832a0225acadf88ab12ae3a6c447867d1aaa175c6a6488faf1e0e0cadf88ab121e4814a8089571d36223c68f4893896e11146b7488f90d2325c70f8c5e90f3114c57a486d9a96175c6a9483f8892580233ed35915f604ac14f80a303ba2842337c5e31965199670a8c912b9516ee68f85bb0c67178c68e45bb83a6117e2f18cf083a70edc2248878835f0e445cc40ab835602ac12141379dca393208fc5fb0237178c5674007826e047c0d783cd000e0e0c08d93cf14de19bcb6a895f122e387c60e939d079a001c1c1811b147906be1e6800707062fdc08dc3cd000e29bc344811a823f2cd401c411b807204dc59a811b0dde06bc1e680070cde2b5c2dd8e1f121a47849648be0823704dc01c8b35079a001c53787030e3e257c48b8957115619bc26094f703a6)) (q (ReplayFast.packedGroup 6 0x17c45674027822e00f4005800918f602f401381850dda12ec38393e5000e4c6479c40278dda001c98c87070322245449c871f0bd219fc362802718e9064654480bc804f02c40d492770476110c0134117807a0ae2040c1a91b5e02049c8851f01ca0a7204bc1ed23f900f62f7803c810306a4354860304d24e4411e823b090a039404b847a807b002c051800718621c1c01e8cdf161e114c1ca8117141d00f6040800b0012061400380a3001630c424e965119be352c25d803c830b06a43548daf2722013407287c7053a17da0b7c871029902062f78080824f1c0c093411b89722ffa040c00b1a9a046c24e800b0012028c0038703010230c466f81871a0205bc587939b195905be06981a92722055e196809708ca1dea040c00b215a002408d81a9272203c413480070146002c6188703093a1c6c3e7885f212a27940c38d0101a61f441968f4f012e0b2c11d92f701021ad46c44117822e351a08dc5ef02ae12ec383849d0016001c0b7873719ba046c79c416f80161a24b27877282af001c051800b02ae1c6c4078c0b187220143e7885f0f8647220abcc03185e30b4229861f1d35053625b96e4824f1a2479c411b8d26352206ec4651569002e57e80dd18da0374051811b0016307208dc009298a0664b0f80f9023503760048ad5090e1264a6281992c3e03e45cf87010146117c38384bb01ba04447a7827723c2243426f8387208e05ac04b946f0285046e7a7914e81bb50148ef81628013002455c4061848208e435a81c0806f02bc1d38465274e0b0c7268aa70fb60182004c0370012117c06e8707022212ec13b91e1121a001cbcf95d318a6175c62a40dd8e0e044425d8277116a22ac8e981810dde478448696b5019e255406e95d3000e31542ee8c5106d2277c62b40dd89761c1c088921681a7077c95040619042143201bc6470e0e002408884bb04ee478448680072ba63d32004c03700123ba201ec70710f100de0048f9500124a9401e81570236055c25d8707093e1bbc0038397006e4b1c4ea94b90d120604acc8994807b028c00382b90dde178c55f85bb180900de0ab84bb2dd2178c4878b112bd22ba2013c1c518e5002e6908e8719450026004889d0016002401e80270d12349a013c67f006a4f52005c00b00122272005c00918da009c377800b0e0e1c7c4ab88ab001200f404396d70302033c1b492ac804f00245e6400b8012028c60e4009801600f4004879b0cfe1a2434e8027071200d6058886a804f178c6384009807a002c22f8009006a1bbc25d87070cfe051400385e3072e3d74bcf89d5121a243c0c091e111e622ac8e882772d6a071403080cf01ba034c01b8689004e02c427e816508861194171816f038a12ec1238ca919b6350c67f8a5f0c061c5433b83b703aa205c145841e806f1bbcbcf890f11565ad406784bb072e27540c085f50bc619fcae18d34806b1a042f78035175a3a1c5eb4035af3e24348f091d1038a19fc34480370c061c5434e8127016200d400f825308ee39e46ce8d94824f2eac7438bd0806f507c5d9400988be00f4308803721421e6c377835309761c1c0a282090bc6049c1cb8f5d2f3e2754486890f032206148f088ab23a209dcb5a8a5f001100de22f800b007a25ac104867f06a600dc77286890d3a31d401a8c88817b001c62c40378dde12ec3838611028a178c09383972f3e2754486890f0bea06040c8818523c222ac8e882772d6a033c00495c314a500d605885192b32162c29f81a0801700f401b8035029a18bc25d87070c220824a7c80bd0e3e53dc0cb895712be3d7445589172ba6002a0a6c0a30a46028c0a685ef17e10536051826707de3d745fd8a791e9100d601b803d0c5e00d205ec0bd029900d60d786110bde00d2133c6ef0dda2e320d7c0a317ee0fbc7ae80a3185500de01e803708be12ec12385a10c22065c37781af04ce126c26f890d0bc647848e881c517461bbc0d786c90936137c48888770bc6243c5d7823f060a221c4e080b10a321ad41da8bc10b16133c73c845307a218eca4442678c2216840cb86ef04cd065e383820929f229dc38f806112ae257c45589172f3e002c24d80bd261e474cb5a83910322061405d89f715b100de01e845f282e168430880358e0e1c7c4af891712ae22ac25d94f7038a53e4104979f0016126c05e8869261e474cb5a81910176550c44480371dc22802005c061000e3d344fe91d32d6a00d40b781970176002a22fc0a327490da635a95c28573028c5fb403d807a18cc349803d0c6600f456580070146305c383871f12ae22ac15c95bf27150ae601e8d16853713041c689e111ca4c320c3c44506d1053600385ef177500f601e8187029a117c14d85fb0bc631f214dc03d029a127c377979f121e22ac12e80cf24b10a2e14589c105722114423829b1acd117e22f80070d264dd222fc49f0dde12ec3838e3329ee1c7c22181c512ae22ac9f1825a829b00f434f8693014619140a643ef814617bc5c6403d87de028c22f86470bf600f222fc0070d26301a1f7c0a307de117a291cbef203d0fbe05193c10c8e0fbc29146478146178c5c7445f800e0c7e2f18c04830f0c7c0c38bd90cfe028c003845f0e0e1c7c4ab88ab0c8e19ec63395bf189d19ee6ba80871a32064c6634647863e061c5e485d9178d117e2f78c14863f061c5ec867f063e) (q (ReplayFast.packedGroup 6 0x49ec569889f1625048622984d7079a223458b880f0d0a513c40b846502420ecc89044fd800e2c6c61f870b273511ee27e8007294e4f4423d44fd800e13f41e68d29183a2c046518711022a476456483b31372345434685190d6604fc7b1451994e2203c7b2450d800e4f4457f44fd89fa143423d8007294e176c6a7450d8bb2346a27ec0071a42529c6ab447b800e529c58d42a780f60a9a01cd5992c36562a00ec24d152d001e003801d007111de71c84ad055235dc3e2954e88772bbc66f9383177d001e003936c87e72e4c5d98bdf0b9e2e921d1ccd307450d8e40c94912dc620fa0f4c81706c50486232843b01d607a4a7740658976019208dc4bb0235001e1f9812108aa08241e6800714f50fce0908f1708ee08241f98afd000e1c6c3948a8488ef11dc09085e3186a26246aa4477800e2ae21f9c3f30243048457e401d803a2bf220fcd1500131784690400780122bf400e8f172f1e527400380fb036e11dc20f933f169e330c4a18c0a88ef132423d4007800e11da1f9c3f312d511ee6bb80c386120e84254924d092a320a004c0090412030c23bd36d083f002457e83f31e2e52744b543f38dde0fcc9ac81c50d42395a1f9cd6b27490fa68ec8b7280134d4c935800926a50f763c8843c875f0c14a0943a3a7d62b7a18fc06f03fd0a7e7438ce284ef08a4ace41df963e065c665419b8e724efa0cbc18b031e2f2a090c01d26a5009e77e860e803b002401389cf15720024013812103360f7400e80b1053e002401383a30976065c226841f1985048600491eb004d00d6b1487d907d1009e01a801d0012009c1d784c908ee477434a402780120eb40138035268604840ef938b006a4d0c013812103be130438383dd003a02c4004849f032e110c18f847b01f6059408890bd04ed0c7e260870707ba175c1f9867f063d11ee2f18cda87e713041ee85a107224e7a090c4c107ba1bbc344953502420fcc690431fa6723322013c00924d6002401a8027183a4d0c004802708f6077c18f447b89722f741ee4035801249ac14f866f003a00241d683dd0bf602c4377841f0c6611ec44e80351a4d11ee26086892755107e25d841e88ef0ebc07d9046853f00241d6801d0162002423b801d0162002457d935902560a7c079816a80ab068405886b50a3e49dc54c82eb00a911de2f7816b01f630aa22fc1e70475107e2298196824f0a7c2bc401d8bea007400489cf024d0fbe4248676824f134c093800922f23362093c1271a2a0f7400483a30976114c0578196824f00249008c28803b107c1ee85f5001249ac0938d152686007434481df19b1049e1e68ca7024e32fc68a84c109461c1c1f7965b02424f9a093c6ef094617ec65384c11a2a049c69c8e791a79107e004926b0bea1c6c8f68c2887e700741ee43ef8dde1c1c38f895f122e127c505930f08a60e449a143dd92d64d7400443d1875a02bc2358dca806b1a9c01a43c38d22196a1c4c6fd24650e0e37e927886ef1154510436989964fa2165c4b11491053624d814c8573363c6fd429b88d63792145c6f32a8109ce24d88ca84db2dac34b426781e622ca11fc4ab1021030e1e680c283bf0f34537417d82fa1ffa0eac4d3129103be1bc80ee81c7154c0714197893e27720c8c2511495028e11389be804f48041c140098bde028c63d80090146009a004c00901462b4a013c5e5190100260048027023e028c2fa8c7481472bf42f78009004e028c78a811f8d6a219c1d8846d017b0644b4240a395d6002422f8707076211b405780a30dde05ac0b480cf02225b5c45488ab23c2255c139871f038a4a72051c009004e361411f4081a2d2424a013c027190a0204013811e810302040518027017a075425193e5032d07560138ba68147028c5fb8027804e2bf20cbc6eb0326065a0d7d2ef0471064605893fb2edd021e3e18d4a804f002401b8009004e19fc0c881d5035e2c140ef846d01620f0c04381ed097e34120efc69d1a71021e377870706ee09040c081c52dda021a0eac0a3187206be34980268323009c34486931ab5009e00484c92f3a009c00481d5014600240138007101e4db40d79689076211b405781df2d1212844ab895911d6099c43b84bf032220145f1819703020dda133c8ab178656fc68241df8e0e1c7a0d7cb97187206bc60981d588c636d42429252835f20140c984a108920edc1ef88ef11d60ec423680af121625bc6208eb10a6a210c2b58c28832f1c1c709871e832311241db83dc830b20146a5415797ca2f8c08b8bc2804f17bc0048037004d0206004803789925e72013c0072d120024051802701021c1c0ab871f0bf6255c45580870302352c6ad94651a0a118c01b8cb7098202bc1bb415797c62f940518009000e009c04081171786494c23183b12812527cb448bb505362f82040cc390bf62e5a013d68918161c1c5df8ceb0e3e337c13689571156021c0c096890e36330c2318027006f3b9401b4027a6861304a7b8377038a02c48b6400b82e6081a004c185004e00242f88b0080130024005819103524e44078815701021f1a0abc0a3004e00240c881a9272230741f980d302ad064601380070e36203c538885f213d0616013800b1a35045e4028449262500f62cb8d20804f045c013803d0309045e0138117097600f40058007159a314cae9890d23c2386463b41858bae) (ReplayFast.packedGroup 6 0x30a46f48c3921f20e8a268c453072e127425d870b2112446c5078c731a0a34e408881c50f4a204c40b84d086e7446c7ae8d4a82af01542858a33101e2e5c25d913902ae2f8c488887706e5142e5df8a3318160e5c25d870b2af233a4486890f0de6478445596d71c02033c088925889a302bc23281692c2e41420e9c0790245015600381d31abe074c268849b0a160f3ca22940d19122f946848cb926b22bec4da8d55120607740958783121e177c09d88eb1a7a27fc02a8d5a8a17114c5f28c3d0e222834210c90f115656fc4db8d5a83a7001c0e990e717ce322c42f84fd187e2354685842123d632ea210c3912091074e268850b288a1c4ca06842126b207144db851f04e632dc0e98c988a3f243448788f3126624ec7798d048843382c229849b17862ed49ac8819076e26d40e2951d0841142e268851f0a15148e30c8a5d0005147e38889b70a3e148c5fb8c3903a647ac609452391aa446c68291eb1909147e28f8bff187243f4139451fa23632dc45c8d528a1713445d38b970e2226dc4078be302ae0dcc4bb891704e647ac5da4373900a1a1422983a32bba210c5ea88170f3e1adc232837289fb5e3c8f644d1800e33b45df8ceb093e13446059445281a4d6457d8cc31c16323c67381c50222206422689b507221f5c43d44d198b233ac46a8cc323d6323c45c8ce6883f1be44a043ef90921eec1af43df9f26354a1cac4d31b8e208c326438f8e1e51ea1c2c6ad012d0a1e14383739bee34448b9883323890a1e401894d1a2246dc41c917484f3212c4118b5a84d34c1475b85710aca462a0acc007101e45fa0a8c15102b239c2124c71507dd061e74c8159208905be22286fb003a530c4ca414d87222b7a08ac0072c850426402816e803b042400e8115095e48d200ec007029a042408a84d1240600840e2801d050e12bc13494c70a262c6c6858c8b1aae357440c84b7089a12741ca870929221b7c26d414d800e0424a6393d10212531c08a82870299007608494c7095e045418489c3003a14640a6c4fd0a4504260848aef0bce339a090cd1b1a46348468a81210a66142c8c041219a2a1a0c691411798da1f0c68d41098212529c090410982421bec50f81090492126c2298117029a341458b8c3910320e3a0a6c115030e0e6c0a68c13135217cc680414d907e515c0a64187822a2be4561883f096e270c4bb914715a5045e24d870b022e061c68241178e16114c08b8af9073628546814249822a33d45808d23022e30744d481259a36176c690410982420924325811502420424229812509360dcca22880f0a3e0e5413c94af18de1adc40b8d89070a30e461a8c29100a0f7a1c2c70b097628544098d3484f30e140848121288a114c4078279083e30e213cc109022a114c24d870b04f10e1609094450212192c08a8453024a203c28f87110df63a7c27180cf030206641c28c39100a236c7878c3108ca26e407696451852510c61a853322c50e160848373022a114c24d870b23ca31cc08881c509960b0c33e92bd0709147e2298c85083f20142329056824b1c4426586fb049a12c4184812523ae476493d92b10032183c28f86e68213048408494af18de1acc35b8d891a42203c5388d1507bf14cc8d74109824209240908109090a121c38881150996511437d864b049a4e9c16184652bea10e4a41860f109221cc3734109824204541ef83730e221bec3258e9f09c606940cc82c308ca57d43078263018a04244dc841e87bf1c4429a4279890e121425d8465293e09e41c38e2a86e704842cb8b01288a2b0c569845309765324488887706e652bc637867f0d66205c7d043738242165c5809445158612ec5698453299224348f0870b022a0dcc242848704f3132c1618465086e10e40e28849245609e21b9c121288a2b0c25d84532992244443b890f11d6126c388811509961bec126826909c6223458b818107be57741da8817092e4ae423283728b2f048438881150a6b132c37d864b049a12c4184812523ae476493d84e32562006430782630a3f433caf94121800e04849e88aec82430454a5d8007022a04844e18d2916364a34645920526b2205c1ca8d0b038a2872090c47b000e30fc69484bb0936114cb098d56822b04842228115298e323a08ac445294e1114325851f0a6a1114a638121199e302c38581150b2e4764b204597a98e17cc66f4535888a531c0908aee8a47001c6c78b148a27001c69444fd800e4f4456089e715ed1116003851283c750c496184831c9104860908523069e51140f184fd1932328c40c849b088a0e3e25b839b09b624341c793588a47001c65d81e38242078c325851fa6b2077426a8afb0df61c4c12692311c5e536c06486e70ff6268c30741e389fa04840f180070936135c1e6920526b2342c66681c51032251c47b89110c79146600393d083c70484003920526b22bec6948d0b038a078c19084bd076e112440c84211aba23cc4b6883e89fb2b7c27e847b024251149ac8af90722071485c44fd824211ec1a78b0088f7001c58d43a38d1a4f22090c12108f62ffc56f870b09360e8c8f24121824213f42f38c3489fb048423d849b0722046c92791e1121a5762090c47b093613f456183910936135c1e68453243e2be409091d729b60ecc446880f2931048624d921f15f2133c139891110ee24348f783910242)))) (q (q (ReplayFast.packedGroup 6 0xa243588d23051a30740e681d51a36002401e8bcd2b4e4bd46e08258807b001c004818106ba2d9c69382891a521ac4691828d183a075468d86f1039a17fc33f81450df6515409081170f9e142452a861d126e24bc1b784af04d600f42d6436f94e2286c8034009800e0d745b38d27051234a43588d23051a30740ea8d1b028a0dbc5e6800928aa04841b481170f9e5b3c6678a7106e7063c7d9436f831a36a412c41d5800e34a43888d27051a30741ae8b6705121ac469181d506de4cb20eac007030234a43888d27051a3074385835d16ce073414486b11a4619fc9968373179a1bcc0ea4373800e34a414682890d620d740a2812101f21f4c04a858302d606fc249816286df1c2c0e6867f298a2f34379818d03a90a360038d271a520a243588d230bfe0d745b3871301fe50345e68ca3048a1bcc1468afb09aa4d6469087090bb2346c18d8cf5182212f41e18595127e251448088fb08fe275a18dc12b0e3a093c91d81ef0542183c04d89b11be21b9c3d88b08851b001c18d8d288513001c6948289183a289c12541d593ce33d40d884710982551cb868ca31152110c8f083a703a909660c686f30d0e17fc3858247051a169412c4289800e349c1ae8b67039a09bc69487110512205437d8d23179a1a1c0c68f811f86569c97a435d800e34a435b828906371be412542e38d363cf20d8c70b039a1a1ca999109105a554a090c0071a521bec97d80071a522c0437d80531a4e1adc3588b67036202cc09041b1800e348c07f8c1d0e1634a41238369298a333c538880f1a36063c6de81b11f5104860038d2916021bec02986b10d6e04840df80950497346c2ec8d208243001c0c080ff183a349c5b381cd1a461c2c6948b01048e1bec86292f5199e29c440784551ff6373c7fb812101f2346c0d8c6f10b450486741816b1de20b8c1254009800e03fc60e8d290df6003c008800d0362349c0048d1502422c0419680a706364cac0b58755199e014402781a516ce14040e68a71101e11547788ffb1fee3a0c125cfdb0b52290416b8fe4824306c469380ff028a00745b38501183a07340a28d212c623cd2004c12100122c02090c0070242152c0d8800d0022003c694832d0eaa4cac0d286bc8243001c2a581b11a4e0034008800f1a521bec0048b01065a1c9c2a1875526561b7402885bf024106c60038d290df61c3c39380071a52092c0d883688497001c69486a51a461aac3568b67199e29c4407818f1f12345400680510086092c75d85630a9a3b5494a8ec48497159483341b382d6058c1d3857881ff001c694824b03664cac07880ff024b049458041b3800e34a437d824b001e003418d93ef0e2606040288043034a06cc02493ad1d3e120c96181c506ba348c5b38ccf0d7a240c2c684550cfe1e7c1bb8975114e087a1aec0071a52542c029866908de141c5388d1529e24572125c0071a52092c1ae8d2709aa4cec1ab80c90cc50d76003824b1a524fbc38986fb0c960d7426a933b25860d5c34c822925da044c3e98e4a86bb001c1258d2927de18a426a871326761b341ab424b800e348469493ef0e261bec995836909c624d46678483050a33d496180c1038a092c693870906c6348c35883238bbe345215fc69926b10a2600392fb1a510556a068e1682a7127c9e1954882330aa4256921d1b6234c2071d03702a63be2048c0071a6501a6745900f0062409417b82fd0f1201a4825809101c6172479f40e3a01e3a2c08883870f1200c46ee8dd90ab238841f68ac5269e249c0a28155097a4a5c77c80c116da414c3af8b59054a0c1419183b70fc22252048ce8b201e409417b82fd0f1200c408c80e30b923cfc048836f0b96415208cc5591d15038e1c387891d16017c80780311bba3764047887f10fa4a5c0a082bf26ca0d4c25e80e30b9641544c190530ebe2d641529307076e221c47040e38f123a2c80780310b9102460a28e8b027e02440aa8ef8812342ec9bd40698f12017c018855302323cfc0718d9b1236248c0a08863110a0afc9b28b53138a02441a9840d0c96051410480692bfe4ef47de40e382323cfc2a987650f12017c0188ddd1bb2038c0a08863057e4d946dd8b53097a1c24144808f0fe621fc182925b252e145415285ff0da212841db890885131e242ed8dba81c7154c3b2805f006221f445f891b138a02442e982a50a2a036c18b818f1df2038c7bd41198aa61d9402f803112f20dcc82a851510ea1e2c2d0811910fa22fc4e28091218e174c152814504123be418b818f2d7e3dec0248f1882331d942a9803106e621d428a897920aa1e2402f82891bba37640a0886312c60afc9b28dbb16a61eb43d784bd02320d742e885ff12c2414c3f986d1077a0c8c48443738aa61e2402f891b124605044318885057e36ec08c89c481c701242a98ddd1bb24ba41ea85a11f7a366c071806912350da637d8dcc82af1e2c1b44055800e055c6af815700aa0c5c1b9871117ca33ac61e84bb084244e20abc05502ae13f400383a30a16147c268450b800e0e8c285845309a230fc38584bb093a2834639890d038a478470281111dc1147e61f90891a15142e0038453187e32ec2e78d5689a3001c5f343a3800e33b20abc055062e055c1b9d445281a4d6470d81dd09662bec26a824f092e588c332415780aa1c44285845302ae28cc1b989b909a2) (q (ReplayFast.packedGroup 6 0x323a149d5010507503465c4265a81a177c659423f8976429210dc6f70c41067e22e89f082673bac791821b1e5103f639c958880b3016402f8f6880433c3c618401d9b4e358c1058dbe802b00542638717258607c4a9590df069e00841408783065a001c00e816a80430d3c23d8015069e08fc6a2401d80860104b894015898e00544ca801d026600849ac8e272afd008609984c70956067c95d8309004203f4141877f01d60a4c153419f833e04cc00a8995003a2bec9ac807506ce0a0c101419f8266131c2559335033e008613580210da654aa0cfc315009209940cf835484cb099418ac133002a265400e8ce50e9e1c046124265802a265400e804906a24bb49ac4133a6b22bec00a8995003a07bc0fa886f16e60d3c19081332e2603ac99b82648547414c74a82171f09099635d820508b616ea099c1f5064200544ca801d03de21bc5b9834f095616ec2d682a2802b172457d80151f3204cc07880e50f060c541414015898e12ac132826b0da65594961812b002a06947dc45c9898e0d3c25587590b92099413586d323f25594961812b02260a8c021800702d5172607880e51fc10086132826b254e00822ddc6bb145614544b24283898e12ac1268283098e12ac3698cd119c910ee17484570a32002421d45ad818e37f2189cb75062600a221dc4570875165e15888c2808b12b424b8e6d008a03cc2cb45a5a0f23a742a9906a82b3217c28581588b471fbc3f487f12381165e24295148b2b1614023852c8a6b127c853451f8e224cb2003c00721cd145e0038b2a8a2b001cafb4511800e2e52286c0072c29142e0038ccc8a13001c7284495800e341a249c007189112260038cba88ff001c2fe4447800e353a21dc00715fd10860038cc08833001c67d4415800e33ca1f6c0071a150f0e0038d5c877b001c6434395800e34ea1c7c0071a490dde0038d5e86df001c613435d800e306a1a0c0071a250cfe0038b8085d3001c5c242cb800e318215dc00719150aae0038bf4851b001c635424b800e355a0fcc007194106a60038c3e828f001c69f4139800e2c2a09ac00719ad02de25289ca811b536c0d480d30d6603943e8940f0475019eb2e91f680b741fc80a905f0e6a3e02011d5f300b60e7c1618067011a106401181351fc1008e033854b00b657cc1cf8317004602dc17a82e906964eec3b881390a961fc477b9039201a16a45504139a02e40fc7808a0720c102de0118465058657cc1cf805b03aa12a4184921d0832092c156816b016d045e2c881f90b1902de24287d9052e0cdc14892f700ea07fc22c93ed022d023615580ad0495008e161805b2be60e7c0468dd30045028e288905a811b0b0c1cf95f305f20ab40114067873e016caf9833f00b657cc1cf81d500ce106487a84b109521254184921d14ea0b0c09c834119f20bec17c8465016e04cc7a780a3011a181c12c884d2ea6217a051d73104b20be42328849109a217c97b972f01460ff41ae413980b657cc1cf82c306960ab4146839f00b60d2c94d95f300ce0c2420c813902d657cc1cf805b06960ab41654139899604e4aa280b6827343d42af81391c7a2c0a033c4192be6016c1cf81d509621264242831705560d2c16193bb0ece0bec0548b730076110c02180a501061dc43ab876f0f5e2d2c01590f506a610341b78623072a21244ca8289028e0e3c1bb90e116b222fc0a09111057636640338ff886ef367c28a891b02820ddc4b190b486ef0ddc85493291fa90e3e34388a286ef3eb48d2873521c9051e85f814716b222fc463814125320ddc2a685630a2e16a4793437786ee460c7fc932922150dde2ab936522190dbe981800306de5604822436f8fe241bc7809061149e405a1aecf830fe23de2125c24b06950cfe3c58dd30f550cd609a841485970b0c1748022851b1194011428985122aac1468aac85130a245e785e117ad0a262f685db17a102360de808d0d79096684687f1209107e635890d483e73a741058f8c822f203c400405b822e132c2588309049a4ac407b839f2be6106414b82cb22fa0ab402d876719f1045e20c80c12be629d41cf82c3062e096425484ad067e0c8c17d82f72e2211945b98117026203cc09d81f90f5207ca0fdce9d1316420a0f9c13109121f6414b829125ee0f240f98113101e07ec2c08639109a3a747c68219210507ee308854b2a0e189c4268bb883f312143d5923d0ed607e40fd839483f343d424481f910be212442692f7022605ec37386f70e46000c3ef83fd1eea3df47bf97811f02111c7bb41f983ca282499341e58e221cb40fc872a822f0c5c20c95f304b212a42568345067e0e7c161832305f60bdc08b846516e6110c24c80cf03ca0a24455890f09c20e6c58785d9206507965ed85f31565045e5e6850d24d2012402684650646122453a82c303ca103438887d9052e0a4408b86f72b45045e0ef8a71101e045c7ce8fb31cf63e6c7db875d0f0e36b20f2d269009201342328b7306461ea487a81e4864703040ad95e483cb333c0f28d14851b17b42ea8aae8513578c21d4259873e57cc20c82c3061209640988fe284b30304bae95ed24d2579419a82ab04974eec3b382fa83ab0c24aaf922c82430eb49aa40099a4200241914117837a29c44078fa8807b1aac1c74009800e34a400486ab0e1e51ec1254009800e0d745b38d291a4e) (ReplayFast.packedGroup 6 0x4342c6802b00960b7c3e78e7f0b762794988820b011e21f40a08d9920623ddc1ec900a8bd34a1c94445a58bca13141d484f307c6365c27e84872e8613d47a392630bda17a494a874d0b4a2a422f4c16b0bd204b4086804b281a4cbc5b98f1b2506157c3e785bb0bde3034a038a908bdf3eec3f68fc48bdb0ea426284f509e6121c1f185e909fa1214a0680a51e9e17b4a03820128b917b626284f30e5a121427a86bd297a4e24ad545e986f60b740b445e5898a0ea427983e31b2e13f42428f4724c61794a0680b3143205a40b58201025a0134014810d02fe1b6c99645e5898a0ea427983e31b2e13f4242940d0bca17a477286f9265a00a4a4786db2d2517a62f283e30a5614a439e8739280e209cad545e58752178e052804d02d5082e7e0820b1efd13f626283a924c65d0c3a681bc881320145f140bd8d6e02f482343e388c20ea4a40949f09e90e2640083c903fd0d561aa864e83bf1d94152401b9926006c7b982151f3d065e0ef8197176d0d5631f805123d10d2e2338400858f1f84821406980d2413206dc6a51cce589ca2840d981b2036c5d342a1895a0d2c2048346848b1174a3b403b81f63d6a003d78f0076217c08793630f2613f421d871909aa001c12781f9224a091496987dd26e658d418683e2848b00ec27e843b10be07e428984890972043c3ea82bb048a2932003c03b0a260e1c1d682bb093a001c1f6885f09fa10ecbc78ddb09110916874890c800f0eb415d92050076001c707851309a23d7422382e926b207bc5af8759101a057c0ae838710be28949b183c310420e2493682c707ce4bc42c6403b80762bec263871926b25e3c4b8843510b607640f7824b058e26c41aa403b86c600ec12282bb058e02cc7d3403b87622bec09593590e32131c1508461014a178c6dc803a8bc700440538a10897b0eb491b4245af1e12242638f05058e0054268824b15f604441f684bd13b6238446c9255088e09143eb838d062e5e3c4b893590e320514127800707460edc4438e0d1c62491405989b11c5a05ac6b6817b0f824df4a9c8e248bc317848bb87eb22e117863f087e522dd17762ed85571d95176e2eb856d0aaa3b022ebc5710ade256a2eac291087115f62be94248ba31b547aa45cfa7da014c29645c996ca2ddc59488b9168116ee7e38e9504163e122d6cfc504163e0a292cfc904163e1a26cd15b0b523c8a10ec21d1f85083e73a820f041608647e1420f9d22083c73e448d891a06a212dc4bb2d6a096c0678181225e058a249cd8927e2140a246c4891172092a239c6d7273111a602a8a7088971b5c91f43cf94ca530a1b2c6f92b5a51ea1b1c24b06ab1764223430b8616039c066859d1b0d0d4622a9646869f1c442468309061a29f487b432f8df20a9a190d4c7012a2dca18dc85d25990a362578e9f06d22bec1ea935883bb0774146839109250b1e0b885df04950ace23e8473145e0d920fcc513072212220eec38d072e07e2093d14d0fd64522045c05f0115013e02781270e321354bc7920512e20b1c9c081dd000e370a0eed78f024e52848f6404f824e1c6426a8afb26b254ac09581dd281e13f402784691741013e9ac81dd15f604aca0787792f1e48144b880070566090c02782f6856711b427e4127862a0c6c0938afb02564d640ee940f2a020f3ca068713237a0acc14d86fb0e46015451d949485671c4c4db412795f604ac9ac81dd281e5034093944512e2540426a83cf0e26093c5138753065626dc9c0822900aa05ac15983210b810ace197834f095a0acc9928496869f4d1c9794321a186149439982fc86370c54004429ba6b2077457d84d5049e0a6c6588e148537093c8ea87fb280105c60a383151a2a05c40a3826509720e4457d81110e261354a959359062a0c8414d86fb28aa431490d8cbf12ce24348f7834f03ba0c6c196932a869f2da44ed8b328537051c905832102e2099425c839115f6044469a87d719fa0a6c63a907713690c860b88147288a2dc20b8c14704120d3ca85832102e21af49f743219a6a051c1a7826509720e4457d81110fae2f5424f832109be24348f7930718e90d3e67e81472e1e051c13284b915f604444da890d23de0d3c5ea945506a234d21a7c14704ca2bec088834f1a6a12e448691ef06a3276c63a429b828e50344b89455062a0a6c5b8434f828e4d640e28321093e099425c839119fa34d422585d909b234b44888fa7144e229404195c68643051c3ac8713099a4b0c0f7813b267604ac09082a08537540414d805486370f3c38986fb090206943c19512862b5c1c882885d2b560a4e335872c85074b049d095aa84cb042442e940d19665d5c1904109a81a042413282818e262052084c109281a32da084c31505060a4ca068b4300124d640e2831b281a2ed4a85940d28aa0a046259319191e32641cb818f02110c6e24f964c862b5034659800926b22bec38984d52a56192c3088293281a177c18a83210df2289c18d9013298a2ed45a18e0b2a990c862ec8cac862b503465342a7899a4cec38992c32a165034513831b0d790a4e1e7940d0e26540457d935902560774093940f052646f442e82a7102a29a435b9507193a1bec028920900a90a9ea06826584ca329a149c29304ca4d640ee8afb0256503ca068127038a54041e79445194e326465986b72a0e1c241b180512412))) (q (ReplayFast.packedGroup 6 0x11e62f580c288ef3f2c7364423884641043f8908488471fac2114475858e4102211c7ef207d0f6e843903e87b3080428b9002871f080428b8fec83071dc40c1437183ae0e3a1b7c35105750db629980c286a3092c7438488832f08240cb43478316063462b43418b2a14bc07c816a866312ecac342e3829e052c734429ba9e23aa42ac9154852716441ec80c2851313642d38f2084af16342af80c2848f2d1c061422b819e432a0b8c6a3018705c40618d14829341a4aa341478c4a2ff209cc7e52085030e0a380c327da11e40a340c38292030c263829302720a6c5ea8b711a7229b4a588c748293051c09c829b101e0d040de828881b7062c1a840c388ee0b8c6148293028e0a6c5ea836d09463684adf818b08aa1b2437a8d3904ae34b4067822b016e31d4254836f194e13141d08309249a05241a3829906620ed41ed88e911de091c4538cfd0846030c387928701b50dbe23b829305362f541b695bf1a7211540c58c29028e1304b238d3d10ba501a115c47705260a6c5ea836d1b421bd469695bf1a7211540c58c29028e05c41b784c10456591c69e436d85c6336218dc74916e50b8e18d8c29052604e414d8bd516e234e4aa3818d14da11d42388c7506da33f4171870d1a690db60a3885d1cee329c4d983871cb634d218dc31b06e2070a18dc1470636217467e8c290272501c1b6899486372174015942c85270a4c23b88a923c230a469a814702e24b24386836f2596369467e831b1a790a4e0a3970710ba56ac149847990ba04e40f2447782722dc2217c3ab05525bc2211c14702720a6c5ea8b711a7a1a4477d81c5039a5c1c614428993363e2209cc139296e04e41b88289101e266c84f4139827250241b8c85d028d0a6e14d94a7028d0a6e68a817186e20a6c0b88c29117234d220cc4b91132387a1fec2b313ad08ae388822a86e30dc4653415388ae054a1b8c419161a0dc41fe89f31a69106620c8d2d028e1be4211837109760ff45b8979f2986243469e91e11c0a0444a744423828e10641b884bb07fa127422b90a71a5a34f469a839727da1c3469c894f141e054c67e811117aa485456a441987fa0e5c2d083fd062e1f3c3e190b6841b35c423c820c86e30dc461441f7849e1c4435292a303e207dc345922e87fb0ff41b8842317aa30a40a2816f07362dc422b841909c1108e1b88c2907fa483420cc90d23c24dbc69a43fd828e0ff463a945516190ff61fe890f17aa127c1b88b0d18ea30a40228a0b08a633621fecbd5093e0dc40a388ab161a31d4614804519b234d4adf870d1a720ff45b8894f08a2262467e8c73216634f21feca33028d0dc60a3940d05372c342f38d3484ff2bec09587130b7a540437d827f0ea60a6a1b7cca71a2a0ea458643418302508c1fe40d9955203645dd42dda6d22b9a16bc53b154a2af2168c543002e006448f42b9841e2dca144c85d281504b61d3812c850b131c389824f0df221745be866084db0c24256847684571a94a3d40cda4ce033209ac52b2e2e14a202dc285085e04d411582dd00b508ae38a807b12e236740bd81fc80b708ac217807b05ae134c09a8289265e49f40fe801f25c6016c0b4826d06de041497d8e3d0df22dcc3e7971525b109b600f84af05725afc278405b89a608ac09a842f00f60a240fe92e302f6094400f927d24fe4cbc142871505a20b5c16f926706e24ae47368f8f0ce20fc41ec8591068205ac086947b2bf24df4136805a851308ac21782850e2a134c09a82df049e16f457d926706e238541f2867107b2164409c87150b7a4fb49f7947b16e634e434d8f81031a0a221a0c4d3092e481c257844528f61f3c5b9810b25b238f4b8a422b826a0a1438a842f0456132471a82d724e20d042de8444868310bc2648e3500f649fc0fe825106de499c1b88f4510b108ae09a842f08dd04d6142871505be10bc03d82b7038a110c115834105ae11b423581350ce24ae4933836f27da0e56407882e86df05a4737847a826b0f642c895010e2a04d4a6193ed0ba21bec6148673102e0dbc6778d0f178a22f4662436fa41612ec26e8c73121a1c34479842319ed0d0638a82b7250249946ce846d08d6567c1ec85d1026b0d0409a89f908310a1631d82df05ba1644142807b085e4a9c0e282d106de1c441ca820125de11ac4db947b101e14a402d86151a710e5615b817127de26549388cfd088620642118d1511ee2444905970886df0e542178419038a110c15b8819084623e445d836f02e204e628c813886df37e41b7430b89a6521a142c2df05ba0f6205fd1f50eea02fc31c85990a55099e26484bc81cf0eb40b5816901ce35920dbc6fb2656138ca7d806d0509011625683ad04ce134c0db830925c63d3c1bd830b058a004e00980448b4b4d6403a8afa89fb075c1bb44f3920e092a200c0cb092d0c0e9258890848f12fc12388ff060610720d3c1a7095e52a4200874704720394078848b00f63e3a14bc4d3052e4c2a239c0c90c610f662ed85d70bba3afa1d4c85d005505fe05290f2825b3b946d5832b26aa00a2047c5c10c6a19b2015c3a909ea11b426283a909e61214a0683e309fa365c2f2802b0df24cb4a4784730db608042df817f065500ae2f283e30752131427e84f3090e5d0c27a8f4724c650341a9814516e616942a580b314321cb40b4816b04021ac40968d37101e) (q (ReplayFast.packedGroup 6 0x43c1d681530bbe32020a9c10f07b61a5c313804f15f6044426a82650e260e1c03b849f0972115c0b884db132e243440b91ef263a216a087c6270d2e0acc144810f0df200f414082a7075a2bec0888265070e01dcb3b84b908ae136c48691ef02a62e9c4ed8be082a712e422b84db121a23cc0a982cf18fa317464487d707f90b3e48691ef13b6354a087c6270d2e0acc14483ad2cee0a0457d811104ca12e41c38b73021e115c63d84db121a47bc4ed8d4102a62f5a087c6270d2e0acc144810f16e50a2657d812b2a021de435b80550356525a087c3ad0d2e0accb3b862705022bec0888265070e043c3ea92b3097224348f79307174e054c642410f8412189c57d812b26b213543898e15021e152414482f108621a0c35587231822566c2cf42898c4e1c4c2d2978f1c2a0b3c140815d02be1a5c1d6828907ae43542de858105f90a263e782888567189c1408afb025604440ae935902be169434b978f04ca1c4c12783ad0df64fbc74f84f104fe4cac0298499143602dc809825724760a9c1788b0911be2dcc3e7951b05660a2622b84d90b560a22159cd470fae12e41d6838708ae31eca648e3f1c760acc1f5422b8f8608aa34ec713099a4cec96181ef1361148639d85210b3d0f5e02883d68d332e9c3e18bda8d2f0ec400446218c42215a34ac3db21191a360c6818f17111a2e5f1818b0d1333a40c68bbe868f0d1c5d34653a0d6153483c455b87624342279c55b0ca51376bb693b31bc1113622690610a9a41ba226c5630aae4172222c9b303f307e4824411986c6111428982bf02321164428805482330afc3138513089a03ec22c811900a9113615f920503520aec28984f309110db628687cf03ba453215fc43b057d001e0038444857f13442228459000e144c17481a909ba0dda133c26708f50a162cd93ca84e706a40e583ec83ef527407b8a3683eb1d2c94893148123024423d40b78e3a23f4481407796f21a2403b8b4f16e60ba43a4978f0012289c5bc8b4308a62bec25c827307221f5c088890d121e0acc8f788eb260e2ce415f8b27241e2dfc35885de80ef2dcc17486f90e3213543468077170602dc3458aa32f1e28c434a8b79168607d438e81ef054e1f5c1c186b1130249141b683db234502de1748a2716e501de3468b3905d20a34593824f16e620345ae869515460a145b3844d2b9a243c4558c21016e2dfc0c086a50c0607dcacb8076850b217434284a705091a565ae82e9051a2c9c3468b39094a2dcc3a4978f00122de45a18e0b07222bec4da87d720e91a361748b730d1a2de401e85de8d1b1a54308868d16e60ba437c83ad25ba03ec7ad86bc8d2b2dfc17482810d27177c5bc468d95461a2e2f38b788d13179c55146879ee205a218dc31b05d11a1637c97348baf2cc42eb8b3a8d070bbc149468180065d64419883120f519f62fc86b70a3119ee75e854d1d8d19de16f82eb295519be2a68ec48cdb38dc92045f185fe0c046bf85f08ccb1ab492443f987f20702330d26b057511fe38792a2827b04fc09e80752e0d0fd61fa847e8cb70034296465590be4322329d0610ac241ea328d42528ea05a2327c04508f5193635b86008c8f415474b82111f91191676a855923491906b6981628c7f177c5b0463d9d16413c1098fbc8c672234546880f1f1118c6280968f132108ae190826b08ae08aa317c5d917c118a67ae84d08c4f0ec400381a90c4e0e9c2444627875a0aec27980088bff1434ad0433f941217fc19f461b893a273230ac6150c3518867ec885885af042c16b45518aa241bc83d854f20c1156e2b1856d20bd15462a8855b0ace41722a8d06d0aa2417a30fc61f0aaa15348c8461fa33a15848c3461d8e1e17444f483ce80ef1c3c03b94508c331c444dc454ba2d645742a7916288ff152c23f45698a9621d229cc54b0a7100062a580008a6f152c29b40c38ad2030a2b5c56b0185159e2b380c28bbf177c06145f98bf2030a2b2c5650185158e2b180c28adf15bc06145ff8d1a030a2aec55d0185156e2ad80c28ab3156406145578aae030a2aac5550185154e2a980c28aa31544061454f8a9e030a2a6c54d018515ce2b980c28ae315c4061456d8ada030a077c39f01dd0f3e35683ce8bab133c2ea411988d604620cbc197163d17962c085e4885f119c217434b894e0d2a278c4af09e1015626b8054866b0cd4ba8412181e6048207fc01501fd17f61c6889e8213042400345fb875a29fa2fbc009160116563b58594862b0c54003426584ca001a250c0f3242103be26980ee817f12848da40778dee1c3c03b860323d21e643209289001a02fa2b0c561018517d66b984a3037517c686182568bdf4d043018cd48a1f062c25f81cb0a1e1b0c495450f88aa0c0c363882b0a1d17b6749814f1e8106962e880b103724c840d2852f24c117ae8a186530ca23fc2291c5232ecd17965b986b3256d17767f491430caa44ea2edc7b90dcd022604480c285af1f3c16b80211e05175e5988b2e8b47168cb0445cf8e5e173a16ec79d00fe1c3c936415182a240da06cc2dd01b10b8e17195611dc516fe0528099005116f6121820516e5164e6f5859f01920582292c5251d2d16461d6813b1e9e059a1edc7a5018504e61ed87f10271157e3f890448a6703240b344dd893e5e3214dc29b0185128e00f8019028509a613485930185) (ReplayFast.packedGroup 6 0x313c22b811ba7c25b32072c3870016023c22a80e507620eb463640e589362732047c04f075a2fdc040804f1816189c04083ad009e002c388864b041203943de802101f25314a3d85c1011e4aac35e858302c60e9c25140e58d2e02041d386270e220eb498c800b08ae1a443258209009e0e1c5ff811b12ce0c14865890d1222033c8f788f310ee3a7c9958973090a304c072881500f9039661c81bf289e4bd40f44081809e020404a80cb9fde30c2040c62706d20604005838b0d2d002e0728627009e020400586b700fb177c61a400b8c4e020407286b70d66002c37c94c3009e0eb40658721030a0934190961f15aa531407c8383090a120c11982350452296c0b1859b1e9e359421b807d02ba216cb808fd10a590616040862701ca1adc2ef83ad0d2e59dc0728627001602bc04086b30df2530c1c38be11aaa354c11f86f32d22044448789f502c503961d88009074e2d0c0c280e5120e2de20c2c3ad167103960278b2c8197189c28f800a811b264c31340818c4e264c005c00b0c4e2dcc0578465011a0c8404086b70d664d14065825705b61adc3889697099e09dc39940cb8c4e1adc0578385075a032a040c00b011a189c1908b73015e0e1423291f1292e49cc8fd81810356071407292c504ea2a2ca838b7308ca295427884350101039631380af070a49cca4b8e8108ca47ec1d680e5257e091ca1e83ea81cb525c93981c5030209d2046c62716e6002c05783850d2e189c3888b7300aa1934313800b16e6015404686fb049a133c3888465015e061416d87332bea1cec0d281af047210dc0cc84850c1e3a7c37380e50b3d06be11487d1265506960c2862716e6002c02a808d12f6203c1d69319258a119405783a7009e0e1c8f892730b7a48840e283eb0042279422981a199021f0c6a341858c4e2dcc0058055011a25ec37d8711015e0eb4153825680cb1594769400b830a2dcc00580650c4e1ab40d24185830a01945b986270d6e002c17892c507b642120c2c06516e6189c356800b046a0c8434b86fb09c61264221804f075a0e1c0d0802113ca12dc26d890d11e647fc64487c31a99019603292fd0c4d01960058b73075a06bc3e781b300ca0bc48424065870e0eb4027800b0886189c0d7818516e606cc34b967700ca077c3e7870f102a02c40a2879f2b3e09a414990d50a7e254c1244065921a019426d42498fca39847318edb2202445c000875b00621df402e887f10fa4a5c0a0894b054a2adc1d782c083bf189ca6183ad14321b642e8870f0762213c124884903c219cc29e83a719221f7423583cb0f6e4b820c2c627035e1c3c005844316e6013c1d883ad070e4fb40d987cf015e0bc4235818504d22fe440792bf21ba08ec0b181c52766044487a885b096a077c6f48a7121da136a0f5c409177d077e8e1856d237506ce31394c30dd2110c02783ad070e1a5c01086992cee1384486890f23c222ac057825a835f002c5b981a588d60b3a0c2c3db1da646c42ae91a08197150ca3a86408017189c5b9804f075a02bc06581850d6e473c120800b02e64bbc2c58293040e1dac52a801700ea069486d418581962dcc0578185035e002a03ece370cda5e6a005c04f048216f403e800a835f06bc2498626835f189c05786b3075a0aca0c2c185009e2dcc31380cb015e06cc35981af04ae19b40ef8721015e095c03383b105ce07ac42d96c308d20a220f5c0af04ae0e9c7e892ea83bf3a74835855320f106163138321009e2dcc06580af03661acc0d782570cda095c03383ad04ae50f4144847903be06144f241dfa12620b41eb41b381962dcc0578627009e0eb412085bd02e6081c00b81b325fa5b4a0d0cf091a01032e5b986270d5a1cb45b983a7015e10041d687cf1bce189c35682410b7a13640f5870f0762077c37b91fb102a06840d686030dce12cc6ce80cb04f2399c2f7928905fa1ce415a41df96e60eb43e783a7015e100431386ad048207ac2de84df03be4afc1f590ab0a963b3475c85671da5152e2a5918d0ae6464a2a5c56b018646c20efc3ad0f9e2dcc1d380af0802424c31386ad048216f426c81e10e1e013c0a285d10896367433984f104d20b9c2a5800110fe21f494b814103be0f340e08263001e06ca0efc5ab26f242bc887803103bd16ae8ad8f3721a5152e3e78ecd10663aba278d0d50aee0bf226fc5bd25ca19c41f58a810b161ea4028842c87d74afc1f544d98372189a200c62703721002229c4bb08a6136c2a5890d100a478498d8cb68803189c35685bd030209040e28275809e0eb41c3869700421a64b3b84bb09be243448791e11156581413a43fd88021b9a1f5c3eb1d863b342a78eb887d70fac8c6855d23090fae061855323310f5e757856522b50e0e0cc932a85a315f422642cf80aa1a5a159c7210e460a9e80d854328ea150400b81630e8a1d0c086824d05a106be29492bf035d0a2614491870ab23aea144c5650cdd057e22e840682bb26f407e882723c5054e34e871328f613343ac944525861af40f78382821f389c7dc810c809f189c1d6838704ca1a5c25c815f15f64d640ae8111021e013c1ed8153051259dc5d382a70faa1f5c70a8b23102e115c0b88840854f12e498388e31226259c22b807685131cc457d812b09aa169438993ef09e21d549958a1b0d7a095c33586632ab2216c3da96f682a7))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac17581f70a1a1f3c0e49040887b0c34011840f89a2102600381a908c2119c236837b87da0e8c28782e8861b217c13e81f98a3211ec00581f884fb008c18682eb04fa553c254840884fb146423d800b057609f40048397282109f6003851903520354011830d08f6002cb7d84c507c611b41d183ed05d2143c0e584d1049a1d8ca4e84ab0a1a10f4207837b092e0a5c09887f924fe09f428a9006806b134c01a443d81aa008c186851908f6217c236840f00160a5c21e8715103613948668168887b008c186851908f6217c23683e3000e145c1008fc6881f146423d83e3000e1e9c40f86bf0a2e0cfc1008ffe861b1d9c28c847b001610f46bb840f277603ec7ad87aa8047008c3b3830d08a210f607e843c88a30c3428c847b00160bdc01183431aee3d6c553443d8a3211ec00589bd052d0c3628c847b00160bdc011830d068605aa186c30d086f0774210c51908f6002ca08430d8a3211ec00582f70046099c07e834d154e16d47ad40238a3211ec00582f70a3211ec005802328d20c341a6840990be146423d800b20921fbc84a440190be10ec82d434d8a324e7423d430d8eda146423d800b0699008e3b6851908f6002c011830d099213b4253834d82fe0ad2186c02310be17fa011c2670a3211ec42f94730046142c82d40238a3211ec0058119099e008c25880f71b220d343699317061a29f2133c51904cd0ff6005816887eb101c6c984e687e7002cb9082fa87d7566c42a43d78a3211ec00587f707ad0f7607c90ce8443002c07b822087af2e7c08a43cb8a3211ec005912508d604521c2c00b05fe15d41c243b1ad520ebe00585e2875b001c0d443a7a3b2008a1c5d7132c764bb21c3c455089e108210ec0830c7a084410e4385858a00a21c1c3f50a6d0d0678385a920cd0be63b88d6884a31abc360409181221abc05a8096829b0e6c0a641ed84a609440144091a59a0be4356834103da02bc17c86ad01210d06231885e83db0be4356885f05f21ab493583410d5207b41c1976d05fa10f46bd866704ad0e0e00392830586095c8618301001611ec09f83db0bd90d061158dc686730b3c1ee87aa866315bc2aa85611d650c862fc85df15c90be62e381ed2506208c91142cf81aa4902159c4bb24310a9eb1580d505f10a7e06a8732851f12fc6ff427f8ac215b48954279873e19da13bc0b500c109d61bb83c311620e8a11ac235279501f6005816b01e205a411d848100f201f212ec07904ad030e28a880f0d72030a12dcd7f09b909261fe85da848f17ac2ee423f801603e456a87290ea653140b584830fa6010c1ab41e38df61c4c0f142159dde3ca410a8f22846b1be49e6422b8f16087e06a87aa841b16dc94941e9801605aa0efc03121ad0726244838d057506ce018954b2145030e06181b2838f032406085c48187030c75d854f1d89030e2ae80c3230d06ce8c8919d0aa63b3a0d7c0312a965c620d2c73916c50396746855920b9037e831854d20e102563f787e10129035606a87a90bbe11e46a340d581aa1ea42ef8749049503563d485df0bf22c4c004800b0f52177c23c876d0ed61d9c6a385fb19020e5c06a80af05ea52145bc40d580163a242b29038812b44b42a69136811f002c9e54081810218640a28711102a2e0c2fb8d5b072e2892040cd550bb2353203ec58b05261dac1a0404fa94e1bec6c8800b001232241cb804f1a9a1f3c3e19040809f1bec6c88c89294e002424e804f187a1c4400580f9298a0254a3d816b030219fc1198a1701060cc45c1404f84fe2bec088828d294e1bec6c881450bee285c13283912632259c48691ef191212e44ed8d548017002c3138711102a01f406f85df1aa9002e1d880090016013c03e80df1879002e06f807d075a3224040800b074e12bc31380950df6037c03e8cb904563532005c0df00fa069400583a7053e3232005c00b01ca063c047867f08a20e1c25d908b1222229410f81c9038e088c487893311d623640d2849d01be08240a286bd100a1cfc18383e100661d9423e828f21ae21fc92d88650ad203543e641a581be01f41d68c8881cb037c03e8d5a811f189c97e808181020e9c06f807d009e0ec41d6808f01be01f4005804f075a0e1c27083f3121a288c8f08cb51aa24b2461c40df81ca0ec40a285f70c4e1be4005804f075a0e1c06586fb2cee1bdc37c86e92d22243c45580df0c5e497a06fd54701bd005e96b862d0e72148400b928881cb189c38780e50e4d0616a6a916e81bf097464280df1a95058e74685631d2505760ae85650ac63ab20aecea90ae24562072c6270d56020407282f105ce0b6c179806926ee3a2c2b2904a81cb057431386ab0d4a0e9c072808307b61c3c0058209011a0614498833902c6182c9be92be82c7002c104804f0bea058a0c2c5ad0ab219a4837415d8c4e1aac35283a701ca020c1ed800b0412013c046897b012a03e4a6287d3037e4c22072c6270d560f6c040905105de189c35583db1d25023e60c8c6913da327a046c56520c1020600584570d2d01f61d881450bee023c040800b009e0eb41c3845700fa00840468bf7041a30c2046c04f172d01f60478081009e2e5c313808f0016013c1c38a2518720234358807c811f020400583ad070e1a5c22b96771399020604083870016023c34b84570c350206047808100160ec41d6838701ca) (q (ReplayFast.packedGroup 6 0x11ec0058035266600d493582bb074600d401c851908f60f8c1f680350072134402b8055090e48d202bc0230a3211ec005840929b1015601a926b1af60a640038519035212fc2688511089200e4262847b0046002c057846d00ae0b1402a8059078601848ac8ead011623742f4855322c1022e011850d0f9e45ba030c0230a3211ec1ed87ed11ba1ad43e781850482163c2a4909280b311241db84a50c22201412f880f1c820c6444b405588920edc011851908f6002c751911d22321e8c1ed8033000221fc92d971f017e15a201cc0350a3211ec0058489007211b4330838d07da0e8c2249036807300d4048848924d60aec01a926b0a3211ec005802308c602bc1808d7b0532015c15b87b30932001c182838d0352130401c87bd0a1a0154088836111c2236419380cf0b810156164851908f602bc005968502c235fc1ce80c28073001c0d4838d060a0a6419488d723de17f412540358232015426895d1006a018428982bb000e1424285851908f6217c011800b29920e5c48783ed0c520e8c8a483cb11d6111c1db803907b500d602c8061006a008c28c847b001602bc2358de280c307dc02cc51908f6217c011800b06da07748a483db0162237408a83cb024e11ac6f18837137a202c8a84055800e144c24680610a3211ec08c80590a26015401a87570e2a217ca6583170046002c8a480af1db20ab469590ff24ce00c47b7963d2709018608c851908f6016428980550e2a217c2698857102e00d4011800b07b602c41f683a31ba20adc69540598a3211ec01183d080af008c28c847b001602bc080402380460b7c003805900ae022c030851908f6002c264979709a20dec0d4408b869a018601182df00ae100202cc51908f6002c02c8f9700b2008c161851908f6002c42f844480b3008c1618059086e008c16a80fd0232016601182c30a32122423d892d09a2015c00381a905d20e8c26080db06ee0dbc011879105860b5428c847b001612a448c8dc680af008c3c88057043e0b0c02b851908f6002c02c802305aa0f5c045900d0a32024423d855b08c6002c164808b24d6082431d80d30a1a1f3c88f8ea5226a017c0d9914b00c2203a069c0070a3211ec0058f5b2d0a128c195406188c6146423d800b14a2156c935811f01a649dc0d686b50a1a1f3c030913f223e4b7c4199092811749ac0e4405980460f5c02c81dd0a32039c23d405980460b7c28c847b10be0b541eb82090f22002c32a8ea7224a00c4000887f24b64a5c851915100b244c40c49145011620cc8a9408b81aa015c011851908f610d4b96861325fd016628c847b00161d942b485d30b420c5c1b640578a3211ec01182e1001605ac04580230f2203543d5851908f6015c00584c923ba0b7cbce80592502055c93b83d529d1055e28c847b00163104067827509a1022e011879101aa1eac02b851908f6132416f800b23ba0b84128823904821ad49d6851507da09f41d184491fed016600c800d00f609da02bc02305c2146423d82df05aa015c0ce885f00b243640d3850a80b3055c02b815901160674269802301aa0b8410485190c7601647428ffd00be06bc0ca90088117001c045839706ba0dc420a408b800e0aac16581d707790166011815905c2016404587ef1db9022e0ce84d300ae03540ab819480b3008c02b819d0c76056426982df01aa055c104851900b2459402f81af032a45ea02cc007004606741628057040e05cc0b6815909a603540ab82090a32016402f808b035e3ed40cac3e707d61f2a02cc02300ae067431d815902ae08240ca805906f21fa48d64195804614640d782672355022e1e9803104121464045887f1136065412a81f682b3008c0ce82c500ae0b5416f82e1000e146423d800b201a0564103817310be44947d183d30746069e0d381f682b3146423d800b00ae217c0ac426787ce26f46be419d80ae008c0ab8791250201ec42f81dd0a3211ec005815984fa3fca02bc02305aa0b7c06a815705c208243c8851908f6002c38a80350f56217c932928103ba1abc51f8ea7224a015c03d900d28a25cb40d9915082af008c16f8156806b217c01a415782b2008c0ab82c50a3211ec022851908f626ac090859103c201542fb415980460b8411c8157058a146423d8045024216440ce815882af146423d802305c2039e00380e681fb146423d800b096203dc8ec8a368047035428c847b004602cc3d5878b0e860b3c05782f501fa001c19286bf067e055c159830d0ba9055e003851704023fd4133843a81fb008c003851908f60f5c0ab80d505ea02cc3d582cf0e861e2c3c780fd063e0c9428b82010d7e0cfc7ff87e320010c7e18f832590a61d4442f431f800e080435f832482af008c0ab82b38a3211ec06a82f501660ce20abc02307ae001c28c847b02ae217c26780d505ea02cc97582cf0ea20c7a0abc2b30046146423d800b01aa0bd405987ab059e055a1ebc519015e11ea159c4170a3211ec005836d03ba046407c83d70565105e003851908f60f8c1b781a8864b146423d800b082e091c24a431f88720c361e2831e8567146423d800b10be3c7c21d912501aa117417581150caa0aec192914d01fa1f2c3d58599259d09f600381a909fa0fb20fbc0070a3211ec0d4800907da0ddc02a870b03ae011415982ba8047146423d800b004609f4186843d293a) (ReplayFast.packedGroup 6 0x2c60038b730002002c09c86b101a600f407580e10b4205141c185cd01623dc47a040d3865e001a05fc00700162dcc0008139007a03ac07080610df20244996884f1092000c32b80e3040230446f58f5a80c3001c5b9803d06360004005813900e602fc0698091265a212400180eb01c2195c07182012f1e01847ad40eb801615f4073c1d302d1034e00380bf00162dcc000807306361a7412c80b100c208d205fcb73000202cc05f40b1800e00045b9800b027200f409b801902460f1426592e700fe1be43908849088205ec37380b31eb616c412b407f800e00045b986f9001601fc355863b0162034c390813925ce1e5c424800301c2039c34e80eb0cae038c03d81ff02f6546c9b840eb86360b0c2e440e7800e002c5b9800100fe1aac31d80d301c204e442480030f2e4b9c39086f903b24dcc0b381370b661b9c0bd80e30cae2e0a071cfc50fe23eea070c83520dd034e000800b04b102c6000800b0272499cb4240918e22001a045c30b000d01fe059800700022dcc00582690526147428d82dd0f3a18ec03f8d8301160244648860906f24df49234091800e1be41b580b90f6a08342e1408b800e18ec16e800116e61be400585a30b7216bc0b28a931e9e371c9324073a0821fac81f4001800e2dcc000899280af001c38880d28003001c000807300ae2dcc005808b2086375c3f0904920821c8410f878f025a40ec008854d018640e2045c007000201cc02b87e90fde423c84d87670e42490495c4001800e01cc5b985a1028a161c3588581011603ec04887e90fde419474b908f006600049a3887f212e496c3b085688123002c070904280e72dcc3c5821f01161e2c10f831b0b0e002c0b4800716e603ec07c80f500ae1f64269871100163d3c1ba837901624cb202bc05700e61e2c5b98189012101ce0038b7300e6289c071831b00161c4410f82cf053e03543a1878f099e2d0c073932f040217bc786938d2d522ff420f87ca81cf19e42e48247072218fa039c00701c60c6c5b9800b00e61c4410f82cf053e1e3c3c88e15091e40ec8218b430a9a1f841ac9039208235cc061407396e6175c5a180731f4d038e0038b730b42002c045831b00c2410c4c980e1801605142c3857b1d1240ec02f85cb0f020e0a06dc00701221c442c0947a81a7134c14f40c38a0a51b205fc007001605ac0b4829328f609a403c870f0b72048c2d140b190922c24af783c909660fec1f882f68123001c37c878b130647343ee408b800e002c0b585870b0a0d92039c39116c202cc2ef406196e603ec2eb4057800e264c5b94039800e12c437d84e3000e015c12684b10126134c3888039058a0e7c161830919a2529407581d52571015e003824d0962024c3888039058603bc72c94a5257100e6003945502de0fa4003945502de0e9c011846f0a0e015c01c84b106b6093438880930c7a05f4100962726ce49fa02cd461000d015e00384b10df6138c003945502de0e9c011846f0a0e0e7c01c835b00ae1aac3588995037e0164071917d02a101664078201111a0e947fb4057800e51540b783a7004611bc283839f007212c418491d906920574115939280730e7c00384b128aa0c241ad86fb04d65634a2f403780e6048a01ac5f908f22c3a011d4a7000f00dc01a8209000e0afc01184a90a3211ec0059481000d00de003851908f624b40038037006a082442f84590072203c28a86bb145646fa01cc51908f6592c0114007806e00d41048387000e11bc9fc40078046146423d84c9097a103c01b80350412132401184a9000e146423d800b049a03dca4e97132c9607d4b0c8f53279500de1a6885f069a07e401185190c9d008e01c851908f600dc1f184c500b21344005805703a200d4104802306c63b941d682bb07da0dec25289d1094e10241e1857500c2022c0d185bf0709022e00584771f96516a030c0350072146423d803707c60fb41d6824b0e1a4b2c45b88770576008c005820900b213441bd84090aea12944e883c3094e0d8c7728061098a015c0e88803100e20244f58605059a0ddc3a88f91123a0d7a030c007035200e428c847b006e0f8c02c84d1006a0824533837a806f00dc28940598a3211ec01b8009293a1f3c00580572082146423d80370012015ca4e87cf0046421428c805708f600dc004949d0f9e1f9c847851908f600dc004803907c600d4104800700ae1d8c00584c52f2e09cca4e87cf00b201849978f050716074442483dd212620a404586ff1c8d022e1d1803504120f0c72e92ed06e5018628c8715006a008c23d800b20063fb41ed87e7200a02cc42485bb212638241fb8829200d016628c83ed000e00d41398209004611ec005837704020e3c1ec88190fce424c424900480af00dc28c847b0a1a015ca4e85f680af146401c8037006a008c23d800b09a200241f183ed089e10243f587ef2239015631d825680730aec0038351035100de01b84d7084100de1cb82ba806b0ba401a8023000e146423d800b00722e7c799961f0e0203e48ec94c5208e066401b805502c23d3c9228fd10a5a0ad40e3910280ab146423d94c50332476407c8701281e3b9492293cc806f00d428c847b00723ccc5cf80370046146423d800b10be14544078115238e1f9c8e54039806a146423d82210f9e143407080378a3200d423d949d006e2dca01ac2e90a32))) (q (ReplayFast.packedGroup 6 0x94630386bc803b0074128803504622d2ca1f85470899094e26681ef11cd041e0b984730ea900761298251026e02fc083943f003a095c5b981272cf9041e54a8253287e113200ec257218259f49ff801d0c4a003c0834263801637ac29994ec84a70c9401a4251806a09445a5943f00162d8c2a84251acfa09060808188804f1b849da8026847b15142a8423ba44a0ae2118c3af27fd089e95b852713f614a439c868f052506ae193831a82530cc40948eb50a9a3afa030c061065104a62ac85652301025e04b80b502ca27ec040819c812f025c05a81ab2806046409480b50a8a1a04417846b2a1104a605a811902a2180c0948225145906ae04b80b50232154204bc2f501aa02d408c87ab059e1e3c04b918922aa20cc8c04097816a03543d5878f059e1e2c08c8097044a0b8417a82ed05e606ac0018833209906ae899911322be438c7d5919b233e36dc8f982bc824b1fc43f791b0819b041408580c5059102ae7958f2510763cba04fc2b101aa0bf202ec09f035615fc29f878f1eae059403f81b90232067407186d900ba59b416a867108d6482415782e7055228e4a7085970f760c4c42783f880bb054408c8649035607e413e809f1eae01fc0dc805d24ca134c235825105b602f40558a390ce23754085830f019a563a02ec119037201fc04f81ab0aee15fc0ce950111021924374846b04a219c4005815103f2000c02e8e8b10663a4202ec22700ba049483e901520be413c531922926f10496419904b20a6403c09285a71cbe303cb688bda844f409441990288357027c090c78f043d027e0d5816502320674040809f24124ada04fc0d502a20464141867301c63d5c03f83ef0242027c2c541ab823205440d582830cea08940f3858b0241079e3b582988383020412992268243054410f82cf1c05041ea7686e6812f087c1678b2080ff04640ce80e3010201fc0f38b4b043e025c2358120812f04640ce808103ce08ec0b2807f03822d2c10f858b012e263c3e7898d050609f40dc81510482152408392b903d204642c582410a920bdc29f819d0102059413e813f1b8a28ec19582e3000620cc416907e820f078408c8151067a0f54250804904c60d0c08382a72d86543c93241e7833a059403f81c1023209a4118822505664f1c0f341f5823209620f3c11912d101fe03f8165033a02044c7407f83ce07d408c823d033a02040b282f90476089c2c4807f063220e430f423b969602d410f42278ce20a1a0fac19d0102059417c8119016a0bd427941e7823206740408165047607d486a877103ce0a4c338822702ca263c9dd967b2b1d089e08c81650729079e0fa8165033a4a7c1d78e29010259f486a81190486110c11d81e7050605443cf85770ce61f3c40b82f1054211b471e8a371602223424c883d12ee245c5058ac283eb046412184430476016c0f381e105060544523819d01021ba40b281b904d21d9c4c6898f0f9e2d2c3e487ab138e11b4175865d0e9619c414b958f090612d465e80cf027604fc737813f16021854b688359176104860a8811903f204843e741c180a24a7a090c119016a089c159878d109206740b2880f02a207e40dc8dc726b2206c42581c114b20484024865d065d070640786d903824a7c134865d0ece2c2416f829703ea128c1a28169065f38f4195c88d06822c3a18fd047018205a203fc31f0aaa01fa194d05f0a9a41b2193c5550ac2449a192c00b064909fe13f913c864b2d2c5b1431fa2be15348ab431ba26615348944319863246042ab918a863315342b19196800f13fc003415382a6001a0f1c1e3000d013e0278006847f08fc00341298252001a186c47f000d0c2ebb58006860b1a14003413d827a001a17bc665000d0ba64c9800685bb1794003403d807a001a166c61d000d0b2e4788006859324a400342c58c86001a15fd6f5000d04d609a8006837306e400342bb86aa001a0dbc1b7000d0ade1d48006817b02f4003402b8056001a159c3cf000d0ab6300800685570d9400342998b9e001a146c34f000d0a0e2e88006850310b4003427d8896001a10dc21b000d09de140800684eb513400342738506001a135c28d000d099e1b4800684bf0cd400341e583ca001a12cd271000d045e08b800682ab0554003424b944e001a123c41f000d08d64bd8006844324d400342078a06001a0fcd47b000d014e029800683ef501c00341ddab56001a0ecd4af000d07261ab8006838f5d5c00341b3a892001a0d7d423000d06b6b838006835331bc00341a79b16001a0ced4c3000d06669d48006832b3a7c0034189a5f6001a0c2d42f000d05f6a2a800682e74cac003416da7de001a0b2d3ed000d05869a8800682bb1cbc0034159a5ba001a0abc815000d05463878006826f1c84003412d8d4a001a093c6b3000d047e358800682331ab400341158d56001a080c6f7000d03f635b800681ef1c4c00340ef90ba001a071c72d000d0386395800681a71c9400340bf8e46001a058c6fb000d020637c800680ff15848aa40618aaa158482e403b8ada41ba002c7b10b250006349800716e6002c01e831b0002013c592808100762cda000c00716e6264c000800b04b2001c5b98001001604e405f803d01d6038403088490006195c071800700162dcc0008139007a03ac070884900061e1403f80051c8a01ac05888290abd) (q (ReplayFast.packedGroup 6 0x8ac04e8127016a015c9ac813f012e074c1788238816b02ec13240a981fa02740938119032e0a0c046409d845a027204bc0fd04ca06549b08196807702d401d8531012e509201dc09d059a02a4167803a815302bc04e82cd0a46265204ec0af26b208f408c812701fa04dc05f94250306113410f80a9013a1d149c3823325160cdca7a423381fa02bc08c94250306113417082f30456074e1bf80fd06b219f42ef8ada8307046407e9425015e08f411b8233024e165499e818303a650942ca8035132a430c20382610006212419085e084c3195c514423d84c208f407142618232025c13a85311b9108f605a857d047a194a103c2cf0456081a11ec127047a07d604080e18122038201ac1f504b203f401a80ef09ea098413282f305a1098612c812701fa0824129826084cb0394090808c84c30b7411e827f032d00d601a846303ea09ca01ac03504a702040cc4035856e096407e80348077509401d425183f2058a121c3af0f0504f63a595fa818f002c0638367027908d6080830a844f024406941e98202049c0c440bd801602f400e41b788ae1154664404f809e2652083c0b100ea0f54083897c808706dc021899f2dfa4f5a0f3c60b04a1072635e801c82eb38a408f937e82bb0434b6992a882a705d408a802b0392002c026852f02ba16c40a9820108ba0bfc161868682a7002c07b815302d209ec60841c980161ce41588de305f6117403d82012f1e4a020bac6bd0cd2095c0ba90dc824b0f940de403b80761554092403b807641b2028c2930b1601440f341a782160124005831f0219065607e8119034e5b840464173801607a40b38173032a029409584830391058e0b18b0f0bce351a0b1c5d90be62c4a046c08d02c508863468c38841b06345c441df899a094c96141db809a01440b941d39f82155c7e241bf8d120f340c7868a8337054408a80d2828f051c2ac857122c10476058823502e601342d8852d11921cf408e419787b641bc2ac8e9282ff089c76b8559234d05f68788afa82ef0f6c32241758b62002c0a8816900ea08320add71b04ad02362b8808c829f0244310414b82b6052c2ac8ed88297155c0ad41479d56155c7564135801640ec2a69038822f04b432840e581ca15342b28e8e81f3002c2f840bb875e14b2018c00b08ca52fa015c0b3005600c400580638fde3a22018c0fd0056045408f800b006205fc05d87ef00c502ee005816903d206f40be80f9299a0ad40cd811680c700c407e800100163de410b903705d601ca018c02b0016018c806875f0062002c0b48115028a11d40e9903b00be435c43f925b252e2d643e1856900e6160481c40638fde00aa016c0312e3218ac0ef402b805600b2007c1450af6003a016c00b208100ae84a802b01fa047c0df81bd016607a4196817502ee098407c80b11bce04dc077802d08de133c124402d81fa047c01581bd016607a407c800b02d2379c09b81bf065a05dc05886e714ea00bc08a804902261fa4323402b805e02cc0f4802d0056047c40780b31bce045407e800b02d20a8c2dd80c108de58d403a8427005210ac110838902f6425405f81370dce216c3da812314ea2c249be8256805702cc08a80fd001603bc18a85bb00561a1a016c0f301e202cc08a80fd005a0c54031402d823e203c059811501fa00b47d98a7107220994031c5010b7500be07e8000805b065c1cb8346801f41c40168181005e003c17582a2801f003c00082eb01fa090a017c02f0b42018c007800100cb03f4174406390fe496c00780630b02418c5b79018805f017c01790d7001d00b6838805f005e003c01690d7001e2dcc0318581022a0604005887f10fa4a5c0a081e902d2410483185bb05460b7c3f4902d211e366453a936506a610347b880f704f6304405880bf021e0c5c30685d308de0aa480c406383024b62016c00b001e03f4823858b0ed60134140400f801e156474a400f801e41c2012c04d24725aa40a3937c802f04dc1d881e9075e18949be9238801f0484007856300c9003e00783db00c6005c05d9283222a379c09a81a72e36362480190930836009446688d1252e22840a5864b02a2197c09681db26fa430c7d88f2d21f6363401687570e720a9494483cd037d052e09a8d8921264a0c88a971b200600944698883050651d431a8f6d1f62053c6d141358ade46c205dc0172dc24a5400681652d51005e1ed81212325003e6f390630cb2054400b8135001e00349448a430e72149c31c82ba80c70f6c75c8ed30ed61e3c031868f0a55018e3c7876b1bce5b8494a9283081600347508e730a5a0c342d88e6b0296358405d80631db5005e00b92be8507150c1418540834f046409381a70a860a0e39c865a84ff2dcc093811909f508f62c189fa844f155c2b88ec683ef04dc0f241ab8cf615942ac918882b746a42b88ec8803b00741748241044d04962ab907a80c3115c2278cf0803b0074092878f00c1049610f801d803a07dc134401d84d206ac13f812502b6038c155801c824b3dac2b18f66803b007409241ab83561544005823d0ca2054400581ab0aa21e5414181f91696307a11ec1ab047a0a820d5c21f0506002c3c7878b03561fa48cd854d231d0a8608883fc85070444005816903ef02bc0fb427f801609fc2b1912883ef05c400041e581c6049c08f81f703c909f6842855720e1) (ReplayFast.packedGroup 6 0x5c08a8169018200142bc83d5002603ac4c6825680270014018820109961404005837d2486121c02c815c801f002c0b4816b018200142bc83d5002e003c01e81650b7a38a402d8269131a5df43e7400f801605a40028075002e00c4280801d2a0d00260098009001e1fbc83e4013802602340138213001e1fbc7e3402780ae003c3f78e948027015c0468009001605ac0b483d525b21fbc007c0170166002c004903d02d205ac744808d00a208641ea8f788013002c211800b0012003c06290408023002c81c87e920c9003e00587ef058d002600580170b0e00240318e948013002c00b858702d205ac060800501a600242c0800f00221fbc81c4011801605a40b580c1000a034c0a287ef0eba54e4811400f8016005c2c3816b02d216042bd802f028a003a004c0170af6002c2c3816b02d216040178115028a0024008800fa0c640b4838800f006601ac7c290d707aa21f40398fc68023005c018800b028a169c82e9039204e017c016901100960bac8258921042e3efc0898f7c80133a542d38e8c800b00140e380ef001200140408011016a03dc00b803d0062135460881c701de002c00980271eb6002c6f58474804f00141258017007a02dc9ac978f04ee00c400580db01663d6c04a858c80270e440844011802e002c05380f502d50016005800501de077412c8a9f02aa5e2cacd40058022002c01380bf023a05ac00280b501e61f3c0058011004e02fc08e816b000a02d4025816926b20f5400b802b02be009c00b8005002209dc00580bf023a05a405a83af022a59749df82572e5a06a2002c00b0022009c05f811d02d205ac9ac827b025e04ac00b811500620014bc7824f021e080c0bc809900560a34009409986664f7a013d359002e02cc57d84d5002e5e3c13b800b013205ac05b867107aa07c4ac782431fa232444058017001605ac04c80b7168a1f3c57d811100622dcc13b92d90c2a00240d08c8508320422008c159002e0044013802a8023026c77e809b0022007c002800b00ae05ac08684ad078203dc12786e109aa092204dc01700a609dc018800b014a16949ac8afb02fa080c095878314e610c440e809b0e76202cac1816a814b005c02981592f1e09dc07b824f006216949ac977311be48ec1014027802e014c13b8263049e009cbb9400581ee005c00580b102da08fc0b980f1016605a40978783218a104c002802a813301f400b827704960ebc545409582ea054a047c05f002e05148759364811b00c4000407390c605043c4811880af02cc00b402582ea0a4a00ec7710501005e00b811d003a02fc04c80a500ae02ec005865116c6197c9c386e700e616fc064802480e7002c00e8017023a015c5b187430ca202649ed80bf27b202ec00f819100e603ec541808b011d01ce005805716c61d0c03987390f9501ce00b809900ae4f6c00592950b45005e00b808d00ae002c7ee816880af015c00b87ef0269015e039821f00ae2d2c00b80de80af01cc11582cf002e025402b8e15015d025600b8135003a03d4074808100e6087c1158031002e02ec00580c3013216fc9c381e70dce16cc04a80c58fd2423a061c01701c901ce00b844c804b03140b34017802e08c405d801d00620ebc08b80250dc6079c061892501d216fa012c00b0176109400bc025002e002c0394117804a005c0cb40bb803a00c40a881f70391009600e800b022e002c0d280ba802f0ec400b83af2471005e00e81f7002e123c14f4017803a07dc31281c1043e04840128207003a08ac167800b002e059c04c8e1500ae050a090c00b084a2d2a08ec0b30205046616081cf0a71040e081879f0d29040e103908c81fb07cc7e6404980925b64082406d80da097207cc0910dcd010e0338043025a054403384d5053e2a0c2d2935904d6095c08e81f12555011e023957c81c7054408a82be81bb18dc145407384fa1fbc03940d58fea0582069c3791ac9033e0c78193163902f66488091119d02a608180a8816b03dc0ef40af80160a1416540a9810202e43e296fe813b170402580cc812f13ac069407f806a008c0de81eb031603bc7c6407d8b1604a202ec3ab036501467dd8213207900ee112803a8063019c0c48081015e014413481e921aa00740059047052638a405e95290062168a028c0670482019c02e9225015e007403e800b208e014417481a680a3014403380af003a0174912800b208e01240b480fb2ef62a2a028c067003a002c823805d244a0124057807d063e038c0b480bd2a0200f403f82b300a20434424807904f2050a02ec067015e002c00e831f02d2411c01a83d500ea025c22f819d007a01fc0f081b900ba0a74374813b075e00244078067017a110c00e800b208e033c04e8de9118a07aa04ec067017a110c00e800b208e033c04e88c50d322e9c1cb914a813b019c61c80212376465430b8fb2812f019c00e800b208e02bc0b482e92ef63602033c09701fa049c08c80b500ce02a411582cf2d5238549774067812e03f404e822f024e0354167812100ce06ac14d882d0511035604b80fd013a056a05ac0b5026e027407e84cf053e023401a8127012e08bc07e8119016a04dc267829f013a03e411490c32e36037417e8301028e10d41d9817f048a20b44078176816b02d404e80fd029603f410340b5812e03f4b8d4097815203f410f879101aa)))) (q (q (ReplayFast.packedGroup 6 0x1e4059808b01020ba401e800d000214742c185810b7200a400781ed01be007c07a87fb0c1e000c04188290fd64242000c01104aa01e4072826f007a03ac00680b30116000402080cd00e6007c07a89bd0c1d000603c800d009200f405980a700da00049a38027014e01b412b83e705e20b6c1738411080e01a497c8506800301e4053806d007a02cc0668001008a009c6f982f105b62c240348051078e3292013c123004d0046033810516e6004422b84bb016a351a008c0671a420954077805504de019c0828b7304aa0a3400884a903ba02143c993730126340c0e58fcd018a269a049cb73259a03040e680931f99004600880cf1e95024e0d4843128f9015604281dd095239541d081d50192030c02a8092820b019c08280bf897602fc6a34105806a3482033c2e900ce2de407281150182047c12980050a6a347203fc49f00fd03ee154834a813b2f2403e8c648123167407c400f8122003a000c001013901260008048808f000402340f78122041a04bc091012d03d604881c0819b000406640f38002058a009d555002503c600081e281db024414f40eb800218c2074c001151d039e00082d681cb17e400940df8bda004a044c0890025036600080d881bb024410d40db830e004a06bccd30025034e000838081a314ec00940cf9576004a064cded002503160008d0c81870004af640c18002265205fc4f9002502ee0008428816f0004ae740b5aeb6004a059c0012d1d02be76f8012814f39bc00940a5acea004a04dc0d10025026600095e4812b390c009408f81223042046c00124d1022e000917c810b024427b408381224b6a03fd1e5002501f606b801280f300040854075810a004a039c001020901b600083b280d70e6400940638736004a030c5e70025017e1c9801280ab1ff4ab540398002024412840138002004c58785d91625004e048801303f1002600080088063000404884d500ce1f4c71780070b4a4d64a8581ef04be007405b80ed1dea076c6f9859913a61702009c013000201845894013800200c401c8ad323b2017c127806700262a8c58b8ab3144a01540a640138002019c00940398002017c033803100722a8c1cb867f00c2000422b84e11222229458b8a2515664d6413581c513c62bba018c0011626000402f803115a6127403380631546429c4ca81150bbd00e60008b1280630004561800100da017c03584bb00722acc24f954d214e00c458b4039849a015401c406d8002019c551406b8002019c551800108ae018c56f88c11625018e0008ac280c3047c2ef405f84a617da02dc0ef02050166096823480af02c44be405589a609b2028c06116a900ee01d956c809b047c19d404b81de528a022c0812399010e096950c806f019c0ac4033800205ba018c12d132900be01783cd037e203c01a81bd100a3e22017c3cd037e203c01a81bd1a962f8c22a86f5005e0c0c7d284611a0900be1e6807e805b3f340e781cd182500ae0e68eec805300049db4025894e101200ec0670d79006603382011f9a040c08f8c39039a075c5ab4017819e0832009c1bd0c650046000813e801f000437286e126fa5afc026888a801702b405080288013045402140058e160734348818d0de606c423880dd2e1a20b40a44001800a003c000801701661fa474b4005800a002400b87af002202cc005805116120ba49da400b801605ac01282568023002c01b80e6801f005c005800101663a22006c09102ad001600b811502a20ab40b2803d00120014018800b001a015c0b4800f0bea08ea006c009002e045400680b3001d003600b803d022a0034059823a801b005c08a8165001200f43e7803102a20ab402281bc8003002400280170062002c041816902d6004c00e802b0ece00040a88115007a0594156823b210217d49dd977c80030024015800b010605a401681311306003400c80132ef61d9c0b58deb0f7a074400b8031028a0004025811f02ea00440198055012200bc3a5860f0dce02c46d981bb04150156015800b010605a4bbd8009005a04c44c1816b009605d40088033002e047c0188001003a004c00290730a4a3f2481785f5011e073c027404b801200ac005808302d200b4006977b0ece0a0403e402d8056020c0048767003a004c00b802d0096541c1d782808097002c0b4800502d603040a1804b00a3002c0b581750ece37ac3d7802e8097132c3b3800b06fa12441888291088100b6004800b010605a4002816b0182050c009802d02ea0024005801d00561d9c025874b0e860a5a025c02b0016020c004876702d637ac017c7c9048e1f2a016c00b010605a4002816b0182050c00b80312a0e38a400082b7063a11bc10e402b803a004c005808302d605a40608009002e00ac149826900f238a418e83f28057002c0418169000a05ac060800902ea01b40a18017022a095c0758027a4de022a00ec00b010605ac0048017003a009c08a817500a9009e005816b002e0a4c1348e530c761dc414c401d802600c4000801d05be087200ec03100020024005808302d605a4060800501a6004c00b814502ea15ec16f80110c8e00cc6d98fc104224132009c00b010605ac0b480c10012001400b80310af2003c08a82010586020c004800f002e004c040800b02d637ac018816900ea001408a81ff02f61ef40e880f88027002c0b5800f02ea) (q (ReplayFast.packedGroup 5 0xce29e882503fa010a018c1b5035d00ae001802708ce003c00a8013000a49749e3972d0eee03bc000811501c607644a880d100f202aa013c003001e203c08080ef0336004a007c0130006009c080800e805303440108132804f000c00a80d50986203c25380272eda116c07782d909dd009e0018015101e129c06a87f5000a10cc6c9843123b500560ee80028027016c0014011800600543e789e501b23c0a002c003035a2bcc00a820901de0774008866b000a03840408323001b00bc02e804b0019001606e8004801b03bc00a82530019004600180ef15e60054182830b06460404017805d009600363e789e501b23cc2003c13d14e5001626a80ed008e388c2269415087e3852001c003000e0014004c001019500160008007000a37a42d08c390012000422b869b00c6004c072890f122223644758933114a21dc42189ef18161e843d1818f0e7e0c1c24d83e104460ee41dd8b6f007e01d448d892310c225849478b590f7e026a004c001000e3072002c001000e00145cb91d90002001c0028b9705d207d414a826703020034037807100220efc00496970c460bd44248138801b099c0c0800d00230044027803d01c90046000800717ee3074609806b08ae138477389ac801b12bc1338295250a0934104800d01ee01ec053806d115e381c22e809e801b00242678295014e1174b334009833e01b2003c01104d600440038209101e003401480f10012279422a802b20ae11bc2158a9b004e2bec104905701b658d405b8e14805727944028087190900a64078011041200e407f8457006211bc0149056801b203c0088209005200ac01c8031001900ae00387cf212100a603083de804f02b499b8056801300440b68009003900460028010800f0014003801180c22f82006c46f0a0e415a002c00500c23482002c45700c6288c00180611aa5000e00680e480030184000800517c232040198b790006348425d84570022004c060890d01ca478408a802701ae0a3c13880d3038a371c41180bd0cf23f4429e80a901e5009e0018d2100022f840198b7908ae004c486800519020c241d390b109a6340c1da839f0839004622b80630235001600180011a422f8424e803316f2429c06080e5022a00e2001c00100462f82000c00100060404002800f823e0c2a002c05b0001000e0008035002209546a98c8100fa03945bc80050d36030401e811500f23bfa000c0e50002019405f8d20800303cc072800d0002004413782e9007a000c04a80af05b20bbc1728583014a1704028934707ea06dc5bc400381821c2c000801104aa09bc08880e900fe02740158b6080030394008825504de) (ReplayFast.packedGroup 4 0x299c002895d20b20eac9b540178006129ca9b800b001e082421780dd2b4e012497a801583ea000400280d100421f3c7778e6b04223c8a007c00f003a18d406082070006129c2339537003a1844226825b0031002e0058102801f02240b880051da1002e06e8003094e0824ad3800b001e54dc0e1927c801f0824ad38003094e116c93e824f15e6131c4c280c70249002e08a81fb000b00040018209000a004c00580ad002a005c08a800f003e119c00d80e303b210bc05d80210f9e034496a8214803f003c00b8015002608240de80b100a5006e0778002801f00040098017022a001400a80a10006002c104800f094e009480e8467080e3f2c245927f05520b9417682d3003613bc143806b00be21241be8be8802f000400280150026028405681ed0006002c00b801f1bd23e240008003000a002c00980a1015a07b400b801f00460054110401f894e00942338fcb091603bc0a740178006008c00a800b0412005c0de803b094e0f0420180ef09920b942774017802a000c1048467004606f200ac013023e08d4001400f8002000c0d7800518721a6c00582091bd2005c7d7400b8002009c009800f022a00543fa800500060824233802b101200c4005801f03460f04026809901f61f3c014400b8c06040405080ad03da002c01980910171))) (q (ReplayFast.packedGroup 3 0xba4073400785d2000c00581af000e00bc00b84a7095201e40084017802e000c1d580050016081400181af000e00bc03c84670021005e0c28002800f000c579824f000a002c10782050202089c274801700320b1400380f88033040400184c7002a08243708603011d005e0808003098e54bc1278015041201647dc808f1c4e50ec73640158016001400184610036028a007c00b000a000c04b82048017000c077800b0412003c0f281bc801f008c001400b8006008c005800f01ba002c00a80c10006116c10495a7254e06b401640158016003c06e801707fe000c253953700160824ad392f50032012400a40198006) (q (ReplayFast.packedGroup 2 0x3ee40068253011900360038013023e000c002800b035e003c040800c801f06640014005800e001408a8012800b005400580050006082410080ef01f9001e00080150006002c0d780050412083c00382e9018a0044007810118721a6c00b80d11dfd005e00883ab0005004600181b30002000c00581af000e) (ReplayFast.packedGroup 1 0x7980010006020401b807680030024000806501c9000600180011659000e00a8003001606bc1048007000a2bcc0d68013022a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37712 : (runProg 6 (evenMask 217) (s37712,get4 s37712 0) p37712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h40 h56 h60 h62 h64 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s37712 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2942 u125 125),Z7379,(R u1 Z3 1)⟩,⟨Z561,Z4321,Z561,Z561⟩,⟨Z1354,Z5237,Z1354,Z1354⟩,⟨(R u45 Z2090 45),Z6366,(R u45 Z2090 45),(R u45 Z2090 45)⟩⟩,⟨⟨Z139,Z3353,(R (R Z7472 u16 16) u80 80),Z139⟩,⟨(R Z772 u80 80),(R (R Z4686 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1483 29),(R (R (R Z5486 u62 62) u103 103) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2243,Z6770,Z2243,Z2243⟩⟩,⟨⟨Z292,Z3591,Z7557,Z292⟩,⟨(R u84 Z1041 84),(R (R Z4857 u62 62) u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5678 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2364 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z459,Z3973,Z7734,Z459⟩,⟨Z1198,Z5042,Z1198,Z1198⟩,⟨Z1858,Z6050,Z1858,Z1858⟩,⟨(R u49 Z2587 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3043 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R Z590 u16 16),Z4378,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1383,(R Z5269 u103 103),Z1383,Z1383⟩,⟨Z2160,Z6450,Z2160,Z2160⟩⟩,⟨⟨(R u84 Z177 84),Z3427,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u84 Z177 84)⟩,⟨(R Z905 u20 20),Z4745,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1505 29),Z5537,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2261 60),Z6813,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z320,Z3639,Z7640,Z320⟩,⟨Z1111,Z4911,Z1111,Z1111⟩,⟨Z1755,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1755,Z1755⟩,⟨Z2467,Z6982,Z2467,Z2467⟩⟩,⟨⟨Z492,(R (R Z4041 u62 62) u126 126),Z7782,Z492⟩,⟨Z1229,Z5093,Z1229,Z1229⟩,⟨Z1924,Z6134,Z1924,Z1924⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7231,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u60 Z3077 60) u64 64),(R (R Z7429 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z616 u80 80),Z4470,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1412,Z5419,Z1412,Z1412⟩,⟨Z2184,Z6523,Z2184,Z2184⟩⟩,⟨⟨(R u65 Z221 65),Z3489,Z7507,(R u65 Z221 65)⟩,⟨(R Z960 u20 20),Z4779,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1567 29),Z5593,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2294 u124 124),Z6850,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z351 u103 103),Z3719,Z7669,(R Z351 u103 103)⟩,⟨Z1139,Z4973,Z1139,Z1139⟩,⟨(R Z1812 u103 103),(R Z5789 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2510 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z510,Z4132,Z7833,Z510⟩,⟨(R u93 Z1286 93),(R Z5130 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1973 u104 104),(R (R Z6235 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u56 Z2747 56),(R (R Z7298 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3317,(R (R Z7447 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z714,(R Z4590 u103 103),Z714,Z714⟩,⟨(R u84 Z1444 84),Z5449,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2218,Z6673,Z2218,Z2218⟩⟩,⟨⟨Z269,Z3538,(R Z7530 u64 64),Z269⟩,⟨(R u84 Z1025 84),Z4826,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5625 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),Z6887,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z400 u80 80),Z3765,Z7699,(R Z400 u80 80)⟩,⟨Z1169,(R Z5004 u103 103),Z1169,Z1169⟩,⟨(R u40 Z1829 40),Z5954,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2530 49),(R Z7094 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z542,Z4206,Z542,Z542⟩,⟨Z1333,(R (R (R Z5170 u62 62) u103 103) u126 126),Z1333,Z1333⟩,⟨(R u40 Z2037 40),(R (R Z6314 u16 16) u80 80),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u56 (R u40 Z2843 40) 56),Z7320,(R u56 (R u40 Z2843 40) 56),(R u56 (R u40 Z2843 40) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2992,(R Z7391 u64 64),(R u1 Z12 1)⟩,⟨Z565,Z4332,Z565,Z565⟩,⟨Z1358,Z5241,Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z6390,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z159,Z3372,(R (R Z7476 u16 16) u80 80),Z159⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4703 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1487 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2248 60),(R (R Z6781 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z296,Z3596,Z7576,Z296⟩,⟨(R u93 Z1070 93),Z4862,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1712,(R (R Z5696 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u45 Z2393 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z470,Z3984,Z7739,Z470⟩,⟨Z1203,Z5060,Z1203,Z1203⟩,⟨(R Z1865 u104 104),Z6074,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2591 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u60 Z3054 60),(R (R Z7416 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z595,(R Z4392 u103 103),Z595,Z595⟩,⟨Z1390,(R (R Z5275 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2166,Z6466,Z2166,Z2166⟩⟩,⟨⟨(R u84 Z181 84),Z3451,Z7492,(R u84 Z181 84)⟩,⟨(R u84 Z920 84),Z4755,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1528 93),(R Z5551 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2272,Z6829,Z2272,Z2272⟩⟩,⟨⟨Z325,Z3645,Z7645,Z325⟩,⟨Z1117,Z4931,Z1117,Z1117⟩,⟨Z1760,(R (R Z5745 u62 62) u126 126),Z1760,Z1760⟩,⟨(R Z2484 u80 80),Z7017,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z498,Z4050,(R Z7786 u64 64),Z498⟩,⟨Z1235,Z5104,Z1235,Z1235⟩,⟨(R u40 Z1937 40),(R (R Z6175 u16 16) u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u84 Z2670 84),Z7254,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3242 127),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4546 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 Z1417 60),Z5426,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2188,Z6554,Z2188,Z2188⟩⟩,⟨⟨(R u65 Z233 65),Z3496,(R Z7511 u64 64),(R u65 Z233 65)⟩,⟨(R u84 Z970 84),Z4802,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5600 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2300 45),(R Z6855 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z356,Z3735,(R Z7677 u64 64),Z356⟩,⟨Z1143,Z4981,Z1143,Z1143⟩,⟨(R Z1817 u103 103),Z5796,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2514 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z517,Z4146,(R Z7847 u64 64),Z517⟩,⟨(R u93 Z1299 93),(R Z5140 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z1978 40),Z6258,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7303 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3321,(R (R Z7451 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z720 u80 80),(R (R Z4614 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1451,Z5458,Z1451,Z1451⟩,⟨Z2224,Z6720,Z2224,Z2224⟩⟩,⟨⟨Z277,Z3563,Z7535,Z277⟩,⟨(R u84 Z1029 84),(R Z4830 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1645,(R (R Z5636 u62 62) u126 126),Z1645,Z1645⟩,⟨Z2329,Z6907,Z2329,Z2329⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3830,Z7713,(R (R Z404 u80 80) u104 104)⟩,⟨Z1180,(R Z5013 u103 103),Z1180,Z1180⟩,⟨Z1833,Z5978,Z1833,Z1833⟩,⟨(R u113 Z2550 113),(R Z7144 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z546,Z4220,Z546,Z546⟩,⟨Z1341,Z5208,Z1341,Z1341⟩,⟨(R u40 Z2041 40),(R (R Z6334 u16 16) u80 80),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u56 (R u40 Z2850 40) 56),Z7334,(R u56 (R u40 Z2850 40) 56),(R u56 (R u40 Z2850 40) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2996 u124 124),(R (R Z7401 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z573,(R Z4340 u103 103),Z573,Z573⟩,⟨Z1365,Z5253,Z1365,Z1365⟩,⟨Z2136,Z6410,Z2136,Z2136⟩⟩,⟨⟨(R Z165 u20 20),Z3384,(R (R Z7480 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4736,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),Z5522,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2252 60),(R (R Z6786 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z300,Z3616,(R Z7596 u64 64),Z300⟩,⟨(R u93 Z1083 93),(R Z4876 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1734,Z5711,Z1734,Z1734⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6948,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z476,Z3994,Z7751,Z476⟩,⟨(R u56 Z1210 56),Z5066,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z1869 u104 104),Z6102,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2605 113),Z7203,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u60 Z3061 60),(R (R Z7420 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z605,Z4422,Z605,Z605⟩,⟨Z1396,(R (R Z5283 u62 62) u126 126),Z1396,Z1396⟩,⟨Z2175,Z6479,Z2175,Z2175⟩⟩,⟨⟨Z185,Z3458,Z7497,Z185⟩,⟨(R u84 Z924 84),Z4761,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1534 93),(R Z5560 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2279,Z6836,Z2279,Z2279⟩⟩,⟨⟨Z332,Z3689,(R Z7651 u64 64),Z332⟩,⟨Z1128,Z4955,Z1128,Z1128⟩,⟨Z1765,(R Z5762 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2490 49),(R Z7030 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z502,Z4078,Z7818,Z502⟩,⟨(R u84 Z1244 84),Z5108,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1957,Z6190,Z1957,Z1957⟩,⟨(R u113 Z2713 113),Z7278,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z3257 127),(R (R Z7438 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4556,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1425,Z5433,Z1425,Z1425⟩,⟨Z2197,Z6578,Z2197,Z2197⟩⟩,⟨⟨Z250,Z3503,Z7516,Z250⟩,⟨(R u84 Z1017 84),Z4806,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1593 93),Z5608,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2312 45),(R Z6868 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u40 Z363 40),Z3741,(R Z7686 u64 64),(R u40 Z363 40)⟩,⟨Z1147,Z4991,Z1147,Z1147⟩,⟨Z1821,(R Z5817 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2518 113),Z7084,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z524,Z4162,Z524,Z524⟩,⟨Z1316,(R Z5149 u103 103),Z1316,Z1316⟩,⟨Z1995,Z6286,Z1995,Z1995⟩,⟨(R Z2785 u126 126),Z7308,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3326,(R (R Z7456 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z745 u16 16),(R Z4627 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1468 29),(R Z5465 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2235,Z6737,Z2235,Z2235⟩⟩,⟨⟨Z284,Z3570,Z7546,Z284⟩,⟨(R u84 Z1033 84),Z4840,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1655 u80 80),(R Z5655 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2334 45),Z6929,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z429,Z3860,Z7719,Z429⟩,⟨Z1186,(R (R Z5019 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u40 Z1837 40),Z5994,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2554 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z551,(R (R Z4246 u62 62) u126 126),Z551,Z551⟩,⟨Z1346,Z5213,Z1346,Z1346⟩,⟨(R u40 Z2045 40),(R (R Z6343 u16 16) u80 80),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u56 (R u40 Z2859 40) 56),Z7341,(R u56 (R u40 Z2859 40) 56),(R u56 (R u40 Z2859 40) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 Z3009 60),(R (R Z7406 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z580,Z4370,Z580,Z580⟩,⟨Z1377,Z5262,Z1377,Z1377⟩,⟨Z2152,Z6434,Z2152,Z2152⟩⟩,⟨⟨(R u84 Z173 84),Z3412,(R (R Z7484 u16 16) u80 80),(R u84 Z173 84)⟩,⟨Z883,Z4741,Z883,Z883⟩,⟨Z1500,(R (R Z5530 u62 62) u126 126),Z1500,Z1500⟩,⟨Z2257,(R (R Z6790 u16 16) u80 80),Z2257,Z2257⟩⟩,⟨⟨Z310,Z3620,Z7633,Z310⟩,⟨Z1098,(R (R Z4892 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1749,Z5718,Z1749,Z1749⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6955,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z486,Z4013,Z7777,Z486⟩,⟨(R u56 Z1217 56),Z5088,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z1905 109),Z6118,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),Z7209,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u60 Z3068 60),(R (R Z7424 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z612 u80 80),Z4442,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1408,(R (R Z5296 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2179,Z6506,Z2179,Z2179⟩⟩,⟨⟨Z194,Z3464,Z7502,Z194⟩,⟨Z954,Z4772,Z954,Z954⟩,⟨(R u29 Z1555 29),(R (R Z5575 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2289 u124 124),Z6843,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z347,Z3713,Z7657,Z347⟩,⟨Z1135,(R (R Z4964 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1789,(R (R Z5772 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2506 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z506,(R (R Z4115 u62 62) u126 126),Z7823,Z506⟩,⟨(R u29 Z1260 29),Z5117,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1969,Z6210,Z1969,Z1969⟩,⟨(R u113 Z2726 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 (R Z3261 u125 125) 127),(R (R Z7442 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z693 u16 16),(R (R Z4582 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1434 u20 20),(R (R Z5441 u62 62) u126 126),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2211,Z6630,Z2211,Z2211⟩⟩,⟨⟨Z262,Z3528,(R Z7521 u64 64),Z262⟩,⟨(R u84 Z1021 84),Z4817,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1627 u16 16),(R (R Z5615 u62 62) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2317 109),(R Z6873 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u40 Z372 40),Z3760,Z7691,(R u40 Z372 40)⟩,⟨Z1155,Z4996,Z1155,Z1155⟩,⟨(R u40 Z1825 40),Z5838,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2525 49),Z7089,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z533,(R (R Z4183 u62 62) u126 126),Z533,Z533⟩,⟨Z1327,Z5158,Z1327,Z1327⟩,⟨(R u56 (R u40 Z2033 40) 56),(R (R Z6305 u16 16) u80 80),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u127 Z2828 127),Z7316,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3339,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z750,(R (R Z4666 u62 62) u126 126),Z750,Z750⟩,⟨(R u29 Z1474 29),Z5474,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2239,Z6755,Z2239,Z2239⟩⟩,⟨⟨Z288,Z3578,(R Z7551 u64 64),Z288⟩,⟨(R u84 Z1037 84),(R (R Z4847 u62 62) u126 126),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5666,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2357 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,Z7724,(R u65 Z446 65)⟩,⟨Z1193,(R (R (R Z5034 u62 62) u103 103) u126 126),Z1193,Z1193⟩,⟨Z1848,Z6034,Z1848,Z1848⟩,⟨(R u113 Z2558 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z557,Z4314,Z557,Z557⟩,⟨Z1350,Z5224,Z1350,Z1350⟩,⟨(R u56 (R u40 Z2049 40) 56),Z6350,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u113 Z2928 113),Z7353,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2946,Z7383,(R u1 Z8 1)⟩,⟨Z562,Z4324,Z562,Z562⟩,⟨Z1355,Z5238,Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z6374,(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨Z141,Z3357,(R (R (R Z7473 u16 16) u64 64) u80 80),Z141⟩,⟨(R Z773 u80 80),(R (R Z4687 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1484 93),Z5488,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2244,Z6776,Z2244,Z2244⟩⟩,⟨⟨Z293,Z3593,(R Z7565 u64 64),Z293⟩,⟨Z1042,Z4859,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5685 u62 62) u103 103) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2383 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z460,Z3974,Z7735,Z460⟩,⟨Z1199,(R (R Z5045 u62 62) u126 126),Z1199,Z1199⟩,⟨Z1859,Z6058,Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3044 127),(R (R Z7411 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z591 u16 16),Z4382,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1384,Z5270,Z1384,Z1384⟩,⟨Z2162,Z6454,Z2162,Z2162⟩⟩,⟨⟨Z178,Z3433,Z7489,Z178⟩,⟨(R Z906 u20 20),(R (R Z4749 u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1506 29),(R (R Z5540 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 Z2262 60),Z6818,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z321,Z3641,Z7641,Z321⟩,⟨Z1113,(R Z4913 u103 103),Z1113,Z1113⟩,⟨Z1756,(R (R Z5736 u62 62) u126 126),Z1756,Z1756⟩,⟨Z2473,Z6987,Z2473,Z2473⟩⟩,⟨⟨Z495,(R (R Z4042 u62 62) u126 126),Z7783,Z495⟩,⟨Z1230,(R Z5094 u103 103),Z1230,Z1230⟩,⟨(R u40 Z1925 40),Z6146,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7237 u64 64),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u60 Z3078 60) u64 64),(R (R Z7430 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z617 u80 80),(R Z4484 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1413,Z5420,Z1413,Z1413⟩,⟨Z2185,Z6534,Z2185,Z2185⟩⟩,⟨⟨(R u65 Z226 65),Z3491,Z7508,(R u65 Z226 65)⟩,⟨(R u84 Z967 84),(R (R Z4782 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1580 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2297 45),Z6851,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3722,Z7671,(R Z352 u103 103)⟩,⟨Z1140,(R (R Z4977 u62 62) u126 126),Z1140,Z1140⟩,⟨(R Z1813 u103 103),(R Z5790 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2511 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z511,Z4134,Z7834,Z511⟩,⟨(R u93 Z1287 93),(R (R Z5136 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1974 u104 104),Z6242,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u56 Z2750 56),(R (R Z7300 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3318,(R (R Z7448 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z715,(R Z4592 u103 103),Z715,Z715⟩,⟨Z1445,(R (R Z5452 u62 62) u126 126),Z1445,Z1445⟩,⟨Z2219,Z6675,Z2219,Z2219⟩⟩,⟨⟨Z270,Z3540,Z7532,Z270⟩,⟨(R u84 Z1026 84),Z4827,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5626 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),Z6890,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3773,Z7702,(R (R Z401 u80 80) u104 104)⟩,⟨Z1170,Z5005,Z1170,Z1170⟩,⟨(R u40 Z1830 40),(R (R Z5970 u16 16) u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2531 49),Z7111,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z543,Z4210,Z543,Z543⟩,⟨Z1335,(R (R Z5176 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u56 (R u40 Z2038 40) 56),(R (R Z6322 u16 16) u80 80),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u56 Z2844 56),Z7323,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z2993 u124 124) u126 126),(R (R Z7398 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z567,Z4334,Z567,Z567⟩,⟨Z1359,(R (R Z5245 u62 62) u126 126),Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z6402,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3373,(R (R Z7477 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4704 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1489 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2249,(R (R Z6782 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z297,Z3613,Z7588,Z297⟩,⟨(R u93 Z1076 93),Z4863,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1723,(R (R Z5700 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u45 Z2395 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z471,Z3990,Z7748,Z471⟩,⟨Z1204,Z5063,Z1204,Z1204⟩,⟨(R Z1866 u104 104),Z6078,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2602 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨Z35,(R u60 Z3055 60),(R (R Z7417 u16 16) u80 80),Z35⟩,⟨Z599,(R (R Z4414 u62 62) u126 126),Z599,Z599⟩,⟨Z1392,(R Z5277 u103 103),Z1392,Z1392⟩,⟨Z2170,Z6470,Z2170,Z2170⟩⟩,⟨⟨Z182,Z3452,Z7494,Z182⟩,⟨(R u84 Z921 84),Z4758,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1529 93),Z5552,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2273,Z6830,Z2273,Z2273⟩⟩,⟨⟨Z328,Z3649,Z7646,Z328⟩,⟨Z1119,Z4932,Z1119,Z1119⟩,⟨Z1761,(R Z5753 u103 103),Z1761,Z1761⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7021 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z499,Z4062,(R Z7790 u64 64),Z499⟩,⟨(R u84 Z1238 84),Z5105,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u40 Z1940 40),Z6178,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7258,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3244 127),(R (R Z7434 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z4547 u62 62) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1419,(R (R Z5429 u62 62) u126 126),Z1419,Z1419⟩,⟨Z2189,Z6558,Z2189,Z2189⟩⟩,⟨⟨(R u65 Z239 65),Z3498,Z7512,(R u65 Z239 65)⟩,⟨Z979,Z4803,Z979,Z979⟩,⟨(R u93 Z1590 93),Z5601,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2302 45),Z6863,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u40 Z357 40),Z3737,Z7679,(R u40 Z357 40)⟩,⟨Z1144,(R Z4983 u103 103),Z1144,Z1144⟩,⟨Z1818,(R (R Z5800 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2515 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z518,Z4150,(R Z7850 u64 64),Z518⟩,⟨Z1304,Z5141,Z1304,Z1304⟩,⟨(R u40 Z1983 40),Z6266,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7305 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3322,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨(R Z721 u80 80),(R (R Z4615 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u84 Z1453 84),Z5459,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2225,Z6726,Z2225,Z2225⟩⟩,⟨⟨Z281,Z3564,Z7536,Z281⟩,⟨(R u84 Z1030 84),Z4831,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1650,(R (R Z5641 u62 62) u126 126),Z1650,Z1650⟩,⟨(R u45 Z2330 45),Z6912,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3854,Z7715,(R (R Z405 u80 80) u104 104)⟩,⟨Z1181,Z5014,Z1181,Z1181⟩,⟨Z1834,Z5982,Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z7152,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z547,(R Z4222 u103 103),Z547,Z547⟩,⟨Z1342,Z5209,Z1342,Z1342⟩,⟨(R u56 (R u40 Z2042 40) 56),(R (R Z6338 u16 16) u80 80),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u56 (R u40 Z2852 40) 56),Z7336,(R u56 (R u40 Z2852 40) 56),(R u56 (R u40 Z2852 40) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2997 u126 126),(R (R Z7402 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z574,(R (R Z4361 u62 62) u126 126),Z574,Z574⟩,⟨Z1368,(R (R Z5256 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2144,Z6414,Z2144,Z2144⟩⟩,⟨⟨(R Z166 u20 20),Z3385,(R (R Z7481 u16 16) u80 80),(R Z166 u20 20)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4737,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),(R Z5524 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2254 60),(R (R Z6787 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z303,Z3617,Z7598,Z303⟩,⟨(R u93 Z1088 93),(R (R (R Z4881 u62 62) u103 103) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1735,Z5712,Z1735,Z1735⟩,⟨(R u109 Z2412 109),Z6950,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z478,Z3996,Z7754,Z478⟩,⟨(R u56 Z1211 56),Z5067,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z1870 u104 104),Z6106,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2612 113),Z7204,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u60 Z3062 60),(R (R Z7421 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z606,Z4426,Z606,Z606⟩,⟨Z1402,(R Z5285 u103 103),Z1402,Z1402⟩,⟨Z2176,Z6486,Z2176,Z2176⟩⟩,⟨⟨(R u84 Z186 84),Z3460,Z7499,(R u84 Z186 84)⟩,⟨Z926,(R (R Z4766 u62 62) u126 126),Z926,Z926⟩,⟨(R Z1552 u126 126),(R (R (R Z5564 u62 62) u103 103) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2281,Z6839,Z2281,Z2281⟩⟩,⟨⟨Z334,Z3708,Z7653,Z334⟩,⟨Z1131,Z4956,Z1131,Z1131⟩,⟨Z1770,(R Z5763 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2494 49),Z7039,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z503,Z4088,Z7819,Z503⟩,⟨(R Z1251 u120 120),Z5109,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1960,Z6194,Z1960,Z1960⟩,⟨(R u113 Z2714 113),Z7284,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 (R Z3258 u125 125) 127),(R (R Z7439 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4557 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1426 60),Z5434,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2198,Z6586,Z2198,Z2198⟩⟩,⟨⟨Z255,Z3505,Z7517,Z255⟩,⟨(R u84 Z1018 84),(R (R Z4811 u62 62) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5609 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2313 109),Z6869,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z365,Z3756,(R Z7687 u64 64),Z365⟩,⟨Z1148,Z4992,Z1148,Z1148⟩,⟨Z1822,(R (R (R Z5821 u62 62) u103 103) u126 126),Z1822,Z1822⟩,⟨(R u113 Z2519 113),Z7085,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z525,Z4164,Z525,Z525⟩,⟨Z1321,Z5150,Z1321,Z1321⟩,⟨Z1996,(R (R Z6294 u16 16) u80 80),Z1996,Z1996⟩,⟨(R (R Z2786 u120 120) u126 126),Z7309,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3327,(R (R Z7457 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z746 u16 16),(R (R (R Z4642 u62 62) u103 103) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1469 29),Z5466,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2236,Z6743,Z2236,Z2236⟩⟩,⟨⟨Z285,Z3572,Z7547,Z285⟩,⟨(R u84 Z1034 84),(R Z4841 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1656 u80 80),Z5658,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 Z2336 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7720,(R u65 Z434 65)⟩,⟨Z1187,(R (R Z5027 u62 62) u126 126),Z1187,Z1187⟩,⟨Z1838,Z6006,Z1838,Z1838⟩,⟨(R u113 Z2555 113),Z7176,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z554,(R (R Z4247 u62 62) u126 126),Z554,Z554⟩,⟨Z1347,Z5215,Z1347,Z1347⟩,⟨(R u56 (R u40 Z2046 40) 56),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7342 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3037 127),(R (R Z7407 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z581,Z4372,Z581,Z581⟩,⟨Z1380,Z5263,Z1380,Z1380⟩,⟨Z2156,Z6438,Z2156,Z2156⟩⟩,⟨⟨Z174,Z3413,(R (R (R Z7485 u16 16) u64 64) u80 80),Z174⟩,⟨Z900,Z4742,Z900,Z900⟩,⟨(R u29 Z1501 29),(R Z5534 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2258 60),(R (R Z6791 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z314,Z3632,Z7636,Z314⟩,⟨Z1102,(R (R Z4896 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1750,(R (R Z5723 u62 62) u126 126),Z1750,Z1750⟩,⟨Z2435,Z6957,Z2435,Z2435⟩⟩,⟨⟨Z488,Z4016,Z7778,Z488⟩,⟨(R u56 Z1221 56),Z5089,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z1906 109),Z6122,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),Z7212,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u60 Z3072 60),(R (R Z7425 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z613 u80 80),(R (R Z4462 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1409,Z5298,Z1409,Z1409⟩,⟨Z2180,Z6517,Z2180,Z2180⟩⟩,⟨⟨(R u1 Z195 1),Z3465,Z7503,(R u1 Z195 1)⟩,⟨(R Z957 u20 20),Z4774,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1556 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2291 u124 124),Z6845,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R Z348 u103 103),Z3715,Z7658,(R Z348 u103 103)⟩,⟨Z1136,Z4968,Z1136,Z1136⟩,⟨Z1791,Z5774,Z1791,Z1791⟩,⟨(R u113 Z2507 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z507,(R (R Z4116 u62 62) u126 126),Z7824,Z507⟩,⟨(R u29 Z1261 29),Z5118,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1970,Z6218,Z1970,Z1970⟩,⟨(R Z2731 u125 125),(R (R Z7295 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 (R Z3263 u125 125) 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨(R Z694 u16 16),(R (R Z4583 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1440,(R Z5446 u103 103),Z1440,Z1440⟩,⟨Z2212,Z6638,Z2212,Z2212⟩⟩,⟨⟨Z263,Z3530,Z7522,Z263⟩,⟨(R u84 Z1022 84),(R Z4818 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1628 u64 64),(R Z5617 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2318 109),Z6874,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z380,Z3762,Z7692,Z380⟩,⟨Z1158,Z4997,Z1158,Z1158⟩,⟨Z1826,(R (R Z5841 u62 62) u126 126),Z1826,Z1826⟩,⟨(R u49 Z2526 49),Z7091,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z536,(R (R Z4184 u62 62) u126 126),Z536,Z536⟩,⟨Z1328,(R (R Z5163 u62 62) u126 126),Z1328,Z1328⟩,⟨(R u40 Z2034 40),(R (R Z6306 u16 16) u80 80),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z2831 127),Z7317,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3341,(R (R Z7468 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z767,(R (R Z4667 u62 62) u126 126),Z767,Z767⟩,⟨(R u29 Z1476 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2240,Z6761,Z2240,Z2240⟩⟩,⟨⟨Z289,Z3579,Z7552,Z289⟩,⟨(R u84 Z1038 84),Z4849,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5667,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2359 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R Z7726 u64 64),(R u65 Z447 65)⟩,⟨Z1195,Z5036,Z1195,Z1195⟩,⟨Z1852,Z6038,Z1852,Z1852⟩,⟨(R u49 Z2578 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z558,Z4316,Z558,Z558⟩,⟨Z1351,Z5226,Z1351,Z1351⟩,⟨(R u56 (R u40 Z2050 40) 56),Z6354,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R u113 Z2933 113),Z7359,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u60 Z2962 60),Z7388,(R u1 Z10 1)⟩,⟨Z563,Z4326,Z563,Z563⟩,⟨Z1356,(R Z5239 u103 103),Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z6378,(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨Z146,Z3359,(R (R Z7474 u16 16) u80 80),Z146⟩,⟨(R Z774 u80 80),(R (R Z4688 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2245 60),(R Z6778 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z294,Z3594,Z7567,Z294⟩,⟨(R u29 Z1044 29),(R Z4860 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5691 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2384 45),(R (R Z6942 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z465,Z3975,Z7736,Z465⟩,⟨Z1200,(R (R Z5049 u62 62) u126 126),Z1200,Z1200⟩,⟨Z1860,Z6062,Z1860,Z1860⟩,⟨(R u49 Z2589 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3045,(R (R Z7412 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z593,Z4386,Z593,Z593⟩,⟨Z1385,Z5271,Z1385,Z1385⟩,⟨Z2164,Z6455,Z2164,Z2164⟩⟩,⟨⟨(R u84 Z179 84),Z3434,Z7490,(R u84 Z179 84)⟩,⟨(R Z907 u20 20),Z4751,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1508 29),(R Z5543 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2269,Z6824,Z2269,Z2269⟩⟩,⟨⟨Z322,Z3642,(R Z7642 u64 64),Z322⟩,⟨Z1114,Z4915,Z1114,Z1114⟩,⟨Z1757,Z5738,Z1757,Z1757⟩,⟨(R Z2482 u104 104),(R Z6991 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z496,(R (R Z4043 u62 62) u126 126),Z7784,Z496⟩,⟨(R u84 Z1232 84),Z5096,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u40 Z1928 40),Z6154,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7245,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 (R u29 Z3124 29) 45),(R (R Z7431 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4506 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,(R Z5423 u103 103),Z1414,Z1414⟩,⟨Z2186,Z6542,Z2186,Z2186⟩⟩,⟨⟨(R u65 Z227 65),Z3493,Z7509,(R u65 Z227 65)⟩,⟨(R u84 Z968 84),Z4799,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1581 93),Z5598,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2298 45),Z6853,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z353,Z3724,(R Z7672 u64 64),Z353⟩,⟨Z1141,Z4979,Z1141,Z1141⟩,⟨(R Z1814 u103 103),(R Z5791 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2512 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z512,Z4136,Z7840,Z512⟩,⟨(R u93 Z1292 93),Z5138,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,Z6246,Z1975,Z1975⟩,⟨Z2770,(R (R Z7301 u16 16) u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3319,(R (R Z7449 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z718 u80 80),Z4596,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u84 Z1447 84),(R Z5456 u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2222,Z6694,Z2222,Z2222⟩⟩,⟨⟨Z275,Z3542,Z7533,Z275⟩,⟨(R u84 Z1027 84),Z4828,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1639,(R Z5627 u103 103),Z1639,Z1639⟩,⟨(R u109 Z2326 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z402 u104 104),Z3823,(R Z7704 u64 64),(R Z402 u104 104)⟩,⟨Z1172,Z5006,Z1172,Z1172⟩,⟨(R u40 Z1831 40),Z5974,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2532 49),Z7115,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z544,Z4216,Z544,Z544⟩,⟨Z1336,(R (R Z5181 u62 62) u126 126),Z1336,Z1336⟩,⟨(R u40 Z2039 40),(R (R Z6326 u16 16) u80 80),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u56 (R u40 Z2846 40) 56),Z7329,(R u56 (R u40 Z2846 40) 56),(R u56 (R u40 Z2846 40) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2994 u124 124) u126 126),(R (R Z7399 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z568,Z4336,Z568,Z568⟩,⟨Z1360,Z5248,Z1360,Z1360⟩,⟨(R u109 Z2128 109),Z6403,(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨Z163,Z3375,(R (R (R Z7478 u16 16) u64 64) u80 80),Z163⟩,⟨(R u49 (R u1 Z849 1) 49),Z4733,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1490 93),Z5515,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2250 60),(R (R Z6783 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z298,Z3614,Z7591,Z298⟩,⟨(R u93 Z1077 93),(R (R Z4866 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1729,(R Z5709 u103 103),Z1729,Z1729⟩,⟨(R u45 Z2397 45),Z6946,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z472,Z3991,Z7749,Z472⟩,⟨(R u56 Z1205 56),Z5064,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1867 u104 104),Z6086,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2603 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u60 Z3056 60),(R (R Z7418 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z600,(R (R Z4415 u62 62) u126 126),Z600,Z600⟩,⟨Z1393,Z5278,Z1393,Z1393⟩,⟨Z2171,Z6475,Z2171,Z2171⟩⟩,⟨⟨(R u84 Z183 84),Z3454,Z7495,(R u84 Z183 84)⟩,⟨(R u84 Z922 84),Z4759,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1531 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2275,Z6833,Z2275,Z2275⟩⟩,⟨⟨Z329,Z3651,Z7648,Z329⟩,⟨Z1124,(R (R Z4935 u62 62) u126 126),Z1124,Z1124⟩,⟨Z1762,(R (R Z5759 u62 62) u126 126),Z1762,Z1762⟩,⟨(R (R Z2486 u80 80) u104 104),Z7022,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z500,Z4070,(R Z7793 u64 64),Z500⟩,⟨(R u84 Z1239 84),Z5106,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1949,Z6182,Z1949,Z1949⟩,⟨Z2681,Z7259,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3245 127),(R (R Z7435 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4548 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1420 60),Z5431,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2191,Z6562,Z2191,Z2191⟩⟩,⟨⟨Z244,Z3500,Z7513,Z244⟩,⟨Z981,Z4804,Z981,Z981⟩,⟨(R u93 Z1591 93),Z5603,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2306 45),Z6864,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z359,Z3738,(R Z7681 u64 64),Z359⟩,⟨Z1145,Z4985,Z1145,Z1145⟩,⟨(R u40 Z1819 40),(R (R Z5805 u62 62) u126 126),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2516 113),Z7082,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z519,Z4156,Z519,Z519⟩,⟨Z1307,(R (R Z5146 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u40 Z1984 40),Z6278,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R Z2783 u120 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3323,(R (R Z7454 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z722,(R (R Z4616 u62 62) u126 126),Z722,Z722⟩,⟨(R u84 Z1456 84),(R (R Z5462 u62 62) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2231,Z6729,Z2231,Z2231⟩⟩,⟨⟨Z282,Z3566,Z7537,Z282⟩,⟨(R u84 Z1031 84),Z4833,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1653 u80 80),(R (R Z5645 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2331 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z406,Z3858,Z7716,Z406⟩,⟨Z1183,Z5015,Z1183,Z1183⟩,⟨(R u40 Z1835 40),Z5983,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2552 113),Z7158,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z548,(R Z4224 u103 103),Z548,Z548⟩,⟨Z1343,Z5210,Z1343,Z1343⟩,⟨(R u40 Z2043 40),(R (R Z6341 u16 16) u80 80),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u56 Z2853 56),Z7338,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2998 u124 124) u126 126),(R (R Z7404 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z575,(R (R Z4362 u62 62) u126 126),Z575,Z575⟩,⟨Z1369,Z5259,Z1369,Z1369⟩,⟨Z2150,Z6422,Z2150,Z2150⟩⟩,⟨⟨(R Z167 u20 20),Z3408,(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z167 u20 20)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4738,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1496 93),Z5525,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2255,(R (R Z6788 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨Z308,Z3618,Z7618,Z308⟩,⟨Z1091,Z4884,Z1091,Z1091⟩,⟨Z1736,(R (R Z5715 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6952,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z480,Z4004,Z7760,Z480⟩,⟨Z1215,Z5068,Z1215,Z1215⟩,⟨Z1871,(R (R Z6110 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z7206,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u60 Z3066 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨Z607,Z4436,Z607,Z607⟩,⟨Z1406,(R (R (R Z5290 u62 62) u103 103) u126 126),Z1406,Z1406⟩,⟨Z2177,Z6494,Z2177,Z2177⟩⟩,⟨⟨(R u84 Z187 84),Z3462,(R Z7500 u64 64),(R u84 Z187 84)⟩,⟨Z934,Z4769,Z934,Z934⟩,⟨Z1553,Z5566,Z1553,Z1553⟩,⟨Z2283,Z6841,Z2283,Z2283⟩⟩,⟨⟨Z340,Z3710,Z7655,Z340⟩,⟨Z1133,Z4957,Z1133,Z1133⟩,⟨Z1787,(R (R (R Z5766 u62 62) u103 103) u126 126),Z1787,Z1787⟩,⟨(R u49 Z2497 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z504,Z4094,Z7820,Z504⟩,⟨Z1254,(R (R Z5113 u62 62) u126 126),Z1254,Z1254⟩,⟨Z1967,Z6198,Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R Z7286 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨Z87,(R u127 (R Z3259 u125 125) 127),(R (R Z7440 u16 16) u80 80),Z87⟩,⟨Z671,(R Z4558 u103 103),Z671,Z671⟩,⟨(R u60 Z1429 60),(R Z5435 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2199,Z6594,Z2199,Z2199⟩⟩,⟨⟨Z257,Z3506,Z7518,Z257⟩,⟨(R u84 Z1019 84),Z4815,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5610,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2314 109),Z6871,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u40 Z366 40),Z3758,Z7688,(R u40 Z366 40)⟩,⟨Z1149,(R Z4994 u103 103),Z1149,Z1149⟩,⟨(R u40 Z1823 40),(R (R (R Z5826 u62 62) u103 103) u126 126),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2521 113),Z7086,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z529,Z4166,Z529,Z529⟩,⟨Z1322,(R (R Z5155 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u40 Z2031 40),(R (R Z6298 u16 16) u80 80),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2787,Z7311,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3328,(R (R Z7458 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z747 u16 16),(R (R (R Z4643 u62 62) u103 103) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5471 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2237,(R (R Z6749 u16 16) u80 80),Z2237,Z2237⟩⟩,⟨⟨Z286,Z3574,Z7548,Z286⟩,⟨(R u84 Z1035 84),Z4842,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1657 u80 80),(R (R Z5661 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u45 Z2338 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3863,Z7721,(R u65 Z440 65)⟩,⟨Z1190,(R Z5029 u103 103),Z1190,Z1190⟩,⟨Z1846,Z6014,Z1846,Z1846⟩,⟨(R u113 Z2556 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z555,(R (R Z4248 u62 62) u126 126),Z555,Z555⟩,⟨Z1348,Z5217,Z1348,Z1348⟩,⟨(R u56 (R u40 Z2047 40) 56),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u113 Z2921 113),Z7346,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3038 127),(R (R Z7408 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z585,Z4374,Z585,Z585⟩,⟨Z1381,(R (R Z5266 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2158,Z6442,Z2158,Z2158⟩⟩,⟨⟨(R u84 Z175 84),Z3417,(R (R Z7486 u16 16) u80 80),(R u84 Z175 84)⟩,⟨Z901,(R Z4743 u103 103),Z901,Z901⟩,⟨(R u29 Z1502 29),Z5535,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2259 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z316,Z3633,Z7637,Z316⟩,⟨Z1107,Z4904,Z1107,Z1107⟩,⟨Z1751,(R Z5725 u103 103),Z1751,Z1751⟩,⟨(R u40 Z2446 40),(R Z6958 u64 64),(R u40 Z2446 40),(R u40 Z2446 40)⟩⟩,⟨⟨Z489,(R Z4018 u103 103),Z7779,Z489⟩,⟨(R Z1222 u20 20),Z5090,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u109 Z1917 109),Z6126,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2617 113),Z7224,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u60 Z3074 60) u64 64),(R (R Z7427 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z614 u80 80),(R (R Z4463 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1410,(R (R Z5301 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2182,Z6518,Z2182,Z2182⟩⟩,⟨⟨(R u1 Z200 1),Z3467,Z7505,(R u1 Z200 1)⟩,⟨(R Z958 u20 20),Z4775,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1564 29),Z5587,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2292 u124 124),Z6846,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R Z349 u103 103),Z3716,Z7667,(R Z349 u103 103)⟩,⟨Z1137,(R Z4971 u103 103),Z1137,Z1137⟩,⟨Z1799,(R (R Z5777 u62 62) u126 126),Z1799,Z1799⟩,⟨(R u113 Z2508 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z508,Z4122,Z7830,Z508⟩,⟨(R u29 Z1267 29),Z5120,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1971 u104 104),Z6223,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2734,(R (R Z7296 u16 16) u80 80),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3300 127),(R (R Z7444 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z695 u16 16),(R (R Z4584 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u84 Z1441 84),Z5447,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2213,Z6658,Z2213,Z2213⟩⟩,⟨⟨Z264,Z3531,Z7524,Z264⟩,⟨(R u84 Z1023 84),Z4820,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5619,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2319 109),(R Z6877 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z382,Z3763,Z7694,Z382⟩,⟨Z1160,(R (R Z5000 u62 62) u126 126),Z1160,Z1160⟩,⟨Z1827,(R (R Z5845 u62 62) u126 126),Z1827,Z1827⟩,⟨(R u49 Z2528 49),Z7092,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z539,Z4198,Z539,Z539⟩,⟨Z1329,(R Z5165 u103 103),Z1329,Z1329⟩,⟨(R u40 Z2035 40),(R (R Z6307 u16 16) u80 80),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7318,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3351,(R (R Z7469 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z768,(R (R Z4668 u62 62) u126 126),Z768,Z768⟩,⟨(R u29 Z1477 29),(R Z5481 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,(R (R Z6764 u16 16) u80 80),Z2241,Z2241⟩⟩,⟨⟨Z290,Z3585,Z7555,Z290⟩,⟨(R u84 Z1039 84),(R Z4851 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5670 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2360 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,Z7730,(R u65 Z452 65)⟩,⟨Z1196,Z5037,Z1196,Z1196⟩,⟨Z1853,(R (R Z6042 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z559,Z4317,Z559,Z559⟩,⟨Z1352,(R Z5227 u103 103),Z1352,Z1352⟩,⟨(R u40 Z2052 40),Z6358,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u113 Z2934 113),(R Z7369 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2982,Z7389,(R u1 Z11 1)⟩,⟨Z564,Z4330,Z564,Z564⟩,⟨Z1357,Z5240,Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z6386,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨Z152,Z3366,(R (R Z7475 u16 16) u80 80),Z152⟩,⟨Z776,(R (R Z4702 u62 62) u126 126),Z776,Z776⟩,⟨(R u93 Z1486 93),Z5494,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2246,(R (R Z6779 u16 16) u80 80),Z2246,Z2246⟩⟩,⟨⟨Z295,Z3595,Z7575,Z295⟩,⟨(R u29 Z1050 29),Z4861,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5693,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2386 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z466,Z3982,Z7738,Z466⟩,⟨Z1201,Z5058,Z1201,Z1201⟩,⟨Z1864,Z6066,Z1864,Z1864⟩,⟨(R u49 Z2590 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3049 u124 124),(R (R Z7413 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z594,(R Z4390 u103 103),Z594,Z594⟩,⟨Z1389,Z5272,Z1389,Z1389⟩,⟨Z2165,Z6458,Z2165,Z2165⟩⟩,⟨⟨Z180,Z3437,Z7491,Z180⟩,⟨Z908,Z4753,Z908,Z908⟩,⟨(R u93 Z1527 93),(R (R Z5549 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2270,(R Z6828 u64 64),Z2270,Z2270⟩⟩,⟨⟨Z323,Z3644,Z7643,Z323⟩,⟨Z1116,(R (R Z4919 u62 62) u126 126),Z1116,Z1116⟩,⟨Z1759,(R (R Z5741 u62 62) u126 126),Z1759,Z1759⟩,⟨(R (R Z2483 u80 80) u104 104),Z7003,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z497,(R (R Z4044 u62 62) u126 126),Z7785,Z497⟩,⟨(R u84 Z1233 84),(R (R Z5100 u62 62) u126 126),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u40 Z1936 40),(R (R Z6174 u16 16) u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u84 Z2664 84),Z7248,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 (R u29 Z3125 29) 45),(R (R Z7432 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4508 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1416,Z5424,Z1416,Z1416⟩,⟨Z2187,Z6546,Z2187,Z2187⟩⟩,⟨⟨(R u65 Z232 65),Z3495,Z7510,(R u65 Z232 65)⟩,⟨(R u84 Z969 84),Z4800,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1582 93),Z5599,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2299 45),Z6854,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z354,Z3733,Z7676,Z354⟩,⟨Z1142,Z4980,Z1142,Z1142⟩,⟨Z1815,(R (R (R Z5794 u62 62) u103 103) u126 126),Z1815,Z1815⟩,⟨(R u113 Z2513 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z513,Z4138,(R Z7841 u64 64),Z513⟩,⟨(R u93 Z1293 93),Z5139,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1976 u104 104),Z6254,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2779,(R (R Z7302 u16 16) u80 80),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3320,(R (R Z7450 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z719 u80 80),Z4600,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u84 Z1450 84),Z5457,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2223,(R (R Z6716 u16 16) u80 80),Z2223,Z2223⟩⟩,⟨⟨Z276,Z3547,Z7534,Z276⟩,⟨(R u84 Z1028 84),Z4829,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1641,(R (R (R Z5630 u62 62) u103 103) u126 126),Z1641,Z1641⟩,⟨(R (R u109 Z2328 109) u125 125),Z6903,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3828,Z7712,(R (R Z403 u80 80) u104 104)⟩,⟨Z1177,(R (R Z5010 u62 62) u126 126),Z1177,Z1177⟩,⟨Z1832,Z5975,Z1832,Z1832⟩,⟨(R u113 Z2549 113),Z7130,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z545,Z4218,Z545,Z545⟩,⟨Z1337,(R (R Z5185 u62 62) u126 126),Z1337,Z1337⟩,⟨(R u56 (R u40 Z2040 40) 56),(R (R Z6330 u16 16) u80 80),(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,⟨(R u56 Z2847 56),Z7332,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z2995 u124 124) u126 126),(R (R Z7400 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z569,(R Z4338 u103 103),Z569,Z569⟩,⟨Z1362,Z5249,Z1362,Z1362⟩,⟨Z2133,Z6406,Z2133,Z2133⟩⟩,⟨⟨(R Z164 u20 20),Z3382,(R (R Z7479 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4734,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1491 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2251,(R (R Z6784 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z299,Z3615,Z7592,Z299⟩,⟨(R u93 Z1082 93),(R (R Z4874 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1733,Z5710,Z1733,Z1733⟩,⟨(R u109 Z2409 109),Z6947,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z475,Z3992,Z7750,Z475⟩,⟨Z1209,(R Z5065 u103 103),Z1209,Z1209⟩,⟨Z1868,Z6090,Z1868,Z1868⟩,⟨(R u113 Z2604 113),Z7202,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u60 Z3060 60),(R (R Z7419 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z601,(R (R Z4416 u62 62) u126 126),Z601,Z601⟩,⟨Z1394,Z5279,Z1394,Z1394⟩,⟨Z2174,Z6478,Z2174,Z2174⟩⟩,⟨⟨(R u84 Z184 84),Z3455,Z7496,(R u84 Z184 84)⟩,⟨(R u84 Z923 84),(R Z4760 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1532 93),(R Z5559 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2277,Z6834,Z2277,Z2277⟩⟩,⟨⟨Z331,Z3675,Z7649,Z331⟩,⟨Z1125,Z4952,Z1125,Z1125⟩,⟨Z1763,(R Z5761 u103 103),Z1763,Z1763⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7026 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z501,Z4074,(R Z7795 u64 64),Z501⟩,⟨Z1241,(R Z5107 u103 103),Z1241,Z1241⟩,⟨Z1956,Z6186,Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z7275,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3246 127),(R (R Z7437 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4553,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1423 60),Z5432,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2194,Z6574,Z2194,Z2194⟩⟩,⟨⟨Z247,Z3501,Z7515,Z247⟩,⟨Z988,(R Z4805 u103 103),Z988,Z988⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5606 u62 62) u126 126),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2307 45),Z6866,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u40 Z360 40),Z3739,Z7685,(R u40 Z360 40)⟩,⟨Z1146,(R (R Z4989 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1820,(R (R Z5809 u62 62) u126 126),Z1820,Z1820⟩,⟨(R u113 Z2517 113),Z7083,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z522,(R Z4160 u103 103),Z522,Z522⟩,⟨Z1315,Z5148,Z1315,Z1315⟩,⟨(R u40 Z1987 40),Z6283,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7307,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,(R (R Z7455 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z724,(R Z4621 u103 103),Z724,Z724⟩,⟨(R Z1462 u124 124),Z5464,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2234,(R (R Z6733 u16 16) u80 80),Z2234,Z2234⟩⟩,⟨⟨Z283,Z3569,(R Z7538 u64 64),Z283⟩,⟨(R u84 Z1032 84),(R (R Z4836 u62 62) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1654,Z5653,Z1654,Z1654⟩,⟨(R u45 Z2333 45),Z6927,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3859,Z7718,(R u1 Z408 1)⟩,⟨Z1184,Z5016,Z1184,Z1184⟩,⟨(R u40 Z1836 40),Z5990,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2553 113),(R Z7162 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z550,(R (R Z4245 u62 62) u126 126),Z550,Z550⟩,⟨Z1345,Z5211,Z1345,Z1345⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z6342 u16 16) u80 80),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u56 (R u40 Z2856 40) 56),Z7340,(R u56 (R u40 Z2856 40) 56),(R u56 (R u40 Z2856 40) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2999,(R (R Z7405 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z579,(R (R Z4363 u62 62) u126 126),Z579,Z579⟩,⟨Z1370,(R Z5260 u103 103),Z1370,Z1370⟩,⟨Z2151,Z6426,Z2151,Z2151⟩⟩,⟨⟨Z172,Z3410,(R (R Z7483 u16 16) u80 80),Z172⟩,⟨(R u113 (R u65 Z876 65) 113),Z4739,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5526,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 Z2256 60),(R (R Z6789 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z309,Z3619,Z7623,Z309⟩,⟨Z1095,(R (R Z4887 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1737,(R Z5717 u103 103),Z1737,Z1737⟩,⟨(R u109 Z2421 109),Z6953,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z483,Z4006,Z7776,Z483⟩,⟨(R u56 Z1216 56),(R (R Z5071 u62 62) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 Z1873 45),Z6114,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),Z7208,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u60 Z3067 60),(R (R Z7423 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z611,(R Z4438 u103 103),Z611,Z611⟩,⟨Z1407,Z5292,Z1407,Z1407⟩,⟨Z2178,Z6498,Z2178,Z2178⟩⟩,⟨⟨Z189,Z3463,Z7501,Z189⟩,⟨Z936,Z4770,Z936,Z936⟩,⟨(R u29 Z1554 29),(R (R Z5570 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2286,Z6842,Z2286,Z2286⟩⟩,⟨⟨Z343,Z3712,Z7656,Z343⟩,⟨Z1134,Z4960,Z1134,Z1134⟩,⟨Z1788,Z5769,Z1788,Z1788⟩,⟨(R u49 Z2505 49),Z7054,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z505,(R (R Z4114 u62 62) u126 126),Z7821,Z505⟩,⟨(R u29 Z1255 29),Z5116,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,Z6206,Z1968,Z1968⟩,⟨(R u113 Z2720 113),Z7290,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨Z88,(R u127 (R Z3260 u125 125) 127),(R (R Z7441 u16 16) u80 80),Z88⟩,⟨(R Z692 u16 16),(R Z4560 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u60 Z1432 60),Z5436,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2209,(R Z6598 u64 64),Z2209,Z2209⟩⟩,⟨⟨Z261,Z3527,Z7520,Z261⟩,⟨(R u84 Z1020 84),Z4816,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1606,Z5612,Z1606,Z1606⟩,⟨(R u109 Z2315 109),Z6872,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u40 Z369 40),Z3759,Z7690,(R u40 Z369 40)⟩,⟨Z1154,Z4995,Z1154,Z1154⟩,⟨(R u40 Z1824 40),(R (R (R Z5830 u62 62) u103 103) u126 126),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2522,Z7088,Z2522,Z2522⟩⟩,⟨⟨Z531,(R (R Z4182 u62 62) u126 126),Z531,Z531⟩,⟨Z1323,(R Z5157 u103 103),Z1323,Z1323⟩,⟨(R u40 Z2032 40),(R (R Z6302 u16 16) u80 80),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u56 Z2797 56),Z7314,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3333,(R (R Z7459 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z748 u16 16),(R (R (R Z4644 u62 62) u103 103) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5473 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2238,Z6754,Z2238,Z2238⟩⟩,⟨⟨Z287,Z3575,Z7550,Z287⟩,⟨(R u84 Z1036 84),Z4844,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1658 u80 80),(R Z5664 u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2356 109),(R (R Z6934 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3864,Z7723,(R u65 Z441 65)⟩,⟨Z1191,(R Z5030 u103 103),Z1191,Z1191⟩,⟨Z1847,Z6030,Z1847,Z1847⟩,⟨(R u113 Z2557 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z556,Z4313,Z556,Z556⟩,⟨Z1349,(R (R Z5220 u62 62) u126 126),Z1349,Z1349⟩,⟨(R u40 Z2048 40),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u113 Z2927 113),Z7350,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3042 127),(R (R Z7409 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z588 u16 16),Z4376,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1382,Z5268,Z1382,Z1382⟩,⟨Z2159,(R Z6446 u64 64),Z2159,Z2159⟩⟩,⟨⟨Z176,Z3422,(R (R (R Z7487 u16 16) u64 64) u80 80),Z176⟩,⟨(R Z904 u20 20),Z4744,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1503 29),Z5536,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2260,Z6809,Z2260,Z2260⟩⟩,⟨⟨Z317,Z3635,Z7638,Z317⟩,⟨Z1108,Z4910,Z1108,Z1108⟩,⟨Z1753,(R Z5726 u103 103),Z1753,Z1753⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6981 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z491,(R Z4020 u103 103),Z7780,Z491⟩,⟨(R u84 Z1228 84),Z5092,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1920 u103 103),Z6130,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2628,Z7227,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u60 Z3075 60) u64 64),(R (R Z7428 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z615,(R (R Z4464 u62 62) u126 126),Z615,Z615⟩,⟨Z1411,(R (R Z5305 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2183,Z6519,Z2183,Z2183⟩⟩,⟨⟨Z218,Z3488,Z7506,Z218⟩,⟨(R Z959 u20 20),(R Z4776 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1565 29),Z5588,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2293 u124 124),Z6849,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R Z350 u103 103),Z3718,Z7668,(R Z350 u103 103)⟩,⟨Z1138,Z4972,Z1138,Z1138⟩,⟨Z1800,(R (R Z5781 u62 62) u126 126),Z1800,Z1800⟩,⟨(R u113 Z2509 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z509,Z4124,(R Z7831 u64 64),Z509⟩,⟨(R u93 Z1281 93),(R (R Z5125 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1972 u104 104),(R (R Z6234 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u56 Z2738 56),(R (R Z7297 u16 16) u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7446 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z696,(R Z4589 u103 103),Z696,Z696⟩,⟨Z1442,Z5448,Z1442,Z1442⟩,⟨Z2217,Z6662,Z2217,Z2217⟩⟩,⟨⟨Z267,Z3536,Z7525,Z267⟩,⟨(R u84 Z1024 84),(R (R Z4824 u62 62) u126 126),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5623 u62 62) u126 126),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2321 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z385,Z3764,Z7698,Z385⟩,⟨Z1167,Z5002,Z1167,Z1167⟩,⟨Z1828,(R (R Z5855 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u49 Z2529 49),Z7093,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z541,Z4202,Z541,Z541⟩,⟨Z1330,(R Z5166 u103 103),Z1330,Z1330⟩,⟨(R u56 (R u40 Z2036 40) 56),(R (R Z6310 u16 16) u80 80),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u56 Z2841 56),(R Z7319 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3352,(R (R Z7471 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z771 u80 80),(R (R Z4685 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1479 29),(R Z5482 u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2242,Z6766,Z2242,Z2242⟩⟩,⟨⟨Z291,Z3589,(R Z7556 u64 64),Z291⟩,⟨(R u84 Z1040 84),Z4854,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5672 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2362 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z455,Z3881,(R Z7731 u64 64),Z455⟩,⟨Z1197,(R (R Z5040 u62 62) u126 126),Z1197,Z1197⟩,⟨Z1854,Z6046,Z1854,Z1854⟩,⟨(R u49 Z2586 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z560,Z4318,Z560,Z560⟩,⟨Z1353,(R (R Z5233 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z6362,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),Z7378,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37712 ok37712)
