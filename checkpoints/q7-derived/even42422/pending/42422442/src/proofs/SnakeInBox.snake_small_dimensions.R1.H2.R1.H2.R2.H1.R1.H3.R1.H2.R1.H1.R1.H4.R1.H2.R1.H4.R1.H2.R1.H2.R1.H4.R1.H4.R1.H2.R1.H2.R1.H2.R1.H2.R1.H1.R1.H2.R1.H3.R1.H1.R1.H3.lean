import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s39317 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 57349) (lf 57349)) (node (lf 119307280507017) (lf 864770298930003984) (lf 119307280507017) (lf 119307280507017)) (node (lf 864792845361676440) (lf 117659287601196) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 876647) (lf 1071931485487497224) (lf 876647) (lf 876647))) (node (node (lf 13355901063) (lf 3244399) (lf 13355901063) (lf 13355901063)) (node (lf 125906229436549) (lf 963853888913047576) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 1008911876090396736) (lf 680003) (lf 680003)) (node (lf 132506789404841) (lf 101165136543766) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7527046286980976582794) (lf 1376419) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062952877763625100) (lf 8855401011470265925660) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 1062934733740933134) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419347177) (lf 134153707094086) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516071190675) (lf 8855121781696298680336) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 1008901985317683246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 972895731106496662) (lf 1044926383417786406) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3195139) (lf 9076770962947600744504) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 1302683) (lf 131951059927056) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 918829987132964910) (lf 1466539) (lf 1466539)) (node (lf 1990819) (lf 129751768203276) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 878287698908119056) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486322024707362447522) (lf 711654508668895260) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1468229559387742274) (lf 14362001492) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 13429734148749317144652) (lf 1062931982679932950) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671497359) (lf 878307492130979886) (lf 10671497359) (lf 10671497359)) (node (lf 1071952929991475342) (lf 6715389548831227346974) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15973564614) (lf 1098959681194197012) (lf 15973564614) (lf 15973564614)) (node (lf 2007157) (lf 129757942218856) (lf 2007157) (lf 2007157))) (node (node (lf 30238247673863) (lf 6641539514444890226704) (lf 30238247673863) (lf 30238247673863)) (node (lf 93696104703966975552176150) (lf 1008911880922333248) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622509721) (lf 1062957274601717828) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244301) (lf 1108004263508508752) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 34636696838159) (lf 6420241640352802766872) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058205) (lf 8265006135112823734324) (lf 12685058205) (lf 12685058205)) (node (lf 15638241445) (lf 9530114062) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 878287699444989976) (lf 11476787339) (lf 11476787339)) (node (lf 1044928033423917192) (lf 7084324429206577840156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15637995657) (lf 1044920334828765192) (lf 15637995657) (lf 15637995657)) (node (lf 1648379043718709350) (lf 17181212708) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 5435957263) (lf 12886237248) (lf 5435957263) (lf 5435957263)) (node (lf 1369155863667130384) (lf 8855247890182446678046) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 16309182611) (lf 13288824902) (lf 16309182611) (lf 16309182611)) (node (lf 1112522164304265398) (lf 7969822192339821985828) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488019) (lf 11275468816) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 6715398563727063498796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 134150821412944) (lf 1728667) (lf 1728667)) (node (lf 3473693) (lf 9003074085033454960744) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 1400995) (lf 8855247886883911794712) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 8855301946572114755638) (lf 12819226783) (lf 12819226783)) (node (lf 7986798631) (lf 127553281785876) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049483) (lf 107212853379100) (lf 95118293049483) (lf 95118293049483)) (node (lf 3020201997) (lf 8855247889082935050268) (lf 3020201997) (lf 3020201997)) (node (lf 1925323) (lf 1044920335097200652) (lf 1925323) (lf 1925323)) (node (lf 16040911023) (lf 130854232637496) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 14362894422) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 10603888670) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232641372183) (lf 747687708499165220) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249001711) (lf 972868784883367974) (lf 17249001711) (lf 17249001711))) (node (node (lf 48929945346069) (lf 8855220860888101011472) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543129) (lf 7084369473998944649260) (lf 4362543129) (lf 4362543129)) (node (lf 6376054815) (lf 81372987424776) (lf 6376054815) (lf 6376054815)) (lf 3309863)))) (node (node (node (node (lf 286727) (lf 3195197) (lf 286727) (lf 286727)) (node (lf 119309428007049) (lf 105562780467216) (lf 119309428007049) (lf 119309428007049)) (node (lf 1007677) (lf 7084360467899201519662) (lf 1007677) (lf 1007677)) (node (lf 1925349) (lf 78074720927756) (lf 1925349) (lf 1925349))) (node (node (lf 9739988966106397196292) (lf 3482023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526037914533249156) (lf 8265105198911463276568) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 8855401031261475225664) (lf 1728707) (lf 1728707)) (node (lf 15638241449) (lf 118757322850326) (lf 15638241449) (lf 15638241449))) (node (node (lf 25840603766799) (lf 810742495423397932) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154436111) (lf 131951865233436) (lf 3154436111) (lf 3154436111)) (node (lf 130305886822541) (lf 698140415546802196) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753663541484) (lf 15570108496) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99516071190661) (lf 6346382602065745772560) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 918833291304992820) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 1107976778201088038) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 8781713129760258621496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 10478020865789331144716) (lf 85772107743256) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548349) (lf 1080959575597416494) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 9002749775282748817420) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268778629) (lf 878296495001272336) (lf 10268778629) (lf 10268778629)) (node (lf 101716168335525) (lf 774711505353801756) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027736550504384708614) (lf 131955757547606) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307900154029) (lf 9003074039953478221846) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222795) (lf 1080971124630487086) (lf 11745222795) (lf 11745222795)) (node (lf 4362461229) (lf 7895981169550786134046) (lf 4362461229) (lf 4362461229)) (node (lf 130855441318030) (lf 738675561106538518) (lf 130855441318030) (lf 130855441318030)) (node (lf 16443654324) (lf 17181769832) (lf 16443654324) (lf 16443654324))) (node (node (lf 30238650327047) (lf 711647911599128592) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802102669491) (lf 963882481718313036) (lf 135802102669491) (lf 135802102669491)) (node (lf 778333) (lf 140750642962500) (lf 778333) (lf 778333)) (node (lf 3293455) (lf 1099005860212703312) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (node (lf 10551960982613777399830) (lf 7527046284777389129752) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 963869282075836468) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 17181032462) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888523) (lf 963877532842246168) (lf 24740957888523) (lf 24740957888523)) (node (lf 3154485291) (lf 8855211860285916020764) (lf 3154485291) (lf 3154485291)) (node (lf 15638143113) (lf 698136016963354636) (lf 15638143113) (lf 15638143113)) (node (lf 1648379043718676526) (lf 118758396592166) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 5435957257) (lf 112163272949836) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 8855256897381701435422) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 1007696) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986815065) (lf 7969885242734605287460) (lf 7986815065) (lf 7986815065))) (node (node (lf 118208171532423) (lf 7084324422609508073488) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 7895990184446622285868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 140751985139800) (lf 6510321749) (lf 6510321749)) (lf 3408159))) (node (node (node (lf 4764852231) (lf 3539297) (lf 4764852231) (lf 4764852231)) (node (lf 10773348927599370608674) (lf 8264961083723387158552) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1441187619047702584) (lf 8855355989767643299894) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 135249863294996) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 10469531676) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 7527136358968959959068) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 1107970729880502284) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856946281) (lf 108864805060676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 16107462768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 123155906297886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 972867689868099620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17181884654) (lf 1153055656166457382) (lf 17181884654) (lf 17181884654))) (node (node (lf 31337759285257) (lf 7527082309176361648144) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974297) (lf 864785692092792876) (lf 101717107974297) (lf 101717107974297)) (node (lf 12986944728738600517712) (lf 101164197019656) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211569)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 7969822186296669536392) (lf 963849490866536464) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 94905178124558540946620442) (lf 7084369475098456277038) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925351) (lf 90169349013516) (lf 1925351) (lf 1925351))) (node (node (lf 1188963496839159814) (lf 3408249) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10847144907794593103878) (lf 131951596797976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940565910645915652) (lf 131954281152576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 135249997512726) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448974183116652550) (lf 918841537910636588) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943849737030778894) (lf 819747501761806366) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062962225558880396) (lf 747682760227078164) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986913395) (lf 16509747280) (lf 7986913395) (lf 7986913395))) (node (node (lf 810733705035423890) (lf 7084252365015470014480) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 34638441930791) (lf 12080971828) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288983) (lf 972878684984377400) (lf 6510288983) (lf 6510288983)) (node (lf 3383707) (lf 1153055657374416952) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3457357) (lf 872488965) (lf 872488965)) (node (lf 85837127663780156267462668) (lf 810740302104395800) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 123156980039726) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 1153040261258608652) (lf 7315693637) (lf 7315693637))) (node (node (lf 11342585993) (lf 918813493921341456) (lf 11342585993) (lf 11342585993)) (node (lf 128105521160359) (lf 918826693429919772) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430036103) (lf 698139315229851656) (lf 14430036103) (lf 14430036103)) (node (lf 130307497500845) (lf 108862657576996) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745353871) (lf 864790088797028387) (lf 11745353871) (lf 11745353871)) (node (lf 7583834159) (lf 783713202218582046) (lf 7583834159) (lf 7583834159)) (node (lf 62128917192721) (lf 85222218137622) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 17181802604) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834835) (lf 774711504548495376) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669479) (lf 131952670539860) (lf 135802102669479) (lf 135802102669479)) (node (lf 778323) (lf 1071965573368102982) (lf 778323) (lf 778323)) (node (lf 3375385) (lf 1099008059235991632) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 855771350710796430) (lf 6715398552731947221016) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 8855401024664405458996) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 82473304375316) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217707533) (lf 13087473688) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452171) (lf 8855220867485170778140) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874094915720) (lf 9396248588) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16175194343) (lf 135251071254566) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724123619464) (lf 13690830915) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308953267) (lf 7896071241543333707806) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 15838961772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852597305) (lf 9076689887159191650340) (lf 7852597305) (lf 7852597305))) (node (node (lf 7895918115861830975622) (lf 8855211853688846254096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 6715425585324827770924) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 1099009161364930670) (lf 6241820701) (lf 6241820701)) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 99517413531813) (lf 864774696976515096) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620231151800) (lf 117659958689846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 891794095449096212) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 10940039198) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884133) (lf 8855301932278463594524) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 738675560569667598) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211049) (lf 129755526299716) (lf 7584211049) (lf 7584211049))) (node (node (lf 46731190509587) (lf 5829855753602429288464) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573477) (lf 864785697729937452) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415315) (lf 1071946881670430756) (lf 135804250415315) (lf 135804250415315)) (node (lf 16510730430) (lf 9002902921859335503928) (lf 16510730430) (lf 16510730430))) (node (node (lf 10330573011789929414664) (lf 98965710602256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288703145) (lf 105564659515436) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401323098192) (lf 130851011411976) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 237595) (lf 8855401004873196158992) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 864786791604420654) (lf 1548443) (lf 1548443)) (node (lf 1990891) (lf 108861046964236) (lf 1990891) (lf 1990891))) (node (node (lf 9731907719) (lf 3187075) (lf 9731907719) (lf 9731907719)) (node (lf 100616656707719) (lf 6641539521041959993372) (lf 100616656707719) (lf 100616656707719)) (node (lf 15369543813) (lf 123158993305676) (lf 15369543813) (lf 15369543813)) (node (lf 15772246187) (lf 882787995705966614) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365063) (lf 11543273516) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458746023) (lf 1080956280149770270) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040681671) (lf 85222083919892) (lf 16040681671) (lf 16040681671)) (node (lf 16577880275) (lf 130856380121176) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 85771570872336) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 12215189558) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332377) (lf 891820488761327684) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293449) (lf 1153040265150922822) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3293521) (lf 1409392645) (lf 1409392645)) (node (lf 990895282651873428) (lf 963862689435271192) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 100067638165556) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 9002677718788222386190) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 9663963152) (lf 1006739467) (lf 1006739467)) (node (lf 128104447385737) (lf 11275567132) (lf 128104447385737) (lf 128104447385737)) (node (lf 15637995717) (lf 882790748243132424) (lf 15637995717) (lf 15637995717)) (node (lf 1080994218401956012) (lf 129753378816036) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1140973581) (lf 13087703092) (lf 1140973581) (lf 1140973581)) (node (lf 7583670289) (lf 6715425577628246376478) (lf 7583670289) (lf 7583670289)) (node (lf 1728595) (lf 11141341222) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 135256305746036) (lf 16577880247) (lf 16577880247))) (node (node (lf 118208171548823) (lf 918826692624613392) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968418967) (lf 14362673238) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810643) (lf 118757658394704) (lf 1810643) (lf 1810643)) (node (lf 3522841) (lf 9076843038133824847960) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 303139) (lf 95667712540696) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 131953475846196) (lf 1581247) (lf 1581247)) (node (lf 7986864231) (lf 107762072190996) (lf 7986864231) (lf 7986864231))) (node (node (lf 81000834017446539126980612) (lf 783715955829489692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 7527082315773431414812) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 882790748511567884) (lf 5167996939) (lf 5167996939)) (node (lf 16175194287) (lf 12348686392) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 1335380) (lf 1204243) (lf 1204243)) (node (lf 31339638579237) (lf 7896125284738862252062) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254343) (lf 16510050422) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862825528) (lf 8781695104366632828964) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 7896026205551422750854) (lf 7084333429808762830864) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655833) (lf 7896017206044386557996) (lf 3825655833) (lf 3825655833)) (node (lf 14832738461) (lf 630578719991365640) (lf 14832738461) (lf 14832738461)) (lf 3326245))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 125906229469349) (lf 105563317338136) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441906360) (lf 7896125303430559924288) (lf 140750441906360) (lf 140750441906360)) (node (lf 1908841) (lf 9003056024455457079316) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 107213927809068) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062952877763674276) (lf 963856087936303132) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344237589254090412032012) (lf 891797947900542990) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584161873) (lf 13288210502) (lf 7584161873) (lf 7584161873))) (node (node (lf 29139004465157) (lf 6641512492847125954576) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973625493) (lf 1080958479844114476) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 882796796832153638) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419248833) (lf 1107986671322398776) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 84122774184073) (lf 8264961079325340647440) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495992488) (lf 963864884029325356) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17181712600) (lf 747672310303211528) (lf 17181712600) (lf 17181712600)) (lf 3359031))))) (node (node (node (node (node (lf 90117) (lf 3211577) (lf 90117) (lf 90117)) (node (lf 119309428007063) (lf 7896071233846752313360) (lf 119309428007063) (lf 119309428007063)) (node (lf 516157) (lf 8855446056262632734764) (lf 516157) (lf 516157)) (node (lf 843843) (lf 9002983960264349253640) (lf 843843) (lf 843843))) (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 6641602578041397330052) (lf 1008889885857841176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 1080969471202066496) (lf 1614019) (lf 1614019)) (node (lf 15638257833) (lf 107762206408726) (lf 15638257833) (lf 15638257833))) (node (node (lf 7527046286980775231620) (lf 783720904101576748) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 117658213859356) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 1071941932995690510) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153054011731837160) (lf 135253218738246) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99516339626131) (lf 83572547584016) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 1080959579355742254) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270019068054) (lf 1062940781927301158) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3219847) (lf 1153040264211398712) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 1269907) (lf 5829873772398985314328) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 8855355985369596788782) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 130851279847436) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454789) (lf 107213659176976) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486285992611741450374) (lf 7895918118056491204636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468220762288046086) (lf 15033172052) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 110016382146554406048989228) (lf 1071939182068891670) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745239183) (lf 918829992434565166) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260750) (lf 7084324430306089467934) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13557612686) (lf 140747891441684) (lf 13557612686) (lf 13557612686)) (node (lf 7852433461) (lf 130857453863016) (lf 7852433461) (lf 7852433461))) (node (node (lf 47832447000599) (lf 6715326490739862650896) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 1080969474960392256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384921) (lf 1071964473856475204) (lf 14564384921) (lf 14564384921)) (node (lf 3162383) (lf 140751984590928) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (node (lf 52228882882575) (lf 6641602569237720039448) (lf 52228882882575) (lf 52228882882575)) (node (lf 12684992669) (lf 8855301945472603127860) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 118756785979406) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 107213659242520) (lf 13624270987) (lf 13624270987)) (node (lf 1044936279962468488) (lf 7527046286976412385308) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638143173) (lf 1062934733338279944) (lf 15638143173) (lf 15638143173)) (node (lf 13503521126143666995246) (lf 101166210285606) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1140957193) (lf 12885450816) (lf 1140957193) (lf 1140957193)) (node (lf 1369155863667114000) (lf 98966650126366) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 1089988771729391762) (lf 13288562758) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986913385) (lf 9002839860469435924516) (lf 7986913385) (lf 7986913385))) (node (node (lf 118208171532435) (lf 6420241635954756255760) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 7084333445201925619756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1663131) (lf 135250333057104) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 1153051262549065832) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 1466531) (lf 98966247473176) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 105565330604086) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 129752305074196) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093899) (lf 963877533110681628) (lf 112710479093899) (lf 112710479093899)) (node (lf 7315234853) (lf 98966515908636) (lf 7315234853) (lf 7315234853)) (node (lf 1663115) (lf 1062934733606715404) (lf 1663115) (lf 1663115)) (node (lf 16040911023) (lf 134152767569976) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 8265105202209998159902) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 828752501791981604) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001663) (lf 1071947978161913894) (lf 17249001663) (lf 17249001663))) (node (node (lf 31337759301641) (lf 95667175669776) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511056563710617616408) (lf 7527091331768779194412) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1843297) (lf 666607517010395144) (lf 1843297) (lf 1843297)) (lf 3326247)))) (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (node (lf 828746454143238280) (lf 918813494458548240) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516147) (lf 810743596075876398) (lf 516147) (lf 516147)) (node (lf 1990885) (lf 81373255860236) (lf 1990885) (lf 1990885))) (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 8855401009271242670104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 117660629778496) (lf 1613893) (lf 1613893)) (node (lf 16175145129) (lf 129752439291926) (lf 16175145129) (lf 16175145129))) (node (node (lf 25840603750411) (lf 864785690750451747) (lf 25840603750411) (lf 25840603750411)) (node (lf 7449468967) (lf 774711505488019486) (lf 7449468967) (lf 7449468967)) (node (lf 130306960629901) (lf 10403086356) (lf 130306960629901) (lf 130306960629901)) (node (lf 140753663541480) (lf 15838576720) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516339626117) (lf 6420169578360718196752) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 98967321477172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 882806692436803640) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 9003074058645175894072) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 10478164980977407000588) (lf 711652309645639704) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 11677630510) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 8707691942095406694412) (lf 7047258181) (lf 7047258181))) (node (node (lf 11342520453) (lf 783715955024183312) (lf 11342520453) (lf 11342520453)) (node (lf 92919941079177) (lf 783718704608559132) (lf 92919941079177) (lf 92919941079177)) (node (lf 1761479) (lf 131956428636256) (lf 1761479) (lf 1761479)) (node (lf 132507057823949) (lf 91270471270436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938911367) (lf 11678277678) (lf 96217938911367) (lf 96217938911367)) (node (lf 3154485265) (lf 8855211861385427648542) (lf 3154485265) (lf 3154485265)) (node (lf 62128917192781) (lf 747682760361295894) (lf 62128917192781) (lf 62128917192781)) (node (lf 134706416615604) (lf 130857722298476) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47832447049751) (lf 8264852992934283558928) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091751) (lf 1080976072030158924) (lf 105015777091751) (lf 105015777091751)) (node (lf 761939) (lf 108862053679174) (lf 761939) (lf 761939)) (node (lf 3490067) (lf 1108013059601662032) (lf 3490067) (lf 3490067)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 10551960982613777399822) (lf 7895981166252251250712) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 1008905279020630068) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 1071934784022380558) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143932939) (lf 1080971123154092056) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745468587) (lf 94568469331996) (lf 11745468587) (lf 11745468587)) (node (lf 127557845958852) (lf 698139315498287116) (lf 127557845958852) (lf 127557845958852)) (node (lf 16175194347) (lf 127554489745446) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 963882483530252364) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170899) (lf 100066161770526) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 14496784472) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815033) (lf 8560181053094384680996) (lf 7986815033) (lf 7986815033))) (node (node (lf 118209782210711) (lf 7527046280379342618640) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 8264925065921484406828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 1062977065811017832) (lf 6510321741) (lf 6510321741)) (lf 3440927))) (node (node (node (lf 2617434119) (lf 3162467) (lf 2617434119) (lf 2617434119)) (node (lf 10773348923200854310916) (lf 8855256894083166552088) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197744825) (lf 112162400469046) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257831) (lf 17181081620) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787525) (lf 13087506460) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125925) (lf 864776895999770652) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162635) (lf 140747891376140) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129856946257) (lf 13153992772) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 131951999451166) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511405016791359471638) (lf 972867687720615972) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140753999085758) (lf 7969876246530466807864) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 48929945329673) (lf 810727103401459728) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719529) (lf 7896071249239915102252) (lf 106115288719529) (lf 106115288719529)) (node (lf 1585320401457348696) (lf 9127460872) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244337)))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 972878684850667656) (lf 1008885487811330064) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564861) (lf 8855256906177794457646) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 91268860657676) (lf 1990887) (lf 1990887))) (node (node (lf 1188963496839159812) (lf 3424633) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 10847144912192639614982) (lf 756691609286066204) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 1080976068271833164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726091) (lf 17181098006) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 94563637493795) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 864783498035593246) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464460) (lf 828747553519894548) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577896691) (lf 2097232) (lf 16577896691) (lf 16577896691))) (node (node (lf 810731505810817156) (lf 7526974222785304559632) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772698647) (lf 864791195288076342) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348761) (lf 1071957876786708536) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 1098986069003206724) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (node (lf 103914386137229) (lf 819747501359153176) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074909) (lf 131953073193006) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 9003074034455920082956) (lf 7315693605) (lf 7315693605))) (node (node (lf 11342651529) (lf 918841536031588368) (lf 11342651529) (lf 11342651529)) (node (lf 128104447402121) (lf 92369446404124) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503909063) (lf 10402988040) (lf 15503909063) (lf 15503909063)) (node (lf 1080994218402152652) (lf 11006509092) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 6420178585566483398790) (lf 12080021539) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583686673) (lf 7895990176750040891422) (lf 7583686673) (lf 7583686673)) (node (lf 1513271052884082704) (lf 1071941933532561430) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 7986667575) (lf 134156391448686) (lf 7986667575) (lf 7986667575))) (node (node (lf 118207768879251) (lf 783718703803252752) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669463) (lf 1376340) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007711) (lf 1098987171132375110) (lf 1007711) (lf 1007711)) (node (lf 3408153) (lf 140753326932048) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 11074183301) (lf 11074183301)) (node (lf 87421510402190) (lf 7084333434206809341976) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953575607) (lf 117659824472116) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 90169885884436) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932933) (lf 878288799225069596) (lf 42333143932933) (lf 42333143932933)) (node (lf 15772016811) (lf 95667980976156) (lf 15772016811) (lf 15772016811)) (node (lf 127557845958792) (lf 738675560435449868) (lf 127557845958792) (lf 127557845958792)) (node (lf 132507192058031) (lf 17181229094) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731948684) (lf 13691805772) (lf 9731948684) (lf 9731948684)) (node (lf 16308920467) (lf 8265006123018195828766) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400518164) (lf 15838699628) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852466233) (lf 1153030367264423972) (lf 7852466233) (lf 7852466233))) (node (node (lf 7896026205551489900690) (lf 94567664025616) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655861) (lf 7084360466799689891884) (lf 3825655861) (lf 3825655861)) (node (lf 6241755165) (lf 1108016360619688046) (lf 6241755165) (lf 6241755165)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 95119098552453) (lf 7896071238244798824472) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 123157516910646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 9002902902068126203924) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 10603749406) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 105563585773596) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 747682759824424974) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211025) (lf 130855037943876) (lf 7584211025) (lf 7584211025))) (node (node (lf 29139004497941) (lf 756688309945827344) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 918828893258481708) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 1098968479434702884) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248952545) (lf 972878680488017976) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330573028832560988180) (lf 7084369458605781860368) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288703129) (lf 918828887621337132) (lf 106115288703129) (lf 106115288703129)) (node (lf 141302345474265) (lf 134149546344456) (lf 141302345474265) (lf 141302345474265)) (lf 3424565)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 253979) (lf 117657408552976) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 8265006131814288850990) (lf 1564851) (lf 1564851)) (node (lf 1925315) (lf 9395896332) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (node (lf 100617059360903) (lf 6715326497336932417564) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840311429) (lf 131955086458956) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071986469458493610) (lf 9002893895968383074326) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 96216999387271) (lf 13087637548) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384938639) (lf 11275583518) (lf 131403384938639) (lf 131403384938639)) (node (lf 13624729743) (lf 972862741596012564) (lf 13624729743) (lf 13624729743)) (node (lf 16577880243) (lf 134154915053656) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238247673875) (lf 756691608480759824) (lf 30238247673875) (lf 30238247673875)) (node (lf 93694038668630720082395158) (lf 918839888374759488) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385241) (lf 107762542051396) (lf 5973385241) (lf 5973385241)) (node (lf 3326217) (lf 9003074066341757288518) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 2483134469) (lf 2483134469)) (node (lf 990895282651873420) (lf 1008898685709058072) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559213) (lf 7527136372163099492404) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 82472901722126) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 10939924496) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160329) (lf 6420241642551826022428) (lf 128105521160329) (lf 128105521160329)) (node (lf 13356277897) (lf 891797947497889800) (lf 13356277897) (lf 13356277897)) (node (lf 1067481769849749676) (lf 130852890460196) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44531361898509) (lf 864791194952532022) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583834129) (lf 7084360459103108497438) (lf 7583834129) (lf 7583834129)) (node (lf 5839167571) (lf 12349300792) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 17181868148) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615582834823) (lf 92368641097744) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015642742935) (lf 1080987067146436704) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 127553751547984) (lf 1810635) (lf 1810635)) (node (lf 3375389) (lf 9003074076237361938520) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 319523) (lf 6715425574329711493144) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 7527136373262611120182) (lf 12819292335) (lf 12819292335)) (node (lf 7449927751) (lf 108861583835156) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720907) (lf 878297595318222876) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020251173) (lf 810733700471226396) (lf 3020251173) (lf 3020251173)) (node (lf 1679563) (lf 891797947766325260) (lf 1679563) (lf 1679563)) (node (lf 1958123) (lf 118759604551736) (lf 1958123) (lf 1958123))) (node (node (lf 1543675923) (lf 688195) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579221) (lf 112160789856286) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 16509788278) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862694456) (lf 1153055656032239652) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1253401) (lf 7527055287578597376016) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 8264952087519248678956) (lf 35737953542169) (lf 35737953542169)) (node (lf 123160135041180) (lf 8707493781512778776584) (lf 123160135041180) (lf 123160135041180)) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 125905424130181) (lf 7896125281440327368728) (lf 125905424130181) (lf 125905424130181)) (node (lf 565315) (lf 8855355995265201438784) (lf 565315) (lf 565315)) (node (lf 7584161895) (lf 9003074038853966594068) (lf 7584161895) (lf 7584161895))) (node (node (lf 6346382602072256233604) (lf 95668787241006) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 1008892084881096732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 85221681266702) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192107241) (lf 118760544075846) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190509573) (lf 6715299469142098378768) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025317) (lf 11544100908) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 891803996086911014) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303352131776) (lf 140749837041720) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 101715094462613) (lf 8855256889685120040976) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992472) (lf 1080958476085788716) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 843877) (lf 828737103596027912) (lf 843877) (lf 843877)) (lf 3408183))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 90119) (lf 90119)) (node (lf 101715094446217) (lf 8265006115321614434320) (lf 101715094446217) (lf 101715094446217)) (node (lf 499763) (lf 123156845821996) (lf 499763) (lf 499763)) (node (lf 106994141370981130044981282) (lf 1153040260990173192) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855906) (lf 1080947480969510936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 12885590080) (lf 1630403) (lf 1630403)) (node (lf 16175145189) (lf 108861718052886) (lf 16175145189) (lf 16175145189))) (node (node (lf 7527046286980976582788) (lf 878297596391964716) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3154468903) (lf 8855446047466539712540) (lf 3154468903) (lf 3154468903)) (node (lf 130306960629957) (lf 1098963530759962638) (lf 130306960629957) (lf 130306960629957)) (node (lf 1153054011731837160) (lf 17181491270) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 86321931657349) (lf 5829873768000938803216) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 11678318638) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108004270018969750) (lf 1071947981182058534) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3227907) (lf 9003056044246666379320) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 1269899) (lf 8264843990133075312664) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 112161863598126) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 135249326424076) (lf 1876069) (lf 1876069))) (node (node (lf 9731907717) (lf 774708755769425936) (lf 9731907717) (lf 9731907717)) (node (lf 8486322021408760414342) (lf 8855148809891132719132) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1468229558381068294) (lf 16107044948) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132507057873101) (lf 1098960780235767830) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 96217938911371) (lf 918841538044854318) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664227982) (lf 7527046288075924013086) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15973564558) (lf 10403102742) (lf 15973564558) (lf 15973564558)) (node (lf 16443654372) (lf 134155988795496) (lf 16443654372) (lf 16443654372))) (node (node (lf 30238650327059) (lf 7084261372214724771856) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107957927) (lf 12886278208) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272217) (lf 1098986071620747332) (lf 15101272217) (lf 15101272217)) (node (lf 3211535) (lf 1062977062656868432) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 10551816850382935736334) (lf 6715389545532692463640) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564735) (lf 105565196386356) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 129751902421006) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 918841536568459288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044936279962452104) (lf 774704903452196892) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14564237449) (lf 1071941932593037320) (lf 14564237449) (lf 14564237449)) (node (lf 13503521126143666995246) (lf 108862791794726) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 44531361882121) (lf 13087801408) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 7084369466302363254814) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 655387) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986913369) (lf 7305793448880598712356) (lf 7986913369) (lf 7986913369))) (node (node (lf 118209782145171) (lf 6641602564839673528336) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 7527055302971760164908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120960373571738) (lf 17181139024) (lf 120960373571738) (lf 120960373571738)) (node (lf 3522845) (lf 9076897090125446414440) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543626759) (lf 3490145) (lf 1543626759) (lf 1543626759)) (node (lf 1351717) (lf 7084369463003828371480) (lf 1351717) (lf 1351717)) (node (lf 1564831) (lf 918834385179476022) (lf 1564831) (lf 1564831)) (node (lf 16040927463) (lf 130851816718356) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 1080971123422527516) (lf 112711552835723) (lf 112711552835723)) (node (lf 7315234829) (lf 7084369465202851627036) (lf 7315234829) (lf 7315234829)) (node (lf 15772246155) (lf 1071941932861472780) (lf 15772246155) (lf 15772246155)) (node (lf 1958063) (lf 135252279214136) (lf 1958063) (lf 1958063))) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 8855401012569777553438) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151174) (lf 882795697320525860) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248936127) (lf 1107976775717748774) (lf 17248936127) (lf 17248936127))) (node (node (lf 48929945346057) (lf 6715425569931664982032) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719541) (lf 100067101294636) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332555800657) (lf 82472499068936) (lf 53332555800657) (lf 53332555800657)) (lf 3359023)))) (node (node (node (node (lf 155659) (lf 3375425) (lf 155659) (lf 155659)) (node (lf 972861642219094152) (lf 8855355968876922372112) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516123) (lf 8264952088618760306734) (lf 516123) (lf 516123)) (node (lf 1876163) (lf 666609716033650700) (lf 1876163) (lf 1876163))) (node (node (lf 1188959098322862084) (lf 3277175) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (node (lf 11953868503918561476612) (lf 8855446067257749012544) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1080992019110461608) (lf 130851950936086) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 25840603750407) (lf 878307491996762156) (lf 25840603750407) (lf 25840603750407)) (node (lf 7449468943) (lf 783718704742776862) (lf 7449468943) (lf 7449468943)) (node (lf 1062970472097464516) (lf 9933119508) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140753663525096) (lf 15972810832) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 6641530511650192507012) (lf 6641530507245635469328) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 1008905283852566580) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 891813891691561016) (lf 5973401685) (lf 5973401685)) (node (lf 3514795) (lf 9003083065844430651448) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10478164998020038606868) (lf 86871619387416) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 117659421818926) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 972854491232206860) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001391241) (lf 878297594512916496) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402149) (lf 810740302372831260) (lf 128104447402149) (lf 128104447402149)) (node (lf 1892551) (lf 85221547401228) (lf 1892551) (lf 1892551)) (node (lf 132507057823917) (lf 101166076067876) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671480967) (lf 11677491246) (lf 10671480967) (lf 10671480967)) (node (lf 7583686701) (lf 94568603549726) (lf 7583686701) (lf 7583686701)) (node (lf 53331750395921) (lf 882790749182656534) (lf 53331750395921) (lf 53331750395921)) (node (lf 134706416615604) (lf 134156257230956) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 84023517546404981246148614) (lf 8855148803294062952464) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 13691584588) (lf 105015777091735) (lf 105015777091735)) (node (lf 761931) (lf 1044943975603830854) (lf 761931) (lf 761931)) (node (lf 3162391) (lf 140753058463824) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (node (lf 86441664369572064459407374) (lf 8855211858086892765208) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 1080962874132299828) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 9003074035555431710734) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 10939990040) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234443) (lf 7084333436405832597532) (lf 11611234443) (lf 11611234443)) (node (lf 118760544960648) (lf 698140415009931276) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175194347) (lf 129753513033766) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724123619464) (lf 1080976073842098252) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308936883) (lf 7527136360068471586846) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 14496522328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986683961) (lf 8781541981979301953572) (lf 7986683961) (lf 7986683961))) (node (node (lf 118209782145159) (lf 774698306382430224) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515577) (lf 8855220876281263800364) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 1071984265065775208) (lf 6510321693) (lf 6510321693)) (lf 3490079))) (node (node (node (lf 4764917767) (lf 3178857) (lf 4764917767) (lf 4764917767)) (node (lf 10773348927598900822020) (lf 100065759117336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197728441) (lf 12214501430) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577847527) (lf 9002839851673342902292) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 918841536971112478) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 7896071240443822080028) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921869) (lf 698140415144149006) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211053) (lf 118760409858116) (lf 7584211053) (lf 7584211053))) (node (node (lf 15944596496403) (lf 16107724912) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973740181) (lf 783720904437121068) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215052822) (lf 1044925283906158628) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17181884606) (lf 9002893914660080746552) (lf 17181884606) (lf 17181884606))) (node (node (lf 48932092846101) (lf 8264952072126085890064) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719513) (lf 8265006130714777223212) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401457348688) (lf 118756383326216) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309873)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 972878684850651272) (lf 1080943082922999824) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548467) (lf 100067235512366) (lf 1548467) (lf 1548467)) (node (lf 1892547) (lf 101164465455116) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617059377319) (lf 6346391615862070296604) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369609413) (lf 13690896460) (lf 15369609413) (lf 15369609413)) (node (lf 15906726059) (lf 747680006884605974) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387275) (lf 1080958479508570156) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971431) (lf 963862689837924382) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 882790749048438804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662547) (lf 127557845188696) (lf 16443662547) (lf 16443662547))) (node (node (lf 810733704834072708) (lf 702640712344371216) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424767508519) (lf 918834390816620598) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401625) (lf 1098979474550980664) (lf 5973401625) (lf 5973401625)) (node (lf 3211529) (lf 1153040265016705092) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (node (lf 846763051944411276) (lf 864783497632940056) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 7084369478396991160372) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 1153051256375050252) (lf 7852564549) (lf 7852564549))) (node (node (lf 6198790635083801870468) (lf 1080953530431176720) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 1008898685977493532) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430036103) (lf 738675560167014408) (lf 14430036103) (lf 14430036103)) (node (lf 1080994218402152620) (lf 118758262374436) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1187857) (lf 12080930868) (lf 1187857) (lf 1187857)) (node (lf 4362444817) (lf 8855220868584682405918) (lf 4362444817) (lf 4362444817)) (node (lf 1513271053890756624) (lf 1098960780705824790) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 13798700558169410289718) (lf 135255903092846) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 87421443301511) (lf 810740301567524880) (lf 87421443301511) (lf 87421443301511)) (node (lf 100617327796375) (lf 1008923975550238806) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 1107994370387132486) (lf 680011) (lf 680011)) (node (lf 3424537) (lf 1108019656671526992) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 13221666949) (lf 13221666949)) (node (lf 104464276209814) (lf 783709903683698712) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953575599) (lf 8855446060660679245876) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 91269397528596) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 107213659275292) (lf 42334217805837) (lf 42334217805837)) (node (lf 15771984011) (lf 6715425576528734748700) (lf 15771984011) (lf 15771984011)) (node (lf 127557845942408) (lf 747682759690207244) (lf 127557845942408) (lf 127557845942408)) (node (lf 1974511) (lf 107764488110136) (lf 1974511) (lf 1974511))) (node (node (lf 9731948680) (lf 117653516222531) (lf 9731948680) (lf 9731948680)) (node (lf 8929043885775664726162) (lf 8855301933377975222302) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 15973179502) (lf 1761367) (lf 1761367)) (node (lf 7047159865) (lf 8560262117887677497380) (lf 7047159865) (lf 7047159865))) (node (node (lf 7896026202252887867526) (lf 6641611572038928285712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 7527082324569524437036) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305037) (lf 140753461534830) (lf 15101305037) (lf 15101305037)) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (node (lf 125905692598437) (lf 8265006119719660945432) (lf 125905692598437) (lf 125905692598437)) (node (lf 140750441922748) (lf 131953610063926) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781927) (lf 1098959680724140052) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 13087522846) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304812884109) (lf 8855355975473992138780) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162573) (lf 828747553117241358) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194665) (lf 135253084520516) (lf 7584194665) (lf 7584194665))) (node (node (lf 46731190542357) (lf 6346364587667236257808) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 963864889532268588) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 1107975678689460260) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248952513) (lf 1044936275599687736) (lf 17248952513) (lf 17248952513))) (node (node (lf 10330573028832560988168) (lf 7527091316375616405520) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101716973658265) (lf 8855355984270085161004) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101296856) (lf 135249057988616) (lf 15101296856) (lf 15101296856)) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 221203) (lf 8855446040869469945872) (lf 221203) (lf 221203)) (node (lf 1564843) (lf 8855301942174068244526) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 118756651761676) (lf 1925283) (lf 1925283))) (node (node (lf 10268778631) (lf 3416479) (lf 10268778631) (lf 10268778631)) (node (lf 127005875364007) (lf 7084261378811794538524) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878448541828) (lf 1008923970718318676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941613) (lf 891795194960723990) (lf 1941613) (lf 1941613))) (node (node (lf 9731956871) (lf 810743601377476654) (lf 9731956871) (lf 9731956871)) (node (lf 855780147877691534) (lf 6420241643651337650206) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040681615) (lf 1044920335634071572) (lf 16040681615) (lf 16040681615)) (node (lf 16309182643) (lf 135254426697816) (lf 16309182643) (lf 16309182643))) (node (node (lf 30238650343447) (lf 6346391609265000529936) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855654) (lf 105564391243840) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288921) (lf 972885282054144068) (lf 6510288921) (lf 6510288921)) (node (lf 3178765) (lf 1153055658313941062) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 8117414155484147122316) (lf 1080956279747117080) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 864790090139303988) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 90169483231246) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 9664225296) (lf 11476770955) (lf 11476770955)) (node (lf 828755251310133384) (lf 6641602571436743295004) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15638143175) (lf 85221278613512) (lf 15638143175) (lf 15638143175)) (node (lf 1080994217999302828) (lf 134151425392676) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1140973577) (lf 878307492667850806) (lf 1140973577) (lf 1140973577)) (node (lf 1369129474180087824) (lf 810734799982854174) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 16309215443) (lf 13154607172) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 17181884534) (lf 16577781943) (lf 16577781943))) (node (node (lf 118207768879239) (lf 963862688898400272) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802505322663) (lf 15033761888) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810587) (lf 129752774836304) (lf 1810587) (lf 1810587)) (node (lf 3391773) (lf 9076897081329353392216) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 1351843) (lf 7084360455804573614104) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 7896071254737473241142) (lf 12819292319) (lf 12819292319)) (node (lf 7449927719) (lf 9932767252) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 810737553593761820) (lf 95117487743115) (lf 95117487743115)) (node (lf 3020251149) (lf 7896017197248293535772) (lf 3020251149) (lf 3020251149)) (node (lf 15772262603) (lf 85221547048972) (lf 15772262603) (lf 15772262603)) (node (lf 16040943791) (lf 127555697705016) (lf 16040943791) (lf 16040943791))) (node (node (lf 82814444134824463330082835) (lf 1597524) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638464533) (lf 963857187447930910) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 2097307) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338057388088) (lf 7969822193439333613606) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 13745439023113) (lf 783705505637187600) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 8855247897879028072492) (lf 4362543157) (lf 4362543157)) (node (lf 6510338135) (lf 9076428662987640897544) (lf 6510338135) (lf 6510338135)) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3162479) (lf 13355835527) (lf 13355835527)) (node (lf 99517413499013) (lf 8855355973274968883224) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 112163071557696) (lf 581699) (lf 581699)) (node (lf 1621357445551800420) (lf 1153055654958497812) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7526974222789667537028) (lf 112163273637964) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062952877763674252) (lf 1080949679992766492) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939107644646129676) (lf 972862741193359374) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303419363565) (lf 127556637229126) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 46732801187861) (lf 7526956208386795044880) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 864786797241565230) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 91269867634726) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 8560262128882793775160) (lf 3162371) (lf 3162371))) (node (node (lf 119307280507029) (lf 100065222246416) (lf 119307280507029) (lf 119307280507029)) (node (lf 833265998702641304) (lf 11543412780) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 876645) (lf 7969822176946659196936) (lf 876645) (lf 876645)) (lf 3424567))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 155655) (lf 155655)) (node (lf 119309428007061) (lf 8855301925681393827856) (lf 119309428007061) (lf 119309428007061)) (node (lf 499739) (lf 131952938975276) (lf 499739) (lf 499739)) (node (lf 1892581) (lf 1153055654153191432) (lf 1892581) (lf 1892581))) (node (node (lf 13745036271621) (lf 3342703) (lf 13745036271621) (lf 13745036271621)) (node (lf 8412490009117514285188) (lf 10201235480) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 8265105220901695832128) (lf 1663171) (lf 1663171)) (node (lf 132506789388457) (lf 10066984982) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171471) (lf 810742501865848876) (lf 1171471) (lf 1171471)) (node (lf 4228243495) (lf 123155772080156) (lf 4228243495) (lf 4228243495)) (node (lf 121509793800333) (lf 1107970730014720014) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124990184) (lf 14496235600) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 99516339658901) (lf 756690508969115664) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 864790095776448564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 1098969578946330662) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3318163) (lf 9076843020541638803512) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 1286173) (lf 8855139800492854706200) (lf 1286173) (lf 1286173)) (node (lf 855787295240175770) (lf 963865983540953134) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 7315726437) (lf 17181016076) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325701) (lf 774698305241579536) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486322024707295297670) (lf 86871887822876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 123159664394326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057873069) (lf 9002983967960930648086) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671480971) (lf 1080959579020197934) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959233624260750) (lf 774706002963824670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15973531790) (lf 10067337238) (lf 15973531790) (lf 15973531790)) (node (lf 134706416615604) (lf 135255500439656) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47830836371475) (lf 7526983229984559317008) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107957911) (lf 112161461010508) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866687640) (lf 1107993270875504708) (lf 123159866687640) (lf 123159866687640)) (node (lf 3244303) (lf 1071984262045827152) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 10551960965571011592206) (lf 7084324427007554584600) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 112162266251316) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 135249460641806) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 83568521404440) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 7895981168451274506268) (lf 1400875) (lf 1400875)) (node (lf 15637979273) (lf 140747891343368) (lf 15637979273) (lf 15637979273)) (node (lf 1648379043718709294) (lf 11140726822) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 5435957261) (lf 112155823800387) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 7527091324072197799966) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 1269840) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913337) (lf 7969876235535350530084) (lf 7986913337) (lf 7986913337))) (node (node (lf 100615985488007) (lf 6715389541134645952528) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 783720898799976492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 1071975468972752984) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 1153055660864077932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 10773132750418740527108) (lf 7896026202248525037592) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1581121) (lf 7896125297933001785398) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 134150351650836) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720901) (lf 10940022812) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403915789) (lf 100066027552796) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1098963530625744908) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 17181376568) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 15033983072) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 117658348077086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103366625961301253300994070) (lf 891802896575283236) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577847487) (lf 140748629082150) (lf 16577847487) (lf 16577847487))) (node (node (lf 48932092846103) (lf 7084360451406527102992) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107974313) (lf 7527136367765052981292) (lf 101717107974313) (lf 101717107974313)) (node (lf 12986944728738600517712) (lf 90169080578056) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178801)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 112159850332176) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1007679) (lf 98967723868206) (lf 1007679) (lf 1007679)) (node (lf 1876131) (lf 8707538819708075819020) (lf 1876131) (lf 1876131))) (node (node (lf 1188963496369373188) (lf 3375481) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10846928735012479320070) (lf 123155503644696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940561512599404548) (lf 123158187999296) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449976939) (lf 134150485868566) (lf 7449976939) (lf 7449976939))) (node (node (lf 81604190059559036492267526) (lf 918828892922937388) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 25841409253391) (lf 810740302507048990) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 738675560972320788) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1990771) (lf 16375513168) (lf 1990771) (lf 1990771))) (node (node (lf 702645114753925252) (lf 6715317483540607893520) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339772796967) (lf 1080962877890625588) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603545) (lf 101165472284728) (lf 48934106603545) (lf 48934106603545)) (node (lf 3547567) (lf 9076897063737167347768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3391821) (lf 1089541) (lf 1089541)) (node (lf 10478164998020038606860) (lf 783718704340123672) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 8855446057362144362542) (lf 4362575901) (lf 4362575901)) (node (lf 7852630117) (lf 140746884251660) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268844169) (lf 878307490117713936) (lf 10268844169) (lf 10268844169)) (node (lf 101716168335497) (lf 864783497901375516) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630343) (lf 698134917183275016) (lf 1630343) (lf 1630343)) (node (lf 132507057627309) (lf 107763145932836) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745222791) (lf 13087653934) (lf 11745222791) (lf 11745222791)) (node (lf 4362461201) (lf 7084333437505344225310) (lf 4362461201) (lf 4362461201)) (node (lf 62127843418129) (lf 891797948437413910) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443539636) (lf 135255768875116) (lf 16443539636) (lf 16443539636))) (node (node (lf 87421443301523) (lf 86871082516496) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107859607) (lf 123156577386580) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007709) (lf 1062958374113345606) (lf 1007709) (lf 1007709)) (node (lf 3277079) (lf 1071986461069115472) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 105014031999119) (lf 94568200896536) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 12080283700) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 1153055654555844622) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 10201096216) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772000427) (lf 8264925057125391384604) (lf 15772000427) (lf 15772000427)) (node (lf 127556637982856) (lf 10403020812) (lf 127556637982856) (lf 127556637982856)) (node (lf 132507192090799) (lf 130853024677926) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 79724123619464) (lf 13691543628) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282388627) (lf 864777995511398430) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 15570526312) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852597337) (lf 9002902910864219226148) (lf 7852597337) (lf 7852597337))) (node (node (lf 6715326495144419672198) (lf 8264916043329066860560) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 95669054717996) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820749) (lf 1071986464089030764) (lf 6241820749) (lf 6241820749)) (lf 3522847))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 88255274414894044026257412) (lf 7527136356769936703512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624304824) (lf 8855401025763917086774) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 9002893894868871446548) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479126669) (lf 10603487262) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460010125) (lf 8265006121918684200988) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 10403037198) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 127556503011396) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004465171) (lf 5756068777307456864272) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025331) (lf 810742502201393196) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748167) (lf 1062939682415673380) (lf 119311441748167) (lf 119311441748167)) (node (lf 17181819070) (lf 7969885253729721565240) (lf 17181819070) (lf 17181819070))) (node (node (lf 48932092846089) (lf 8855247882485865283600) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107875993) (lf 8855301941074556616748) (lf 101717107875993) (lf 101717107875993)) (node (lf 1585320401457315920) (lf 129751499767816) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 1269787) (lf 9664364560) (lf 1269787) (lf 1269787)) (node (lf 1548459) (lf 7527136368864564609070) (lf 1548459) (lf 1548459)) (node (lf 1892515) (lf 107761535320076) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454791) (lf 3539321) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005338443943) (lf 6420178592157042720796) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758931077) (lf 117661435084876) (lf 13758931077) (lf 13758931077)) (node (lf 16040943787) (lf 828744800177422358) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956875) (lf 11544059948) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971407) (lf 1008898686111711262) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097415308) (lf 891797948303196180) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443662515) (lf 129756868477016) (lf 16443662515) (lf 16443662515))) (node (node (lf 810733705035423876) (lf 8855139796094808195088) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 65424633258023) (lf 1008906383364194358) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288981) (lf 140749837656120) (lf 6510288981) (lf 6510288981)) (node (lf 3227913) (lf 9003074065242245660740) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 990878240020267148) (lf 92369177968664) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11658630518499183001628) (lf 8264961099116549947444) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 7852564517) (lf 81373390077966) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 1080971122617221136) (lf 1138699) (lf 1138699)) (node (lf 128105521160357) (lf 1080956280015552540) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564253893) (lf 747682759421771784) (lf 14564253893) (lf 14564253893)) (node (lf 8855504637150434525356) (lf 127554355527716) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9346855575561) (lf 12080144436) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583834157) (lf 95668115193886) (lf 7583834157) (lf 7583834157)) (node (lf 12396716473473078755344) (lf 11007123492) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16577880279) (lf 17181818990) (lf 16577880279) (lf 16577880279))) (node (node (lf 100615985504407) (lf 864783497096069136) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968418983) (lf 1080981569588297814) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 140750777180230) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490073) (lf 9003056061838852423768) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 104464276209806) (lf 7895990173451506008088) (lf 104464276209806) (lf 104464276209806)) (node (lf 12953575583) (lf 123157382692916) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 101165002326036) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000833945388945089052676) (lf 774708756574732316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 7084360458003596869660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 828747552983023628) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 108863999754296) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731932296) (lf 131954482479188) (lf 9731932296) (lf 9731932296)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 16509747227) (lf 48934106587207) (lf 48934106587207)) (node (lf 1693418338862825560) (lf 1153040262869221412) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 7896026205551489900678) (lf 6715398548333900709904) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543159) (lf 810742496564248620) (lf 4362543159) (lf 4362543159)) (node (lf 15101304989) (lf 76974940848136) (lf 15101304989) (lf 15101304989)) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 99517145063557) (lf 8855301930079440338968) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441922744) (lf 918839882737614912) (lf 140750441922744) (lf 140750441922744)) (node (lf 15503777959) (lf 9002983966861419020308) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 94569275613228) (lf 112711552835717) (lf 112711552835717)) (node (lf 846771849111306380) (lf 112160655638556) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 882790748645785614) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194641) (lf 17181474884) (lf 7584194641) (lf 7584194641))) (node (node (lf 46732801155093) (lf 6420151563962208682000) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859493557) (lf 1008900885806055468) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441649815) (lf 140748495478820) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248821441) (lf 1098979471933440056) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330573028832560971784) (lf 819734302656217104) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288604825) (lf 112161729380396) (lf 106115288604825) (lf 106115288604825)) (node (lf 17181712604) (lf 17180983304) (lf 17181712604) (lf 17181712604)) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 1286299) (lf 123154966773776) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 105564793733166) (lf 1564827) (lf 1564827)) (node (lf 1990851) (lf 127552744914956) (lf 1990851) (lf 1990851))) (node (node (lf 11342520455) (lf 3383707) (lf 11342520455) (lf 11342520455)) (node (lf 6715398561535624495238) (lf 7526983236581629083676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 1080981565829988436) (lf 1630279) (lf 1630279)) (node (lf 62129722466349) (lf 1044917583902015510) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938927759) (lf 864786796906020910) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664260774) (lf 6641602572536254922782) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040648847) (lf 1071941933398343700) (lf 16040648847) (lf 16040648847)) (node (lf 1108019665060905138) (lf 17181638744) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 47830836387863) (lf 6420178585559972954128) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855638) (lf 963875884648546368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 1044942876092203076) (lf 15101272279) (lf 15101272279)) (node (lf 3195149) (lf 1044953867785797712) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 1302559) (lf 11275534360) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 7896071253637961613364) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 101164599672846) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 13087408144) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279962468516) (lf 6715389547731715719196) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14564253833) (lf 972862740790706184) (lf 14564253833) (lf 14564253833)) (node (lf 1957999) (lf 135250937036836) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898505) (lf 12214362166) (lf 44531361898505) (lf 44531361898505)) (node (lf 1369155862459154448) (lf 8264952079822667284510) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 14430134419) (lf 13154345028) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 7305739405685070168100) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782161559) (lf 1080956279210246160) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 16107503728) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 130852286480464) (lf 1728715) (lf 1728715)) (node (lf 3440925) (lf 8781713156148537688168) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (node (lf 1368227) (lf 8264952076524132401176) (lf 1368227) (lf 1368227)) (node (lf 1564855) (lf 8265006136212335362102) (lf 1564855) (lf 1564855)) (node (lf 7986798663) (lf 118757188632596) (lf 7986798663) (lf 7986798663))) (node (node (lf 112709673787531) (lf 918841536836894748) (lf 112709673787531) (lf 112709673787531)) (node (lf 4094009381) (lf 8264952078723155656732) (lf 4094009381) (lf 4094009381)) (node (lf 13758980235) (lf 972862741059141644) (lf 13758980235) (lf 13758980235)) (node (lf 1958119) (lf 129754720993336) (lf 1958119) (lf 1958119))) (node (node (lf 10134659219) (lf 14362001475) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 1080950779504394270) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 2097275) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693417238545760312) (lf 9002839861568947552294) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 31337759301653) (lf 8264925050528321617936) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825639449) (lf 98967589650476) (lf 3825639449) (lf 3825639449)) (node (lf 6510338079) (lf 78074452492296) (lf 6510338079) (lf 6510338079)) (lf 3227943))) (node (node (node (lf 11208417415) (lf 3211631) (lf 11208417415) (lf 11208417415)) (node (lf 125906229502117) (lf 112160387203096) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 963875879145603136) (lf 614467) (lf 614467)) (node (lf 16175145191) (lf 90170020102166) (lf 16175145191) (lf 16175145191))) (node (node (lf 7527046280383705464964) (lf 13087604820) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 10469670940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 1044920335231418382) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303419363561) (lf 129755660517446) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 86321931657363) (lf 684626313834856464) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 918829992770109486) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068102) (lf 972868789379727398) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3187075) (lf 9002983986652628320312) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462601) (lf 7527136352371890192400) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495894168) (lf 8855401020266358947884) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 827427) (lf 882780299124572168) (lf 827427) (lf 827427)) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p39317 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x87c07e50c784c20b3401650c580c6426a861cfdb07ee06321cac3950525430622a846e904704740aa477f8efe208c2524fbd803e188a7c7c663094b11f42524f819f1e1d443a78f809f1f3e3c3aa8fbca17f11f403784a6a17b120c025849ca1770d242134f7d8e8e1d147be50b98832109417b50b780aa063a85ac25f0ce2188a859c293216321ac3c950af82ce15cc2a150ad855e19c403a82a2a15701c48454ddd828e05246ee50a993e21c8c50b50a7811a1f4e3e990a591361e523f5c88b0fd5428e33e8291214321ac436483990b620e284fc8990fcd427684c8832a13711f42529093811a3b2e41188990f253986165831c946f01c42914841912a2102449cf110e863c3a40fc6230e32171238bc5e30ef50d0e32186fd0d660d0c28486b50ec2424c397842508320bdc800837b0a06356469d874b1a9d140e332868c86e31c5c392436f87c20f6463043438c861bf4359850314ce1d943b0836f0d6a3f5416c837104c2105c16582eb09b60d0a3c5c259204a09ba3c3c42f08d11e0e3c588928687139c28785d50ef61cbc392846708de0f941ab837d1fb6404430982a10d1a169c2aa84ab06862ae2247c47b091d128623e84a086873b2c1a18eb31ca61be4730434384b218b413487d30fae1e0c3c387e910de207c84d86f90cfa0d0c32a8a36a1373bac70d847b007a123a765ce1f1dfa3b2c75b8eef1e4e11f412d8661007618e413784a10fa2426644c882294cf16f42e1850e86e3140c3b286430dfa1acc35a837114cd424600280d89c33096413543718c860bc4213871706e21c9a533c2f7087641643bd4a379df2051c70c450386de190c37e86b30d6a3f5407b82f30a06039428582f52122088c39286130c3e18840168a370d1a299c84ac07100ee148a533c4af099d28de3b28761146e299c04d82bd07ee16943bd4a678846088c397818f1fb60e043bd83e7013e0b0425e859f14cd28de03d8a3694cf088c11081d31ab2342c6928d39196635041cc81dd0ac6299a51bc0830a450dbe32186fd0ec21d941b785bd0bea1dec3978fdb0e4a184c3468d591a961d246a7436f8eca1bf432186b50d6628dc281850b05da0bd42fa85c5084e1dec38a846f06de1c9a51bc7650ec2190c37e86b30d6a3f5484a861320ae17543bd872f087611bc7ed901106fa1a3451b509788f618ac2474a37946e3c4478487491e0d28de84b8a371dea1d2477750979cbe3c5437c8ab71cc32ec40ba8a3c946f28dc3a48e690df215245d84a379cc2152451b859d175d42563218724a127190c27f850521231c94847c7150b8942361ae862d007e09b2845c2cb018204ca844d089028e04e472050899c12050470d508782be063a082c4650edd0406080801302093f9e22e8fe6a10b1cfc3b6476b8ed60ec419250838436113c0ce8248a10321944338812a0ff088412a507d8eee11643b7507b8ad2065e81487ca8323064400a819688f30974024864b06f60ad4144447788f2104c23b50798f2a1e0600787830f011ed644a87b4a0ef118c3b8507584be0ebc15882a4a0e718b4135507181820c4c0994fab8c7a1a327d0c6730e260ecc3a04f9f86a2109a7bcc34907853dd602a81929ee73e7c7b98f750e923de27cfcfa11f3e1d347d54fa18eaa1d2c7d0506f80460742836c15f03a941ae241825d00ae00b2834c6450a0a1272833c86d10fb226443e4d039a061712832d06110dd418e42d881ea0c3226c3e9505f8e261d0282ec35707f5416e0b084268fb3014c1bf81928f131e243ec40c5844a031282cc5d520af136c287505584e600b23c7c7cf0bda1e3c4345045804607623e3d0450f8d414e1898426a0a30a9c33886750ee1413e33a82a4a09b097c153504b82ca073a824c15f039d1f0e2eb87c2a08f1b940988322a08b227c42e504385960c8a820c3f7202940fe110813104ad409e10f9026a07b1b943b7503b84be19dc1535039887a11d281bc43b08e540d63ba8c8ea06720743d0c88b0f4121e64458878a0631c4c39247f78f1e1fda817c89b103540b633b82a48017002c00086310d46123c43c888b1039211e44f8846a0571ef442f50298f16212a813c5d9087a08ea004c00b0012000431c848f04da409640f885b0fad408e21d900a9fab17647ea50218fe622543df501f9036226c437501d85960c7a80dc2cb0d6209d417c5019a0321d3c3a88edaa0333b743a98f14a02f3b8c78d87551e49405621d846ea0270fdc237501187e63f62193c421064d403e07a823aa01b09841318426a0170b2c17e50098e8e1d1476d50078e8a1d0c78a5005888e3faa801c80f0f7b22743de500184e210fc17b4fff82ce09523f8c89d0fe13ff624384890b893fee2c6853b0aa13fe629d85689fef0d247fac2cb087e109a7f9c16b03e53fc62208fef830e08e23c8c791108e15a27f6c23b046e11040c94feb868e0e7a7f4c3ef04253f9e11081b704a93f963e8886b91321f6a40ac78f102918163bf886b0c091f9644f87e49fc7057c0164fe18442095a7efc80d1fbb227c3e347cd90ce1f327edc3f11fb310e42374fd7887e0be27eac21f01f21f0e221823a8f1b1e343e14fd38c3218441108255037206dc3a04239843e08e27e8c2190b9a10bc1164fcf8436177c22582489f9b02cc10a45f189ba14322f7c5f10b5217ba7e5c69b084a17127e4c4e10a41) (ReplayFast.packedGroup 6 0x932124c21b0491091e10d8246851f096c147429184b60a42254c47d0951200640b88008f9f205c3e747c5902e1f123dcc8170f710576433815c9017219c43247b790ce1eda3cdc80b0f3520ae42d882a8f53216c3d44831911220c23f9c8950fe51e1644e8784905f227441747ab913e1eaa3fcc89f0ff1213e441888c906f222c41b4437913610da3cfc89b0f3d1df644c877c8b6f21642db480990a616da403c8550b6d1eae42785b68f0b21442db4437901210da208c807082105763d5815c801f1e14007477d8efa003a88fc643223d472630c86b4a25701a489551c78bae17d2899c06f22650a9e12f82a6a1ef097487b426b8c6609aa857c489215d3e3e0378f8ea38b115480a5069890641a2838c07b20e11f0e10f87c282d3088c0b442d784c20b5a151c25f05450a8612f82a0846b087c11a4237843e08da11ec21f04790a2e12e828a85130974144428584ba0a12143c25d050d0a7e12f829e893b120c24e435584c60d522a1c4890a850a0e12e828284a70884129425184420942827c07f209d41d603f9074a10b117c842503b810640ea8e1c421083a0f0a8e0c1af005946fe089802c9f430abc81643018afa3e8217dc2fb082e0c028dec5bb0a4946ee36c870690af05ac10743198b6e104418c8856a3730bd421351178082445a856c5bb0a453fde22d8ff68633219c40342a5855e01d412f90ad0ce20c5418c82a486eb11b41ba51b786ae064a8dac075055e41b23f1c80b0fc50a9615291b3874a109a8d8c4db0a25428e12d830b0de2428a850d0a10cf946be3488fc8a35b1954173504f84be0efc82751ab84be0a9c12851a9a24619f28d3c25f076219d415051a589b6148235ec5d90d7941b612f906ca347217c41fc89d107d445e23d862b222d129e23e84a6a34319d41d8905ea33f058c2e2449188f61242149c25b0525467609b808ca1bb01fc12f83bf21b9466e3219030a333195425245fd8bfa19f2816c25f2059465e01981eb011d4656094802c894f156c253512184b64482425c5650b6e212c44a8852a05b0ebc81651938cae44c205fc0bf0b89464631586510de219f28c7c1430119450e3898649228541b633a906ca31b1a4435948758f3621d433e518b90ea1e6a8c4c6e520ed461e37a867ca30b17548c0415b82b607840d65183a1620222006c00d022121de44d8876a303136c2e247a391321e8a440c88b110145fe172863109ee452a8bec7db067d45461019150a13f096c84f48878d8a1f8c4058886a2f702dc08851798ee617da8bbc2e509ee0362402c89f100a10428bac4590eea11d28b9c43f071144c612d9130a2c3156c8b051718c761a4437d86b6a2df17ec252516d8f36202c41684a388fa128a8b0c47d0cc645848b5c393226545a622c8fdaa2cf097c81651658c7a458e37f8502a2c3449c253515f894a457608887a7104d456e31e91598cce1a328a0c68d0c460b4c36783229037206c44d806f2281427e14883410fb7427c3ed51198cc601bc88c515788a60f0420a846ea2ab01042a4815b092206b440c87ad91321eb28a9c5bf0afd0dd61ba8400a2a315e41d981d2a29f0df4200436d86ea0db4213512fa25e023a8a6c4db0a49024e12d8092a2971a3c351511388fa0e648899133224f449c41545018a0e14042e251498d1e1bb432d86c4a257196c25243bd80c644aa1dbc3b7077a109a8a3c5fb2189451612f82a4a2870df43955141904a3e3a1cac0230205024e3308394812302440008092a0db0ec415241fb83f641b289fc663218944f688e86b2a277048c0aa51398f7a1f22852d0a5103544de1198194a26b096c3308399052544ce12d8663052541d63359074a167096c0f1839321660242898c309052144be3cd880b105a3e3a896c04d210d44ae23e865f0ab2129a894c46520fd446688c87e2a0fb1d04336907ca24f216c3f051258ae61712891d09910d944861858290a23f1ad488ec6190e49446e23d86350a8e124288cc80b105a129288bc5490921445625585a68f5f0e643d751138cbe158c2534799811e0f2642d8798878f0f1c20d83c8a22301140a590e4a11b096484647af84b61eba887c45920211e9e44587a6a21b005400881cea21700440e8510984b60a44858808e8f5f195c03582928717220c3d74387871610541c35107895615fa816c0832059441636a8768a07b118c81e5103885610b45ef510188be1db20ebc1d71cae07ac76d41d783d207bc72f41d383ae00740e950ff9e763b041b18e6a9bcf37846f983631bcd43f612e804f050543ee26d85228e5f1cbc72f8edb03be3a22397c72f1cae079c728472f83da078474047298e5e182c39446bd8046038c7f646b98d7a182435c50f98e463212061c5270a42030c09950f78c9a0a2a87ac0bb01f5095e20c841304ad43ce093802ca1e307040b2838907f50a9e22e8461054d43be22d83c0a1db188401650eb82be074243ac80b10e90b9e3bf886c84d7096401d82e704d5095611084571fb60954874c15f0325439e05d8132a1cb02ec07f50e38e261caa7ffc2211ffe1712870c4830c8a142424e50df84be437633a82a6a1b717542fa50d988aa410a86bc5f521ab16ec29050d38906175424e47fd912a1ff2868c4830c921272867c2f906020b3407e503f88c240fa866c3b30b0108ee10f823aa19702ec07e50c9844a)) (q (ReplayFast.packedGroup 6 0x1ec8df529f806a050c853927ea53b050c048529b8cae18b4924529982ae26e2362c04f02ad152e2a586c49eab01ec7aa5297810212ac0ea52958c321caa949c1a50f014a46019922aa51f013c143528d86ba099a945c7e107920232944c63706c60224943c7d304d9495e0299256a36f18e48db528582aa040289bc04d226d4a0e326805724494a06029864b06fe0a22425c5dd0a76212a93fc62d248949f63268057093916de29d85b6a4f71fac19f52798caa00d493bc62d10e91a5e34b82d6a4eb058c2a152738c5a1944378923124894676018805d233949c6154902ca4df00c432881450dde21d643a808c8adf15bc2e2526d89ce123a935c1ef012149a61748426a35319448d452678c7248aa932c639091e386427382d921c9201e02b922689f713ec4188806a4c70b8419f5227855a489a930c51b0b89448632e9120a4bf14cc41b8796a4bb0b8406c5257856e1904364c37905111b1e1af92568c031b1c30086c8a4b7139c92cc639091d495e31b826ca39f18e48e752558cb600c40a290c4a4a7137434d525186920f12927c07f244d49361d683fea49719dc15142ef86e60bba924c6f90cf91e763ce80d8a48f20dc299501f891e407c33e524580760b8470c5243808249061ae826ca47f2104404523d8c960a2291dc43f201548e60788510a46f06cc0b452358572012403a9226a46719041435231a0c221bc33e522f808618e4915835d245b20843c4826ca457152424842ef85de0a0a914c6391c32409424852278cd61904912d14505460a247fb8286a4431934144521f8c9a0a1a90ec0490505486683083d304d948460c384410bb208e2904c0430c5a19f4437902f20c2123c70c84e705b244428dbc043236e09b28fbc65723ed3d461d7903b1ea2459a28bc77b08d61dc2288c5110b76145a900c66300de0c2c3f151db808248228ebc67702460a8a8e5c6af0e0d46fe18d916f8ce241328a4c15f237e43aa7aac31b20a13d4e01681c102653d4614a813103a53d3e8e591549e9b150438d8168894f01b42534e3d87da11ba0adc15b1c793d26176869501793d1627386b29d77114c2384eab807a13cc7554eaf8bd61e1442f4eab8a6620d4419902f213245ba73fc06922560c348ae4e5382be3dd21c5c34907010dde33a82a286eb0b4c311415b9d5601d47598377093e01a475782af236a34dc75f865f094a209c414888107163d14264866b20ea3ad4151914523b639fc3a28303071a056c75e8ec11ca618f410283750d1a0a943808ebb22923ae27a2c0691d6e487475a8209028248448b54eaf86ee01a4759849f1d5a3abc2648eb50e9a4802757cead1d6e475c32a874b1d6a129475f8ec1098a42643b08eaf10da3aec31586ef0cf93cfe2e185229d63184435943779d563acc7588f451e92122c31586792432359c2658f3f04120abc8da8f510e863d3c7a98527054a0ddc23684009e7f1be479f874b1ea23d4c3b08f551e99419e34b80bd817a0b5a7aac651061a1b24833867c9d63487c9108eb09e9713a43c24f499eaa3d2c2648f489eab12fc2608f54a43b487475b5223a2aa13cc7a3522189823ada90fceab0cf248768eb8749236a3afa90dd1f522fd484e22b8474a41b16742c88a8aa3f7164451c4eab9c7a3aac87891faa06718c405c803d05ca0364819848ea3f73aac90991fb2419486625f8eb4a3f73acc8fd8eb70cae1be48c9886b10da45fc757521788ae3f8290ac6650c761bec3464a118b22165c5085201a4023b02909c4c11d6148462f185a6a41f13c484b520d9d6a12fc758520ba12e3d1e8ee85329e8b3d1c25f8f449e8f3d2425d8f46a403480429351fb89763d2c3a491fb1ea148262a4848ca40f18ec346520588be109a901c7bd1fa148063b08ebea3ff191424e51fd874e07527a2c4c51e8947ee7a991f98ec2149a8fbc62b0df219f4436886b232546a625286ef235147d643691f3a1323e3a8f8c7190e8147be2ea850ca2ab00f48aa46c58c6a12422fec2910fbe21ac440886d0bfa1b128f6c4130795003e0078110a3d71b6429351e986920e0a8f3c43d047147961a58168a3c7097c01651e1869e05a28efc5fb091d003e3d3800ea3bb20dc40e51db9d623ad42ad8e7ea3b319148d851d79d6e1d5475651d588ba09428e9c4df018947466b385c4a39f13cc247516fa2de123a8e6c0732031472e80f917ea35745fc315804110de40bc248519380ce464a8c3c657052145fe315867ca2d7195437c84a5213a14d27acc6f90de63d628b0d127226545562799096a1e301a487847e38fc63e3a889c5bf0a45442606d802ca1e33e3c33183090fc5405e0af901721d5428e2eb82368fc720b43f18290a0e746f42fa50518ce20a8a81ac4651fc140660e8901783aa11747f0500fa15a17d2802c1e122a93fb60af90f09efb0184884476b88be1daa44fc21f1fd9227632b90a29137189c8c34899844246aa44ac06f22c10d0e3488342911b097c828488ba032405a444c05d2325220e376917e90cf0184898486580de444a42dc06f22d521663a18f7c90ab096483948538ee640d2116c2190459091610d82448497086c12548518bb2403a134c25904d109be12c826e84cf0964133426d84b209b2117c219045d08c610c823084530864114422b843208aa246c47b0919124e23d8492902f0f3c802424d8436) (q (ReplayFast.packedGroup 6 0x2414111822519c633941858cd504be00b42418dbc9a07340c9d88ce29a070b841728d6e91af235c18683091b09235e2e185bd0b8233cc1858d0284f7106421282fd0b86088c20f85bd044a4eec46b827b063a4f2412e906b005a145424293cf19aa33248788cdaa79f0b949e98904a793107c20c842505fa4eec13d831d11ae170c11185bd044a4f3c17293c9120a00b4241851527a7243c27b93d19af20c2467b53cf99aa3324669830905c624129e4c8d705ca106421282fd11ae09ec9dd88f70b8616f42898523121e4f2c6de477f890a148a30bc223044a4f2213dc8d70832109417e93bb0b8616f4289851f0446089413d82e5121e36f427a906b1afa36ac759866300de09ac3bf87d084f7088c112822119ba1bdc9e78cd305c6243c6de8483005a188430b861d11ee245436c827b016204ca9e7c51f04460894110825d20d600b46de88fd129a1b6434581330162133a9e4c28704ba18340164911889611a2487c223044a243c488802c9b7b36f427a84f119b136f666e84f71b35235e20c842505fa4eec111822519c6360c6de802d04ba35bc17088f7279236849e58daf0cc6338c12e8d6f05c223dc10f88d700764f3448780cf114a43140588cc2a79b170c2de8512a79712ec25c82c0a793106421282fd04ba35bc67182e10b8616f424585152782243a9e1c0b1058136f620c842505fa4eec67185c30b7a120c28a8da11b7a4f0c6b74dbd9b0612146d786630906368401e860d050e36f46e582b919864f160a190c49b7b360c2428daf00de198c2418da10c5636f441584a49b7b198c43992491b794eee2e182230b7a089412f802d0906121430685152776338c6d08daf007a4f146b7828705560ab46618dcb02864f1e32a90c4a78b120c6d093c385c224449e0c4f31b794efe2418da10c720b8401e84851b5e23e415993b9198522a645484851b5e215447c87d701620f24661806301194eee2de85c3090614549dd93b6a77b48c442a53bb85c6246a9dcc06325554ede306848509064edc172891109ee13d46cd53b78446087c66c8cdb19a618c414382a905560ab466b8caf19c200dc03186f50caa19f443983c9011e076c0f4818f19954ed66728ce30c4e106421282fd0446107c1128cd5063e0c2c48282e319a60974016848519b64ece037889c920b088c1128905120600b29d8c2e319a54ebe0cf8246a50719dc0419282850b0dec14253ad81aa08ba13dc68b05820974016827b0c454eae2cb8a14a7531a943558622a3d712ac09891ea90231ff440853a784c2097c18e53a58b9a4bba9d1c1c3039200b29bcc37f26f14e861688322a73f120c243850ca73b11740e5907ea73711740db8250a73306e483f539788ba071c12853958b9a4e1a9c9c5cd270e4e4681585eaa71f17349c3902b0bd94e3607a823ca717092c9c4c7c70bd54e1e21a80cd045d4e1614a8320896b047425a8526a7071aec3835381812e05522b7c56f0a454dfe29d858f0aa14df60c38386a6f702b40ab53798c960a2a2dac5b509d2153a192c6e506430c9420e8320a6a711049a9537782464dd636c8322a6e70a541e353718ee64dae36b936aa6af1cfc9ab51c3a3860c7a9b7c64105154db61ee92fca6d7118c3b753698bae3fc29b3c0ef046d09361a3824ca6cb19d41505363a54205529b0c53f02d14d7e22a9012a6bb16e42c1535b80f60a7a9acd1670a4d4d5e0df83c4a6ab138c0625353830e08d29a8c45520214a5694a86b6a69f1c642a152a58e364a929a6c43908e54d2e3bb85f6a693175c2fb5347852a0c7a9a2c4170826105414a831f0ec20f0a9a1c0ef204d4d062cb8550a67f136c286533d8db2048c292533b8a7616342b4532789c64c9a99cc29b21dd4cde39c873d266b1ab435386229c7b114c71e533387d611ba998c27106960e02983c44301da08d40bf8185012a02b48639306a65f1b543b7532981d24ca2996c2cb02461b942318322a65709c41c0532981ba00b2993c11701894c9613882bca6471ca47bf48178ff21ccc40b47f78fee2112990c29907814c7e0788156a637175c98d531d8ee617e298dc7c304720134070817f00594c66146839c849b113c2f081ab0e6609341cf93178ffa1f2a98ac2a120761b7c29353138ce20a82988c5d704714c3e36b8463063e01ec191530988864c22986c6d9063d4c2e3e28844a613175c96a530781da08d417e82f7030a4c16323828881370fdc04d8212a607061c1c2530184e20e0a97fc43b25cd4bf6391875aa5f716842fa52f980f600b297bc60b25954bd640585e6a5e70df439452df88c24b7a978c5910bdd4bbe0b9822ca5db0e24975c42105f14ba622c877708e94b9e22a8474a5cb175c8f352e383460e7a3e0c7c109f14b8621885cf01aa08c60be8230a5bf047c7f052dd87ee11da96dc77725b3116481c52d78cd60a823e0c8310f814b56076823aa5a71ef43d952d185ee4b3e16786b2a59b190c39392cb8c321aca964c453258f0f947ec52c5852a0c72961c64105094b062eb823aa57f114c1f68472a57b0184331808f1d9612a295dc63924894ae60fc90eaa56f19040248286a56b017409e8088a56707a492187d301214ac602186c7204a446a7f1c0791fc54abe0a48090a55b198c14852aba48a050c85352a98bf60a42953c3c901214a960b08354a5470a2c07c8190a543) (ReplayFast.packedGroup 6 0x170c2de851302860b940428419084a0bf41b0433d8b8616f4289826b02860b94042827b0832109417e833d06c3055c4e5433d80c6050c27a8dbd1b76015c37a92791d6509ae005827b005e09ac31993b9005e0cf20b6c02f043e272c4c488a709ea36f406580550efa05b468c433d8c6649143eb83c90faa1e840a182e52556467400280d909ea33ec28f8daa84d7002c0a182e504f600bc20c842505fa170c11185bd044a09ac19e86a320d6014c3208277056e14541b087ed09ee362c6bc8d1503d20184044879310d6024c8718da690f3087c43c8ac28fdb087c5618bd50fda21e60be8bf28fdb2f5420f84231a261c9c1e9871307862f8a1b0c5bd0b8614545fb84f71b16369468a836117bd1a8e1728419084a0bf466185c30b7a144c75986f717ea1bfc6bb4605891e124e852808c867b0b9420c842505fa2dea135c2e5001609ec20c842505fa170c11185bd044a09ac249833d20d6190428a8b7322c613dc6d4433d8cca0a8c18183cd02860b9420c8423125235dc3cb91650fd60e0c19e83dd16dd124e135827b055a050c4948797106e3acc37b84f50a6509ae13582ad0562358a135c00b0cca050c172827b002e006420c842505fa107c7aa82a30926190413586192281124e7aa80850832109417e85c30b7a144c0a88eb309ea272a135cf550032088c112906b0c8242d41358cf51b160a1627b903284d7108c2e0906d050a1c7a005c4250c0a0c0c13d802f08320bf4005826b0926368417186331c321f5443c86a3198a012c6d146a39b4218cc171868f0dda1a8c492804b1b79124e20c842505fa0c0c13585c30b7a122c28a84930fda2496657814719791fb60248d36892718c4017821f05c638643ea87d710f2418c3f68ce5198a13dc0238ac316e6249424947ed8c62122c34786ed19c509ae01787ed0dda09ac657804b009233646818cd30c620cfc70c8883a0c21fa2135c6ed05ca0cfc3f4887720c2220c1358da19b42015c0258cb49b4332e40248d648fdb170c2de8ce5198a0b9402585151b4613dc5b980a31395002e212841f0c0a0c7c181827b005e002c68187ed0c6638643ea87eb1ade0cfc37686f71b7d002e212841f0c0a0c7c13d841905fa170c11185bd044a41ac28a800b1adf05240a18cdc9a0320ac442400b80a60894111906b060600bc0058d011add360e1d7910c9a031bb4112822320d602343ca8797205e1fac6804d6f99ca368c17284f716e609dc14a82a917aa2f8c1e98d9280170894111906b000a002c04887950f2e40bc3cf87eb1ade33948bb8da29adf1bb4680c33f05ca33643188dbd091d002e02f8063044a088c835822103b6340400581d1039e35bc1d78d1703d236326b7c05f001649c46b7857703d207bc68d400b8dda1a3c666800b1a5935be376868f19ae362c005c2e509ee002a680c05f00c6347c6d88d3303d249c46c947ed805e340c6698d7102861bb419f87e90fda21dc3cf83c91106359402a8d0f10f6022400280d9198713d4759487b844608840ed81e903ba358c69483af039d181643d86051a6d24a60a1802f0b8616f42e0808d253a018c0f791d1097a35a2484d18b01191816302887b1aaa1a3c68186ed0c6609ac3ea88790d4613d46de85c30a4212e49398dba91b71a2c383470f8bbe4e2a302ccc30832109417e827b10f635543768d030b7a170c2e08fcb005e334c65786331c321f4443588db0c0a335432cc0612241181634786ed19a618cc0178e190faa21e4351906110de1f444948ce10cd60ac48268dbd19ae334c12c80170032106421180550c7e332c1c0862306ba1c3c48486050cb21ce467449298ca219f246dc419084a0bf446d8b7912523352661cccf0b7a170c13d804b0a2a106421282fd10f63554376868f1a06330c319826b0faa21e4671cdbd0d45330e02582250442359427b8bc516e60c34051813319e1292627b8b72924b029c68f88a982ea292243dc87b1aa9221e33582a290f70894111906b04f601240178419084a0bf434786ed115221ec66c8caf0c62221c66a82a30cee19ac66d8ce100c646a466e487b90f62492494c2a30cd61c1a492c2e51972236c6bc82a30cee19ac6cc8d9f00c6189c9378d9a91b70c2c5b648a98dda014c0248225044641ac01788a905ca21ec65c8d150286236c6bc87db86161974030833f0fb60a4246dc225044641ac15482ad1b16367c0f486511136462c94e487b89ee18c4441887b20c6123a454c6ed0d1e0124112822320d600bc66c8caf110e33541568ce10ca2226c66e886f205e483a443c30b0cba0184443829084f7106421282fd0b86088c20f85bd044a09ec454825d04ca41ac30b802d0a2a340446d82e5276e339466a93b5063e1bb41858ce10d1624a246dc4850b7a170c28a8425043e107c6718dcf1b4236bc661831f1b060c2c49280d511b5330e32d803d05560ab46618dcb0286018c04686f1231645fa680cd510832109417e85bd0b86089411188a920d61454487825d005a099413d841f276e0c7c8f193b0915309ec20c842505fa088c20f8225279a340c48788a9063e097c01684831b7a120c67193c11b4122a6681890f0446089411089052762478c6e78d6f06160c3401d8d831a02097c099802d026a22a49df8dcaa3c7241448785c30446089427a8dbf0a420c2c24291e31af94eee2428528a763)))) (q (q (ReplayFast.packedGroup 6 0x10645bf8cc78d1a0ab417b86b8997f107c3b84cb19a3607bc6894b7f8e02331a28ad033197a32bc694800b0c7612142e182230b7a08945bf86910df6497c12e906b005a143c65c80530d6e13cc65884bd04e6145465f525f801634a45bf86fb0d2218ec2e18425083216f417b84b90a1e1ada5bfd033196e32f46948425083e0c7c662830b0de612e465e8caf0b8616f42878cb909e62dfc3458c22a06735bc694800b0c7612142e18425044610642de822524be335403090330a1e46fc046879310d6448494a8ce4a4c7366c6b286f324c5460e03091832241497e6b78d29001618ec24285c3084a088c20c85bd044a40cc287925f252b1a4437d86b705ee097401682732429497e01884850446089494a825d005a014c92f8061011a1e543c9902f10d644846df8da31a3e13cc8ed84bd1b8d497e94a82250446121412e802d00a635f46c28d791a221bcc279925f012207ac25e8d7ea52b00c494a8d7d1af2358495dd2bb204a473a94ac03100c202343ca879320c221ac8908d712576368a819c4b91a53085c2128223083208946708cc11b7636040a192951b9a34a46cf906b05ee35b416082e1206626c2694d2951b9a01840a1803109e602343ca8793205e21ac24785fb10ce34a294ac061028649e6018926fa51644828f1ccd51b0a35ec8718cf2a37f00c401b8cd89b4319ac6d04fcb9f96457c8bbc9c9065a281a8afc329066227427e5c9c313c20cdc4ec4dc38cb643126e0c79520c24aec6d44da185621a32699c0350062334a694c51f19fd34160299378877b018c84983bc99fb02e48af4cad855a1a3250ccdc723223672425d0931b41085e6e08cb31a0a002c10b8d6f19fa32b466f8cdd0df245dc8f1849f19a618b401a926f0f2a1e5c1e4902f106e21cc33e86510ca633947e58575096e147c66c85350a66054424885c909d2212c50c4cfd99fa4edc2e185bd044a088c67e906b0a1e002c3238dc1231a08941118cfd20d619e426a8d05196635bc67e8d330df20894111825d090a00b402985c30b7a41ac28782651b82002c6e18d151b4634a4328867d0c5236948df8157137d46fe323827704e64a528d0c9251a5934ce112822320d636e46df8d9b0de2370a67eccb31ade34148d091bf1a6e34cc67e4dc1996634140058d6f24f200c46e093b7278e46fa9e0c31b1ac146fe33c85c30b7a17048e8929f24e6018402e805f1b6235ec67c8d2f1eaa46fc9dfc3af05894ee66cc91631ac94ede33c8223044a4ed683584ce9b8332cc0058d0524f219e411182251b8233f46b4906b09a933f694f927300ba371c28f8cfc9b83002c6828cb324f234cc69b800b1966341493c8dc10dce35bc69984850446089412e906b005a014c6e18da31a2a1944694867d0c5236940058225044641ac8cd8da70e96362c9d8c37b0e5134a6018886f10e640bc1e4929d0112076c4928d289b8712140188dc310de21cc81783c9276a455494e808903b624946984dc3a322488c6df4dc18dce35bc69984850062088c11286910dfa19bc9d88795079240bc4398d7704ba191c83593b50c4636a48aa917f0a96194c6e087131b854ed6111822504ba41ac01680531a32455468a4d29844608946948d3120d6455469653b180624a748ce808d03b6017c49293b09a6749fc94f92730fae017402f83c9253a076c4928d332763147c67652799ade1b9c66f917723c6334c316803524de1e54817906104da49e425b8cd8a4f30d5c66980350c5a1244391872919cd49be7a3808d03b6017c93751e3a2ee1214111822504ba191c835802d19b200bc0298ccb23c63d1c04481db24df249466651e38f2a0f2481788730a9646448bf8ce719ca194c32b869119d2335438990b4a2ef088c1128cdb22ee1954031906b19b200dc484c90922fd468601893c6a2ef334c66d916380c649e28a0c08d00c63502876c5c30a41438e05c81391cfd40ce28f81509b9f01a48af4dcb8dfa331a6cac575234134160058425044610641128dcb1a0a32bc65c864520d60bdc65a9273198a1a4466386fd0d6934160058223044a1d543a787491b9e41ac7e5919b19ce36546b9929f24e6018402e8dd11b0e34141d891be9f9733a46ba929f24e6018c02e8dd31b6a147c6834f4781224a740a48cdc9b9f36948cd8da69b97122c33c8dae9b7b36d43b08db69b5f162426a4da180c612a2671c223043e014c0c74cc38d2242d2524cdb5233636ca494c223043e063a492c223044215dc0e848a984fa0bda453c223044a187c876487980c61fb60f7808e8f1719a429045158a922e9a1b0c8790f16123a13dc14709e6272a005c00b1aa1022602f81dd011109ae20c821f08462b0c5f98b7302fa229c5ea83f50701002e13d8419084a0bf42e185bd001609ac17283610096145405280ab0fda366c6de81471395229e4548ac28fdb0b9452443618832109417e827b00160d8413546a3817204e406c436185ca106421282fd0b8616f42898cbd09ea051c1b0433d8146272c0a38d4684d700bc2e185bd195e012c02480470a2a33646818cd304d633846de84c91996336466f854917e509ae42a87d720c6483c66e416d9e8e123a005cccf04d6050c1728085001609ec0178419084a0bf42e185bd0a260cf435184f51b7a36ec6d580571d66096493f87d10fae0f2428f815119f601740b692b48d47) (q (ReplayFast.packedGroup 6 0x229624285208c2f0b6430b88a511f1185e0248616914b097c66388a50446089410b8903090a00b40178047120a051c17084f31ada3d64905490599c2339466586f90ca246ac2a484bf19bd23f62e180930982148247cccdd05c23aca452cb7f19b100162798004906b1c0434647a98126109420c841f044a088447e82f70f52229441a831f026604d447c8cb9199d23e66698904906b1ea400580931a8e23f420c842505ee23e465a88349207170c2de85c119b60b848e848a58f5223e420c842511fa0bdc6a380930016240c65a88a4920720d4452cd390616355241ac5c30b7a170428f8cdb23a236b4170927f0df21f5c83191551b3236dc66386fd12291ea620c842511fa0bdc6a380930016243c3d488d7106a2364170890324fe1f5c83188a522aa4f42452c14700962294663490399fe0c246c048d99ac20c2467848358b8645c453384b90a451ea66a3890f028e107c212831d11f2106447e82f7043e20d448188d905c203540648d671ac233c4491806714ce04443d487e1097235848c98d6c906b024c663883499a7270c0518b6c998f088c1128483009600b241acd47121e051c21288f9083223f417b80930b86088c10f85bd044a143c41a89b9005933068b88524921f109447c841911fa0bdc6a380930016170c11185bd044a336c66a8cc9090a1494487802d0096143c66c917123ee3382487cd47083e109418e8cd5199205041848153115523e647c8419084a23f417b8d470126002c2e185bd121e331c2878147043e33044dcc0ab014a261c4dc80d5136133060a38223044a3302663c147044608940258cc1805a34dc17088a58a2a02c44524cb985c234da65ac00b0832109447e82f7012645c42638a66921f3354669890f14ce2e9c2638ce0974f47d494d490f844608944878cd90c8a012c016861d24021adc67286fd19d5243e331920119ca45c467086f9243523e620c842511fa0bdc00585c30b7a120c306861b0a1e1adc37388f919b23354331920119ca45c490d8ce091f3243c30d8419084a23f417b800b0c1a170c2de84830a1e1adc6a38093083e4c3447c4b7f85c2359247cc61b0c1a1adc241849f0b86089411081330a421bf46d484f311f1243e2e1849f0a4523f66a38225044641ac2e185bd0a1e024c667822504460974024802d20d634f40a384f3116623e605888fc906b12146a045ff884a107c11282210266147c18f45158446089447b88f90059085e24f90ec8127024c65e85151b56018c4878d6f19ba085c66085c30a42148c89f8d7d106a2dfc75940938016085c28a8cc10b8610941118419044a024c27385ff1ade243c290852322e20bdc8358835174e13cc6cc8cafa27e35e25d3ccdb227e3352487c223044a34cc83591be8bff024c27382170a2a330400585c3084a088c20c8225195e13cc65c906b05ee17fa049c00b042e1454660863b0b86088c2de82250126243c65a906b0a1e43b45c4c6910df61aca41ac2ad1ea9001601e85331d5620d4002879f01b129261fa82bc921f14542e185210832109413282f70016085c28a8cc104d718ec34886fb0d69024e6b782170a2a33040498cdb00c6088c112826b19a641ac8df8cd9091b02343ca902f228e123a135c0630016109420c8265006a0bdc04687950f261e5c8179099106e496466c8d1319ca45c46948f8f19a9024e10b85151982002c2e18425083216f4018809304ca4aec17b826b0a1e36648b892551b4509ae24680930832109413282f71ade1454524890f00aa09ac6638d169493120c20c842504ca0bdc6b78223044a125c01681571149024e10b85151982002c2e18425083216f42e0809305ee474403180311ade49540468d710f2645c484c8d96812712340188d6f0016085c28a8cc10b86088c2de822520d6143c6918d9917120ab415b8d7b1b1a018404687950f2640bc435848f012618d45244b89844a088c12e821f16e62ac447e802d00a609f468b8b8902fa2e9a691c0311ade018c8498d229b83368c6e08cf69a47018c112822320d600c46b782170a2a33040468795205e37241568d229b93170c2de850f0a2a26e40a885c31f1e12942fd8521091e37067aa8d789a473e3c25291df1af1346e335868c9a271bcc299448d9a261e4c84c886b0f2a0b8416c80310016085c28a8cc11a36123492a8d231ae245c46cbca671a523e3c6b04d298906088c112825f092e00b2691c2d90b86088c2de822520d6143c2ffd1710a41123681782e105b2170c111821f0b7a08946b3906b0a1e36648b8847b091e36c42ff8635224236cc6bd8d05055a345c55880c90919346e6b782170a2a33042e182230b7a089403180611af6359c83582ad0a1e4a62689c2e105b235bc10b85151982344c031806100be35ec6b38d2f055a185c83a80531b1a345c0f480909a2700c46b7808c891b40bc3c08171091933066708cc11b5a35bc1118225198e4ed46b64cc780c600c45bfd1472555145610b8d4f0a2a002c21284190c762dfc34886fb242a0ab417b86b70972299a65fc2b124292dfe28a8b7f056241b465f4b7f8972089411184850a2a097c016800b097a2dfc663870119d6365c6e481ef1e8e1e546e0902f1b8a36a46bb84f300a6476c6914cc78b8616f425c850f0a2a19dc005863b084a10646634b7f8b8616f425c850f001618ec28a8677084a) (ReplayFast.packedGroup 6 0xbcc145837905850b9e3d78d5105ce17f40178037006a18a4395c5091a7918a610f822502060bcc8ff8d648bfb354410f82250c521cac674813501fa03ec67082d905e620842fe8eb299d31cac9e38daa99c3139c84b8cd28e5718a40a4872b0f2a4502395c1491aa2170c10f85bd0b82089481790610e5634f484b84e702060b641798855278e4742395d0e11aa11ade284849c8c533544348801100a2013c395862909ce03ac35b902f212e36646698d651253052437c91628e57013c00882d901d21adc83088551a6d1ade35b88252332350235bc2250442018c030805d1af633e418d81328c53013c0268051043e088408081350c521e54046809100c6018402f81db1b32345c6b38d7b1a5e18ac9598d831b1918a66a890610c5234549dc8d650dce18b413686b706c6190c6d24629a0c240bc6a8862b09224f1c68b8d670a9609b46d9835702ee190c048872b0d6e0f2438986e710e636d4329917e8bfb1e2442a42e78f5e17f409a81491b5636fc32a8d51043e1bc41738cd3219204040178051009e0b646b2862d27790b9e32a806305ce46422fec7af0446087c11085fd04be18a49e38db10ca21bc4494919110e60f24046809100b6017c0ed8d2f039e0ebc6c681e9225a345a494cd51044608946cc848300a200b4494805b24ed337616c810299a714246cd462984be35441118225000200bc0018037006a00cc66986f1125239fc667807b005a120c9dc8d1505e64de46d286292352366a494c5c3043e16f42e0822523a224a46cc4cd3843e08946d189291ae1333e10f822519ee33c4494c50905e6040a2fec9291aaa195c030830b0de217f2494c7af010a35446bd8d8500c61bc48b18d610c8e32e4179804f05860a2c1bd8d871afa18a48d447af8016334c675807b0f5e24a466a8d7b1b0a49546be4929801633ac03d87af19a624a403c805b0126195c66791bf006200cc66d8ccd19d2339466593b3216618a466b914319cd333e005805b012602343c9886b230e0c2c32b8093218a36c2494c00b00b6024c6708d8124f237323d7c00b19d601ec66980930f5e36b46708d81006244fa3d7c00b00b6004404987af0fc20f240468091006200cc0ed892919951ebe6678d510d22002c02d80930f5e195486284a5237e00c4413864519ba20dc37c8f450a651ebe6698ceb001601e403d8d7b1a5e1ebc6de4ce9999a33544328ce8999f348c0188cce9a47024c0058cd319d601ec6a886fd1b6e348c89f8d809a47195404990c49a3b198c4334cfd99e244ac6b84ceb99a63cfa66ccd811b0a46446bc410f99f634c466e8d7d19b200c405c8309021d33668ce8cce99a712bc0054cb9809e32e241ac63b1069003600681ac998f07e405a4cb98c8e0bcc1434cb58a462dfe0a5800a93d30044022800a8633170c84a800a848742948cb42418482090c18c410f821e1e4a4dcc30903c60e4c95a90b1051d248e4e280d513d124562128419043e089407e8101009e0be240dc81b24b1243e111822504be020c01649098c72010c482d0a71c3123fe2e1821f0b7a089408080fb00a2143247cc1e30121180e334868c834b19743778f4e821f096c3d1886b05220a3c0878603034a1df246ac30913b5230e4848d9a916736fc8908d7c91373f7c23447a98106492a30bc5150dfa357228ac5c30a4913be8c5889a86c30c2c8be9120867b13bc3d5427b83ca156c95e40938016333c09c814319de01c4659400b8126002c3d4827b06c20cf46dd82b324290cf604987a904be0d8466e827b0446089419e8f5519f604e428a8049005a087c46a88a3015e230c47f817519c6346228ac36119ba1ea413d833d1eaa33ec09c809304be331c2e185bd0a1e109420c821f05ee23e44dc8514867b024c3d4825f198e0d846cd862b19ba002c13d86910b8616f428784250446106411282af05560bdc47c8eb3248a4184437833d005a12143068dab0d6e1954373917e867b3acc6c78419043e108c02380a31a320e0419e835d157a033c4e2436181261ea412f8cc704460894667836105660aac30b88b31b3e35b4481c4f3007a0b8431c88fd9c32409424748b38b8616f42e086f9116645547a788210caa1e2493f91d0916736646b28655110749fc316923086c323f41b087a904f619c41518303199e051c35f809304be331c14688831b32370432a806919f9220e11282230f52097c441802d04f63d5466781470b8616f40498cc70a1e13cc0a988b291071ea42e185bd0126097c663850f199e051c2128419110523f63d485c30b7a024c12f8cc70a1e333c0a38425044610641128485005a220e02482f7043e26e21b0c00b0f52170c2de809304be331c287827b242a3d546678425044610641128d9f09e600f479f8485005a012402382f71ada3474170863906c11dfe3bf802c8fab119c200427b81261ea413d85c30a42097c11182250c2f1214055802c84f723f42e185bd01261ea412f8cc70a1e10941118419043e089430b827b19ba36fc6dd86f121da1214925802d0606012417b8eb324fe2aa45b987d5019e49ea13dc0930f52097c2e18223044a09ec024890284f7024c3d488fd0c2e170c2de825f198e143c2128419083e0bdc487804721da492c1818323120a051c441812304f5220e6cf8d651b46498c441927e920b241466c490f8b86088c1128903805a))) (q (ReplayFast.packedGroup 6 0x485428a472b9b1633d435bc4f311a90e4e20f8423079a0e4c4dc83c119ee13cc4fa410f80b600846d5890f010201f4087448d94ce139c005805b0126085c04484b919b600c404687930f2e21ac41b848d1e7e01ec03c8d7b1a5e36dc3b091351b6912366898db0842f19bc0448223043e085c0188033091a46fc6998ccb0986495c66f8cd7032a0dfc3a98ce6891b3544044866f042e00d401b863b091a1adc6b2448d9aa219bc10b8037043e0894179872b0205085e246821690370ab465c448d9186127c6a880890c761a4437d86b30d6a139c28482d905e603c424690fb137632bc0a48d7d1036334a657c063121232ba4ddc22504420c6c03d81328ca70524329448d80c63acc6b281490919235e0108fbc9187002c6a88089093e230c79f807900f618ec34886fb00c6024c046879321321acc031913f0946299c695855b098635fa461c063012602343c9909910d63544044863b1186235c33590c50bf6196c67292ab19fa0ab434687011ba9235e24f91e311ae4ab2461c063012602343c9886b001601ec6aa91211a7120862738cdc8fc70c0c3c44799918607a43cc87d68cdf19bc008800b1aa2022441090ec8f13198c3f1466f8022002c0448789097a0184334804f009a01440178017002200646a8863b0cde26ec6878d190292023448487950f260b64817886b24b2448427391711a3d26ee030804f005e35444dd87950f2640bc43591211962052465f9291091e35a46e384e712120b648b84cbf809e354431c88211ae132c675992671b7126ee0469197029236e2410c63b0d221bec3d7c6b301ee1ad2337c0611aa234546b28d9b1b3a19bc0a4919723064a243c98da31b4a21ac34886230e26369c33088670a3e33da3c4cd39011219a4008800b009e01340288d51097a1ebc0a48789056220d46e247af81120044005804f1a7212f4028802f0f5e20844dd81eb01221e5481790611962362c9338d62996300440058051009a013c20c8423070200bc6a88cb11aca152c8ed8d7309ce35dc38092cc99633544461928d0d8e0b646d28da914331c0488f49bb9b3a35a46c8896f8c724aca461c63924852226444897902ea2632444c17d02ee25ba410c0111aa2109410f841f056232fc8b387a90646475c4dd898702ea05f44b983e913691ebe008800b009a342a3c4cd9b1a323acc6c7922f1b7119be0f58d9d03b607748d0462984ba013c01640898112353a2fed02f24da040a173c64500a21ada044c7af1aa2087c112808905ce00bc01b803519a6040c1798eb285cf022417387af0bfa18a446184850cdd18a63d782e7011217f424286290cdf243c0288d9a8c530b9c04485fd0f12088c112862920d63acc6df8d7d0c5a19ba314cd790c52018467b813d011a235c410478980b6020c44445fd81120b9c2fe878900b6222603e88891af91e262fe808905ce1e24461cd7d00c2147c444ccfb027a4a2c44447898bfa18ac245808905ce18a446b878900ba208443dc13d011920863c983c910d621cc8c38cd88f1333cc6df866f80c22272314c5ff1b7e04d432886f11afa018446145fd81120b9c3d785fd0cde04d4242890f009e354410f862910de40bc8308ce102020b6442a8eb28cdf147c329c13d19f517f61738485121e1ebc026804f0c5621ec04480851aa2087c2fe8795205e418467086290a3e3acc42a82d9250917f6242890f009a013c315887b011a17f428f8629a32236fa2fec05d19f5022617387af0bfa18a40088051009a013c33781490df2333c28f80890c5621ec8c8917f1ae2347c32992b31ba6364c1d890df0606286440e88210fd61e6c3c48341012209b423381db20b928668c8854b222e37446ca8a1890f70044110886f10e640bc83083c909220234048805f03b621ec6848d83124a32c243dccf910f502261108d651a2a18b46d186510cfa21bc43990610792423404880891b16076c6c18d2c999f1be40288149009e01342428d5119d6359468a8cf70c5a0174046879507924184439826d0cfa0d8c32986511b4a369c6678da299d71be40a4804f009a12140428d51043e341c84b84e702aa040416c8d110f2a0f24830887310aa46448bf8d0f0ca6152c6754d11811a01746774d0784422084817879b10de0234048917f00ba017c0ed865319da341c1df910c99f305dc1364ceb9ae235d46b98ccf8d221c4c32190b48cdf05243d78629009a00442fe82e70cde0234048806100be076c6888d2b124a07ac6bf466f8f5e18a4027804d00a2005c2fe82e7079221cc6678ceb079221cc3ca902f090a35446bc8cd91a221be4348866f0a9645fc6c386530c863624389862299d70f24439929a999f35946b0862b0df2195c33e46298bfa0b9c24287af1aa2088c112890f0c52139c284814919d633e404687950f2640bc43590971aca35e412e8889005a01f46674cf98446089402d8061005a09746b04ceb8f5e17f4314814905ce12144878ceb1aa214242738795079240bc4399097253635e2314c2e7090a243c2fe87af043e089408190c905b204d431488550fae0f24675c08d19d3018469c4629a19204d46a88225043e040c17982d9090a243c6b086f900c2195c1b0808d1ae21e4c1e4886b10e622248bf86288bfb0b9c24287af010a35440178037006a00cc48790e10bf918a628f8cce8bfb359468a86471972) (q (ReplayFast.packedGroup 6 0x336c143804909a934e625785269a67108417f46cd8d9a1b443114d31888208e2697c0b31a5b09c41624d2b887e09fc369c2cb05f11b3e36786d30c4534a602692a29a4732d498349b980c226e22dac14122d516b62d685b48fdb01843f64d1f8b924d0268bc0432451344e32a92489a230ab492746bd80261af265dc4db197523562ee88d49a1f0cbc8af4d09806a4aea683c45f26ad33fe08d938099fb17849d74cfb88824c0a67bc43325dd33d621f930099e700fc9464cf18106475a677c03b239d33b6020922a843b05948fe415d843a0572666c435199933ae2ea91b099d3010c92c4ce780de4ab2492c0811249152e020854a99cb01cc95c4ce188864b52177c04f05dd337e376865b061a1b0a66ecf810e861d2c3a48f7e90a3087c428440b8c8e102a329c6490ca5243e242890e99b7015c90f4cd985724ada66bc05721ed335622b939899a7118c37082972039333e2e5852b0bd933362e993ac9997174c2349003275933262e684330b3a17ac81593a4998b0a548774cc18ba24e1a3c4c5d30f1132fe230813104a132ee8ec850e996f110c98d4cb19962188c1a68ff4996b03b49a94cb1852e1b4c80e4caf90ba17aa5c4c77b20792dfe0ce8fce94cf17742e685ea946f072c8ea49e9a0f609224ddc41305f126ce2f0819f049123f6083824a91b304847f048d58b163fe2461c45b258922ce232876c836f06dc22e83c091631b5408248ad8842105413882f8914f0c7c19180bb25f1228e21f92eb0705208603d90de8a0b141429247e38bb208ea3efc78f04951e26067822e8a0b439c03e852089ff172c2f6440b809e0bcc14543a389fe14142e243a18746102c1d046c38d1e1b0a153c2a720fd0e560268233072a44da3bfc061230d1ade83091b68ca7015424e462980e6057c0fc81d48bff088c11286288927190c89e4291a1420a42087c62b1139016e02d810f19650a3e1fb82bc821f043c147848d80e22dfa147c10f013227a42e18223044a02c43bf841f04be4e9c47d8d39061233ba087c9e91aa2088c10f8225051e002c86480fb1166139c28482d9021e097c01684850ca622c4159848d1145043e4f48225043e0a3c00580fb05b23544864850909ce22cc110810f21ce17fc181878906c61f7a087c28f001627a46a888b321921424112821f01f60b6427384250446107c18e848d021e236445588ad0059043e6a889e9051e002c45990c909ce1424112821f01f60b64246810f04461adc1b184850982367c6cd802d0df222d2246c49306c61232147c9e9051e35442e0807700ea027c04e807100e616043f18093219222cc28486b702b51f8e20f8425063a08844d98973133626f40cf8d2b061233b235bc225043e03ec16c90c909ce0d8c4534653a1923544112821f01f60b6427388b3021e20846b68d9f06c718e435b43198c72010c1b1428f863212fc147461781e21aca28ac19d1a490c6628a85c30c2e0a3c26289e9063236b432987e31b02148c458c5c316fe26ec29047e38ca60894110806f21e233fc5bf87e30265194e03a80711b0243c467f43199162194c18c48b3843e089445946538132194c00543199aa2087c112831911670bcc07d48b18632170c3298a371041229e6cc8d7921e233da410c21f044a03f427380fb05b2170c11185bd0b820884410802d114e18ac35b91d11d66195492486f910da22dc24690e723e64f0429048a78b8608846cc8d9b1aca195437c862d0cfa22dc436849323e6439c6bc831b0a412086110825f1e7e439c18187890c5a1adc3efcd990e5635e23c4c5c30b7a17048e88d610e5701bc3c446b7808623f2329c5c30cdd0d8e2a583632459185e329805b0c2e32dc65d8d512402372c66246178d6e354400580710c2d1ade6a885c3008a043c337c14b0a45194e6a885c3051e01d40058045196a043a28ac05b099232ca249cd9b028233da246ceb3028233c2147c05b1965085e02186391c31043e10f822501f61abc07e408980fa17fa02dc05b042e350202dc05b0cde0224242890f097212bc08785ff026a33a469e8485121e0894111802d04ba0a3c01b808d0f2621ac890851f09250a3e2468d78821f1214337890f021e018402e8cf2821f1214337890f0ca6089411184af005a0974453805b011212e4087828f19ee35e46b28035011a1e4c6d4886b0ec244c43308da6851f097404484b9090a19bc4878037011a1e543c9902f10d6123414784e724b2123c46c92a8851f19bc242890f011212e412e848d006e02343c9886b0cd2087c112810305b2242425588d905220a3c330838d0e8235d2246c21f044a358424688211211043e3298493021e366c45980372515124e10f82251ae2368c01a8909011a0b643ca8103205e496a087c21f044a1bcc08782d90206139c2469121248e1f7a246cd611af20e4e01a849324b1043e1b08d61121235e202dc2170cde354404485c30016024c087848d00b601f41c990b91981016e33782170016024c087848d00b63544044863b19b600c4046879310d63cfc03d8d7b22422e246d843938cde085c0058093021e123402d802101120214212841f121e020403e84b9063a05448df808d0f2a14541c98cd5199a33244dc8cd68727108c20f83c104420e4c6bc8d2b19e611ec27980b91162269c94989f487271cac1c98d2d0d6e33b228acd51056e) (ReplayFast.packedGroup 6 0x184435a5411838e0704016540f8dc601fc18e540d86424e8414d802ca817013402783868dc71b8c1915409a7e21414a03c5bb09c6369234bc0c10d2d32762cd8c9ca52f094c2938fed252d501636a8706a25b1764220912ca807136ca00c6d50a494ffe53a8595190d4b8e39992e2a7fb14fc2e251e38882062c8f1515f9ffa457a9fdc7cb27f31ed40f94dbf8882087c2ec921110a21af46df53f78c121c926dfcdbf1a614fd6390816b26fd4a3e9f9928f07014fce1c0864b07094fc636a84db0a094a26220818b070e013c11a4dc588ba4a226b0c3491ac136c66d88dc4a70317842c79380a7df0e0c3238dcca7db0afc162807520994fae26e8426a7ab011c0c74c2fa4b630bc9ea832f27d54f56617925b1b62306a617d25b0cce4f5492d8bcb0cce0ce461751df8312477a9f5c32b17d94fa603c81ce8ccf116433353e78cd641329f2d0e7002243d29f1c3e11bd1154e2e88552a7c313c4674455382ea166c2a953df88ae199a9eec43927b7116423753d98e6614ec2c681ab0ad14f5e1a48d06a0f341e404753d586660cac601447388b211ca9e9c28d05794f4622b9010a79f190c31e8702a79b116421c84738eea11ca333c775265d19963328666a007400c23453c98e6614ec4f4c5e113d14b4e96981f6a77717449dd4735a1ce004486547118e221cd29e3c1b504a54f062558580a77b174421793bb82ea08b2371c6e3228a0c7299cc1bb26714ee60ba937ea76f127493e805105ed4ed600c802b031d4ece22b8472a75f1dbc3b686db1ae54eb607080c4a74f1b64190538d895a149a6e4d3351b92188a9c0c53b13d14de637291890cea36ea9b2c34907814d5e3898388a68341fc03c8fe0a64310fc0c580f304694c6e05a9315008e08d2934d26904694c5602280b4a60f43cc12853038a061a34333c6670ee14c0684590e705f94be62558520a5df108417b52eb8e4a0e2296ac5430b891ba678b8f190dd23c52966c6670e82182c34652c5a1e60d2c21352bb8ff21eea95cc16b042148b683f922d1fc14ade21f827d03160e02959c07303a94ab6372901ca553011417b52a387e22ef292dd25b17794a6613f88a2a52b00540ea5293853a0c7a946c0752289496e92d9169191d45be03a916ea513071c990528588c23fd2695c6ad1a553fe62c78ff8a4f706741cf5279833241fa93bc0f9248549b622f873f2489499e07c85d92361498e8898580a4bf4d9481d829f00fe161292dc33b195610fc8e082cb12c6259c5de827105f21a7435686a700b6118c6585259888e0f54234525388ca40926b1ca8f18622da46b18c72a49f0d2c0af8380a49710841c452498e7e1dc2923c45d20fe0ecc922c6d50ee1490e13882fa8dc31b8483b522d835e43ca915c6af05f548a62e88ca285a70b4c6e4521f895636f66de8580a43710743b8520b89c21b6c34d51fd895613328f1c2770701477e13b8386a3b3118c370831f0cea35da8ebc7312311475619a8c04a3a306241c051cf885e1e228e0c32f186146fe36a8504a35701c403c820c8407080c83f51a18956149a8cec4b10b09425e36b9096a32b1b64098914ca30f098c6e35183853a40726e5c6e51b9545fe2e38ff0a2fb0b3c213516b836a47028afd0f31fc1370607c8dc0a28f013c07f514384a643ce09690f2a2831144125513d825e465289bc22306963fd26bec5a3042532366be8c8c824b04ac092513184fa06241c34f4d88820d2c0c183851e9a1c92896c18b271944ae36b8dcaa22f04242288d66a1ef4d6c98a50ef84fa432a876d0e700224392870cfc90a4e049c16b50dfa66a41b431150b98e4a0e0a17fc43f0d5a09fc17f4cfb99f60e04138827f0e4a184c39c83c3078a42d603f82a2a16708942e185210a4a12bc09950a78e4a0e12850c183031600b284bc21f09b617646db8520a12b1a2c69750939fbe0912846c421063d41ee22583e1113626ca6b8c68b1ae141b63428706a0d71a146b95063a74641fa819c1830a854096446807b1fc13ef622f87709f030cbc19d8c2e9eb3068c0f94f478842105c21283749e8b108420b8382824b04940164f3f830200b273fc4872775375683f8fff03a9374e6dd8421082e37326e8c34d0e3d37361c1838500a60a1a6e5c4630262410a6e4c4e10d35371e1a5802c9b8b2fb41958c1a9b83176411e4d738e7a35ca6dfc183005936f62df85209b770c7c6d3832289bb137426f82d69b7319cc3a04db7a0ee171433987190af61d0247fc5bd0b8623fc2894db588c61cf439c83749b67014426a4da58472369411d4375a01a0dd42134db1865e0cd45e54dad809e48ca6d5c04f21e90e8614683a09b5301ec8364da780f645126d2c04d01fd368e36a845f266e1dc26cfc3ff1b3b09c41604d9980f60b026cbd08b21ce40026cac4632085364e1a68426907320e44424d91835609126c7c60b0c0e1d02699cd3307113636213900d059e188a452c4871149362e03f888c9b1309fc17d4d879136420a6c2c0b5099d360e43e86c09b03014424e4d7f804607526bec333183535ee06082d69af30dac2134d7788ca1dc26bac6e10c4535ce39c86229ae30a5405982c29adf0b3c9294d6d876641fa6b4c6d711b5359e2f0824a9acb110c07c82fc9ac704240ce82449ac311742134d5583561784124450d8b7e14326a7c279058935061658fd69a7b))))) (q (q (q (ReplayFast.packedGroup 6 0x50ac3a0528984a650442718524a4b711040c590a7a7e6429a6bfc5dd0ac9248600d8d7e915f4a24220821f08ca403436a8d7728e61dd481a903f20fe4d044288127115e24847a983490e720ecc0c593f324b6525a490c4411b4a52f4486c57d21a922be490890d065622ba944c6d51aee51cc2328441043e1dd47f3903f273248449a98fd3206a363c8728d7b1b261c9494483f51749530e4f18329136153060dc922d297f187c30a8740a97b11040ea9295030608d2a5dcc1113e60cac5f0525b8c36182492d8f52861f114410d830ea97302b40aa54b788ba2362a39c121206916be22c9473296e16bc81e8b77065a2e02a5bc5af177552d617e80532609515e1fe8476a5b301fc2c0527b87da11da50ec45308e916be22c90390b5e315a3d9c1f30f621ecc3fc87bd073e10149dd45af943a0e6c96e84590eda40f4a2b85ae92c71c8c4b145af8e622da45838c73151e30c4226927b0b5e1ffc2d487cd210516be2d7927a9eb316540cf93fb1365287681e8229143a277c22c9473065a273a1cdc45711b10c3e7ee87f9100a0914187839a845308a481e92d91eb151a621e94688ffb113c3fe534d88b24d32a59c7291e76526ea4d8c568f3300dc3cc5071a0e20edaa58c08f0fa6386246bc3eb07e20d5200fc01f11ae188aa57ce0d084d52b6a4e93e8a95718ec15f54a981e6529e0c28234a92b0fec7734e2d87660fea706c3b9292937666ec8e2d03d63832a52c1ff20fd528ea1e92b2a943012405a549f8b464f02a4ec023003a04ca46bc8d7004e04caa4cc51f099552560b29482a90b0fd413b80a70579520e38d8354a62f113c98b42318866174411842378bb2061411b469783621a5a9a6c3f1269937062218dc0a8eb01fc825545588ae41fa57dc17315f508de07a8236a78f43cc9e3802c903f19cc40f541782ee4dfa3fec7cb0ffa49ea9f6c43d242535963578d64a4f70d1c1e8927aa633181c32393eca453041c2934cd387a20da2428c21f201a176442884db1ffe457a114cbbd19a6118c1149417185e4c6440894590ef61b5c80e828d191e30bc91491890e62315c1ce8c7290231b94a47439d868e111ca238811073950fe1399494a63340f46695229885610bc56f51c182ce17127accf811919358e0be8e668937126c2884cd3a38208a46474963886650fca24401f804a007c09947f58e6616343ad47f38ec235bc6b9436588b251ca114d41706ca1fd45de8b07185e315c3fd8459087610cc1148c7319322da41a383d30f12113c3dd87f923121b943989319203908a6669901b04520f4c6394229845205f4651422992ce258c16582290126402c21386a90c461c6c8c4422998e60d1c21980c704521efc3f9949c8ff71164a3a47f5a82e372c1b247ef87a20e7a1b2c365177916be3fd87bd19ed0d96a0b843b29320d94567917506662c121b2c43b06ca30bc62b948318622da422887bb1fba358c1fb8473066632aa1b2cc2f18ae10ec809843328aa52146188a8f18e605cc226834706ca0b1c2d7949c8f1b16547ac45af886608643f787f5100a1e342d78cf686cb31cc1a38a8f28aa0bdc132922906c940868108cf686cb10cc0b9836519ed5216a2a8433018e52143df87f3151e31cc0b98347293b0da4a4dc7231945526622c9475282d525e3118d730dbe1dc2a4ac0f705ed1c7638e853f06a9524e1e79446a8b3524ca2c8c40a9270f741e98c5ea9230d441e1548f852a116c80e548d8a821c7aa45ce15028e3b62a44c353084d521e011801501f935d601180fc8dbb09742ff802d084e0d4c36e8d74a90b10cc1148173151d4cce2299332a907512465154818956134a57dc17715f551fe1ed900319ed51f612e825f057d50fe0be943ea8f709cc07b82faa8f306440ba8e56a8ef011407e501388ae404aa3ac43b266551ce21d8474a8e31cfc8c4546f833e07ca7bec6631ef951b6345870ca493117c924546b88a651a61f58470a8cf05f4a32c72306d14db62c6936ca8b30f5c61b5417980a51643339416862b0a54461832108420c52a31d46311854dce3ba903ca11b091c0cc9373198a1d84846546388423312a30c77508ed517e36c9384a8bb505c60253f9a7f21efaa2dc3dd08d11a5e1a78cc4862f0c5c34b5459980a0ce4655545787d611daa2ac3df07a629a2a29c29b06395146027944f8c820a22a26c64105f5512e3358da6a89310cc2e8817d0459511e2238468a55b0b2c9564d55889e3552956d379255951163de822ca443015c91043658f7e1fcc1b25317835617841cf93170491510e31e8726a8831154238543fa0420da2a1ec015003a02d2a1dc04f247950e6012801701f950de027804d0701411e2309046a52b50b494a80fea86b1a2c16246938d2614a2a19c011031d50c61c28053070550be02382bca85b006c00880fea3a309dc8e8542b8cfe12b426754298882509a92dc725251130be92d8c05185e505e19a8c8ea547505c0248380985f4a8c6175427830e4a3c9a94c2f985e3f662318fd8a84b184c34654238262508626d86e50a49507e320863d070d50762559262a74f04c49d3536183064d82a0dc16b04794d669ac83208c23186430887409003200444b46758cea1d0218ac76106295066130825f063d503689e940ca82f0e049f982869aeb0b4c3114315862a0f0a36ec6dd1ae95056a0590f4a827) (q (ReplayFast.packedGroup 6 0x23c499086d5114a50342319137283244f2a06c58911e24c84a06807100fa134c26686850939503645788f11b321624990844121164c048738d9705ee1c0405a94ba945716742cb8a2aa5d723c46cc8c79020e29445244d99a642110436a80ed023a045c452823503064284863825d05ed292663c88f1050222bc10f87751b324d4c5248ff588c64ab47fa8d2b04e24baa524c10721ce01c403d8a492259366647893210daa366423191372832229489e4d9991e222bc3ba86d50bc6268c1388d991e32365c03e807b27073bec9008ec89b334454061868b00e236629bec59716c14bae1b883f526f944b64d18b0d961a1c3a6d2c32f0a5a3092524c27114912c365288451089e30424d1c99b16260cbc58648f1850222bc22087750daa369420d844508c6268c47887e381de1f8a85cc6210c1e42e2522c25d0c42183c97548f198f2041c22088f1030e4d4c7f791110b76148481d8a45284e44b41e68589299206649c1859125f22e7a9c1cf4d048a3f744068469085a2dea896c70f1fdb3fb45894a4587ea085425e82c291e3229408b811d020e11044788a4b148a444489690a104ba1884307861d0e4a1aec1c187070d160ffa896d4d11a6129164528441046a08ec0ab90a10b76183c30e852109824e0a478cc79114a178c38788f1214234c42dd85212076445478c8ec9299e0c2c59749a39b4a118c457949d1346484489685d927e2227a4d1cda50ec6118c2228107050222bc22087750daa178c63c940721da4d4c11d94ad0b72148488a8583281a292c2ce94cb145e29144d154d18b76148481d83758b124be4a66859d06ea28baa67cb2d06522cdaa66c68b058252ee93e84d4a81b1c3c4cf94bb281a2cba4cfc99f163a0cbc4ce499f86520cd44cf54cb901a3f74a6385df0495531e2c88b669b4b0a04220821f0daa40343b894c71b4953260c3935322220832a63c123023a045c45294c3214234c42dd9400a98b177c22587dea813165c4d44da58daa0a04220821f201a1dc4a049097025e04a46d25147866a2c2a6d2c4411b4a16eca0088a5069a1c4c8508389228e08d2a04c6d50ee20a04457844129861b54a0094090b7608eaa61c441043e18646bd8d929497167452554c19136092aa5fc4510e1d493e2ef924ea81b113438789a506562c8aa00d2f91b7214829c5c597139931e62e585c91929268e2168469288e0cd422589a294074e2c2ef9401089e092c7ee885d0bda1644501852d18f150062c88c5ca71716445a8525ba4b649a652892691615496e5c98b9f24b62c4a934ca51066a266a92dc5e1249f113c9c54281a49e49a436a8e7f08be0a04220821f201a496c0c1802d0daa34e292dd2690daa39fc22f87710e7a1ce4220821f201a0d24213890d07ce0ec4190925b22fa4cd46b9827f258b0e2494bc63d0e0d49a62719400a4b70b5c304924aa49f087c220845f0692109c06086d50ee20a0439e8739201a22bc927818324d2496c7fb917d252e03b40ab5297803e1ab483652899dda3c5c75a8f0709e20d8a934c6d500e22294016524f843e110422f8349084e030436a87710e724034486924f07663fdc93482351a6216ec28252698daa03b408e88a5047a00b42dc8168a4b70a0436a845f0ee21ce4220821f201a0d24213924f0306496c452940ca4b71b5422f87710e72087c2208349084e4034140924f0306030416b861b005a01f47e4524f8692110448683b307ce492c30686091af650340b485b91a61492e14392ea8503062c1409401248f16ec698428180321b5422f87710e7a1ce4220821f201a0a0499a827d01e60bea140c441031644b414091110469292e2cb8a70945f16445254375865228ba140c4410daa117c3b8834903161ce400c873d043e22bc923837505020e248cd863d2375491e00880130266039c0ab4fed94a23d365868329161529462ef844b271522be4579034921b0e1438990a6915f22bc486924714a2119436a8d770882087c8068f4d1fda22948794fed8882087c1a5818324d2493a7a6cf4d114a4b127a6cd8f1e9a52fc8794a5188ca1b546bb8441043e403452884651b96409436a8d7708821dd41ff82711fda1a2c94b919b0e0d3fb61388441043e119480686d51aee1dd492d82c10cca1c0492588a5115a1c6487981830e263fb40b4525b8882087c232900d0daa35dc15d88a50e0e43cc8cd834b2981491e48688af0882087c232900d0daa35dc1a487392512109c0969247214e060c45290c69503165c540490da64222be81f88af0882087c232900d0daa35dc4868349084e496c9448d6d29854a2636a8e7f2511530e0938d7b0c36182487994111e9953060c18388a4b70d2436a8d770e7251cc92d83e726c35314a6150e18b3a1d72486c6d51aee1194486912d09b6453497c936094a3530483f4a4587c229141eb897a948b0f5c522832b14a124362328fe108ca1b546bb890d21c24d86220821f201a18446bd8d93084e1d041a5861521e54b16879834b26c1492e220821f08ca403436a88a521e6060c92550e18882087c232900d0daa12ac87088a525892436232890d20fd492e36a86870e02188c39284e124961a6aa62c32f297b0cd45e7542b865e0cd4520490d8316005409681270daa35dca3984411b4a08d48888051285624340ea542b88ca1b546bb8441043e4e647e98d7b1b26) (ReplayFast.packedGroup 6 0x38447098009021d23c60838d7b10420d844788a2f8586280e25f888a91e3178c1fa83730b4e4b143558a11161a4a3c59747f38842105c1c4412d8eea0a040db86d501120bfc09687010d4a1fcc83b91aa8fe71a7402d84db0a4212b497c8107114a1d8c8cd91470c420d3439c8dd50b8e46ac6dd8dd3082e0ffc93383891a7a162492d412d8daa136c29084ad25f204b49f290f508c646241698dbb009e01343a08421082e4d5a0dbc6d50112136c29084651aee06dc2be907e836f1b5404484db0a4235dc3398465044222943ba82ff036e10fc8e586af201a1a2c09687f301ee1d041b090f3069a1c4c17488a3071206041ff41b78daa022426d85211aee19cc17f813108ca088445282810eea178c0db90250c221d0431087190e2637548de87010746142c8d588f10b4e12fc10182c291e31354059888b056a4b143558a111e2a387478c92731d691aae0a38e1d1792292a20fc5910b2e31fa0dbc2ff1aee19cc23287391ada06da17fc6ab20d906de1a48725282a04b435293a9226200a400b825f036e063a096c70709721442044c089087e04b436a88a50502107c2908fc90b86138c17f876311e2403439d8737266a41b48a342ff887e41dc3b887350266107417f8071276e0bf438084ce91e31b5420f85210b863f24044843f025a28bc45287631b1e40344788cb1255923c66c786d50a42138c63c81070eea04cc0088071093a133c266868b1b49107e044843f0eea0a0409685e3145e176c63c81070daa1b9c03e84ab211642cc20f846311e2365c81d93010e02280c6d2c5892259280e63c92471422280c63c937d1b4a5312923cf191d920c2c43f50b3895610fc36a836100b642cc34e8d69255902263ba8281025a178c2ed80890daa41dc9278521018616fc03c8587248e182c3039296a48f1b5483b8fc9248d493e36a84ab095a4a5c3058619248f1aec8ded1bd0e0d02263b1828102021dd409685e3145e176c63c81070daa229404484ab0e761cdc7e491470d0a1c1c92386470b124b149278c79251d493e97589a5249e27ca975c52d18f94b167868f091c3649cc759528f94a22cb4934c335135d451e3119419003d022663c81070c22363c35d87070d1619fc6d387410c420d3438c8713011246ac6e98dbb07fe105c9338389228e16249348ba4a4cf06040c4913ca28f49f466c84cc8113022493050df8696437a898c6230e4a09741c3457b8af6498286fc18102d104b636a8d7708ca088451788a50502178c8a3843f201a04b4255873b0e6e3f2486f412d88ca088421f900d0daa35dc2ed88a50eea18446c7812d1baa499c101922d206244c2933c465044210fc80686d5114a48b413e80a909a61334380805105f5375628d881e825b363c09685db0b4e41fc6ea81d50a3600541a5815f093a243426584cd05760ffa8a3c1310daa35dc2328775228e12ac7e4907f0af2499a8a3ca2f02621b546bb86111b1e1aec3838775237928be2f182810bb61b54452926d08be1dc439c873d251e28bc94b82cb1a5650646e4506b80f201ec9b24a2f8eea0a0494786d508be1dc439e873924da178c2ed8107114a4a5c097812905a61c048cd81010bc631e451785890b4e0fa46b8906b141229444cd506ba0d631f42968e1b019e2aba835ca51228d28bea0c830306921b9c43f8a11145e0fa46b893ef082e0c7c1df8213041e02a479f4a2f8b3a292c19a8a2e90ff38747838f191e2a1804939887f1d6a40bc93e91551dd90b4e36a845f28321dc4452870705a641aa94bc6d5293a42cc2a185c524c21384061801f00e21a143838645099d4a3e36a845f0ee21cf439c8349114a0a04110928f0202432ca1c843f22fa013413e9335258a35ca947c2210daa117c3b8873d0e720d24452928f087e45f480693351ae65134383528f8262088436a845f0ee21ce493685e30502176c3ba907f1fce07042a185c524c213842f185a724cf46f4923c7070996191435d51bd8d1646aa4edc9db0652272a73fc0cf158136e62e58b5a97930cd41978591179136de2e58c7c91e3146c6db8504915f3b6c78a874b1e390d863b88d931b710a0645786d51cfe0d8429385250b76138c3ba828111e2491c22080ed047a400413091bca48f1b543ba8281115e0d8447885270a4a138c2708e7f229a491c8de860f11b71aec46d52478daa22bc92385249fdf110410f8dc7a01a371c21348f18a4a16ec7f883ff0a4a138c2dd85271cfe110447891bd047a03b47f751bda14201dc0aa4fef888208f494780e708360d2c1a68771005a19cc25a874086c31b54457844106c246f47f74d9987ea3662767c30d06123b3a8d5d361174942e62558a109feb165c50b4d99970a0cbc4e04b2f96462cbc19589a4949352f44f14371a86e502c1b88643252d0d8636a88af14920d82309c6130c0e1c92524ce7f0a4a149c2dd84e31a6212bc850859d119923c612e826321710d8636a88af05021b9c47882d91b2a178c293911520763c647838e431d920504033836091e31b54457914d0882501c29248af91e222bc49dc6af24cd22be7fa88f11b3231e40838281115e11043ba86d51276292c5018fef127b12ac86a493b9fea23c46cc932118f2041c140877514921c3c2278b0d088a24ec49e913722793fd64788d99050222bc10f92eb0b1250340c3935323563fd4873540da5d6))) (q (ReplayFast.packedGroup 6 0x1804057815701e2141c17f83750b12207a1bac215042606040ec42ff8a0e1b54004828505fe1b9c3ba8281026a139c26d8521229a04842558cf10c0202bc0ab80f101d60a1c08b811d020e4cf445283cd06ea1a74380850b0a12016c33484d524c21dc4103841b08262914925854100590dd638384bd09721f6420f87631e9a177c225837508d1141e36a8009050a0bfc3738775026a139c26d8521229a12ac6788601015e055c07880eb050e045c08e933d114a0d2422f877120620fa42a19365036237340168387083207f4930850b0a0e1f6420f88fb065223da300c5e3222a06947838f191d9214cc18588390c010d862e685c915fd0a16004828506c2228e05881548ec710bc28dc59116050d860048361015e0a140aa43618bc61b5400482850a4e445425582810eea055426083610ee2117c1ff88af0b3a47ea1b0c6d50a4e229429285c309c612ac0aa84c10e0e02943b18153020610fc28d82ed06c11b060268f3e8cc3097c15e428580120a1408b812305021b542f180b10d161c1c360866107ea0b1469782770206055a330d11502ae1984267483b8f7a3332360c68b299a1354269903b24fa0f9c162467fa1ee0ddc7de4673887e4bb2334d2610ce615ec8f8451b88be40346d1428580121b541428707024604840838c79026a1dd4373851b015e052c052866923fe1b9c2f184cb0b12169c93690f707fe2c3443f8ed91d86385476b883b1da919a63d484ab097e0694923451b8bc60a0400482850daa1c1c34e805b0bb631e40ab8661099e135428d92608cc319146c0451b8956002409187a90a36048408386d50bc6162488a85430ee211143878b1a86eb20347ee824b298d0a163808009022e04740918121020e31e436a88a505021dd437385e30cfe1a1415183750a423f242df85c30cc21b0426481570cd210fc17c841d04c21dc431187372062169c14288a28cd316242f18103103e005c936845f292e19a42d346c18a4216fc7e48121020e229446d88f1015e052c05284c71456292c17d86c10bbe112c1698623049600a47ee818f101a44c41e6846891e3055c6c084cc91b74e0c78c46618246047415181170242041c09a825d24fa188c1a686c10b1213240ab804f246600b421f82e929120e8c3b18b0d291a0dec43f8ec31bd23b5c76a8ee50cc200dc862487f96260f5c58846c1826a133436080af029606947838eed1d923bec70e883b80de3aaa40fcb0d1fd91b0639b91068cd3117c1f4873929210dd60048123023a19fc15186850e02045c09085e30502176c36a88a50eea146c25c84ab097a13040ab86c10fb2107c1ba843f05f2107421282610cd10dd60818375002a013410a820d07d207623ecd2891e2e0b8c75a46c18d0a19fc36a825d0bfe013c0169261246615041748dc88a871b543b187192802150c1f481b126c919a6167881f0ee10dc619489d285a710bc2168aca857f34043604137827604dc70d4285882e108410383e920be0e220d2c59d0cd104de09b8dea827704ec09f8dd682b71f1c12440098daa002429284e10502453429386e705a6056c18191891b2a4e14080908921721a2c38386bb1b1e15d443f415b85a60a1414086d50012453429284e30a4e22941b8870702b60694a1c94771b4640ec16041a58daa1c1c21f8527229a229437385e321120bdc85c82611b4640ec15f415b8daa1c1c29284e10a4e453437385e302021aec844864521720afc29384ab034a0b1425f815b1e3238749398f14857f0afc92383f522290dc634582d38daa1dd41408009229a149c81a828505a646ac21f87a90a4a138c2708c79114a4e343ec87071382422407e943905da51dc1b880511b4642cc26a83ff088a16244d1870f1d9e36645be47d9887e1c0434290cf05f60be400b804d0842107431183890e261dc2169c6d508c64624190935906460ec47a2919b05a50a1636a8009229a1494270828504e209e446d428584ba1b54004852509c22294142918926b235cc32382d2850b1b54004914d24fa1dd414085e3206a14942718c790a4e1b9c3d491ab04fa03f484490b9050a491c88a86d50eea0a048a6852723561494271827d01fa4224142870705d609744528da30b7e12bc859802d083611140c081690332268c36ec5df27120922142c701097a390c78b8e1d050a3bb2355c0d1019a2a7a352cd730ee119a62c88a8086e70dcc6bc43a3869248120dbca3307ae28d2096c189030243ca087c6490e49022621f805100aa34ca004c6d5114a022426d852100fa06dc004843f23961abc845866926020bf417c84631a5604a407b86dc803f267c5974009825a1dd40db86d50112136c290807d020e1b9c97c84ad05fe1a2c383869d0d4a016c08790770ee24fc4a4e8133003e106c22f81d90026002483484bb096e423c5178a111e3a401c78d4009a076139c28780090b72171c15f82c30e3e02cc25f87d90e5e3dcc3558a11161a25c2087c69d00b6136c29084ad25f2178c27388a50ec6466c8a386210e321ce46ea83a30b8e142c4788303021e069450184d50b4e076c517883b0a663c2476c87511e1d20ee419883b10fa1e6c30080911be128be5178e1b028637aa517c1470292375a0d2c3f5055e169c26a410f945e00261ab85e307ea169c26a82b5258a00240a38a111e2a3bb478c81a51d9100267118e171c3e) (q (ReplayFast.packedGroup 6 0x4b4e9dd817525a5218e4188862a6eb118c9ba5081a10211a2a74c05b1ff9539e004932e907720ec42f54c991663f9ca6454e58b4e3c7aa71c41708e553860bb92128f8f1f1c2f454df843e17647fe54dd8346491a9e6c3e52799536e3e3912c919316742c888c8a9b317443918ffa8ebf19e43af54d78e46399aa6ad44926161542a69c02b0032110c07694d1832608d2a66c16b23cd532e2ec80ef04793aee1f28ebaa91b10e4a4654c98c2a187c3a094bd88ca4e629b3c5d926cd52ee1a383d30e664c5a8bac43d22e952c60578214a92322b467a548d86920f941c2548986920f9422983c0a8b73334a19d02b0bdd25264a48175118923464ae817511a1500646088e3033e234a91dc2af228923964729433280217e2472d45b2866186c3068485004200642438483004e17d426685230bae175435980fd291a04cca44860d00320bec91d82b905112286472852f1141523600c85f50baa009ca2d85d701fa186c30686b30bf2121424184cd2866185481f868d0eee0ae417d892f128a0ca448d548992da22fc19c891aa8b750cc30a860d090a120c34680b10999509e2438489284d4fbe10f93eea87735447fe5433890a120c265542784421712a0cc55d1d11398622a8e60862b117c18a5415887645d249cc95d0e4624e2902c485091215fa0adc5df089e056a848c19f1ca125864ae85d512ce481430f860d0e4a25b44b0941510be1ef4848496192da176447585d50b1225842d38a6710be1ef4a248939090a121c29086e5125e0cc48878944a123176447584e70b8e12140158019090615542d1818f11a205d49dd8e5b1cb2399c11584350c6a00f472e848f0a62206440e90990f42424425154158b12171c2f585ef0bbe23d49029473281b25b429888bea81711847f05407829642b2a00c6ff11494fc62ea939ea7df175c7fe532b869210fc99553d99a8e4edc7895205890a121c90247c1819e1f029dbc5f31ff94e26242848727114e963df88410a9d4e26090852288eb10e423a44f589ea3bc2902c6d50a4136ce0228db28c6718cc90251b38c5600dc24790a527110eae1d591b28d2b1a4434a8322956705dc0b98ab2a71b2e2c556817514614e2602e813f01194e0e02f9382920b018c01a8904a70b18b433e5383806a078c04752b383fe4aca9b2c43d25cd15769b28e850aba3c0a9b2c55b0ab23a42932c63324c94d863168d12a6af010c248490f80ae243c94152ed81e249f28c5c65702921be48c54cc780e6331a3bfc30b0efd4bae0349198a5ab14ec91f937ea58b018c01981e9011d1b2602986c8a55b052429946a190ee1a8294cd16d011d4a5e1bf840aa51f20ac8cc518b8cfa462c8e55289a2c242fa939c15f03fa0752933c031028a0232932c2e31c31019e03383090521496e510869f141d493e21e8234a49713c431884a50002123a148c6570521491e0ba93f927751a9622d86a4a46f0f5ca235213833a420c1e893faa40b0b8ca5851fb86f650ea8f8c7d30d8d463e018918ea3bf00d404651cb80c2023285fc663217d46f615c8cb8a29b010c1374d2f887234bc238514980ea0a8a8a3c01d2865450634f8b7aa26340ac2f4512d8b3a17ba88ed1a30bd1418e22b9062a1ef067422786dca1df10ec71e50dd88c240d483f81af024942e623490810bdd42ce215945aa13f17742c885eaa11f01ec443505f8bc24f626b8c3ef1ae116d603485b490f300d443c46bd843e1af26eac42f1ba936462278d908d2f0fbc34b502587ea477a802c43b2425368631e8da09fdb10cc9d2435386a652327dec42500b61a7420c82fc9ee700d47594241843609027a9c04324c9229ea0c88a69e9b01e48a44f3f80f23d4a761c47b2009390e88a84ce9b9310bc6e44e238446522270fc12102a9384e31e92989bbf040c6ebc023031d375621a8bf09ba7006c00881029b9b33345f04dc9a00608ba33fc1810cfd369608494be9b33112c4d94d9780fe43aa3c3c44b0f0d363608491409b031bfc2934d798036004407d415b82b617b26b6cc2b0b1630b26b0c5df0f761ef47ee885f049605042f6469b936e0f844b946698cd2377c0a48e4085ab0b5434d4d3d8c460b3c6e44d33886a08b2697c41b08260e0a07fc023002a03fa27bc4f71c3534060b1818e950309745404ccb887e0be487782fc996349f42674bc984423582597c43519952c36850823894070c2c5014a9f885e08ba540c26105f129c62e585c91841291634e805a8cff14fc33f4a3394662b041978aba94670cd41958acc9423190c88e86ba93b7276c4ff4a038cba427a4cfc5c9190925c64b88a710b2631fa4b8c5990b1629ca044c057011123ee2e685c913290d2e1a588fa82db13c4318816c91f70d3496a48f78882461c1c2838304ba4282478d0dd0afd236e0cc86dc915f067436e483988a21b72330c25d0cc1207e0678a948fb32c8c6668a9c81d703ac01647638692117c1e0467f869648da123c5df2712091a334c13d028237aa300c5cd0b962bda2a1c07b0cfd141e2e58a0e86eb004c008813285ff19143834285887e3632140c83f0a99002600486d5050a453408b811d09b6148499e88a50bc60a04058868b02ae1c1c075850909aa44541fa82c328fa40ec360802d0362082a140c6d5050a453400484db0a4212ac678828106c204740908107267a139c09a87750dce) (ReplayFast.packedGroup 6 0x53f63728322a9f7067c2c986dca9f3048412954f788c2047c12844ff8a5a13faa7ac1071b2953ce31e9030a9df165c99b50d98dca4362a74c4551fb5537e2c985eaa9ab044c00c5453887a175c96094530471534e2ee9336a9931cec39b8622a92f164c5335453a8aa4ea490b4d8d8bbe3632a1dc45710a1509e9bf87cb136550462c5853b0bd2468c2a85401865e27ea48dc2cb1235410e165904312370c74805891b05ed4d5616580e102524d529ffc77708b21db26cac6e51b294fee7ee8fcea7e33f8400c907ea7df112c9ecd3fb0491400e21783e120064eea9e3c5d102fa53529c0c19f27011f2e42087caa76f1b7c36d862285e30bac1788426909700d40a4884aa76b02a404e802ca75f00dc0308604a75302ec0268018a7473f84209823a93770b2c4dd901ca6af18e42a4935690f7017443d539f83ba41529c6d19321624ad29c4cf111c8e04fc6fa53378b9217aa99ac49701ea143a994c5d50bed4c1e0d881bb01d54a6e27086db0a493f8e1d18740803300647f146a580321a9286ec01921b9418e00c9062961b006458648f7803223da142c019050934f600c8d3ca30f00648c3412d803204b26e3c0191b8d3fbe00c8fee8d83006436050a180324282948c0192821499e00c93c6a2d700648b5522d8032525a8a1c019228536fe00c8dbe8d9b0064366522980324c1a90cc0192459481600c93aea27b006489e50f3803243ca092c01902493d1e00c8f469ae700646b9520380324cda6dac0191b69368e00c8da2914f00644534cc38032330a65bc019196d442e00c93348d9f0064367510980324e8a863c0192751429600c93289a4700646914f4d80323d3279fc0191e7d1f7600c90c68c470064311402d803200b2149c65700c200d43ee8293214a0f6404750a58c5a48643ca47dd80c218b401a87dd0fc241841e4826d07be023a848c13f218941ae02992268487090c9484e5383fa394a832c377078a0a7a82ac03500be023a7ffc15f03f2011c35b4ffd828204427becc4717be1a7c62c4f4b83de3df275dc63b0d65396631d8e589d0719ac159928c9cb31c0435a4dcf99de42949334d8580c2477a6b0d27f20ca4a6a660c1631ffe104c11c4ab38442175c8e3912520fd28d6129857d0a4d28c6225842f0b9a3584117496d87b63f7a4b3c1750455258600c82fd05f202ec82a495d8bfe0be24abc01908b60b2c1a48ff7226e08947de9437005a41aca2949538842105c1c040eb8032037c075494d8032039c884494b9d0237a40ee8e569293252451a83dd146125261ef83e1170d2516559938c927325c49ff491b8032191c66145ff803217fc00540039b9e000c86248f5802a442a476c5631df523ae217923691c7047c9cd48e18a6217ba46fd20310bd234e21583db08d1234621589109197117c3b7461f88a6187a464c3e51ef123162ce83629183115480e48bf81da0bda45bc19d02b52296914870e91431ef442f912c8e4b10d49dd461f87ca494230dc123064118562ce85ea8c1b10f471e45ad8b221c3a244c0631211006645286d50031121e29d81750b5a1eaa242c3ed2389120e21c8eba86c750cc7f6428985160b12015c2e306c500860638152803300644b382890042254c295896c804f13cc2788e20804323244b08ffd148a4e7a00cc289119212140158021090e120c9f780190912009c46f88d30436148c2d2859f020e2304470940103a2238c67e85cf1a4e3a0c2f0853b1e961f22244c48927e1009e00c8289119216942cf93ef276a120c244802711a239642788e62804f00ac01081d111da25244629091129500669f78289119200640138221284e119446c93b70baa03f430694c9276a185445f852f12a518564a68957119622dc06781751c15183645088de8913186c306869d0d661754a7443a78e662352144c3a7051225144b6833712350e9e7898289074e1ddc30a896711921624244895d0bde217c3de88bf1236330447546158c36183435a85db0c3e50ea244c39b0eee259c1d383610512186c30686b50ec223242c484850906122430a85a70bde23d42c3885f033214443de86dd018e100c11788ea8c2b183422c8615090a120c05784cf0d1a3f6c392461f92da246c34f8952874f537c22c88e5090a4fbc22c861f1272087c46485a71ffa10f41cd802b0042122481c87610b0e073c96483a70dca534a49cc6150c1a121424180af099e1a34497c3f711c9187e013861b0512087c22c843d0c3e109c37282d68c3f10f422c802b0c3e24bc6c288d711c924be015861f1c7a40441aa47258c1a187c39289391e1d0a26a77938927b253c4497846329de1854306848509060a24267868d08760b2c015861f238a351c46b8426851310ec165860d003202c4902814b091a0bdc8e283730511481621d8d47240924be9ec88c912ce16242f78487090a148c42e8fdd020e23d42ef824b08a224baa78c77b1e2553be45f86e5125e0ccc4b64d858c2a183424280210032120c6c254ed88764ba29ecd3d9119113de77584f71e1553ae0578154a81b05ac063822a9b0b1a346c252059cc20a948e248e5887a11ba464c8c911ca259c30a860d090a120c26684cb0d1a02c4a0648c99e0e23944b3848509063c4c3b092051192133430a860d090a120c26580b30d193f7e6cc8fdf1221534e30d80270b7a176c21394d305ad)))) (q (q (ReplayFast.packedGroup 6 0x35644038ed11cd207ac0198061225d0c6e788912110323b442c48e69255600fc26384b91bea3c0c0a481eb00c64abc6e186330f2a3cd479790611eaa0c6c37d82b11f9a3b944bb8981065a33ca955c03f09863c7426384b91bea055c78181eb00c618cc94ac2e71e5d44862618f1c9b0b1d4479c4ba789763c0a40ccba71bea20647818d8509763bd26c2cf112242391c40c8f03247a44847238ba71bea2064781865d0de6240c71292091b094a1628f8f02a47b147c79a5121974e37d440c8f031e2247dc6c2c4c11e4d2e9e8908f27174e3bd431c80611e2205246c293af12123cd427384f105b245c47975121974e3bd431c803521612e9e03088191e0648f47938657174e44848c98f352497147c7234ba790d62e9a91ec819245b12e47814819a45a20646fa522d9e2200d48fac149227d42c68c58f10903320647884ba7806a18b43c987d110da023470c83390cf9206640c8ba71e4d3d4e8fa8d12903343c4723922d1c4a01148f9814b0fa220647a990b0a45b240c858c4c71de9220e37c88829b0b05246c28d83a162196243ac6f10ca2097c0a48dc310ea19f4781805f10e63a441e493a9012239a40ed81eb1ea215dc78e46ef8ea23b92350c4f10d1e1bbc328862b1b06492c35088249b071a3c6c18818a4571d5477247999b9e1e6471293a91cd1181626184c91dea37d42788631006e018c0a48604a40b0dec91e4007806e056400386b70f2a023a0eac015002207521d2c3af074a05a28e8c223214a3ef28c7c85f292d457e7f6902b292d45369108510a1ff0f7472c50439f3e410a840c3dd04c14036217880d101e3f743de8fcf03c208b21cec42b07393d1e2ec9334920f113c483496d885625b24b3c5d112cd3bce0be94d89c2708849424e1180c2463a663c047198d35be231950c9193114c4644d658c72453269ec41d1e8d2c363548d6e950308848af439d879e0e724acc9212529253e2319378924f110458644238d9a34f21a5c4230695247e22f922c922f18ec98c490187b24b8a3c6c3d90f19239e01d92aa919b18ec70948bb88a651a245ac3f523a122ae22f92048c3b53243b6461786a21c7a307c5c917650b9683f94d52069098e1658d6484c342042f5418d81e248aa07cc41311b1005e48b801708762a0434e805b04c2098c22c8426802f245c130825d01f22a047eb8443002d03e607c891712820634209844505ca098412e82f7018e1abc30e826104ba22fc4a788e71cb20f34480951b0c1d063630e826104ba22fc0c686168c3b24ac19788ba85cb0b9430e8927123e22aa30ec32f066222d2172c25d04c20b9230bc69d00b6403207cc0f9122e25644a0460f87c2233207cc9170052097413080f905cb22fc30b818d887e005a07cc0f91c22097c12e818d0d5e0b920c6c25d04c250e417b8413031903e6130825d08860bdc07c8a810c3a183c01486b2917f110c45f46178c3a183c130825d05ee185c5404eb99e1a3bcc2788f2a9cb3174c6e44e298b4a17e26b1c5df1b1a14c43c74a4588c6109a014c25f04c200a24acc4551489247e19d8333123d24d621987888e5b167c2fa4621885e174c116402988c64c3200bc9350052005c0ca88e72a26183c310872d1ac62562708c969067622ea6f3c3e72a1534de0b5944493771dcc45842e58db226ea171d5171c420b941718e109a2f0b8468b4a038bbe420a48ec5950e661d6a483c1ab2791237621785df0b9a11a46e4880d018e3f74125810702a11c9e2ca93ee8cc3166499b428f899a0aec265418d84be0984986402588b2183c3108661120e247421c843d08da0094393818d2a26233473e893502e6239a012c661123a10f421c8917051e544c30786210e4e005c12e802511ba02bc07d491d922e0a3c1308263084e09741718d36831b005c01482050319241e48b846f0cc20a3c21e8477120251f43ba869d002e00944b4869f129e02c426380fb0a21237617282e31c511986147866104ba245c1718ec08cc30a3c13082630cc2109c12e8d3705c6245a330c46d0cc22402147c05b201a54741478901087a10e446e861d04be005c130862104ba0094a3e8477120e510c72c80fb02963b7c75c8ecd1e5a0c74722835f0612247246ec43d0872005c014846d218624d430786210e4e097487f428f887a10e4307825f002e00a4310825d12020af4160828f08da430c3938a0304ba43fc46e4a0388ce233449a861d0c1e097c12e8de702e6395473180610d6a1bec3738a031cc9547602d900d2a3a10f400b8025026a03ec517428f84be0974147551daa3a2402483c61d120d547621e8017004a04d407d951d28fa11b471381471e25547621e8017004a04d407d84390c3a0aec483c4771cb2188412e8e211dbe3ae4a8b9443120e0d7c7964a4584c2098c21d8a81148a109aa8dc0ad0cc153762c794dca7df17840cf93eea8ff10cca3f4e3b833e38eaa8cc5a521b5545e17282e11d7154560ca820aaa2724d439189588fdf0d1c3f755118e761da248dc45b05960c8c10f8443084e0d3c1a8891b01c203cc016550f814e09cc15e550d8dae1dc2a85c2951ef1496e92d89d2aa13202c3ff4cc38646330c18e46e38dc6541e00d801101f9541625590fa9fd706ac1e98733089e3faa9e4c58d2791226e44d8248aa070d241f48384aa03174c0678dc8a9ff3b9476d87491db9) (q (ReplayFast.packedGroup 6 0xe477a800724ae3afc02190751d2219ac0418df50992081478e84c11e0601b42518825205e4f8488d8f2f1e7220d41be840126ca0642041cf1100723bd400392571d7e18e402190751d2219ac6ac805f0106391c6d383130756239c0a4808d121238943ca82d90176013411985fc81073c440428107027e05544de815d09563c0a003c0d71bea3b9412f80391dea356412d8f03097a020c8b38f1d1e2241ac1c681ef1d7e0ae448181491c4a49ac9d4804d0f263a4410987ad00be001c0d642b980723bd49588f391bea3c44723938900ba49ac484879505b240bc9f08f2f0527286479e425b81ae37d40318d5904b601ec7aa906b1e6a3afc32d884b1e21096e06b815d9bea018c01c8ef5006e4e248b6808c81af097c03a8047110e0c0c06b815f198e13040168135022a3c0c05b8e4700d2457425140d780ea221c181866b251a116c6ac92351d7e011c12f80391dea3a441e2834f005a02dc2608f111e0601b406b8e47017605164818e2481af128c41387a71ff900e601c8f2701ae131c6fa40d985720c6a01cc1451d7e035c6fa8f11098a3c7406c8f030caa00e40ae886d2132129c9758e911c8e2064768825f2752220c712415d828a3afc78880d926c23c0a0a2c0d71bea00e40a28f390ca634141bf92811faa02cc0c8414581ae37d4262850881b3035c25d8df481af0a4c793922d00720a4c793835f1d7e495c7728d5900aa1b247488d111da2018412d84c31e3a07bc12e816b1aae356c23e87551c8e4ea400c8e25016e00c494e90791e964af43ca87930aae1e7c435913307220e3c0ae927d09ce3c440a280d701b210d416484108eab0d7c75f82931e4e356401c80550d923a446888ed109863c7492b8ee503de347409e92a70fc11b2601c82931e4e130c78e835f1d7e495c77281ef010a066410986c91e0616142ae88951da20ab451c46c9852612e479344ef8ea63ce21afc2931e4e48b41498f2709863c74031849f006a0d7c748855d03ca4a621afc8191da2097c01c82931e4e130c78e806306be139c01a808500aa057c83a807f1dca00b443c80b70f2a1e4c3cb879f20c21e8c41b8f1109de391c9c49091022214cc2fd832d1c3113be12f93a91c4a377492e435f84f600e41498f2709863c7425c8f030ca63ce41af8ee520ea3a442ae81e500c645b482a435f8c6e00d443c835f250d0a4e1498f1109de49f475f429385263b443aa8f03010a00e424a8f1109de3afc3bf86c900f601fc7728e4727123a449758ecb11f113be3aa89291e050a4e27784e705261e5c41b8f110df24ab2277d27d06350a4e149831b90323afa149c293007219341bc8e111c4a49f46948f1103b64aba149cee50cf2021401c84ef1c4a0a4c01887551e06018c94f8ebf0efe01ec03f8e471d22078c18d44ef80721f5c3aa84ee8faf19e40428ee505273b4416182931d7e4a046c244ef9e063b943eb877f00fe13ba3ebcf030fae3cd432a8679010a3afc16280351eaa391c8488f108eff1d54781865504be00e432686c91dca1dfc712803127891dfe781877f09df3a440f1865505ce3c4479784ef255d1dfe01c805502be00b44038f1d03fa1dfc93e4807810a19e42c484d28d930aa436447d780c63c448d492550c4e22023aac4b71e3a00e43aa874f1dca4bcc79c477f8d7a421a284c74f1e3909ee40c8ed0807f193436440398072131413d8f2700723c7401f8ebf0a1211e414f46339f1e3b42284c6331e4d0a7e3a78f38807300e4723827b1cd237d4019829f0a123c0c6fa8ed100c23c9c7888149011a1e4c435877f247914266fa829f1da239a401991f51e210a7e13d8f270a120a7c79a45098a123cbc13d8f27007e3afc01c8e471cd23d541548ee5250a195427792c48a1300fc75f80391c8e09ec79385091e6a3d541548ee50ea31d44338cf3d06863ce2284c27b1e4e0a7e7348033007e3afc6ac8f110292370c403403f8072391c13d8f271cd200fc14f85091e5e19c4437906124fe0b9c71246719e4e2154793851f0ce114266fa88191da23c9c01f82650dea49943eb9061079221bc9c2939f0ca23a4479a8f55277e4a8214fcf27053e4184437850890ab3c0c9b08f108a1318b47888d13174d0a7e93f885524ca389416c8f2f0a12444201cc27b1e4e00e475f862d053e37d425d8f031e224bac8918d12853f00e475f827b1e4e017494f829f11034a5471246719e6a19443789384853f00e475f8e69007e49943eb83c910f5015e37c8f10807309ec7938e69053e000401c80331c4a37d4679864d00ae35641558075121e32e49128f031e5e19c479a8cdf251e221214fc64d00ae09ec7938d59053e37d489082ab00ea243c9128f030ce201a479a919921c6209c71288811972337c7975121853e37d413d8f2719e73b448c987e1105612ec9758f02853f09ec7938e69027a0c6c0f481dd1dca3a4414f8ed123261f841e491ca853f0ebc154927100fe0a7c8a28f030606193c001431b9ab24e34768831b100f3c0c94184b7055218ce9158f1c86374ad43c9909900ba466213dd22d1e2209ec72380691cd2050424f8d59098e130c6fa8f1d006644fc0f58ed101161e543c990612132129425185fb0aba01fc83a88071dca490475f427b9cd20c6c03c807100fa01ec7488df51e063b44019827b22410c6e89084b91e060c6c75f84c71bea) (ReplayFast.packedGroup 6 0x19c78e80051e4e00e477a91911e6a00046fa80370c5619f432a8f031e22052402e808d0f2a1e5c817883722aa389429a85e31c861d4477282071cd2152c79c80d701163afa02ec05d249501de0028f2700723bd48c88f35000237d431586f50cfa19547818f1109e246cc9254067800a00e40008dae800f00e477a80011bea00dc0028f270c5642c2000cf1100023cbc0418ed110323afc024825d000a3c9c32b80391dea1be47a7800723ee38947818e47029602ec20582f300ee444487a850b124d00060028f2701063b4432b80391dea18ac37a867d00ce21bc4368e47205e47cc7818f11241e000444e923c8107001479380391dea356403a80b70c9e195478184bf1e223c74041813f1e5e13c40158ebf05564894325829e827f001479380b70caa3c0c25f8f1d0ca23cd40028f270e9e19c205bc0051e4e015c09f80391dea0014793862b0cfa407c43684e721323c442788f4f1e5e389405b84bf1e064bac723920922220bcc75f40b780723bd40028f27027e18ac33e8f111e9e389480f84e910de40bc24885cf10e21fac83084e700ea356c78e84cb0e9e151467686771e7239a405b8ebf042e09b47ff920905be0b6c1ab8e911c8e22640a08145015e02cc102899b1dca0d641204145842e0b6402291b701fe058405891670f52116c18183c50faa0d0209fc0051e4e00e477a803d0082010c7128e691d7e0aac9408cb91e723cbc37784791e7200147938d5905de0a9479a813f1e0612fc284413f9e22001479380390d423bd206cc1e91cd1035e1bd840a811740bc8308ce9042e139c16c8a10810700e477a8045008e01247128e691d7e152468b4007800a3c9c01c8ef50c563d4a002c0051da20c6c0038df5027e022c73492570105022e78880071bea130478180051da200e477a8f8f104a40bc8ed84f109e63cbc8de8e2481073b94041928109dd020e0038df5000a0364768400781063b9401c8ef5000a3b4404581451cd2057475f82b7000e0184121863101ad05760308639048505160418ee5000a3b4492b831a81af485479740079e6a022c0418ee5000a3b4403080071d7e495c7348d83232d022e0418ee51e3a001476884bd1e06022c0038ebf056e196479a92151e5e1814788408b9e3a12f4781800522323b42041c0051da200e477a803701161f841e4882b0fda3c7425e8082816f00e477a848f19da13c42798e691e5e4a5c712408b800a3b4401c8ef5006e035c723808b13723a42045c0051da2018401c8ef5006e035c042808b1e064e2404687930f463c4472380071d7e12f40408f1d016e39a412185fb10cd02de12e80051da2014c0af802d016e0c247fe40d781163c0c0028ed10a3e196479a408b800e3afc12e80051da2018401c8ef5006e216c67391331d220c0c1c6808b105a1e6c962808f011a39a40ed813500a6057c06b90f32959035e09e8e468117001431940839f1e3c0a003c27b000b00e477a8005056637d401b82b11dca0ab475f80070f2a418493282170d8e3cbc16c82931e71001e0038e6900723bd400282b31bea00dc1588ee5055a3afc12f887b2706391c74893a9028a3c42003c0391dea00141598df505623b941568ebf01ae25ba002c083000a37d401c8ef5000e39a40208d591e22035c0458ee512de3afc0ae807b1eaa489c79a804f1b86055c7818973097a08520aecf11000a035c0458ee51bea001c73480391dea25bc75f864101063564723815500ba25cc10a820b097a34447818d1b009e1b9c7558e2481af3c440a48df4811700146fa90751d22017c01c8ef50106001c734804101161e54817854b1e72035c71291fb1d7e4f849ab8f2f1e3a485425e8f351b863c0a06bc0391dea33bc9d88ebe810700146fa80071cd207a40ee8ee520ea3a42002c0391dea001c73480411ab248d475f8083000a391c7128f1100723bd427982e10d461e8440e8cee800b020c7128d59246a3afc7aa8f351e220b8401c8ef5028e1bcc00281ac810700e477a8d59246a3afc31c8075110e19ac946845b071a001c734804501063d54189814b114e130405a8f03099206c478e8e9100da035a041ce47010605740d6c4c11e050576748806500723bd46ac92351d7e18e4335928d071a001c734849f01ae04fe2648f1c81af157476140839ab248d475f80071cd241d477280391dea13249178f1c800f19ac12f80070aaa020c6fa84c900ea4a3402384c11e3a221c22d855d03f2331c6728f4d1fc1020e78880391dea3564042803701ae3a4402f80831d7e495c83592811dca01ec79c81e3271218d40458795205e123c27884f31e5e206c71240839e22035c74880831dca017c01c8ef5006e19ac6ac8dcf1c4a013409f8e471eaa423c6d383131e6a0eac0a48dc30466242478182d919e243d209fc0391dea00dc335813f011a1e5481793e11e5e20d479e408380723bd431c803701064e0c79c8795205e41849f08e191e5e0b6414940d79e2219ac12f80391dea35640af907500fe42d4772906b06063afc06b8f03097a3c740f7815d1c8e4ea46848e2482bb00e477a803700ba04fc6e7808f1c4a1e4c02687a322f600b206bcd5900fe41ac75f90751dca057c01c8ef51e2200dc042825f093e018c6e787991c4a4e24026808d099a1e540fe86b6810747c49c14007800e423c44387a900ea057478140079e22))) (q (ReplayFast.packedGroup 6 0x256a28cc59d0a310b9623282e48eff16442cb89548aef061c33f9353084606f404a820c8a33165c463447b88f612042e4854e81f315ac07c896485031cfc28c924881f303e42e4895a81f30a0407c4407879a0f5c1ee83e1127e24dc9eb88ce850315dc4a1856b050223cc2ef882f080e357c1eb877b24da24fa140c5770ad611f4232912905021dec3bf8579248915de23e854d105e23cc89482810eea25ac3bf847d0aee207437c8ef88a3314642c340f981f2257a431c0090ef521363b687710daa1dea425cd6f0ef520be240847f0436177c75747ab8a7e070c0c191e489f305aca654281916615e42be8f9881f323a414080f90ad611ec24088bd12a2259429685dd0b9613e40b5895b223a153a27cc56b12ca172c2ee852d08f611fc3d585e910be20bc27c80d11232110c11a47ab8ad625942e585dd0a5a11ec23f80c710951d3e0d881bb084503e63a787ab01f206140bf88f31037216c81a40f991e603e407380db103503e607c823490370bc4a7c47ab850221543d585c90b96251a3d5c8550bc232bc2f0821b090211fc3d5854d88f611f42a642818e9e15ac2ec828101de08ec9b382370826259440d884c90b70464089802c909b0b94479481b8bba05ac23d847d0436256c426854d9a7e350c25b8d4c85031d3c14088f3117a3f5448c854d066a250a2a6c23708ae0ae2140c8550bba11ec240847d12b622f42e4881b127e216c2a68731126e35fc22081872a060a04424481b890211f440d454d8b9211ec240847d10b61cc46bf8849107e1c8c2a6485b8b9217742f5885d1fba36348c4892c90ab15ac4b2484d88f6120423f85c90fdd0a0639082808e9f1d3c467440d82324e5a203c48108fe17ac206885d0812101c3d5440d890211fc130840d081e3aba425c5e710c613e23a7c74f12b520de298912c90131b5ca4747cf91e60e6c45e474f8e9e15ac240847d12ca23cc2ee933710ba211c2b3819922511d3e2b5848108fe086c2f0819f0e9e213481487cf0492103c40485c912c920d62ea934a904f1ddc2fc46a3890211f4351481d88f611f477d8ee909863bf240dc1ab1aaa065c2b34819846e119415c48078e463c6a3f7d23f0a9d1fae2eb84430f86038411c80f30faf119427a475188ca236445e456b8ea223cca39856a8f43175c22187c30bfa08e22b5c7d70ad6471c474456b917a1f5c2fc856b0fae1e8486d89508f431e84297877312d51f5e2c485a50fae1fac46747ed8e464f1a3f5c56b12b611ec24085d102ea4e949de47d7917a1f5c2b547e1880a24023ebc8e90bae45e419d896a8fab0d241f48d0685b712ac2c08dbd24c614f429f86ff29320b6c24c82928f8316e49e046a38d4621242b3456b928615ac9a585d711d11e9e98593ba8ad74ffc39887770ea211ec240847d11e651549a585f90332171c4ad85890b3e16944af88cf0ad605d4424883f0a9d1e8623d847f239e174c3e04755a3fa18fc26947518eaa256c3a8858d12bd1d463a885f90bea16ec2dc879fa5f21d8488347998e7e16123aac75512be1d443bfc47d0efd1e5e057814e8eff12ac77d47558bc21d543a8821b12b611ec240847d08fe353477d8eed0f0a202425c884910823c542b287430a991d562e385f50ea31694467859f0ea2257c2c485e10e9e21343e78d990eaa171c9a589428eab17843a7884d0f9e086c351840f13651d462cf87510bc2257a3a8c8490b12257c3a7c48108fa067c2b346ef887242ea367c2e906e51b366178a1e8d930b2c20a834f05f2402c027802c8d8f2ea45ba869f176d1b068cf8f748d6f40ac49a46a599ee4aec3f746a388fe12043c246a1893e43ea349c44301da402a041c3d707b20f4c52e40278106009a338c17f084519660268d75031d195e18d907e8c9f136c2ec8293043e33042e2464b887a50ea31ac44304750c9e20d83268c67047c19046318a624e3a311c6910d2518760a59314802f005c8e84605802e1872172c01705c917f600b93a88aaf005c9da454b802e4c1a2a2c017276d142600b94c889eb005c9f844ef802e246a253c01728a5123e00b895688f3005c4b04423802e2532075c01701d5006600b80188823005c3524391802e43721c7c01720c50dee00b892686bf005c211412d802e04b21acc0170d810d0600b90a08637005c94842f3802e499a178c01722d50bbe00b891e85c3005c8a142df802e36fa16dc0170d990b2600b92288573005c90c42ad802e2a02152c01711550a7e00b913c8527005c8794125802e049213dc0171ae5097e00b920284bb005c6d1425b802e442a121c0170d9d090600b9108840f005c86341fd802e42920f7c017196d06b600b8f4c82bb005c79f4145802e188a016c017005904fe1788286817301ac89a40298d164f0a012c5d725f5005e01289410172005c1948029125502e64a080b912d10366399800081af00244584025804a0b6400b40b9866e005a05bc4410fc5009e0138e16812303bc2ec81212745022e2cb870e810713dc01384f480ef3f746c64067887e0e8a02ec7732691015e2d285f4807309d4369400f84fa461a003c7450001001603280b9001d00060008df500723bd401b805710e60f2443d8e4710de40bc0038ed104be0014793862b1e22133c0a491550a3e02340488e251e6a017c43a8e911dca4ea406c4057800a3c9c02b80771e5e) (q (ReplayFast.packedGroup 6 0x151413f87ab04a20afc19d94bd05f61ac464d8a910a5a0c620e5c4650886492439f8a3708e6072c347cf551a210afea5e84650bc6350c6a6884d0e7e0afc32ec08314c90afe6e58465109a1cfc92983fb0e5215546ab8f7f1ebe1dec3b091150dce34a47c68f711f161a3c32e82bf217d299653283df1869355e84283fb1f21353687c8c449a8752f423285e30f56372c42694e70e7e09446a18d4d07b2294c1998a769a9b31841998c1084a30384079829304a1350e7ea846529ce34fc2f1877b109a52f418c8a789a7f14c42968c7a86331cdc082854504fe1cfc3988465297a110c2f788610f6a1e0c3ad872105f6191418c83ff1e8a0bda18cc7ab1a7e06642bc81f31f2a0c647ab4d3f8592062c05580589a53119435386ad0a12181437e8d7697270f645c94d1f8b3a25f24fbc59713ed282e2cb8a0a9a3b260c46989f0996f110c0c3867f196d346e78f8d178b2e16744bf4d1186920f2a354c6b10d520512678ccf1005934262e48a1689a3513c91084d09a0b0b2c17b4cf38b2e30a2677c0e119dd33c63ee91d299df03cc1204ced8b76031238fc53d0e3d337e9308586998f10aca494cc190d220548594ba7837a2e9a65bc23d12e703844b94caf888616e429f8635047203cc0c948d1982a303c1e788d0993b10749a087dc984f165c5a74bf98b2e265201cc2cb08c61b5c6b792490e6e1cec6dd825b00720d7a5d3c1b300592a2625884cc95031f742134a39818606f46de490f85ee0bec31d92ce83930a4c0e482410fba243a518c5971909286628f870681171144084808a942300740088192937b069464e8a8893730694783499b834a53924b9c0f3005925be2cb8bf892d705dc0f948a191424e5248fc72302ee347a239c22107ce09c41a483a312a6371495b82cd030600b21c8ca1b072211cc60083390cce32a2239c91f0722286c239843b26be2ee2239cc2d066632a45dc843b08e50e4650d8c8b06760cbc6548c2d26e2322c50d8ca717720cbc616833518020cec654891f101231c422383d70e362c0c2e695011b92325c09c86af16ce51ec1c8496987ee1ddc23b496588b64d1a4b0c7730daa1a2c385495f868e0f4c4b1447387ee11ca4adc60d12af10ec9af893f859624fa38dc443043e19d616584630dae109c80e9245076f0edc38d8674824b11844a1812492ab06bc83f4951886608ba27fcd8d1fba21742ef84fe900f165c40349278f7a249a4a6c60b2391251e21d90128573119415c8943888652a2433c867204d250626d9189269e171249fc6e5129e230249bc46329cd24b689c93948f1f177c3c78d8c9257061c1074929830a03cc9274927a892328248fc5e91436247c645833b065e32a49b88c2c923f17a43bb903d0bd21ddc22c8a1b185a0ccc9978ca881f305a4016400581f2001248dc0f920f11df607c877c8f0303e43c049198896112459944f781ee0a7a013c02709ed242622f88e78ee64cba463c2cb08c208846b786d723b2109c80e871b076e1d022f4c5e91436239c6458909118d243e27193ac9213322c19a832f180244ac6164903889251fa473c8e7194d23f63948f1a91f30fc469648f39b263f8a473ca8d11e616744738fd907e22ee2479ca1b0cce32a41998c2c91d3172465048e798a61ca465085a7100d22f62e68b028bd317a4653485587aa361a2f4c855143622f45b38c8b1712112c2ef8a8d066a30041659375020e092c7ee880d10ba234c2f48c5308d210fc1e683d5091e31c2467c1072805231e19d8ca8917b286c645832f185917a62178b031faa325c0d28c790a5a17a2453ca31027304e40a394c4910b16646134855994e21545b386671436221454688a7195122162ef8b03151a17344428cc918e24b2462948bb8b3a4e4a42aca1b0cce2152455c90d0c3d0c5614a8314914f14c45dc85df08aa44b442e8fdd210631c445d8887852a0fac18ac315020e4232442c19d21ee056c298920c90ab2a345b38c2d195220ee6c6853129b520762ce90f68ffb12fc29347cf8c3e365c4644125a81641fc0d781248caf117432b80bb1fc11dfe990935301760bc23a8c25b0d911a8e22983eb11c915ae3fe90828a3310ec1d183e504f609fc7a2448187c2098223fc303265e1b54882845f1e6e0c341858e4910423b4a23ec80d1fba23f4a01447b8eee40f2207c83b199d101e21194a681f3101c42a877f01f1101e42a80f90d46119428c40f988f6250c07c842f10aa101c2ee856b08f61a8c232884d12be1cfc49f92371026202c4ad8751110a238449b94e712d5101e2b5847b0d461194426873101f221542e68219090211f423f8eaf0bd6103c204885d128609844238407110d1d463a886a3903a23ca2a6c45f0e7e213223dc81d11e611ec42a8cd50efe11ec894819919aa03e442a85cd0432257c2a685dd0d4511ee42a88cf0b3a2074479885501f21f3c9ef896b0a6217bc42f883f08f6256a44ec73f0c3d20be0568150903b03e442a85cd103a1534417481d903a215244cc63f0a8922560568210910f35fc4af4519a732146223dc17508f5221607c84810fd9220e21781ab0bc2226a440c45f0e721dc243dc44b1b9121e629e8dd090eb1cfc6b740f98ad603e44b2487189564692437c77b045121b610f84db2a0a17147a3853f05250946120825081f3207407c486781c603d4016481d8b2e) (ReplayFast.packedGroup 6 0x24ec535c0d7000d24ee81f893b0937178c81a8127093603dc1209128893740d48948127048211943bd884d020a1cec39b85450d52126a49dca45085e4e7449d885f10d21ef440a91cf246e0cec634493ba73a29142178a6b127617bc470852d246e31a2535ca45101e1ef42e68a9f028e24ec2f74a658b2e2bfa522c053000e299402985e317122912532c43f00720024382832f1555291619d832f15a128e62cb82609417173445348d18b9a1724575478f87a61d6a244d26d0daa0b2c6b784630e6e1cec6dd835f04b61a1c3834007800e12243b3c6d510e115ee02790ca85b7168c16d4489800e12242bd87670b1204ca2bdc0530912001c93686d50e5218042558527020e04cc2c485a307f6020c7718ed90a5a2d6c5288d4c82671b5497c84e30b7e12ac7e48527220e36f439b873b0a1201e412d8685237604ca2b8c5ef1aae307a244c0070bc61b5402985db044240d42328d77024e1cdc39d835f0af61a1483f85790482126426541bd8322222473541958a5a1e3a003c489000e168c38b8ff51e3d04a62ef85ea811f51244f840078912168c24480530aaa1c5c00387290956160429f8f1f1e0a3cec6a6808f0ae1001e0ca8717091206cc0de8f1f0e523cec6a6800711a22e9c07281291275001e2be800691a3125c05484cc905b088c9fe479b89b6148465d8544832b1c5c8428717095612240298555032a4f0429f8f1f1e0a023c1fc8a0a832b12ac3008555036606e478f8f05011e40f42b888d0811f076c0598df700c6128c416879b011e465c01781951cd5282e109820f015206523ccc1bf0f3127ae2aa84a10946197c0368a64932b178c4bfc77b2109039667880e5005912262f18488911322244ca897f02e627aa029c05308be1cfc2f1884c93b30fd484a48a589a6133431f849c83970b2c522409d889642ca029c053297a072c221809d00721b544528767030e0024a7391052a22106c39b835f04fe4f3c1c447679a1226bc2ef87670bd522962c482da8ecf21a440a8a0908961d5685989f0813b014c2d187550ece4f042dc85bf0a7a32dc04e889989564be48fe889909a51d9e0e58053297a3f542838199114a50244fb8a0b02b614ac9d54755843e110c02994bd0b4627649e0853f09561614a4193c10a7a12ac2c2941d1b7a1d9c2a2842721561d524ecc1cb1fea229602994bd0396178c0cc8d09171226bc3efc6dd089611444ec456f8d161c343b0870680a7072c68b80531a1249b451c82bf114a28da15fc72901060fec8548ee280a7014c2f18a390fbe44540e58d171faa141c2aa877b135e3a4c15f8f0500da128c41290610ade1cdc53585090a8a3f22535c35705b2189413f8ec104de359401a8ef7098a37da2b7c5e3043e21342c384450b7216fc38781070add28e6029912890db1764436431987f6020c76d405380a615e40e58d1703320c647ea85070bc628e442644898ef60afa18cc0530af2178c232884c80a70c640af81cb1a2e12ac3ef86d524da014c29380792091014e16c84650392062c023805300aa0fec0418f411ed63dbc2448dfc8cbb345c2f1865c8633072c68b81990bc6370418c8507095618d43bd87df0af221344598a39888a1b744d747df8bc6072c68b865d8ef63c7a31ac6d521a90c6622182388593177c3ef41c983920b2215fd0851a52020e041865c8397110c0e5858906320afca5e80390daa0b6e2558a38857f0c640e5858908860afc16d8039195e1b5493684ab278252b429342db94d60c640e585890daa0b6c2558cef21aa18d2535c8b10633072c2f18319297a2e247ea8c7911a224ee19d832f19e523466138d3f0bbe17b442e8fdd1b1a165c60c45718676165c5d843198396292c2cb859d06762a120e5c443039624ec1e683190ae200e47ea8c791a8649b45358d590bbe29442f5810910d220544684d59865e2cda6a1cc79079a110c9368a6b1a86355c2f785eb0a5a177c5a64d5790ba3f746c68b569a8730441e98c0894d70024a738187220a106c48645718bc61dec2b88fd517123c4c298852d14d515c62f1877b1faa094218cc93b0396110c7ea8c79063200e46a1926d114a020e0418570914b49b436a85e30012539c78f8705088a4454452887e9a873f5463c926d0cba49b400494e71e261c14222852d10fe1c3c0848c16984707340e2802c8633178c3bd908529e20c6469f4a65800215e4749493b8396110c15f8a65184600e4936893b1a8631e42f785eb0a5a177c5ad4d4390d220541978d428e0b1b5488295110e6e096c1af86870e09350e4688b369a534214a4a4a65857e1ca42f18d4d14ca3cec3bd8ee324da0fe42d1868b01665202532c2bf1a9a1ca42f18d571dc61dec93683fa857f110c15f8a6518470cec2f18b89065e30ca535c32f18450afe7ea8443057e299600486d529ce4414a88841d0e6e096c1af827f05f1296e2968c9a946f002436a94e724da44147739511083a1cdc1ff825b0f5709c47eb42bf8bc61dec128cd3f1e25072e2f18465297a0afc0e582510106213439f857187c20f7452d425183960afc23285e3067621341288d290daa1cec39b906d06bd0946a5e84650bc6213439f83fb043e1dec0828f830ae215e4129851d1ef6171429685d91935072e15f94bd08ca072c12894e706330f841eb833b14d5094623285e3109a1cdca73877b020a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39946f08e5b24aa382a38fcdeb1df23b1c7b9913e8b0b16146ac46659c6e396c8788e548b0b001c21d808708f20fdc1f88665095646848898761000233cc87485851112378472d8e0b0cbe00c438f4665800e0fdc23c910d06ea356223cd39d000e115c21d847908dd126613992531ab60af223cccbb000e115c24c8007087632ec22b907f03864d04332847904e6359422b822124a6109c16086892596235a38fc191111237848628e5a8ccb001c22b907f0386327421082cf07e2494c0558273000e115c16086650d12142438f4ce7a24e339a682c6f51f65334e24b84ce828738140a18e30947b2e9ca4f4a1d8d0e051249ec64307111e6684590e705ed1d46267927d0581181622c860486cb10ec50e4087810e0d94003472b961a0b2c14b9249129d0a5e165901b287e0a5c669829e86a30a6c1a885ff084d13be730829b09dd15ee165843b0af51b4e02d80930c3b1a7448a435186a20a743a84087800e021c22a82cb087651c486c91890dca24fc39b873b11824714a7482a90da6341434e86a900b6109c46b92a5002a432c49e82388aeb2d0c3918b60871f0dcc17b40bf8f521e6492f40b58c765132043c0070eea02fc69f8007010e02d4038843b19aa02a485590e726020bdc8879304816b34fc0438071017e001c21d85e30c3a02d4a508375008e0bec17b84571b061084167846f0712190c28483430a2d030e29e879a810f001c05f8d3f018612ac0838a2f0176021c2558cd50b460dd426991fd174e3612043ca2f0aaa021c2988575170628f47ea80f70b3a2adc1c785cd297e2c62043ca2f05b2351c77c8deb1d8e018c251872b25122094199838d20c228f41ec80871db211ac1fe86cf06ae361a061d35b273a030a6c3c2671d6534fe25580bf1a7e168c3348d5900e64c548444d59895635626c2c4c30c7e140c90f4d8388ae33549ce83fd08dd030e3d48f5500f6030a2a1cf550a851bc63788f0c9aff0d8c55c4d75800e35ce21d93da9acb09cc95440bf800e10ec05f93da9abf254c8004d5b808a0044139888d05f652ac50a42818a46444c1404d598a4e444c52d4d57895642b26a1c4cd09a60144344849c9a7f149c291876122a5346e48b918c995f05dc73340bf800e505468d800708d610ec05f81c9813e02ac15a849921ce42ac17b40bf800e0fdc05f84ab1a36072423583f107d610ec5178caf295a1cd4873887100f61d842c385b90b821c0c17682e9267e130c1604caf945e12ac235843b044241fc0e184990af209cc02884cf0d061a2465782f9084e235c30c87ae995f0fc421082cf0e3f0514394871e83930fc41fb8caf08d60fac2558d2920fe072467780ab145d34a6a5688630b0e479c3b090d49a37001c1fb80bf07e210ec8448669015612fc68d95050a46138ca3b4d1b995e33ce29390ad047243a452dc7610b0d02fe05f9415000d1616886950719e5126683f81c3052502fe00383f714b611ac1f58499017e52b4255921f0ec2161205fc00707e20fac21d8669013e02ac05f85c10a7e1f7438140bf8cd202ac84485e32a0a176c07e90c9017d126621d921720fe070c24c80ab056a327412080bb05ed126690b843b145e02ec1c791fd04e603dc24c4a5b800e505452d41c9a0fe070c0e44a5b800e0fac23583f107ee32bc6948fd5220e1d8468d853114b5346e7868d1b1d8d34a6446903b25b1346e25592011df115ee811857b05f133ce6ba81ce8d37170434d4cf180964342669ce230289075e0eb8de11bd207b46f64cbba42e001a24cc0510932285265bc6071d611a5622a82cb0876408c38e86950d652fe65d58fa50de23eba5d5c6ed0dea3e9a535c22320b5285696882fa93ef09c47a2900093d7172c53f47c78bbe1f1c6c648b5a1ce01e48ce4863a93a0dd40c9471d85fa191c17b47038e3a109a34dc53d0e3a45f40a245758a6214b45d5457188662bca128c08307f638fa045c34702e6334a029c6df2a21001e34d8a0904a215d49b58251000e014c2b884db0d5e46fc38140538d36014c300857110c614b463b8c1701162d32431c5751e2515c6535825184a215d481e425184a21a6c50442518aea1a6c43182510ae214c4648449b983a36345aa425189360942431cf130a621c162cb8c8284a315d4128869b8aea40f401c465d905a0a7a286c5b90a1915d600382698bc6218a099c575234900e609985a30cba09a401c926d0e0a1a6a32ec007001209a2072c8b501c909a609985a3000e00e409985e30e2e445478289eb104a418413490850d3509a61ab82d904e23b0413482170c5a3bdc2618f288267001c32e81330072014ca5e87d5196e3c7c3ef8bf913ee5024a8285df020e092c7ee880d11d5197632e80070072002468d465d807219723efc4470892275a099ca150fbe52f40994cb7996e285638b8f1f0072165c4ee833114291a6e1ff869b1dcd32de00480068fbf00e468b8f1f000e155425587df1df61cfc3b08f190cb612844129061196e32ea3efc0010072345c02988fb000e155425585851df6066432f84a10fbe20948308cb713464e7465dc3ff0d363b6a65bc35705b209c475a8d6504d2099c7768625005e1272453c33b065e2e0a01cc007087e229c01c88a7148b178c5c4493b8b6253ba453c93b148a17344538d588e071b5400491a50a2212e43814c698dbe15143548d889277) (q (ReplayFast.packedGroup 6 0x1c2aa838d0e7e4b2400084ab1df2197c250872910523c3c4278710838b0c340e284e38b3a1b420e2c30d0b96071454041cd8b962a020e2c30d0b96001c2558a4b033207340e28247020e148c271802d014a0552525d0850e7e492430f8a5b149616e429f843d0476479c5088422861b0c342e585df0bda21747ee84510592041c12481990b125072186c5cb08a218747894309861a0c22568c0070eea3c4a540ca5921ee3052184c10706111c0e6bf8a3e86130c243814a6f9e1a0c2c7634363945a2d0c1b18aa6949b1a7c5964a4b94b22b4c1b18c0e948f1b7c85a41a18bbe103a0cdc3d903e607dc0d0819b0f021e5404648df8a5614b44c046d18b2e295201cc42d17ed001e003803911be178c2a68c790b3a0bfe6358069a1ee2d6a01cc6d128e600e4003806905fd237e0038a7e83bf077c46f4473887e11ca441c44f1105101e00a8406827f191c09f493f8b9a403216ac5dd127d001e273800682830b5409a8140946f1bdc5d5408b8866022a495c3f3125528d621f933093b7162ca6949cb8c5a09b2377c4530ddd0ed61da94748ae310ac2b849c38bae015a4d6c0590721230e16588c292af116c6f346d3826a1b4a1c7d1c5059611547de843b071d2516315901e927f1724a08489b8896226a48ec3d9123923c60ed8944891f10fc2474635885e120217fc14113b5001e49f88f105fe001c368852d0b3a172c36a91a1020e29444d7863508922cda31ac6d5096a49b48d084ab1f924be431a85bf0b3a172c0838a5112ae2a9ca67844301da08f482485870e761cdc284825b20d9255e1f085cb200651fc5978b27146e2cf249fc00711e20bfc29585e30a9a16742e58c7521ee2daa482c44908962cd2478c069000e14b4a3980591f950bfe00386d10a56172c4788a9109561b548d092f91f92041c5168a510b12454c284868505fe132a478c069000e14ac2969473130122c602c89ca915f112c240482b885a12062ce84808ea3173421782608da331f453c8db70da2178c2a68a4b0e572d5c87b8c628da3001c36880698bc61534395806911611b462958c908c3b1b743878199020e3562140c4ab0501001e41580070bbe187453885ed10ba3f7452c8b7f0bc6153460a461d98f220ac00385df0bda21747ee875116fe187493685df0bda21747ee8b7f0c3a1b44a62461d8bc61dec842861c8ea320ac00394c509ca49b4368c6d5020e1d4230ec33118e913961988a90800f139459b882b09ca28b444e8449000e1b4459640078892001c58d861d085610bc5a18aa704e203b417d88bf0d5a1a9c20e85090ee21bf43b6489d86622daa444c33106522caa415c5e30a9a21944154751861a1d42432cdb70bbe17b442e8fdd14f2218e8418c62905713945ab47df865a291a3e3cb55065a2c8a38fca9d19ee2cea381c1551e1a45bc76344e58bc615343e3947300b21c7c27287df0e051f1e2f1854d28e6016438f80691162343a3ccc4490c391cae23281210e551d467258527061240ec7b1471f8e3e307a395c6d5146a491238fd47300b2178c2a6806909ca22c48bb4703938625dc368c42d0c391a6e1948a4c8ccb03544e44627999a33dc5e946259b9a2b9230ec59d07c242e2302cad1066e2aea120c24120fd062e220818b04691396272806900b2181430e86250b960cac6088a530b3a4cbc4588445115e007a312c60509ca01a460b8a6f0b3a22c45a68db70f8d18765238be7178616742e587c711622c8a302c4e500d20164458942b066a0cbc00f8bc5178216742e590f689cb016416a805902810b5616a8c1d06722f0a16ac33306562fba15fc33917cd09a67f0841d19da4e8a128c4e505a9050619d8d0f066a2f32034c26900b2020c1fd860500d243b4a4582be80d30fec25580831dae15541288069094620ac43981411b02149c76c8edd0dfa344c3138ede82833f2c0a08ed88c0b0fec02c871709561b546bb8fc90a121a1438389172355121681d904d0da2149a043d10304c101660038059010e4bfa1a8c2cb06a1021e0038775000e01640438485000e01644ab80868b0b1c0c2e2447980b618747de42b59fb20f940e4c3f1127d021e003805908aa0b2c043843b208e365437294711a2e041c460872b1a12072415a852b141d0ad668489af0592113c4fe41c3a076070c2c042a999ba3eda13ac72921523c6a02cc007282a01620e4c98113f643dc4d6405980b2021c4e041bd8332227203dd4831501016602c800725ba001c02c807b010e4d340de407b80f6001c02c93ed293a087c9a6843b28d611643b6876f0db62084a418509084e09d485586890581070e81d88f080f7001c02c847700b2001c9a684ab010e0b6422c876f0db6181431282750e5242a47ad8e4f1f3a24148788e07055e3da202cc00708764ccc15a8007087635cc23581c900f6001c15a8fd5010e11ac1fb83f100b20dd4a4e94ad10e212ac86192a10ec20aa202cc00707e20fdc7ea907f03860a4c07b8273092e064402c42b5aa0a01ee003843b266601ea154c8890002396c72888651ca901ee6ba8479000e10ec03d82b5055201c43cc42a980f60abc00383f107ee11e46ac809f000e021c82484ab1aae479c444866480f7001c23c80870876161434d807b05521e6234dc3f707e252b443184ab08d610ec3a882b70d121a0c38f869b0b0e34a43b087351112) (ReplayFast.packedGroup 6 0x1f642ef8b510cce27845b249a790be1ef42e58b0319ee314a4cac66d11e5264e1688ad0927f0d241f3827107024fd467a48b781da110c9908235081a060c3ee8bc8812f03b41f382712002254c1668341012e0a6499248b18892120243ec421082e0e1243bc329158d1b260b588548d5b0d241f391e306363312095c12b1f3e1ab412d8243252504ae165845d0886087c80582f901c20d44213831d02561b22204c73112ad0cf62a78409067921562c9946e8fd32d4445b8c5c8fcf115c076924f11ca4d04361c1fb20fd1a9e13889f7281a0e1a0adc5cb18e206740ad852b19511a4e390891c8c2b14ec48f45fb823e503ca7b459988ba3f8483f811300320afe023815682df04742cc403988a253ea003c16f14fe2b8415f816f116218541f0800700b200e219fc42d08562f52003c00725be05bc15f88b1067e141c00385e3171218541f08d6f0e6e1cec3498039807217ea30ac44708962d1a2fdc469101a3f746358b7f16b512862258854857f18542fd816f0a0e128463d82bf13fd1286003903f0a0e05bc2ce84a1169917ee00392df0a0e05bc2ce8b4d116217ea250c4a10bf51856283816f000e15544d6861525be2d3230ac33f0aaa26b407684430a0e05bc2ce80070bbe18543538c5b033a113c87b83d90b8e506c9ec46a78a0e265230aca6f0bf736dc87b8c5a867f17ec19f816f0c2a264c02c8335158518560b7833f0bf6001c0ef903f00b2269c19a8b248bf7141c19f805902de001c4ff8be715d217349c387bd10be40fc2fd8b4c83bf10bc2e685df089624fc2f5826103be1b7219fc007067e178c2838b88894321d4003433f8a0e001c0b78135067e12822fdc5df0c290cfe6b7873b0e6e1b5c43a84630dce0c0c16c82cb04b636ec35383fb01063b8476f833f0fd21f9c43b887d229617ec361450782de29fc003903f02de2d6c5e68bc102de326c28385310bbe05bc896885d1fba420c5e1450782de001c2838d1f21ee51c44fa4bcd800e2f3422a88e50246055419291b523112f360b78b5b0b3a05bc30090f71787001ca388c6a97834dcc003496b87a225aa5d5c69f19212cf61ec8431068e05dca324ae584ee0b12570d03f000d05be003903f02dd221e4c48cf7138920ae058815682df05bc4158a2c8b3302640aa416f905605bc2cc8a91110e274619c8982910f0164527465f94f22a440bcc337149d05be00385df10564dcc43a865f00b205bc296898282df172c2f68a7910d22054527842d246e29b2002c17902de0012432c3f1288120ae2cc80591056219444389d0957f0cec59549d1965a0cd45ab488790ca20ac003937316d60ce42cc805910562cb2432c82b0b3226ba415c59900b2172c00385df105614b42f6885d10d23f7440a908313a22194443833928e20cec5f048658bbe420c003846310ea219422588d3066a281ea738bd093a320ac00389d10672001c2cc8059105651c42ef85cb0a5a17b442e8fdd21062f924e8d373110f172c2ef852d0bda51c4414482b8b3201642e58007110e14ac4e8882b00b2172c43a881d157d274629593731441221e2ef85cb0bda21747ee90830b320164003888728e22afa415c5df13a220ac5034abf8bbe27cc2258abe910f177c2e585ed10ba3f74841800708c627f4842888713812b4622d90ba9057112c4154abf938e20ac4f941f783ee2a6e04281509503048c9ac497f90ea25fa537c45b043e110c16580ed20161c747cf825b0486460a52dc115023600b2431c5df10c5292e22d821f08860b2c076904290c721747ee88628d27096c3494a0d866e2afa49fc42f141a24fc48887bb03ce4fea506cfd1085e24fc0f6891093c314ac89648ef957a0cdc57047d98b9618523d5c85f0f561ef41f087d88943118c25047ab90be21a43de88150fb20b4ca238a9b199a2c82353c2cb1a561eac35385091add22fe091945e8b33166400348b1a8e2001a139c43d043e0b2c076884f039622fc065924f02c209cc0c9488da5921a8c16580ca8cbf197c003484f81da0e3a0e2c5df038920e667b8ccd17bd20a642e8fdd210631d240fccc916851c462ef8cc88da333dc6668b1e8cbf048c36c91a08c3b0f947ec459982461b948d044a182461b649d0843782a60554022810287331a8c58d439788da109a183c52b0a5a2782140c69f161107162cc94e0819710f407688bf296a493a003c0cb184a032c0038059038a0a04195833317e90a06458832d1419001e0658c2518f2001c1cd80cb16b6032c53f859d21ee52fc41c8107019631ac0cc82808197032c295852d060e07145104307819614ac18381c518650c1e0e280cb0a56172c003839b15222dac2ce84510c3a43dc8428c7481970714183839701960ce461940cb860e032c4f14397860e032c02c8bce860f032c0e2830706560c1c02c830d8666301a183c30706130cb4510430780b2274a182d0e90469071633380068337034440f40cb81960714003839b166d032e003839b038a28ac00380cb061a07145688a2d0bde21843da885d044e119c2aa8459207223941e684ab1a9235141848ef91c8204744468a6f1d8e1d841828307217e00044128b6b16962d841968397073220140f98177086d032e0e2800701960e6c51540cb861a0714003839b026a28b42f788610f6a217c3de8aa7169623bc5b0817512ce034c065819a861b))) (q (ReplayFast.packedGroup 6 0x178c33386b90b4e3c5c1cd925a89330c5c13a43a9800e0e6c50d41c98006056c0e48593000e178c33386b907522dac52685a71e2d0ea62c980070bc6067c1d4440f88b20c54a2043a98b4e3a2496481d28393000c0ad81c884e7178c4cd41c988b2001c2f181c922ea1ae47ed81a50b4e1b1c78b41c98cce2d9c65485df1802103c581400382b607240018273073351cc5044273873209cc0ad81c900060e9e2f18b8917810e662e5827302b607240018a090daa17742c985eb10ba211c5bf8b57024646240cf85270e620d8e24f856c84e7056c0e480031119073609182728007001c2f180030cce1ae40d285a71e2e51cc92d4003800e073450d85cb0bba164c2f588610f061ed442e88471fba26bc0cf803919fa199c51084ef13e2462439883df21c215b40fa867b0005073621e85cb000e178c8ba86b9039a17742c985eb06c64304372812323120c841d883fd0562169c374882916d50d8e8ba85cb06c614ac785869f149a00e45e743638b962dac01c8c32839b001c2ce85cb16ce43dc4ff8c708393056c2e580070392286c2ee85930bd6217c3de8887199a26620e4d47302b6001c0e481cc84e70a5419241cd8b96322c2ee85930bd6217c3de862715e507260ad85cb000e199c0e685930bba17ac42f87bd10ba3f741b1803921ee33f4083883915a60c940e4852b15ce2b8c14a8702839b172c5b38ca90bbe333c42f87bd10722c0a0e4c7bd0c39056e2e58007073209cc0ad81cd03920e444f985dd0b2617ac42e884703461ccc7fc8a00839310fc00380ed039209be894903503aa06b411a41c9800e25c40e4826f0b9617742f5886316ad07262e581c90542177434789f7060b17ac0d1885d108e0e9a0e6c39904e6056c2e58007039a0e444c885dd0b26525c42e885f0f7a20fc52541cd839a001c2ce83050b96178c3bd88b3020a18446c7866d028a1acc090871304a6066464585dd0bd621843da8ba504e2524433983cd1fe50c1606b81cd800e4cb40e642a188c644dc165843f26ea4c3c08a801703fa22a46e3426f8b961fa42958c88839b172c5bf81c98b96317440e8b5082b711640ad803b1fb6270205cc1c91fb100ee22c843f06ae0b6400385e3109e1f9c076917511ca074c7ed8235034a169c1bc837d1c3a3ad478d8e89142a00ec31b86071b1e09bc15080010fa23b2443580b882b7001c0ad81cd1b96001c0ad8667039a116421f89c107e209c424c90cf122e1acc68d82758c2235da0e6c6951435056e1cd932d02b650540e68b4b0346001c0e9827507b23a5c2958b6a84eb0fc458d415b8736001c333815b16cd09ce1cc85cb000e09cc13a83a90bba164c2f588610f6a0c144f989e7034625ac5004305860a4cb45e0468f982200e45a243a984ea286c1d4830581da110c89481d506090ea662e85cb0bc62d4449c90f684eb1f646454273873209d41d4868f04e6372c34ac9af0b26172c87b89fc8d1f0ea457092df282a172c2ee85930bd6217c3de885d1fba0d8ca7d90f719fa100c0838695018e08bc57343a9800e1c7a13ac399000e1a3c1d488b70b26178c2d38274916f172c2c985dd0bd621843da843b08b223943f380ed079a08d40b5885503e6068c5a5468f800e0e641d48ae1000e0ea4a0a81cd07360d8a30ecc591fda2c221b1c5cb0b2617742f5885f0f7a27d42958362839b172c2c9803903990ea650d941502b60e6c5b343998b96001c2f1839906920ea430e8ff71c26087c6ae868f072226444d2949729f6217c20187bd27762802347cff70596187400b930f0ef50ea61cc800707521a3c5378a090b9622dc5bf4a6f9436025c5cf468f8752001c3478c8a94970cf450049f7969e00e460c468f8b96164c2ee85eb10be2174579883f0f7a0cf4642431b84e210fc5e482cd08be0d24110917d04fe09f413d831b1aee1a3c12949e180722d5a47bc45f29cd146622f843f0692087c21382cd22fa0f9495b851911ee187c03f8f7889df172c01c89e287534b241ccc5cb000e0e641d484ef111a17742c985eb10ba217c7ee883f13c227dc4f349e19496041c08f8cfd16ad22360038c8a89df22342778a1b020e17742c985eb10ba3f7467e8dcb135d0ea61cc800707521c7c3ecc5cb0b2617742f5885f0f7a27821d4c39908764cb423c81cb238a0ea48c4471fa65a286a1ccc00707321c7c3ec8bc308be0f3447247d993fe0f7c61f471f87321c7c3ec85cb0bba164c2f5885f0f7a0f7c42e883f14dd269e18d91288fb30f3422f90148e3f001c4d387d88733001c38f83991786322a4fbc9f714012f0e2c985e31a9a169c47e4bc18b962dfe5ab8039183d0e6600389ff07321a8c4e043998b96164c2ee85eb10c21ed4076924f02d621540f9819922520e624ffc6a317711c7e003871f134e27fc570c5cb0bba164c2f5885f0f7a27c47f6899893c3278462249ff8e3e164c2e585dd0bd6217442f839b107e1ef44ff8a6f95ae30f419ec2190a764eec4b38175067927fe2e585dd0b2617ac42f883f0f7a3fb457589f78e46505a4f0cfed15e5269e50d839b19151c7e2e587d9134e17742c985eb10c21ed442f87bd0e3e00e442a8c0902e62b324d3c5cb0bba164c2f5885f0f7a269c4f0852b0cce27d65528cf7168127862c98362934f172ca7d84030072172c2ee85930bd6217c3de8ad319ee4eec60547d9934e) (q (ReplayFast.packedGroup 6 0x10e422c85e3000e00ec2f485930182000c034812b206a44a49a085a71242075400c8fef230e493c4ac82e905da0e2475a8f1721a200ac776412b8bc6001c01d85e90d2a03040018601010e217c43087bd0f0631ac57b861d175a0fc431a40698bc6001c01d85e90182000c635812b0b26062c2c9806880771a540608003000e0bfc01d8c9718d60b94232826f225240d496f9341124207547f782d789320b5a172c1a30b2619ec0c5c5ab0c6636e201dc2ff0d2a030400180070bc600ec63c859d0b4e103463581a31d12074c49081d5206a4b7c172885b02ca062a17fc003000e0bfc64b84ef0c02021c434881510ba1fe41d48c7c89df000c0608c6a85ff0e6c300800700060304206859305fd1036633859d21ee189a13ac6330b5643da0c5c465044210f4927842705ae419c13a412b8346067c5a340c18256103433686750d2a03040c580030bc62e24612832f141d04ae206866d0cea1a540c584411792000c2778c2502560b443568a0f066a2dca277c675081a19b434a8c79000e062c1c8800309de0ca45fb440d8182000c63e418ba252103481a81c10846062c42d40c18cea19b410f9035087a1a541a483e50dde03044d3943703151a5600385e30b4e000c2ce87291e3632543918c468ceb000c5ad86750006001c64b8c7929f6112c63e46758cda19d4349c45f07ca2392347c0ff285a074233ac66d0006001c3478c970cea001c001866d192e1a3c33d440f87d6103a347c6a3175919d66dc8db712da311a336c00315ee000c33686750d1e326c63e8bad07ce0cc419b8c25091e2fda347c67501ae1a3a33ac601000e000c64b808710be1ef433a468f8c02001c001866d192e19ee043885d1fba2d6c6cc8c7c8cdb18040018007192e021c42f867b0cda2bdc41f87bd0d1e0e6c30e468f874e0c6c390816b1ff6325233dc601000e000c64b866d07ca10e40018b5b00724304612466d8c02001c0018c97010e217c3de866d0ceb33dc623466d80062bda1afc7750dae0d7a31ac6930d4d18ce227873313d1189e1cd8b58890f121c3dd461d97ee4e1c507461582e60f7c9fc44ed809a377a274c4f309da1fba243c8471ff108663dd82190f7d11ce0b993f886bf4dd43b594e28433210410c8486860f13a496a428982ea1e32095c45d08860884165812a82b70ca4616413186620cbc51040878bba537a001c00308ce021ca3985e30262056c3bd903d0b31056e098800308ce021c23285e3109a1cc42e5800728e60e442c985dd0bd621843c187b501ae440c1f0875d090219e42248a49197e4e9c0cc83bf209e07d46c783fb03aa021414441318006119c04385e30b96001c09894730722164c2ee85eb10d2205442e87f91b96056c3bd83a906be0c1c2d38fa286bf11cc198940082b7372c00394730722164c2ee85eb10be20fc06b84ef1856185460740878262000c2e58007010e17742c985eb10ba21a47ee87f9102a36640ad83a90ada2cdc5968335135e2d2c0e68b1a82b7172c2c985dd0bd621747ee8d9908ce178c0ad877b207a227459b415b8886164c2ee85eb10ba3f746cc821f02b619d459b40878006119c00385e3010e1dec81e8626810f001c001813106be172c2ce83e10c3a0e4422f94e7010e07345dc40878b96246404385df16660ca4594435f87224cb41af8627985a0cc4654435f872203b42ce84670b96178c1af861d96ce43dc638435f8daa117c12e8881109a1c1c39e80b506bd16660a08fca88e71124198832f11a626fc23989ee89df164c2ee85eb10d2205442e87f9089213bc1378481080a0cbc48089fc84df110c076826e89df1124277832f1a3a11cc4e044ef888603b42cc823482b7164c2ee85eb10ba3f746cc8869102a217c41f87f90892234c240840516362d0c0ad89011695056e221815a87330cc41948bfe867b0cc45644131867a000c16985cb000e0e640988b030bba22c481f8ad28263119c2f1839908ca213416985cb09de1774a4b885f10d21ef440a8ccd19ee496430e8bcf026240f465f83250ef60efc503461d85a6172c45844ef88ce178c1cc8465109a0e4430e8c2d207a1b943bd84ef1b1e184454086bb1ad118761948c0087330b4c2e583990c3a17742c985eb10ba3f746cc8aa68c3b2a8c2ef88ae8733187423385cb0bc6077c1cc949710be1eac3de845f0da23334a738b891639187616985cb0892187443b85dd090118760ef856d86522cb2277cd6f0dae047c31983bf04a50ea622387e1246d0cf6001800707520cf4277452796d6372c619433d8b9617742c985eb10be20fc3de885d08ce178c3bd903d0a4e2b4c19e8c2a8a4f172c22483310c6a2c22277c39119522c0c996852b085e1e6461643a98b96149c2ee85930bd621744348fdd102a36641d480d729ce2a9c22f842f24b22d2a1d4c5cb0bba164c2f5885d1fba366443488150ada372c1d48ad309de2b8a1d4c5cb0bba164c2f5885f0f7a33dc1d48449181d15b640f8aa68a4f0e445818399265a035c616890318a513be22488d28753172c2ee863487332d9c0ef8b028007000c29680070bc60e642c983a8873304d41cc43a98b4e3c1a18dc43b06360f941c543a788760c6c1f291e88733001c1c841c986722cb20adc93f16c1000e0ad839902b6000c0038c8b0b26072447b83a68393172c395415b82b607241d48593000e) (ReplayFast.packedGroup 6 0x2b4a0a1c08304d2307a082ca530006305a06bc667010609a406b8c08810751cc08282690106050c0ae89e7128e26d20aec1430106041413482b9135a17740ae8317128e3f9c8948199155a17345c785310bda21744238b8b0bba4cec3998c3882bb050ca0a810504d231120a1c10502860e240ae89ee8713050c08282690cce279a1c2d3e705790c6e06780cd17a9020e08289f1020a09a40418a5d0cce0ccc5304083820a020c16ac33318b1020e3338083020a09a40158b8705aa0c5e1998c4285ab1194357856f2489020e08289f1020a09a40418a5d1486199c1968a6081070b54082808317be31641448ae281070b54134810508ca199c5e98ad70b3a4e4c2ee8c3f273a30f4041852685ab0414134814312f2279c32586948287041413481430cce3112144c5311141080e571939317bd05760a1832d1389050e199832b17b9041623288d9020904b681a84651af60c5c7e98d76820b05742329011051209a40ae80d7141252f41c885910bc610fc23282210ef6213408286df11e610840a1939b07d204b4486414388ca088421f884d020a1b7c47984211b1e40c481a812d121a0e2410194a50d9e050a144c15d08ca404448b415da8e627d40ae828908ca3f6c51f4289851210e42838384851311947ed80d70872141c01584db05120c6c1d3816b05aa2ae2144c02b135a11947ed805905122ae2283c46510a200aa1c2c8fb135a021c42f883f070a0c6c1d3816b0e424dfc50b4385935a23ec043885d108e164c2ee89fd142e14ec13243458bba06941b085eb10be20fc7fd8a8685ab1c842e689ad05aa4dfc1998ca485ab26b441f918e8513525c43087830f6a217442387f90bba0a24298834518da2e641f882d4868b10e422681a30e6624743c6890126761c840b5834517660c361f88384851331d41448ca484cb068c399856882bb035c4fa830d02ba2604196897482bb088481a9129024e0574132819913a626644fe859d086a0f649238a1682bb10e41a483e50dde0574a1883171af622049fb430d81ae0c32132d035024e11949a084390a0e0d0428583e504c90c36195830c93eb245c02c80d70bc60da23aed1990eb927ce2cb93928a17115c47242d5887209c416a8421115a0d2c28582f68a0f50ec2834527886a49e492344078a620bcea19939484d351cc29341b582422364a7c8413035e06d4211840704d20bca4cdd4b915590636078937b031925de623800314c525c6090940292d729640ba8c2a910b25ac2c9888492d729542c58a5684cb11949a0912903aa461c81a84412986099485349198146055a19ec329067922de1948331180d0bc67f8935301ce036c1784527916e303c45b89e3116e246406b823f0676149a4b0c5c9185522de45b893d865e27c249cc5cd15c52466233891781ae1662481c5910721238e2c59130918714c42968a7c916f035c09843698ef609ca16ac271087e0e0467a816b0e420b521b3c5c9150d0b5e3579276831b03c4357914d03190996110821d05ae109a12fc36706d209940b582c504be0852400cfeb10021fd207cc0a1040a03e2458d327029f1efc0a748afa3fe133a451c41523d9076600a801103b1223678b8def03d6398a443ce5f1ca207946f048838102074243cc0a5013200b243bd49b1f21218e0af90b6909f18a4a7c4841a0ca0f0235dcba10d762eea3efc1db0fbd15662ac856303e5161e25585870b7e14f42a292f8907302542d18a88905302bc10541bb837606c40fe481f8d1628642674359815e055a178c2f10b7241fc129841b0232216c1ac8168903b082c05692a28fef1b6430d47ef822a4e823f4c329170100ee0b981f3007603023f3c12311451f860568fe8807700ec3d846c1a10615ac90987c90e8a1b023efc59513791b063f8808a8a1f136c360850e8bf73bcc3fb85fa8fb3048ca10472787c21c9a3b5d07b080a4c5a20ec41d01421daa0cbd05f032e36423e8c0af1af90d36210834d19851cae1f4872a823f0b2c08f47bf823a00b23d5c1bf293d1e666a181568f23048ca75441d91b253e420e81af036a0bc40fe93268ed753e409081af036a07f40a645fb8866519a118c23126163bca167c2cf241511861fa8fcc823f53dc4718461023e06bc0da85fb03fa20ba38fc2950d2e230c1f7871e8ebf0254016472b869250a238fc11b022a543c016470b88be3de49288a470ee11c0e26991530c7e14220c0c181031200b2374c19925711b461f794628d97142443c46c784e20fd46af46bb86622e02356c2cd264d1a9e2d1941c8d370f5c441467b8a7616343f6467586522b3a336cef326164b8231ac77322f24c7436a90d50c4f12f4385461d8b3e132a30ac72d0b3e16e42dd879f0bf113f627e869b14ed13f619887de89df031c27e425f8b121d7a05ac77308be44043b7825f0e721cf4365870d016a05120bcca8f02f2258451f4183888234c40c1842304751266520833512ed11ce22a812329f9103613d877087730d241c443a982361b9469c42ff879e220a176c59f23f909be3798f2282f32a3c0bc8a910eee53b4527832d207a29620bcca9114f205e45488a7904de0cc452c42e5942a108449e426f94f24cb419d89828317087c22181ca82570ee46da40c188e633da034c61519ed00ee2d5879080571a54001803b005601a45078c7d0676035c64d402b8d2a)))) (q (q (ReplayFast.packedGroup 6 0x3f7442e92f1213e16ac2f2863285e715540d2836104eb1b740d58a6c847b00240018289010628b411e8fdd10ba276c543423d9aaa36344bd400980060b5c14480830056164c21c855505e611440cf80390b5627a4398827508a6002430f88c911ea01fc0e880230446371c1f283490872171c1b08dc1047909d617980390b9209d463642f388720bcc18b8b61010e217c41f8305127e2c6a182c317010e217c3de8b6107ca0d2422c802b087215545968725154e087c2ec83a327d608f418287ce847b08f4853861901790c1610f83490e72243481985c485e7164c2ee831716c20c145a542d78106000c17982d7145a2a1c48388f714d90b5e17980030512020c01584b30072183c01c840705ae0d82259c47f00560c5c043885f0f7a12cc7ea8b61277a2a9a259c56d08ff2d5c4cf803885e7000c144808305e611fc2728a7888ff12cc23f889d06c200e2259c47f11a2278223fcfd500550bce001828901060bcc27e840788a226cc7ee885d0072276c4cf832917f900260b584510bba155401c819f0b564f644f483cd0e6249446cb8f788007002433382890106002406184b3221e101c27380031519101e5b3850b08fe22f44d680f108a2101c387810702a512ce14480c319520cb4600447fa6860e42203c5e313790db69c88ccc862305540a9809501d506f633f818726a6036c0738423174e025410540c38012443c0de80c300120a2400384510bbe0c44a82810704963f7442e94ef0b3a2a1a188c00726860d8422882c78e1e041ca8240c380120a2404180c284e7136c8d285050966081c8d840c388b2016400384750872136c061821f0bb2409c11c846f06da419c28240c3800e11441b084db00b2541406181070f3e162438741bd8012443c0de426981421d7a082c5a3020a02bc1ac815503e717f410941f196d626bc5968407154d030e2dc85c1018506f600482890106199c0de8a2d04e6001c23f8a2b08b24d0c1cc8439165a2d840788fbd02ea541443881070d7e1b6c634860b0e6e364c3658587058e1c840cc82690bd616c42a8883d108a1f943dc87c503e207cc9dd8085079a100c58d831104e24f4a134c2c702ea217442f88610fca1ef441f87b52776154c0f881f30806122c04283cd062209a49e98b1a88ff001c9a18aa684e70cb45b541bd80b206f45968b6b135e14c451688a1154d06f602c800704e62dac51689af169614c41ec8b1b07e23b62004c1bd0512002423f450b805629ea029c6d5220a014c384873704b5141e2cb8bfc89c702ec01643a78b2e2c9a1ccc5cd0b922a821b4c5c919490c5e2e48b60837b06f46548289037a0cc464541bd85120da40de831707320cc41d385971949126608381990d4d0e9e2ef8b090b9a29442f581070043217c3de8021153d0e66518828908a22bcc2e686dd0e1e066408395050d4e001a1c5c59715f90e262e685c915f9034e069817b04550da60418289113a2d5a18bc31706d202dc65a802b15160cc45394317862e0e645f5832d19110c5e18b85a30aed0da665a8317816e001a179c8890f8d030e26d9505095617149f280c285d72c8c54e8c2705e506f60de839085130394607415d869211040c393530e9e2072082c5a329610396082910f05120394041815d166e307c616810505d6171c2e68ff115a50bae22586dd035623dc60a415d820a020c59b85df183e112c0ae8ad30ea20f5c3ea8c1482bb112c2ef867f030e05749a98cb512c2036c0738423179e2e9c04a842d04160f34130415d80b22922072c0e51ada020c08280e5166e177c60f8c33185a112c0ae8ad30d36299c3a88c1510be0cdc1e687bd170a2f3c7e8843f04e205ac1c5415d9866307c19d89e3196a0572072c10501062cdc07282898b2e30aa072cc33183e177c33f828901ca30945388ccf10be1ef40ae843f196a2e1456983f5015a09c46968a9f018e243a072c44b0bbe484456985cd0ea229441e683d7066e041c60a8b85179e0d240569325053210fc072428980b205720dec0590b3104160828c0e82bb307c6198337179d0416041810514b205740158b37268606f20fbc77d0f3906f62ce85df12c217ac42f87bd21ee2b4c6158c152776100ca7d86dd037a30b20aec66703ee296459b828902ba01644d682eb08a63f6c5c242eb84ea067c0e98c1313ae14c4743415d82ba2962144c28900b226b46e088850bba25840b585eb10ba217c7ee883f166e355460a896105d61c8428c42eb9ff630aa144c28914b109d60cf859d04e90a262ce8459166e177c2ec821f0872258487b85eb182a21741a4884727d609cc2f185e9033e0f9422c8c2b170a235439885c5119249440b3829903a109ce10f86ef2492419c8134133a0ca5222082c083020a04cc0fbc02b14b104ce60f8a5903ee04cc59b41f7888203bca65816b09c62cdc2ef83e11856172499b8a5110c2041c3da81f68267077c56941058512041402c800904e50416271810500121b54882827302663c7a082c10500561262144c5e30b3201641b4426985d60ba428840d78b9a4e543de885f213d020e134808301ae303c9e88c1e81af09a404180d70736307a0a1c43b28d5035e0418c0f0286035c0418a59005610e42f182890bd2192c0ae8ad30b9a525c42f8861107e1ed4615896b27721e3439083a718290a2602c943b02bb278c6198bcf0512) (q (ReplayFast.packedGroup 6 0xe2622585df07120f743a843898bf617241c4833715890f2e22f83ca8c670084a01808f0b1218cc32e8a670406168c5ae465d90be1ef4a248b5f066e2c9a319c08f154a023c19b8a948043162431985df004203944cd4633811e039458f833728062d02317c44b0bbe10ac84040218b9a00822fdc44b0bbe10ac36e826103320f3c19e4021804217aa2bbc0e511dd0cf619e85770da2283463a45778aee2aa22f4c2c107f10c2635b85ec82bb465404140d7a5ea1ffa047c08f297a44a47f3819910320c2406b839102ba40fc2ee8c79142e30ac64a8c6d0a5a0d1c22685e88613023c40c912903323f9c23294bd0442039481f8083025a1ca406b83910c5e17ec21e8667084e38342c585dd0b920c24319852d0bce217442388d506561ccc5f2463398d6326c39985310c650c2618489d28c5f020c0cc846504420394317843d084e383461289e3182a14b439986338e463ed2317c4650bf7178c426873111aa40a443089da81af06d4047c08f0bf6035c66a8c8481af51cc0478a1707222bfc06b8bfc8bf740fc04794730bf6273419489dc8bf70cd41978bc6811f023c81f8083040751243de885f0b2e24ec3f6408f811e51cc66a8203207e28cc4c84203a8e6023c66a903f146617ea047d47301ca023c31783910bba162c4ed885f0f7a5124101462fa07e020ca398fe70722276c430878315ce158e39185628c3f0cec564408fa8e6286c4ed885f0f7a039404789988c1f0cdc4f74605866e265a2fdc9890652262a2f4c59107a61ccc2f39509073d15b640b880c8ac70f4c3fa4371868e0f4c2fd433d867a1812181cb6b0a562d6a179c1d91ba64114081415da07e020a072c35705e6020c072856306ae0bcc001806b0c1e16441b8856d06ae0bcc07284510606000c03586dd035617a40ae8c6306522f922f4cacb06522bca1b8c56d06ae0bcc001855501ca17a448183708bd3267c2f2c32f1a110dc61ab82f301ca15b46d28371141115b61ab82f3000616442b6835700d6183c17980e508a20c0c001870f0dba041c0cc81ab0bd2061c5738439257e187ca4493330f5247e22b6c35700d6183c17980030bca15b2307d17f06c117962aa89028adb0d5c03583f305e6039422883030e1e369436e8107133206640c38ff1125615a425f90ac86070d5c179808301ca0c0c2b1cb2d06522d5c887806a86070d5c17980030b220c0c1ab82f301ca11442f285cd000601ac53386dd10be06640d587bd1a660ca40b585e918c6117ca73832d19210c0e1ab82f301ca1794001855500d6183c2b6834907d223dc2aa84510b9a158c36e81ab0ada069c0cc870f021a042c181460f86ae0bcc00185550ac6039422885cd0dba066438781070bca177403585e902d6037c06387968bd30fcc414430388be0f1439882270aaa158c181885f0f7a041c2e681db0bd22a7c19880c7105e2de22f4c227060621843c1885f0f7a217442381070bba242c5f4853b0aca127c1f190fb17cd0f8e42385dd0a7615942e680d30f02200c41283e30eb917961ab82f3000617742aa80830bca531c2f49393135d17a61ab82f301062cb22f2c5cd06ae0bcc001855501ca01ac22885e506920fa42f4860f1206299c36e885f03321ef4699832902d6282421c88aa8c1f24b488b45e98b9a15542b18da513a5179622885cd0aaa170448186dd035627f22e0c5cd0b6316446d245ab95ce0c14581456d8ada30022c3cc8b060a318a2bbc337156d15be64581ab18c515b61828be485af0fd422083490d2e0b5c99c91e3005915a610a820b0b12236a179c2f300d505761f4815c8ac716444b745538a56516a2a8c33715f9137e1f18dfa86ef06049f9434d8b2e2b12181ca6713b62b12179d35105e50bf619a8aa88337066c3558b2485e724dc52242d7844a264a168c70f14a2113c63142b5909622ca148c0011d0e158c77c406b86ae002449b8357001240f438b806b06ae0ad400440b986ae002449b806b06ae00240158291135a164c02c85e301723fdc2d38d4a8523118c89b843f01e20a447de81ca81730d5c00485e301722e22148c43f059603c406282f305fa1c74148802c817301ac1ab80b9001101ae0358357126e002214dc45b0536344208ac5dd0fb20e42035c06b0056197c035802b13d60b5c08a909f145a21747ee8d55259229b208ac02b000e2a3206fc5cd272208aa062c2d1022a137c06f80c48523046c1a6406b86ae002481e8357001201ac29381a480d70d5c00485e300d653a43bd406b86ae002437282d70bc621c41bb85a71e321bcc2a885a723121b94181877b25924d640e992cd0c22363c6d48e891e2a1ad48188ec91e2e3c6c035862f052115461ab80090bc63f643bd450b8a165412293c6e510e114662ec86bd06f5142e26d865c8a0b511442f44fd81462b92272ce6b03d237da259c4350b9a08b2203c6830d1205121c1c8df118625f21bbc5e30b4e26e213bc277285e254a1a2cb0906722b2a18bc43910c90bce165843f11510b5e1ab903f001109d61a08234847b173451440098512000c16b8009047a020c3498a2d08a20f941a484390aaa06941b086dd0e1e066408394890c3e24340b59147068a0ddc390838304f24a6c13d423d847a0024001828901060bcc516845113d615540d2827485e7002416b80030512020c9a18a2d08a20bca182cd550356) (ReplayFast.packedGroup 6 0x1d5209dc01f011e49a200fc0050fc6105c9b3817f046e03bc99385571161001600f800501ca04dc6224139987e0c1461a41378406321200fcaf3000b007c09c81370bbe0014083844b04963f7450580e5034227c200fc139011e007c09b808f01ca04ec58f82dd0276023c1088b2b01ca2c7c6638b211ae22c2a108c1390276084216ec80f0f7a51245934211811e0cec4ce413b827204dc04780e5066a084209cc0050272177c083844b04963f744068123027642cc7ee885d0bbe08b607294ef17ad04ee225832921660a2209cc137011e039409c813b163e080c593413b811e18cc1018329166104e60918004826f001408380e5026e04ec2ef844b04963f744068139085a0cd448883dd131904ee0478137152a0cd44c24137800a041c07281370bbe112c1258fdd101a42cc5714139a1662af209bc005011e2a540918329152d001604780e5000a04dc09c85cd045a04ec59189c917ce2f4c2ef852d061104ee0478005026e04e4116810116ae177c50480cd271e3824296813b01662e6a116d4030272173409b808f000a03941168b2313922f4c5f785df0a6217b442f87bd28922fa2116c139026e001411685df05ba4e4ca82890285bb03944f38203140108b609b808f000a2d544d2853105d504e609b800513222b0409c810115d214b40688e1a8273500c0478137153a00144c88af111a2358ca108acc826f023c00280e5026e173409c8a0b045a066c54f87bd101e217c1978335164a2c7c58e852d198e17b459085dd059351c41c8422d826e04e4a01808f066a282c55f4139826e173400280e5027208b416e89c5067a1b548d082c885bb08b400280e513e20ca44f18d6f064a2704398828d052a0e744fe42c9a13e286a116c00501ca08b44e28599064a46244d8828d0e620a541ce89c6845b00141168599066e0c948c489bf051a1cc414a839d13f508b6072860e827304dc002822c826f023c00280e505ba04041a6835b08960cd455e8ac30b9614b40ca82c9157604e417e8137064a0abc1ee8e1486b70cd454a434d800a266216ec2dd28060cd430f42dd800a2624a018604845b023c07282119342080c4d441a18f760086a248a16801b0f7451c4005800a32142cb8005190a00140d085df11a217ac42f87bd01ca00840068af28043500c01041a1811e039432e4021804200140478c850b2e2344072865d0342320c5f4832d183106862ef85eb10be1ef407281a12892310c5e9832d05110686560865f15e10086002808f0fb200842cb8b4f15d6320c5f481a118ed00863ec800511a2023c07285530bbe17ac42f87bd00422bac2598be880430014468808f0fb2154c2ef85eb10c21e0c42f87bd01ca003456b8ae923121cc4391875b155e0f4c0e68624801b12cc355400580421a4c002800d04221abc1018bfc842300341a682030422500c225822d06520e2c610422d88960b7436b822c85bb0f3c5978c94845b31b492485911941084621785cd0896177c10d80e50ea21b742f583cd0332217442f87bd045a08bc0b5835b06ba0b741088805015a48746b5434d801a039462780e50b2e10bc2e6844b0bbe1d4436e85eb079a066442f87bd045a05ac10880ad17210036a018601001a0d34072862f157901962ef9080801b500c300800d14ca18ba006c44b0bbe039456d800d033209247ee8064801b039456d8389001a18ca1c4c9db0d4e2b72006c0e500190cf62258cc080cb2174a77400d885a21a440a8aad0da248dc56a40058d260084006860100ca0cf41c4800517f651243dd87bd1fba217c7e789db033250745ff4005885e177c09a853317e6244c667852b10ba217ca6283311fba1ef40028fce8a67177ca2487bb0f7a3f74407885f06623f3c6638ccf178a2dcc0cc86d117c50e260108693001a1804032833d08960cdc1c48c9307170f74597438980ca1804101833d885e177c072833d17aa2f742a88cce867b177c07286b50bd60cdc2cb8c4c80cb177c2bb806515862b24667885d10d23f7440a8fcf198e0cf2032c6010aee17ec19b838a801b1a4c01083890d6e00341018bfb0fb20cc45e3400d80421a4c1c486b70d2a076c00683370fb20ca46144005845a0014117400d8b9a139c22585df026a51242c587bb0f7a3f74407885f06520cdc7e7824b198e17b4032853310661e8c3d6800c8d6f1a5407286b717ae162ca828bd88d6f1a5407286b72a0a164462446b78b160cdca828c508d6b10bc2e680e50aa3217442f88691fba1ef440a8fcf045a24440cc816b079a22542a84695885e173422585df0ea21b742f583cd0332217c3de8857045915465b78337171d0e2634983890aa22b142c59505158d154634985510b2e0e2219ec19906790e261c485768c670ca41444021811e03942c480210c021a5435b86330bbe17ac42f87bd0d691ade34a8af28d6b12cc5f486aba8922f4a259cccd096631dc0be8c3a8aa72a745918b4d0aa62d5234ac0210c02162434985df089617ac43488152166162430085df01ca1a5435586af81ca2f7a355c5eb10be1ef46668c468d2b03945714693811e1a4c34a820316c11a560478aa68d2703945a14021a80600844688589011e039432e85df0bd6217c3de86930d2a5124642469581ca3112349c02115822bc43ec865f865a2b3232eca9d0c672cec1018b4e8043162401086332806))) (q (ReplayFast.packedGroup 6 0xae0ed802a81c7118c18a409b88420eda047c11f0105003618289fc800b00345fe808f001a001422c892f16f5023e047800d0d5e026c21985070251026e0068aca811f0684006c0050cce023c6528339001a285c047c17101ca1ca404d808f0b46201c0d4408f811e026c0028111087a172400683910b1636940718c3326be2efa071c339013703943948111001a00147fa90a90422168c04d86b924b63eea04dc43d0bb208dc813823901c605fc0168ba701362702108c00d01ca27c4047800502220e4413981f38c1a27f2047c00d011e26bc19c8b6a822304442ef81f30422080c1a281f2842303944f98ae283e7039400689f104062662088c00d011e03945a18431154e4df408841a9867231620b8c667000904a62e4817d04bd04462e4817d04be07c200fc1b3037e0d52006c005001a162400f80af29d6055c06483f7176504160f98214819302bc0f994b0803f165c006c0050cce03940478005001a007c394845901924d0c49786b917661c8c2d18fbb177e1a7c5d640c9801a0014088808f000a0034072801f01920d8408283f7015a05c4094417b82aa17f40ab417186c210c442f88610fe205c43c1844f04221c8c57f825f02d615a2082c00d011e0014072801f01920d84094885f020a2eca0b8c7bd15ce512463641058f7a512455c40c996360fdc082401f9686313c333845918b2007c57180c9187204461f68d07082a38f2064c44f0b92177c4998135086a097c2f586dd0e1e05ec0b8885f03521ef411780c90f021e94196811084c302bc2d194eb02ae02ec0738ba7041a19c441c84b1093a1a14269425f8bbe14142f5421187a60d1c12f418596062bfc1398ae6801b00143338005001a11644978211030a2ee45d98005087a38f41398b9884230034002808f08b224bc58d4185801a00140728459003f24bc5c8400d801a139c35c808f01ca084400f818505022bfc584852b0e521c8c7d8401f803e17745b3401f954e172c2738303003e2d82108cb4315c606162ef85cb06d9007e89892e0801b00140069343003e06145d4819588b224ba0c2c005268603940c28c95000a4d0c1398459125e18345ca4185a686311a00fc005001a4d0c0478b5a801b001433380e506c2023c00f8431027a177c0068aff1606023c00280e5003e04f41398ae7030a2c2499983ed25ba4d141968ad2830b0614584832d155506163ec8ab0827b2d841018aa680cb2d9c1b88b4a803f0d845a185df15c610d4006c5eb10be1ef411780c706b100160068bf1001a28c4006801f1b6e001404780e50bc609840328a090e5235341088b57032a307c5d280b31ae2168c701813d05a10196130800d003e36dc002808f14122d5c0ca8587183e0ce46488d7117490016002800d1461001600680e50e52353478d85a30bc600340728d4d000a1ca479d877b04c2007c0478065030a2d5a130c00d003e31f20c2cc8b190a164462280af0b96178c391853b0daa09cc631845f109a1cc4130816b030a3fec41e883f108e22442b28757093e19e4457870684c302bc130874f04160fbc5d242738e460f4c400426190562e92108c6b90ef62eac3948d4d1f8d06ae08e84af0a4501962ee85df16a100360d58065003e039400686af0b96112c2ef850701ca440c840400d867e2f545f985c9001906ae03281a1811e2cb2032c0e50356172c0d08211066a27c47fa8064834306ac0d080e504220984216844b0bbe09cc1ee8911101a3f7412582dd820e52e2139c5cb085a00345d942618b96112c2ef842d172209cc627859714a209840838329079a0f5c1449463187109ce0cc81bf113608b61eb8c388423068404780e516862d84394937d0e46168c78d41ab81ca023c00f8b5b085a31e46238c95001b112c2ef800c8277177409d41a1803e03940d08c7903560e441948c5300ca1e446b641ab803e31e40d081ab0b2201920d5c44b01ca16443198a510dba041c0cc81ab17221b4461c4065885a112c03241a1811e2d9c072808f003e2d6ca638db90bc617742f5886110d21e0c40a83290e522d0c5b08b37198e4db43918b1b08c62d2c39881a107de0a5436b91c283431ae45b5877b0d3e3f1a09dc5912101007e09d8bf1003e00142ec821f011e08b413982110276007c0d08390845b001411685d9043e136c8c0853d105a168c25588990f36038c2ab422d8422007c1c889db027608b4641841f11c108b64ed8a008423007c00285d9043e023c108822d04e7460436a926d0a7a425c139422d842221744238fdd0276007c00285d9043e0e442ee822d2302500c36a91a50a72041c24f824b088a4914398841f0ac908b609d808f16ad0846108822d10c21e0c42e8fdd0276023c07283391886126c6418705231251c439187310f1e3182116c211003e04ec002808f045a0e4442e8fdd1aaa176410f8339093631844a08697174508b6108808f02760ce45aa4211803e04ec50441a1933e427a09dc13b003e023c0d082eb05fa177c225821108fa08b2108c5df089608444068fdd05b90bf61758b2713b60e441d388e10ece2caa175c85d1fba2cb42ef844b05bb092c083833b2806301a116c5df013a08b2108c44b2166039419d8bdc834304ec00f808f133a27342ef844b03424e2c99b41a181ca33044e2413b866a04ec00f81a11fea177c68485ea8343112c0728869102a) (q (ReplayFast.packedGroup 6 0x14c42f7885d10c23f743da822f22be363456983df0d92370209ccb09186604e45b541f180b20e448af89af13c6266409cc4511b820f7c0b58f5880ef01dc01e8667027207c4298803d0056176410f912d10be20fc0f991810a72247c61541f38a6200f4896885f107e21747ee802b0bb2087c6c691810a72247c5b041f1807a00ac03b85d9043e26bc2ef91810a7207c43308a1683e3217c41f891f142d04e66198b6b14421144084859d06d21c3a03bc03d0cce04e40d285310b3a44b446281f110ba01dc56941a5935e1c444cc4139807a199c085cc0716122dac51085df117500f601e839b021600f4041834d0cce01641c885dd03e63f540d08129034a179c4308783150e158c09c41f3821600f406b8082834f199c548410b807a0d3415c803d069a251c085410d957224d45d6410b81062ae41018bb2807b00f452c810b05fa00f43338a91064e28b2085c03d00120c0a01ec34d08b200f44978b851faa31e422c892f0cce042c0868d63163504365b584ff1935042e0018059072226bc18281f2807b000c1a680590722199c01e828913c630cc56985310b9a08b4615403d869a00f4001805907220ccc1ad403d800626644d788fb00060d341af89f107e6114445c8059072210ec16c845908ce427c182859110ba217c43089fd0e1e1b743de883f0f060d24083810b021a06640d383c507821cc41b6816b0456285c29d854f07c600f40fb436d86920e049f9827104f61ea431182ce86bf000c1aec203142d0d6e001866716122dac2e08a20869b00141a686671522293c19c839b13050d360028667062a0d6c1a68a5886b70014516434d85fa0014548832793060d9c6b14315800a0394181c0d714c50bf69a180d284bf026c193425d90ba3f746aa8c74849739fc5f3407b8442110c9a0894312aa01ea123c33306722db211ec07303a108b62ee88e3289107166318c85038a29e20aec7d901a5037e06f822d02ba02e40698b43047a2b8c8ba8c4520f61c9c21484f8847b067c05c85930b9a077c87b8039048e311461c8289020e0d7a0aec0d302ba08b606987d901be08b48ba80d3012208f423f8c1e847b037c11680d3012225b4117c21116c108b606f822d22be2a9c4b6866715e508b64b880d28423177433085c90e46468ca0b4151860a28b206fc6670006037c0358a6281bf000c53c80df0856034c0018a2d119e05fa06fc0dd25be15c40018a5914f2000c11e833e81bb0244069c0030056001c546802b000629fc001806b0056298c06f80d30056000c06bca2904062a1a069c003005604a406e80d3152214ac06b813994da1a8c51f40df8cce0376001802b14f2000c003802b151a000c035802b14c6000c015812901a6112c215813a81a7000ca39802b1459030e30b82ee811f2d844ed8b6680071e44001406580460bf2001c00500ca023c088800321de116411b9011002a08441328c52800703742e6808f01a6000c84f885f0f7a019414484510b221b743878107060a030c002843f0bbe02bc2f18151018e2a7c06f816b02721dec117856e8273097463140d3811e0194144845101ba17340698139187e30f42cb870f09321b7209cc0d308a208b405780dd11ba0f3409c85970662313209cc42f08a2097c19885a318a1034e228822d01ba02bc2e6800503b615542c88305213e1c3c36e885f020e043408581a70f7a054406380f1153e30ec4988c43027214ac61e80d30f022e1c48d880307de137a116c0dd000a02bc12e8c45045a2372108c3051871023e0328005011e084422c901120822c3a108c065000a023c06e85cd062a092c59d8003213e217c3de821084970a24002808f0496000c1814315800a019404780dd04ba2d5c14485cd000a10bc224831508d2204c405909f00062d0a18ac3d710fe276459c424b800a023c06e85cd213e217c19887bd062a2d02032c0af01ba173403285df069a11440ab824b02a9097e2e6825f0dd21b7212ec6d504ba220416787070d0a0bba1a6c0050222037405785cd02ae08dc06380e912a209943de885f213e30b219ec0af29d6092c0ab406581ba001419e90ef02220e6c11b801504ca01945b0433da8e60cf406e820316be2cc41988b4e867f112409d433d815e0cf436a947316ce168c25591fd25f23f24381433d815e03740ab80c728e608c45b0424b820e031c125913912a10c960dc820c82ff177c225817e842300141ab808f0422037218ac00506ae023c06e85cd153e3f44063816b0d8e0cc458c430986623162181c331168108462e68b571fa22a7c0b580c70d8e2c6a06ec005029e03720bfc3dd29810376002817f015e055c0788601282a03a406e823704ca084420e94eb020e0c0c54e8acd15da11442d64303820e2a9c28d8a5085fb0fd40c08a3485d740d48948119035e07f49bd42d187d2123a108c2cb0db2048c9bb94b908b64d620bfc211000a10ec1688d2301da08d4494814d829a05fc08887be85a30014108845920822ae2132c53f147908461088005029f03b4221823502fe250c6918111029d08465798b0904220cc4569423786b205bc0fe40d78bbe164406b8fea845f0d241f493f30549084699680048353165413241a1870605e20b8c5d12771034e2e780d281871554061412993d605e208fc289181902e60ed80b880130d5c004400386ae000a088c0dd0d59) (ReplayFast.packedGroup 6 0xc50f40398106000c61880390107017404740398006020c01c408f811e00e44f18091867630ca047c1310071020e1978a1e80d7000c2d74059800601746474039800600e464292db194500e601c805925b6000c639827316d1016635192db007b000c5de40398006270c647400d80063232004cfe713f9001e10f8ad0800b110c10f93550db20b2c22d8f9f203a0a741a8825b05f1000e004803d000a0394035843f0006016400388c70105001e0028009126e001c01e8289065e0014072806b000626b401c800d135d001e01e8289000a0394003806b0006023a01cc00511ee0022002c039000a00f4041942312ed00e601e80050072020a015cc230b0500160698009000a037c001803d14c6314c1f0802a800b00f45a180d30122001401e89f11416026c19a8bde8137002401e897704c62b8a048c03d051224f4002803d000e2cec52e809b0bbe3f7442e86611879001601e80d3000a02445a140058172001400480590e35034e01e8007188902e601e8289000a26b405c832f007a27c205cc03d000e279c4cf85b11675026e01e800713ce363459d4077853e01da048c9f114162b8a004c009000e291203bd1890dca097a01ccdcb0009002601e8289007201dc0018009061101de01e8289026200e601e82890106001c2f180770006002459d8a5d0b3a024401c90f7187e153461a4091807a001c2e48c3c80ef00f41448083000e01dc05c8c43167620ec4f34077807a0a24041800700ee023e4d6899f141216c45ab407b82c6064a015c02b03b6035a01ec07b007a0f7c06c407b807a01ec015808f0122508c04d803d07220844615832f142d023e04d803d0056023c08a80d3045e2d9a069c42b12da112c4748480811f026c01e802b00f6176410f80d3089242cc4078813107e202c8c0808f0a7225b448f8ca081a730b44b68b368137001c01e809b01a62d5c03d886d0055034e01e81db000e178c2a681c4813700f40038c8b0422321203dc03d00f6037404d80d307b6036601581db06ae035e00385e30a9a0fec77387670ef5034e58181df28e62d9a03dc03d03b6001c2f183570b3a026c1c8807b08ca44a49ce83190af2213203dc09b072226b401e807b0056069419d87670215026e0f9803c80f700f4015800714122bcc462915f0a620e443b38c90807b00f403d809b14b24cb401e807b013629641658463000e29e421585e313060cec54886d7261e40749ba828d020e05fc51682b523b21cc41ce8a6d077e0a9a04dc03d00f6001c53c809b01a63f5406b409b885626b41b3833e80f7026c6e5809b05720d840018059072201ec215833f15a6080c615409b80f610ac00180590722026c06c81391faa04dc6dc413988560e6409bd4f502fd036602c8391085604ec2258447135e2d2c19d8b1b10122daa04dc09b0b921794615409b885604ec19f844b166d01ee003807b183e118c001805901ba087c0c5844323121b9404d901c80f7001c4cf800300b20e442c88a0906ae36945ab846501ba3f9c03d80d918c50376003813715e500f618a803d01ba001c002812994f2293c19a8982807b0014516800714f202742ef8813101653bc5434007807a0574003803d1b96001c01e8059021b10ec8c486e5025e230423c809b0395001e003810d01ca199c62c833917bd043607289f0810f401c0004007800e40fc01e4007800e021c01e812f0055021e0868391010e04a42988007007a04e4596912d10be1fc4a388b4b167a2d8209cc531007a16741ef912d10ba21847ee8783140604e48c4873125fa31b209cd4710079043604381290a62001c2c985ef10c21ed408681c9000e0f7c01585d9299a2152094c007005600f409c8128810f0434003803d0cce021c1c88b6b0bbe4624a3887310ad631d2043c667027a0da4043413d8cce2dac2ee843d007a217412e8fdd081e2efa086c0070cce0434085853103490436003802b007a0434094c52707210436003802b007a17748af85930bde21747ee8847154e067c67e810723121b9426d873106c614a2003c007135a177409e810d03e204a433381a10bda21747ee85dd087a00f45168151034d07c64ad803c800f00f4086843d027a001409486670342001c1c885dd0bda28b442e8fdd1aaa069e536840f147d04f60868fd50cce001454889d1149d0436333813d0c02043400381a1072217742f6885f0f7a260c514893514fd0436300803d000a10ec02c89ad0bba427c42e885f1fba1ef40d381f1154e04342d541f18f7a177401e8005087624d45ad830518d604361f692bf01c604320d3c005087600f44d685dd135e35544fe83ed257e038c4e0413d807a04bc09e8a2d027a069c2ef8983145218c4527413d807a0014097c2cb0876116486c91890dca04bc4608b0d052e253c20890710d62257203bc0e5000a290c1958978807b00f40ed800900ee04f4041828900564d0c49c8b43007211442ce82c718a504f601e807703b6002409e802b2686076c0c8872915fe05dca6b413d80564d0c1cd8711027901de01e802b00ee192c0f880830cce07dc4d683451fda1ef442f8837040632920fbc03d005601dc325808303e7457c1088afe83e301dc041803d0056192c1ae89988273084450b407780ee0a2401e81db0012199c62c89f110762d0a03bc077007a199c02c839122be164c01581f10272))))) (q (q (q (ReplayFast.packedGroup 6 0x4d9c6228d4d0e5231f40bb8e751a42006c73740f58006323c50485d70e5a169407a8a11016e04240018c8f2612017403b86b91aa504260018c8f0bae02dc63e81a9190a173c22085a5002a007444f872d191614ec0098b5714f2067c2f093090436087c3c28849021201e40aa41a989ae06aa084c53b267606a43988c630536117c1d190670ee103d6001816b00262d5c6458a79033e32142f08c8f1412086c2eb818321d635343948ea51d3634d40ab80ef18fa006e2e78306802b0054008801b1412108c05281568037004c5ab801b191604d40028a7911ea03d460f8375021238ea07ac003191e006c645801316ae321409a800514f2241c631845f11ea239c07a819f002a175c10f89410f86072207ac0030036322c0098b57191e321409a800514f2241c631845f033e23d407980f511ce072663e8c9100ee1ae42978ea08037000c64785d70bea000c2cf8c8e8027000c64791c70bae07240ef801303de006c11c84130886236407f82ac8037000c64781ef0cae07243eb801b004649cc17041ef8bae4e8c85192c1024e104c27a4013800632140e48c8b191e175c009801106f6353439481ef2746428c0908047145e28220f7c003191e175c009801106f63114073804d000a32bc53c41df9032136c2eb8f470c9e094c12b90fb0102405c11c41c98006323c2eb85f5206a11948948ab30af2041628e877080af000c6478157018e04740e480570b4a546462285b9020a077c0018c8f13862bcc62283f904621eac64541df8006323c4e18af30b4a031c6a184ab0462322a0e4c0030176060464785a508c22e920e2c0030bea323a0d3c63b231906960018185191d06863208cac82ff175c698415b811e0546001817f194e05fc0a8815b26e20cdc654417f82a20574a39800301b205fc0d0818d80062c1a0bfc00301b205fc0c68003066e2c146b88ab483432da417f8c7282ff000c0bf818d8cf6328a0bfc0030ce90576a398151066e05440ae818d02fe4dc433d83291855063658481858ee638a20aecc591686313c4838909187105460ae815128e60f745818b670f0e249c407415da8e605740a8818d030906562ae88ed000106360c68195165a2d841b88b4b0e3e2c6a0cac69b0cf631b45fe871f1765063633d8331185506160ae815115962a9c0c2833115a61c7c55c415d82ba000c6548635194d0576001815102ba32ac5838c05031a2da41758bbc831b000c2f0844b031a32642e9833c82bb05440ae863502ff19ec652415d8c6a2c220a8c15115c60574a398b4282bb2f7c629869b187205741988c0e82bb1c7c5c841518006315c31a8c58827b000c602410b8ec2094428440bf821602fa09dc13b055233747c2874d1f8904ee390885919ba3ee43a98f8682733c6c09c8f24817f054400180bf027600141c8877b0dfe4924a2c813d05760fe209dc0030e52526c0928082817f000ca4d87291e7604ec002839102ba168c0ff820501660fe44bf873f017e4d74451823882bb000c00283912936168c3bd872902ba05fc6b781878afa134a0bfc005072252f43bd86d505b5057600283910b46035c0ed86e71d1e37cc78d8f2509aa335c75e862d20aa1d241e4800110e61d8433e86511e65054600194b2827b1ca4a4d8ee28277000c00283910e52526c2a694591dc504e63a48000826f000c3948876825b04b40018db0825b000c50289cf0652277a06bc0d725b604b2098cbb30e462e42096c03d032a035a092cf0f029237ca08fc0031f01035e06b810b8bae001497d839081cb04c44f140d781ae00141c884891711035e0418039811e0cbc003c0031861001601c903f000600149b48c2f000a4da4003803901ae0b5c3954007800600149b4844100720b2c0928007185e035e1ab80d7021501de6488bf10d3e31f2002c07725b6001203bc039000a4dc4072811f000a155401c8077066a0cec60340e5800a324408f803901ca0ce45f8411f823e2824510833713a5047e002803901cb155403bc21f088607bc4a181cb003a01da002c003000a315a06cc00318ad001601c8005087a034e9af803c800b000c01c8005024a323c8ea8a1e800b020c002800328b90016001800518e652ec5b44005807200145c440398072034c06c9369181d036606c80d300724da402e82d481b3034c9b4803913e1034e001803901a6047c08a89de81a700e4069846501b2404433382b901c903660698465206a44a42aa821f01b2110490893530efe4394096884d11e6184c81291aa81b3000c069803913da0ae41958bda81a7000c01c80d901a611644978bae81a7000c0694115800630ba069c0d3185e042e0018a1281bf000c64040d38006034c62040dd8006312a06cc03901ae036401c80df0c1a0372072c00317b627b419c8c5481bf087c0698441030e0d241d183e9214e186405e935281bb000c5f6832b1409036601c80d70006117c06c80d30c1a310206cc443030e0d241f48cfa81a7000c06940d781ae000c61789ab120e27e206bc003186e241c59f40d3865e27b204dc0030d99023e0018c8e807300e406984a70136023c60f833b137630ca069c0031862026e047803901360cbc89490350f42129c1958bf08173000c437409b8072000c7f3912918e60664226834707a61ccc1cf8ca30ff2223c2b1408f93c6020c02e81310072020c2538a088107) (q (ReplayFast.packedGroup 6 0x270c58441cd85b6094c0e68c7516d61ccc1ea876a839b094c5108b092612175c161823902d61c9c5958329166a073458c42c3888231645b5823719490a0662c817715f9094ea398a20807700ec2d480c083930724129833105c109960478331000d072619683370391095623a945684a310bc92342378b1e0f6c0bb93ee846b181ca0942198baa4cfa0f8c205229d049e5268b5a82372b241408af480b7088c02d8127053d024e0cf81a31691016e02d81f1044610641108a5b023612340059333009a4fa4108817880b707c41118419043e088422a8093026a296c08d848d005e002c237804d00a205e4108805b27d20f94478405b80b6346468a86f702d908466858cb303ba3492049c41908aa11bc111809308f213dc7de409380b61a7410f809301e600446bc82830469024e1f280f30442088c0f893e90832087c6bc8211046e024c02d869d11fe496a108c2210486086428a8210846f1de497340f3801617fc212841900b61a7407941f188321154237812307ee016c34e8223044a109420c821f020e049c016807d03e20be487a82358126340c4d841f187ee0fb41f983cd044608942ab822109a2168c2d2813906460e42093c05b0d3a109420c8011001617fc079c91505f223fa070c45711b2129c041845701c241fc9a08cd5087a04d40938cef046a07c498d80f304a907c6070812708ae41fc6778a2e824f129c0938667038f0ccc1958250824f129c81f800681e7011c022924e81c30e6c1c88005024e515449080e103e210f4325895901e608d2070c457087a11bc21e8457024e071c1cd84a701c2020a0f8c12707360e44002845703aa41fa0e3d34103e1049e22b907f07360e4400281c1038e40641cd8391000a07040e3886702f2129c093924f12e6444411b42419dbe37bc0f48e62846f169c0eb83e503dd049e0e3839b072200140bc84a7024e0d040f741f18d8608d2079c457242e006483f40e181c2115c0798241026a0e440028179022a07be2d387df060a23f20adc15b04ad077e0e0881a82b70f84047412b86921b5c14a8cc512ae21d40958321035a4fca08ec68b05850446121819f04310356101822b066e077a050c5d301aa023c15a84471b91003e21f84271b8e003c074831880d704e434d82b480cb0474050814f02b6053c20e80af01420474035811102de08dc0c08065041606c40f740a180d61f440888ba7014203a40ab41378ef60c0c09b411d9ae601ae0358667029e04740ad83e9083a0fd40f7414d820e53aa035c265023a01ac05683f702b6250c0768443029a08d2035c265265a07c48d3830921de01ac989851683e309940f882cb0246398418e845b07f107c608e81f106110c9e51b8bf90de61be47df4323845a093410841f1a1de1074a758107045e0864108819703e109961f983f5265a0c220f7c22f03de0864108869b04050476057811102ae0554074811d04ca00b218cc41525dd03e60ff80f8862b076c11394788007000c57d430980061aea183c0030fd105e600181788453000c11443058006526a181c00328b10bfe00185b485fb000c42942eb800627e2170c00317950b6e0018caa85af000c64c42d5800614da163c0030a690aee0018c368573000c62f42b5800631ca156c00315050aa60018ca2854f000c5b1429d8006321a14dc003194d0a5e0018b3e8513000c5a94273800629d2131c00314bd097e0018c4084bb000c534425b8006289212bc003151d094e0018bec84a3000c6014243800628ea117c003176908b60018b8c8457000c5bb421980062c5a108c003172d080e0018ba083ef000c57741f380062b7a0f8c003175d07be0018ab483bf000c5dd41c98006306a09cc00316d1021e0438138838b10044a481ab91e2395a0d4c011003a53420d2c4e51dcd04267608f291c4e3b4c6b08f1281c737dc0ee8e6a816f02ec0a5947680ef307c00983331411015e2eb8ff1017d00ae39f802a80371cec37040158b3e436a009c1ab00ae29e46458c8528e62d5c0cf80b718fa00540098af3228e43ac69381c51d0d004e001801502d6015c53c8c8b0212323c642947316ae02dc63e85cf033e14ec2c4801b026a175c984801300ee1ae424586530a9e210c41880e30882060c11d81a909dd038e6a68e531d510056001805714f2322c6478c8528e62d5c05b8c7d003604d40718af3002a4c24009817f00ee1ae48688c451a9a05dc73d40e382ea397468681c4816f000c6478c8b28e62d5c02b8a790212321405b81a5265102de001816b191e322ca398b570bc2015c53c819f021232142c49329016e2bcc2e880e2816f000c64785d500ae087c07780b70a1d06962f0819f0b124d9c57985d102ea038a084c1a50211038e4838c6301ea100c22893bb248e307c3dd83cd1fba038c5d241c582ea17442c7853b0bc2086c10c84e912cd06960018c8b00ae29e40cf823f191e07142eb8c8515e6163c0ba8e5f1d12451c8754109a8e62d5a02bc0af190a015c0aa4059848634f4191401b8006323c00d89bb16ad006e00d81ab191616ec99e8c1f190a01645798451034a29e40ba81088357000c30a8c8e821332142e380f58bc2067c2c79381284e1d1c9ec401b800645e464740138006323c2eb81c50006323c50485d70e5a322c2d28a79002603d40588ba48027000c642801316ae1784647821b02fe) (ReplayFast.packedGroup 6 0xf9409942eb8b420c620d4c4430351030e13d80c283970fc40e5416d806e05b20d3c6fb034d068633581a0817f04d405f42dd802628220f9c30b03e508ae183822a818305cc227819d018216a436040c187be022c06087450d4906560ca941885af0b2c21d8455084d049e0938b6a8577367c1fd42ada1a61cb20dac707064e0b6a068c1b501a10a8637b86f31f1109d633b866b099d09be19e8c828497098412542638e5a02c40aecbb702ba2e8a130c6f90de109765aa8c8908063d62126c0271936093412dcf0b0df23c82126c6f50499094e37b8f2a849b3bbc78486f709e2326a125c26f1e1109169308154812b02544114243a96e213c70f422d860a0e9a114c11501b1080e263849d01de055a0fac1910e520c141d880dd1cd906de1a881b6830f061c12141f384ba0f3c13141eb890e4eea0e7c17304a5072e1388d2e83870cdc51041bd8676033c64d40d1931a034456c41b58636248a0cbc1eb02f1061e10183db04590376001825b04c605f41564003800603740f9412f8ab63c0208ec6f91f8503fe81f904c803704741d7807f025e061c00d923b01fd061e03f92530386059c0e740ff836a0ebc03f8463025e40fc8869049039e008c89b818702aa03fc0cb80fb26e217d451785d502f21ae492d888c81ff008c220851901fe09d20c3c3af023a41d4950818720ed06d609783af036a11646c59373104e06f411092df206a020c9508313045235dc23694ae837b0ebc22c8d8b00fe412c0e78223032e4a8418983970edd06d609783af07f5065e0aa8669010504be0ff90752902047683a83af00fe0474816867724e23e8481d84d523120c046c787410e3204bc81f87e7032e07640798391000a020c3348a2f0a02432a097d03d2312118c03f83af03f6074c823812f0fe638b20cbd0db207e076424e412f844201fc1fb846d242e0874829411da0ea134c1d781ff055e4acc0e994732879043619c82e0803f06d40328197087611640de811d05964364097810d2312016ca38873703960d5400f94870e3a176c1bd8584823b04743ba82db00ca0dc404141bd928e00f20dac065013504ce1a484530265065e03280d6823b04740a6c06501050476a0a822880d70edc62c401780fa0604339400f802e003a029c06b026a014c12b81f5018b031404d80d8818b04d415a8357017e06344af82a881431dd496e406b807a07d404782b507ae020c029825705b601ac06c80a1031a0314122829a818b06d416e824c8143036404783d7049501ae05683f5286a0fd4056811d04e204f404782b507ae05340c6819700d6028414d832905ae19fc0628006832f4b7c929414d87ea0bc40de813905360aa40a6819684970d1c4b182a8848b20ac0778260836b06d409c41f580a6095c0fa83f7007907d61cc847680a707d402982b5011e04e4125809b01b2091421581a30ada4962125c0530495091617b829a8117408404541f58cce0b6a029c2db0cce07d416d8245207a004c15a8007065204f4154890700a60a6a122c24503ea0ae40ed82eb022a0aec1ed949483eb0e2c0fa82b5048b0674227808f01360f5406c83470856234c250880d0b661fe4187839f23ae001a0fac2b50716004c16d82a1000e07d4194813c83eb004c15a82a1000e06741ea844703ea3f7c234829b101a3f7436a8245096a041c2428ece83eb0ad40ce83d5088e1014217842b031a036407682a90b360e843ff87cd0f6e09140fa810715350e8615a839f0e6200f492190010dfa486a150c3a1085610b406c82a102790e860ce83d5088e11a44068d6f0ff21cc41d087f687c70f7c62c43d38452119c3bd41f7822a07da1dcc3b902f10f2637986ed1e1503e604a80f88147028c36240c5818a33fc075891900590f16587817d15250f0674281dd1cb50efe3918afe850711ec14143b98322075a1dbc723194903262d28359015e03240aa4283850600f21d8c22d07be090a141c3eb26664d1423b40878e52021a024c28321fa01240ab43a783221ca40018e6687331ddc1c5c77505b50e265df91411759092ea398138819b034412580cd15d10a0662c817305010e0e16082c5076220821c0c68114390da686a85f686170f541ed82ba85ef0da407094bd02b60d8c185854d01720c1439483fb0daa47ac92982f7000d0dee2df84e10a12337a1b4c18d06c60c2ca5e825701b205cc21983050e52064415483df0b360da473a40dd82ea03721bac32b000d034606780d115950dc6199800686db0cac115436982924b4a1b3c667011d0d8ea398082861751cc04d42f79ebe0c2c7c641f784be07dc15c895f01bd0b9621f82fb05ca0bda1b0c3e726550d7e8278f550ee10d7678c8df103ca3a321adc5b90be90d461f08b92869b10fc1dc434588be10320e2c19103890d067458def03ba398a19fc3e1002507ae443833f03ba07ac744433f9bda07846f2433d82ba327a191c5bb0bed0c862dd85f486334d7497d42c395e20574580425387be3d62124c42f20f505760ae82da842710bc83d817882bb0b0c09a815d04260734513421385f205742178213049241ec542424982ea2a42109c7271521057617c81db0586094c2aa815d0bc2169405785f50b8e1a6c124819904260fa463a4249885e112c44d8249079a1f2469b821486071f7403342f9a8e62daa161c135044e0734129c2db1522))) (q (ReplayFast.packedGroup 6 0xf2003c03b000e001416d832d05e100460608e830cd604e400f808301ce116480882b1125e004489d904c80230074008807f012d04e600f808301823a0ca25815481cf00ec0d7903c8077039c01d412b800a0c22060c0c1003e020c058803c81b3239406e40c1800a007c041812b029a06fc060843d007a0adc10480b4818306fc095818d007a02e409c83eb07e20fdc15a80d90182095a05ac00505b602d409e41bf829a001413282da835f00143bd414d803e020c372861a8077001401d412b82560af401e40f9800a1dec07c412b8c82007c041814d0256116423784392586028c145412b829a0014095414d8c8200f46b980050ef64c941528136823f32dc903407580ea414208ac2c12076134a073c01f0299012e02580e681730d8c00fc005003e05e408a80b903b607ba05cc0b905b651c41b840b9822a076c16d80b908b206fc09288e507fa047c19c8333055e001c37281ae837f076c08a822d045106be460813c824b4b6c08a8729060a0214092414f8c8a42f2048c0e5065e0242086c225044600b2013c2e3004d039e028815681b706fc874409b80de036a04bc0b32a29023e1a7884080a716940bc403982ae039c0aa820d0ce201f41014005835e04343738053039e0014047813905520a6c2338039029e095c11b80d9012e00f2002c3670dce014c0d7846700720e44002809b052d073e0d7810d053a023e14d81390dce014c04782fd279a0a0c93d917501b2001c0bc81cf03190a760d7829b0552043409c813d08961b9c0298329000e00f46b88257046e4e0420480d8835f1b9c9368052821b06bc9ce94730136043414bc1ef02f106be3339473021a05e404d82f7035e0fec2d387df060a4c8a144d1631f0909fe2888707049909f6030926e84ef44cc7634027804e2fda0dec6ed1e1904261fa8150816b0cb4003407186924cb421f845f1f7a055c0a983a322fa01c405a827f04fa09c41a2827b0fba1c2c2a292050a82374205ac2fb087e3ef41d182cd02ae054c05a932d29da117c13b890f142a0b943228643008e06f400c85430c2a3444084949904c7092c0ae410982ae098c2f9810884c717dc3b0824b04c509de2ea81c721b509ce66b936f24c2133a134c51f099d097e058943484071334269863f0405017602e92db0bae338400983371801017602e8ca8848f175c0c1422b973a2e7c5578231170d082e5578b87173e2dc45cd866d173907d61df8ae283e73acc7b980431bfd072649081d50205046e08d8acb0d3e2bda0adc17502ee2a62097caff02e60256627817515c5019617189d280b316e4866857e8077072416d4039811e00ec01c80650a9a054402c87d90129016601d8039011e15340a883e908be213439e873900ca04ac36a8059045602b4097811702b640c481281031055056e3438d4e825f4a6c09783811a9d01661f4834902464ce49bb87ef00b2105c1bb412b85b62e240e44039807200ee0f9903f03ea020c09581f3031a00ec0ad829704160a9c43a83d2841719ec5b0415b82b61e1c4068fdd28e20e446cc81788077056c139828904be00eca38829c807716540cf91d7007507d60f98b890256082c20081f4841722fc0f9412b82b607cc04d932d0416091c01e86d707ce259414a8d3b268a09dc09542479dce0f9c01e420b8ef63b9c1f380d483e7023c003818d04ae112480182a8812b02540f98023022e0c420f9c18103e606c42a5826902ad07ce1f48349041620740568413108100e601c8082835f07cc0d7827284134d0c076890e81bb037418281910e52399a0fbc5d502aa055c03c80eb09b6088c8e0411d8dee04720e3d057098a055a0d7c1f305720f4412f41ab82921bdc0b641958cb61bcc163412d832206aa06fc10105961b8a05fd0091dc61d3478d40a7800253fc3a6874b1e29007e01c86670072007c16d8339027900e601c8135013602fc09680a703ee037c12f867b0591029e01e80a7067635c416d412d826a026c05f818c823f0c1410440c5832a1db2053c135018902861fa8086801b00344dd80a1207e047c89481af1fce494c81a8293014e521418d87290249047e09a88a706010286006903f014225a41238b8306562de2050d4ed001b40fc050801f021a047c006410d8dce3f9c02940a1a07e0dd481f810d026a04b417080a106d9043616d81c702190c6e035833b1a990c668b084a8858f0b1c25243138166021a163d09d058d0c3e996808286173b846f881e31d19073e22881ce860f37a476d81e51d010bbe26e80bd0a2508263948df283ff12ac30e41bd87460f9c7a2412fa5360bba07cc15b1dcd036e8b084a4815317840cf8fdd108e33f42b381070d41021e104803d104e082401e931d007a07fc1048239015e04bc06d81ff04120e4405480012252021c1f48733162102a60ff9129015e02a406d803d03fe082410283210bf20d6c3b080f90a4a0a7c4d14195932a1dba097c0db007a07fc10480af09820d6c2c08391032a4b348ad83e91fce15d478d812f1d1d036e01e8185015e27045d283cd041200f406d80af060e0e4418590db089617d42e381bd1b910c2e185833b156d0c2e86d8ae915e214bc783858d15d50c1e01e81ff041208e63e085f481f3437c8f083f881b700f402b82050bae08e420a90a30412036c1ad80f886032e8c4db833316f90bc600f813c8267) (q (ReplayFast.packedGroup 6 0xd402f80631d3e12f474e416d81f20644088805d044e05e409a81cd000a004a030c0f9005205e408280610402044407c8179037a04d439480b31d7a05b401a8e6f00c612dc73941bd826a089c02e81bf039a004a030c06118b205dc652406182aa04d437b86f503d23acc78781bd1e1200d46d0851f00c2018c762420f82aa00a4082813500d61bdc75981bd006a147c0318ef88403055409a86f71d6606f401a851f00c639c2014c10501f204d4373820102ae055402980bb041e12dc261804b0e1a1c1c06b80e7046607e412f802907f60a641d7802d0446147403d81350782018c01a8eb3058e195475b4035806a49943e991de84671ca49108401129204c47b882891e85083e10086e7020a03e409a820f046605b4120946112923b52120c667080108ce33382158802252476c420f903e0552106ce5d03d307a476c42018cce0802044c4f10111080610080530e5237cc9f18d4c840303e420080ed28d907e6658931f19ad041607c81050322035401d810501f228440c881f902ae108c0b1823302aa061c06a8d5101ba171410083fb08be29ac34c81230179080607c8105032207e40ab81551aa22844211816301aa08042e2851d00a6044402681ad1e163b7c18586f307c5080607c819103f2055c0268155003a039c10687070d161004100420d81f2064406a8d51040b147403d410580a607e40ab8205041a07e46a880f902aa09041a080bb07f638b403c802d075a059c79880d7020a1712106c1f9022203e406e839b037e05541a081f70176074c1b28102840b07e408880f91c3e23d41a0420192923b7a0fcc4c9098a081425f87290402083437381f8841b501403542058162052c3948131026a3ec47e08f971c661be491141f983f21ca4100cfb11f363f0417f8e4c83f3096c03541b9880234441ff41978de61f6a0c4c2010b8a44940b3814fa39a216c11e411d99ca18a402381de821746bc75d84ce816701ac1408e748143021c0cb408985aa4774674406589560192013c2fb004d0196053811d049a06bc2bf80ad29e60284263927d0166012c0288089145e0192050c11d029e042ca0f80a10999042e08e824d0afe036c33f80a70216155c266414f823a0624126858103f21334059c63f04c9029e08e80db035e02b40a780b3014e0a9c8fe414f835e029c153811d09aa08140fc828b2336047444540a7835e02b408e80db037202cc0a7811d03720c4c8cd80a6829f06e4189811d041e06bc056814f01b602cc10684ca81671c0465b80b3240d08362be813a83730474a4082a9035e41a4025864505ce02b493e811d042a0f3410681b901b6093433c84b90e0215fc35c873122b20b941fb8a2f121e282485484290eb2225c40a8911135d0aa608e91fc854f015483442a586b202ec0aa40038fd6000a10cc219000501c6038800280bb01740014247848e000a0ffc1ff0005014e0298002830b061400142398472000a0fbc1f70005015e02b8002802b005400142a3a3de000a14ec83500050a6e86b8002804b00940014297a30a000a064c0c900050a561b4800285170bac0014265855a000a12bc323000509361ad800284770c84001417f82fe000a11bc827000508be1768002845b1854001422988f6000a104c72d0005080e9ff800283df4ca400141cfa9da000a0dfd2e5000506d69b48002835f4bec00141a9a696000a0d0d31d000506369748002830f4c24001414da0e6000a0a4d0a3000504f680780028273471c0014137a0fa000a095d059000504762d080028223167c00140f98b4a000a076c7730005039e3bc800281bb1ddc00140db8bf2000a06cc5f50005035e2f9800281ab175c00140ad8baa000a043c20f041a02b404340d3823a34147d640cba1b6000a060c5410a8902e60988f76816b131425f80030baa415c0a590fa812f012c267404599d6000a020cf0b1e421be477880411e2e132c0f085490e923a2c000857d0b2a327a020c0031de201040b58f0b1e421be431581db0b3e01141a082411bde133c0a4918b14423b347a88154808b000c37c862b008a12fc77f82ff0caa39140a58d13128a46b4273806d219643943d08e8a81071444126407b80f6171201ed311000500ee2fb8002803f000c98480d7000e284400184430596175c231823b14d625ca00ed3490005004676d8e810ab63b5a003c00308864c42002d2db0007007401e800703b6004400282db03221ca418280031cf21be473a401d812e117c01e801d000e076c00f808301da00ec14186a311ca493c06581a925e6108405a873f249241441e582bf01b502d601e8305000e076c05c90eb0b4e1f7c7538111045d025e01e800703b6001404b83fb026d025e00e8459202a001c0ed803d01ba00f400381db07fa007400f808301da20aa01ec03d0077001416d803b04c900f68b4803c8077007400f830e803b02d400f80830022001437287d90d7206d2003c17901ce001c00e841701a50076073801f000e11cc04140118182025c01d801d0562004422c80d8807700ec04bc0c1003a0ac400880f8807745a400ec01f01060304335801d25ae0ea48a2401d818219ac00e801f01060a0c0b782a2803b0044002801d0076061c3bd8ee680770074060866b000a1a3446680d4803b04ac00e8005018219ac0d092071a82035200ec401002303040088007052a) (ReplayFast.packedGroup 6 0x466030817d009641d47494113810a055a025c11102ee05f40308ef900c6021400b8135099e012c74981d301020e341d78e2f1ece00c40ac404b802e007481f81ef02aa055c025849d0232044c09786070206413480282ba81030b9c014811101fe1934040417d802e05e40308e87010a05540ab85fd04190186030817703c63b620acd28b226501860ac802f1ee600cc04280171cba0de4030415982b205de00b817882b30794783808502ae077477c8e5d018e04440318135011a1e54830902f002e01340bb80490322064c34e82e7081601740ac8d451a923bac75985610abe18e41c982590922173c3c084d909f505de1ab837d06f23acc4e5826d0c7218dc7d484c31f2505360aa87fd029905a61b5837902d105ce225900282db18b40de414781b63c4c25f816d098a13247948e27028e3bda071c0e31d2505c60ca817881f701346eb80fa828f1be40a3922282a31e9c0b84137916e30ca08ac6f50dee3c22084c713026d04160bb817d144503f6488844b212503ce13782c304a2491c0ba825c8193024c74040bb85a6004a057c3ad020a0ffa043c0ad096e0362005c223001603ac079407d80ca3114076833b18b1019600281950322298c04a806480d70654002819103ea05cc032c0dd1cd5017e0c8805b826223c4733402b816e00e407380bb01fa521c39a8051238a15ec0138cb725ee00ac4604039831a10e421d83951cd600ec06a8195012a05e2015c05b059610ec16b83ab11ae369a013c1a704d100963208026802f03e40578359004a36cc09c80c7054a09340ca80d9015a005c01c805f0fc200ac0a8822a80bf03e40c2819501b202b400b80af004a135493e835909a60b9c06483f927960454146805f20ee0c9c3988c5900ca0e7463a4065832a004a01cc19501f203640568017015e009426a927d06b236cc152815509a601f401680c9003606c42f4401781f20d640578155004a134c26a8db302720a9408190d124fa0b9c00b402581f202bc152815506b20094043804d0072060403e80cb114900e607c802500ca02bc01c819500d5019607c823b049a1e7c06d402581f202bc152815506b206542fe807902120c940d78015014e06cc0128065174e171c0fe804b00261ca406483cd06b2031c0da857510f607d20dac0c9079a0d640638185036a21ec08d8f2c836b03e40c28b61024e3eec7cb85491cf5042607c80db0476061408481b51f5645943c541b581f203240dd83e9036a04241ac80af02aa17f40c280d9015a073408f81d905e619cc45286410c0506ee08480c906b206541fc874f0a9606ec0a8820a821303e4064819502720424009421583de1d848d2419581f208da05fc60b2849022665b82850d71017602e83908023022411c83910b1e036406a80cb060e076c3978e811db20044023865927aa067c0d182151c2a008c5b084f3134e3192044c2390112163ca7c8b61033e3a02044c0db0e5e0c1c0ca80011db202c409a80cb0b360224a7f80bf193e459424982a0832b036c183872f1d020654118858f033e090c5b041959db204d42608ed700da06543b08ee084633b6476e86f901da166c64f40898dce0004a7f80bf098e1c049408ed51dbe02247564215860e12ec76a420f898204f2100c57303a103fe07c811105ce080402880ff0c92125410785fd02a9083e0e9817f069a08160818dd320dd0806028822102aa02ec03c85fd10b6091c0b385010206434433940ff91ea03fa0d2c70d01a60572040c15703b623d404084cf196201fc07882868103076c0e988f5096e02044928883048e43ac01181670432040c174800f075a091406b81a480ff0444024807f00a203fe0fb849c80ff181c13c8d4f05820f9c03f80ff03a50686205804909aa4bb466b40ed834203b436a8627052907e609888f11cf238e473a82ff1ce507a6332899083bf03e406541cd815e387a0ded23104d906b60ad8b60833b05d454c4093812631bc0ce8b64807b05ac01e416d84ae19ba097c45d03be41fa082c45703a5025604a835702ee04ba077c20d1bd502ce7f289ca81472e7c0cf8b12804f1444013406b82a2004a02fc3ef26c50126082802901621324024872902621bd437b8fa8809300a4264940500a631641ef858901f2044401480b100a6017c0358729098a0264082804907fa028c64d845300d61ca462c8ca502ee037481c8191016613c473740a38506114c056851124720a8c2f880eb03de0bbc2e1834f072d012609a8f6d1eee02242788f43193648e4024405f88022524137801318b205dc17c93ef00ba0c54580402981f200a4082815700be028c0c8818701de0e22051c05f02ae031c07c802902f204440518c59037a2adc5d88231176d028e02f80f9020a028c37b82148147017c0148105053a073c1c4405f82aa055c014810501f2017c0518191009a087c06a816d0dee1bb41028e0081470414014805f01461bdc6f540a381f205e408881bd0502378202fc0f9005205e4082805f014601840d684c3056e4dbc10681870dee07320d6c0f90222017c051806102aa00a40bc81ad03d207e426741e981f205e408284b70a3e0c9c0e6c2810e5202cc03581ab1cdd06b60aa9367037a32c428f832680c305540c8819302c6338c06a818704e5017e107815502ae00a4082811101f204d4030804d035a05b437b86f51d66)))) (q (q (ReplayFast.packedGroup 6 0x5c0e988f521d607440b38205076a0eec1b083a5044600a402483b8801f008c0aa8123022e055c11680dd005e005c005817902de51cc01281d311ea43ac0e8820508be088c0b28029038a00fc007927d21a21fca012c22d00460554091854301ba00bc00b8179004a117c01b81b90ec2098a01bc1550246150c00b81790ec60712012c017006d008e11680dd002e05e40588023004a010422f803787fe00da020c025045a010405881230a86045c43c814b0046037400b800b00860ffc20081b900e21d8435c832702b9010e116801702f205bc0478036804b0104058814b0016132426084c7023e02fc14d80250a89010601180b1045a037400b8179029a1b943b2876100ea06e41e380370992083a01bd473002e06dc0648ed90df23b72011c0b1045a03740178017001605bca3981d321d6074422f834f0046088c01b8153029a10dc372876100ea00a41e184010d9e45cc6789165007f08b400b817902ba04540208e62806f08b400b816f28e6074411181d321d6029405880dd005e002c0bc814b006e035c26484c50312138428e83450106191c35c8493069a071201bc0b1045a51cc00b81d308be052c0b781d104460d3c87580a501ba00bc0058179006e12ec26080830d7204fc17281c4806f02c41169473002e074c22f835f029605bc0e8834f01ba0a6c3b083c3079a100403880dd005e02eca39810703322c6c07e8012803b0b04027801d034100d66fb8ef703563cc2018c01703220124050402f801605bc06a81870272060c35c8048801702b40d480cb016a05bc05681c701d600bc25b933f01e212b40058031040e055428f84bd0246092c09b8c908067024c07940318a820a5a017c16f0016032c05681c701d6136c29081ef01e202d40178495015a03048c0402f815a4cfc26786fd223e1d84348921506a6101a014cf49237100766ce81028037339c85f401182ee00a477c801b033201b400e84cb09a602c401781e70ab600440f08e5d1e12128c01f88251d66418493f8e1b280e0362017c0291e0d00760148f071df2006c036819902ee00a400e81e70ab600440f08deb1cba128c07684c724ae20947758eb3205e00bc31c804309223b1c2a38da11e1d006e0198e87005204f477c8029003a37ac058803100363b1c331809b071a00d2018c0db002e082402c8030806b005c09081d280673a1c76c80291e0e00a40bb801d03da37ac72e80a5002e04e4843402f80663be4014806f006a0e3401740358162005c11b83fe806716540bb402f8cc60c62014c01d1bd6051c0588029005e005c0188ed8805f051c058801701ba06da014c14700a602940588029022204bc01783cd00664b2422980e70506455c80a8049046a4522019ce8707c2028a017c0ed022200a40a380b100a602940978033002e3be400e802f006a3b642008e8701460d242648f0902ba1bd4130833708be3c2c3b0813f06860a448b98b74806b00cc0a384c50992029404c80b1002e00d41ab824727aa340476c8eeb1e1205a40f886551d663c3c021874302da00043b08260806b02c400b84010e5202e2019c147002e4b240738049006606440c393430d7100ce0df92c900a602c400b804b025900a60148ed9002e00a40198111023a014c05880350296052401b81b70736074a01bc33f259200da01ac017005200cc088811d00a613240588035067e4b2422988e50e5207e201ac1b7242e074a019c05302f603ba014c01d1df200a400b8111006a02bc264802f0066055c0c694508067132483a8df900de198c2618dff1d6607cc0ab803300a500d62648157056e132483a8df9002e05e426484c303e63acc03786631bfe00ce0aa85fd1bc600cc41284a4806718e4817906119f21242014c01700663be401480531d66044400b80af006a0294262814f02be23640e9838d075e012c2008eeb1d8e3c241ab8043016644ca025c3e5037e00de47881310e5239d201ac01d1bd500a600b8029006702c4267815705ce01fa014c111003a00bc00b80af0052055c0a981470132029426280d7043a04fc0c4851d04fd00a600b8111015e00a2017c225044621e465e4029997201248fd804f0d9e0dcc1438609017a40fc8a888931e11007677c8017010a05f40bb801d005e05540ab8033006a133c04082e70442093c014807f01fe1b3c66d4035810a055403c8157002e41d401a82b7009e48cca2885ff0d9e11ac92640359d8e198c03181351ee6426a019c0611d0d00be0308e87010a00bc06c80ad0f3100be0be808509a6133400e8ef902ee00bc00b803181ba0ffa017c01b010a0e341d683b3005e3dcc0188033056e495c6ec8d19031a488200ec01d01b500be09a81591ec20ef47b2401d82fa018477c8063010a005c09a81110096130c01b801d03de055c08c802f056e3acc7b98035011a1e54763906102b20e340e482d9200a4174133402f810a0554743824f1d8e044c1c6812f005e0562089c01704aa0ffa01bc04b098605f40308ef9002e044c08c8181030a0ffc1c681931d323a5401b81588327005c1ff838d0802130c1d68f6703260566031813502b1064e7b980371b3606363678dac830b130c0888063002e04d415b8eb31ee602343c9886b006a074c1c68276806b04d4046879520c23a6474a80350726085c13e8ea109ce0b648b88ea28303021474381f70071) (q (ReplayFast.packedGroup 6 0x125c09540c18446013c08684af21f60a7c021c0510085022626d80ad174a32142e8867b120e3114631834b07ea0b441b08cf5183e05ac39080890f963fea03ec22d0136084c53c80111909002603e80088017002c07d402b801600aa05fc125001102f60768a908177002c06f40b9801604a205ac00b01a102ce07681268163066c00440af81da050400440a5801615ea051c00b116902863698008813b03b44a6409b80160e4204cc0ed1ef9025e0058daa812b473c0044093945e0022048c00b1995023e005943c811b19a4004408b8016528a044d117001102163c480088107002c8654081866a002203fc0cf001101d6297800880e3002c080406f81da1aca036c0ed0d7101ae0768c7480c703b4652406181da2daa02cc0ed180d015e0768b0880a70ce4004405186760022027c32f001101361998008809303b464d404381da30ca010c0ed1921006e0218148801b0034004c00b01da0024510801b13a608a419689e28037073c004c2dd0016285c00d80ed00160024510903f0662278a00fc0ed00160242004c00b08ce015c4cc80ed001601245078a21066e274c00489af003e00841c887d513fa23ac40787bd0c4205ac36389c0804303b40058a21066e274c34d89fd05a2024200fc00b135e27c404e880f0f7a0082004c00b0092031c507801f009e01340048e58809b002c2338057130a3f9c026401f8016012423380570202007c21f94872a0e01441a483e9286e4324181405180160144225846700ae031c026c98f07ae0132028c00b08960124233801f018e283c72c83d713fa002c0248057020211e41e6843f290e541c1a494370605007e076800b0092119c02b8101018e2884507801f00a2112c0298e5906620f5c1ee89e510222752029c00b00a2112c2338057018e26341ee804c80a3031c027800b08ce015c026800987ae0022026c00b0092283c72c8998803f002c2338057018e013400f804f888e00260058009135d0136005846700ae112c00fc00b0092283c4c390ff1369006e076800b009e01340bc859b07c2288419b80911382274c165818b1022007c45689fd20020b9c483801a809b002c02689ae8037002c1c88111095608bc0ff828f1ede0acc7ae83310035013e0268179001626640b989ae809b03b40058179009a274c02789992006111c04889fd10222702027c00b009a000c4e9404d81da002c0e1404b828a1aa424a850c8093032c024804b231203b400580e4809703b400580ad007628843b08215097a092a024c29d05b9010e005868e808302b4285403f82ce080201ec111278100e60768bbe806f1c5493a40358016065402b40338e4e10a401e403182ea1eca017c00b019a07a4507402d805a0d5c04a8729032a0644a6b402d86ae025439481950322325457f83df0ba62ecc016808b1cda0fac636402d86ae01aa014ce930346067c5a5402788720c32012c6190c1603e40b384db0a46469403c81ef04020a4c66984970dfe0a8c3d7812a804704140ce401d801650f411e401782225072009c05109c500462f0819f0b2a05d42e880f508060544923874703d5003e225824920063282005c0ed001608b4007814701b640f40aa81570072004c46591010a3e005c00884c324fa0e0c0d240118016003c0a3815702aa004c465851f002e00d4008401785ce042a009c00f028e055c0aa822d0016004c65b92f705ce009c3a08768802751cc00b800b02f208b4017800f01b616240a381570072007401180130986034a011c0111e1612f408a401d86de00ca009c00f028e00d2007c22d005e005c005817928e603740118157001e004c08f801d006200940db83ff0192252c27688cd0d1a140c256830b00221bac76f4025845a00bc011800f0016004c08f801d00620554091854301ba117c68893030ec218fc5d6815d07923ae200ec22d0046004c0078157005e005c005817902de51cc0e988f521d60744102845f02ca4c0c31e864122e6017a009c00f004605540918157045a00bc005816f28e6005c344801303a623d487581d102ce081422f822302ca0d840148729059e030a009c00f0d061a24011815702aa00bc00580170026117c00e80d90142350c2de819109da147c1a488810509007622f8689005e002c25e84c3021600c41f392510ec23f2413d4013801e1a0c0118157018e055409180dd005e005c005817902de51cc826801d009e013407482bd01421ae41e684bd06820044009811b0dee241472c8c9a803b008c0aa812302de003c341904d0d12055c0638117045a03740178017001605e4a39802d0206088c01284bd0a3e0364050835d0b8e05ac0c88161264a0f3400e92f70112111401b859b16c23d6463f8dc915f100de16c81351e0e3b240cb8dec803b005c011817906ba00dc00e8f06806f08b406e801702f2166c1e4826e804b05bc0118155022e00b4111800f0d12002c24e802f02ae040c0918683209a0044452810b0b12035c01882cf264a101c1e685410b8a147400ec22d01ba00bc00b817928e600cc3798252801f008c0aa8123022e055c116802f001605bc007801d004a00dc826903b0c0e09d404b849c806f055408b8157005e002c01b83e71a5a13f40814037801600bc0ab8155022e0074091801702f2064401881a104221ae417a8f4907560b12012c1550246055c005816f28e6) (ReplayFast.packedGroup 5 0x523406e80288043000400181bf00222d842cd801903b615d40118e76803f0444007401b83b6023c0018047000a063a00cc019003653cc389810f03fd006e00180190212114c96387288033080c001401780020044030401580ca000a008c00308ae515490b80e103b60374101800f0af200ec05680b7005a00540458483076640dc0084015839e45a4008c0dd01c20a740368099016a38d2007c237000500260078b568007000c004800f8002014403040098002000c5ab4007843209ac8d24003800640fc0574003800e000c004805100ad0026003800315e5001e004822d001e001c00882cb00ed004604d8c85000216545ab8221001e19ec622806718c60f64a6e81a30e66100c018400f800e014c5f8800980a2001e010800f0072018c9de87bd101e23ac00f881100d5000611f80110012035410f8035002a005c0cf8051000e03640008033052e00fc85784af00e60092000c0350d7a035426d8f47033e16542aa821f047e05ac00c829700f614e40b18037269e0b7c0548e8f000212bc3d887470ab23a1200cd0eb003212bc87d4007802e155401a823f005e0104003801a808301440cf8033837e05fc3948d4d1d1d00be00b80050aaa00d411f802f21d6339403c808c805f01440cf8e8700ea31f200bc0d5002d00ae06a8208802f082402e4015801200d40bc40098022002400a822d047e026c0cf8051002e2bcc0ed80dd005a3c4c749807503a6120c56c4017815a06a45794015801200440b8805115e500460048011017a00d402b40118012015c00280d504120174010803320f5003e0408058801300241138017005601c40ef801501360044543800f1909004600880b8805708b404d802b002e01142f08dd5044e086c0208051005e31f403a8e1a808301242e9807f010a386c6688e210f8a13ac2db80628057027403680ad0256021c3cd4017832a05e41148016801301040218009045206540bc8c2508a2080c116873101364e0464a4009832a05e4004801780960044031804d185500262e9819502f2089c11f8455002e026c0cf859500d200241c78fd907ca0fc401580ba802f028422a82cb08760654255804f002e0c741da8426809f0b2c21d80a5005646bc38e806e80870104021804f00ee0082027c041045a010c372804f291e2e92027d1890136010c1138d8f18c61844a5d806f188a0b2c0488d948087010c025c22d0135010e021844b1ace041c6ca801e80873f743dd809500a20122020c1ef053a136c056823f00fa03e40618043014e4be4a82804123621d84051404380fa026c044804f0186030414b80430dca46248d28b0d0e3212b402540c381ee))) (q (ReplayFast.packedGroup 4 0xc3fd80178e52000c00581bf00b5005696480028023000c964800100222d84001801707d600540008003001606fc5494015800200542cd800b1cbe0444587867b1629005e0008b61002a002c72b40158002000c00581bf02b5004600192c907be0052005c00301ba076c0058191000a0044001400b800a000c0058011817e37da005c0110016026c00183e503b6451c0fd94550051002e0ed800308724ecc008800b228e43ac7ec81330052026a005c01906fe000c21c93b30022076c8a390eb0036002c00b401b80060c5c00288f902860e1200cc00308724ecc00881db0396451c00590eb002f07bc0008005016202cc0368e0f1bb6078c7154011800a076c0088863045d0046002801100aa08ba008c1db002d0016002802b0036004400280ab03b6421c00bcd010079004600080050222004400d80030032008400b8439004e0fc41c3887d083609c466c82ab08e204ec029804d0ec20c7c58e40058002004400d809f015604340018019003a007c2ba8e670002000c00880190036027c055810d003a007c00281ac803f10e401383f110fa106c06e80c4803b000c00281db003a4f740c8401d8036000c0ed83f1000a064200dc0010006004400c8b61003606fc00e857501ba00041e28e7c803b006c00f801103b6007400c809b0006) (q (ReplayFast.packedGroup 2 0x5c4001c0070006002c0df81db001e001490b945502220754008829d010500160078111000e002c002800303b6074c06e80e28023001404940078006114c00581bf000a004490b945503824d0400a80190036075c0498097002601c400b82c5097a001a00dc003002a1ca400581bf03b60fac02f4019802a) (ReplayFast.packedGroup 0 0x1800d0001000e0018178800300140008008800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39317 : (runProg 6 (evenMask 217) (s39317,get4 s39317 0) p39317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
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
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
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
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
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
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h60 h62 h64 h80 h100 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39317 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z600,(R Z4852 u106 106),Z600,Z600⟩,⟨(R Z1465 u124 124),(R (R Z5497 u62 62) u126 126),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2495 49),(R Z6859 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3821,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z929,(R Z5036 u106 106),Z929,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5733 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2661,(R (R Z7296 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z297,(R (R (R Z4306 u20 20) u62 62) u126 126),Z297,Z297⟩,⟨(R Z1147 u88 88),Z5179,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1957,Z6150,Z1957,Z1957⟩,⟨Z2877,(R (R Z7458 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z488,Z4747,Z488,Z488⟩,⟨Z1354,(R Z5335 u20 20),Z1354,Z1354⟩,⟨(R Z2237 u111 111),Z6426,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3319,Z7716,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4899 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5552 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2519 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,Z3980,Z178,Z178⟩,⟨Z984,(R Z5066 u106 106),Z984,Z984⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R (R Z5841 u62 62) u106 106) u126 126),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R Z2755 u62 62),(R Z7372 u104 104),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u103 Z335 103),Z4380,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1197 u88 88),Z5210,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z6223,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2946,(R (R Z7474 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z520,Z4771,Z520,Z520⟩,⟨Z1384,(R Z5368 u20 20),Z1384,Z1384⟩,⟨Z2275,Z6550,Z2275,Z2275⟩,⟨Z3375,(R Z7801 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z741,Z4952,Z741,Z741⟩,⟨(R u93 Z1532 93),Z5603,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2552 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4052,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1038 u88 88),Z5091,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u100 Z1854 100),Z6006,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4546 u62 62) u126 126),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 (R Z1226 u20 20) 24),Z5243,(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨(R u109 Z2128 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3049 u124 124),Z7515,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z550,(R (R (R Z4797 u20 20) u62 62) u126 126),Z550,Z550⟩,⟨Z1407,Z5419,Z1407,Z1407⟩,⟨(R u109 Z2324 109),(R Z6618 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3455,Z7834,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4987,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),Z5659,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2590 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z281,(R Z4164 u106 106),Z281,Z281⟩,⟨(R u24 Z1107 24),Z5123,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6078,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u127 Z2831 127),(R (R Z7440 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4688 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,(R (R (R Z5296 u62 62) u106 106) u126 126),Z1323,Z1323⟩,⟨Z2207,Z6350,Z2207,Z2207⟩,⟨(R u127 Z3242 127),(R Z7605 u104 104),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z569,Z4822,Z569,Z569⟩,⟨(R u60 Z1432 60),Z5443,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2395 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3599,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z611,(R (R Z4857 u62 62) u126 126),Z611,Z611⟩,⟨(R u29 Z1472 29),Z5510,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2507 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3830,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z933,Z5042,Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5739,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2670 100),(R (R Z7300 u16 16) u80 80),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z308,Z4319,Z308,Z308⟩,⟨(R u24 Z1154 24),(R (R Z5188 u62 62) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1969,Z6170,Z1969,Z1969⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z499,Z4753,Z499,Z499⟩,⟨Z1358,(R Z5343 u20 20),Z1358,Z1358⟩,⟨Z2242,Z6442,Z2242,Z2242⟩,⟨Z3328,Z7723,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z692 u16 16),(R (R Z4919 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1500,(R Z5568 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z6956,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3992,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1017,(R Z5073 u20 20),Z1017,Z1017⟩,⟨(R Z1791 u39 39),(R (R Z5858 u62 62) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2770,Z7389,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z342 103),Z4408,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1203 24),Z5216,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6238,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z529,(R Z4777 u106 106),Z529,Z529⟩,⟨Z1390,(R Z5384 u20 20),Z1390,Z1390⟩,⟨(R u45 Z2297 45),(R Z6566 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3388,(R Z7805 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z747 u16 16),Z4957,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5632 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2556 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z255,Z4100,Z255,Z255⟩,⟨(R u29 Z1044 29),Z5098,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1864 100),Z6030,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R Z2812 u39 39) u63 63),(R (R Z7416 u16 16) u80 80),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4596 u106 106),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1281 93),Z5254,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2151,(R (R (R Z6319 u16 16) u80 80) u104 104),Z2151,Z2151⟩,⟨(R u60 Z3060 60),Z7532,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z556,Z4802,Z556,Z556⟩,⟨Z1411,Z5425,Z1411,Z1411⟩,⟨(R u45 Z2330 45),(R Z6650 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z905 u20 20),Z4997,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5676,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,(R (R Z4183 u62 62) u126 126),Z285,Z285⟩,⟨Z1127,Z5139,Z1127,Z1127⟩,⟨Z1925,Z6094,Z1925,Z1925⟩,⟨Z2841,(R (R Z7444 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z455,(R (R Z4714 u62 62) u126 126),Z455,Z455⟩,⟨Z1330,(R (R Z5305 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2212,Z6374,Z2212,Z2212⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7631 u64 64),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z579,Z4829,Z579,Z579⟩,⟨Z1442,(R Z5457 u106 106),Z1442,Z1442⟩,⟨(R Z2457 u16 16),(R (R Z6782 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z615,(R Z4883 u106 106),Z615,Z615⟩,⟨(R u29 Z1483 29),Z5521,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2511 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3859,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z959 u20 20),(R (R Z5052 u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1736 u36 36),(R (R Z5748 u62 62) u126 126),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2708 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4336,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1174,(R Z5196 u20 20),Z1174,Z1174⟩,⟨(R Z1973 u104 104),Z6182,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2895 49),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z508 u106 106),Z4757,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1365,(R (R (R Z5350 u20 20) u62 62) u126 126),Z1365,Z1365⟩,⟨(R u60 Z2248 60),Z6506,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3341,(R Z7731 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z696,(R Z4939 u20 20),Z696,Z696⟩,⟨(R u29 Z1505 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),(R Z7021 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u100 Z186 100),Z4013,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1024,(R Z5079 u20 20),Z1024,Z1024⟩,⟨(R u100 Z1800 100),Z5962,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2779,(R (R Z7402 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u103 Z346 103),Z4425,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1210 24),(R Z5228 u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2050,(R Z6262 u104 104),Z2050,Z2050⟩,⟨Z2999,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z541,(R Z4784 u20 20),Z541,Z541⟩,⟨Z1395,(R (R Z5399 u20 20) u106 106),Z1395,Z1395⟩,⟨(R u45 Z2302 45),Z6586,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3432,(R Z7809 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z771 u80 80),Z4967,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),Z5639,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z263,(R (R Z4116 u62 62) u126 126),Z263,Z263⟩,⟨(R u93 Z1082 93),Z5111,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1868 100),(R (R Z6043 u16 16) u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u103 Z2819 103),(R (R Z7421 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4615 u62 62) u126 126),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1293 93),Z5262,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R (R Z6330 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u60 Z3067 60),Z7537,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z560,Z4809,Z560,Z560⟩,⟨Z1416,Z5431,Z1416,Z1416⟩,⟨(R u45 Z2336 45),Z6690,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z920,(R Z5005 u106 106),Z920,Z920⟩,⟨(R Z1654 u88 88),(R (R Z5696 u62 62) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2614 113),(R Z7257 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z289,(R (R Z4246 u62 62) u126 126),Z289,Z289⟩,⟨Z1139,Z5144,Z1139,Z1139⟩,⟨Z1936,Z6114,Z1936,Z1936⟩,⟨(R u24 Z2847 24),(R (R Z7448 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z466,Z4734,Z466,Z466⟩,⟨Z1342,(R Z5316 u20 20),Z1342,Z1342⟩,⟨Z2218,Z6386,Z2218,Z2218⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7702,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4836 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1450,(R (R Z5462 u62 62) u126 126),Z1450,Z1450⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6789 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4890,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),(R Z5535 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2515 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3866,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z970,Z5060,Z970,Z970⟩,⟨(R u100 Z1754 100),(R (R Z5809 u62 62) u126 126),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2726 113),(R Z7354 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z331,(R (R Z4363 u62 62) u126 126),Z331,Z331⟩,⟨Z1192,(R Z5204 u20 20),Z1192,Z1192⟩,⟨(R u103 Z2015 103),(R Z6202 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2933 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,(R (R Z4766 u62 62) u126 126),Z512,Z512⟩,⟨Z1380,(R (R (R Z5361 u20 20) u62 62) u126 126),Z1380,Z1380⟩,⟨Z2255,Z6534,Z2255,Z2255⟩,⟨Z3357,(R Z7781 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z720 u80 80),(R Z4946 u20 20),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z7050,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4041 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1031,(R (R (R Z5086 u20 20) u62 62) u126 126),Z1031,Z1031⟩,⟨(R u100 Z1847 100),Z5990,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2784 u126 126),(R (R Z7406 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4464 u62 62) u126 126),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1217 24),Z5235,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2083,(R (R Z6298 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u127 Z3038 127),(R (R Z7486 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z545,(R Z4790 u20 20),Z545,Z545⟩,⟨Z1402,(R (R (R Z5406 u20 20) u62 62) u126 126),Z1402,Z1402⟩,⟨(R u109 Z2314 109),(R Z6602 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3439,Z7821,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z87,Z3741,Z87,Z87⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4977 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5648 u62 62) u126 126),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2586 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z270,Z4134,Z270,Z270⟩,⟨Z1095,Z5118,Z1095,Z1095⟩,⟨(R u45 Z1880 45),Z6062,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2823 103),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z406,(R (R (R Z4666 u62 62) u106 106) u126 126),Z406,Z406⟩,⟨Z1309,Z5279,Z1309,Z1309⟩,⟨Z2197,(R (R Z6342 u16 16) u80 80),Z2197,Z2197⟩,⟨(R (R u60 Z3074 60) u64 64),Z7553,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z564,Z4815,Z564,Z564⟩,⟨(R u60 Z1423 60),Z5437,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2364 109),(R Z6723 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z924,(R (R Z5010 u62 62) u126 126),Z924,Z924⟩,⟨(R (R Z1658 u80 80) u88 88),Z5719,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2628,Z7280,Z2628,Z2628⟩⟩,⟨⟨Z293,(R Z4256 u20 20),Z293,Z293⟩,⟨(R Z1143 u88 88),(R Z5172 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1946,Z6134,Z1946,Z1946⟩,⟨(R u24 Z2859 24),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z476,Z4738,Z476,Z476⟩,⟨Z1347,(R Z5323 u20 20),Z1347,Z1347⟩,⟨Z2225,Z6410,Z2225,Z2225⟩,⟨Z3310,(R Z7710 u104 104),Z3310,Z3310⟩⟩,⟨⟨Z593,Z4844,Z593,Z593⟩,⟨(R Z1461 u124 124),(R Z5488 u106 106),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R Z6810 u104 104),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3582,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z601,Z4853,Z601,Z601⟩,⟨(R u29 Z1468 29),Z5499,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2497 49),Z6866,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z930,(R Z5037 u106 106),Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5734 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2664 100),(R (R Z7297 u16 16) u80 80),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z298,Z4314,Z298,Z298⟩,⟨Z1148,(R (R Z5181 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1960,Z6154,Z1960,Z1960⟩,⟨(R Z2887 u104 104),(R (R Z7459 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z491,(R (R Z4749 u62 62) u126 126),Z491,Z491⟩,⟨Z1355,(R Z5336 u20 20),Z1355,Z1355⟩,⟨(R Z2238 u111 111),Z6430,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3320,(R Z7717 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4904,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),Z5555,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z179,(R Z3988 u20 20),Z179,Z179⟩,⟨Z985,Z5067,Z985,Z985⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R (R Z5845 u62 62) u106 106) u126 126),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2757,(R Z7373 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u103 Z336 103),Z4386,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1198 u88 88),Z5211,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z6230 u64 64),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u60 Z2962 60),(R (R Z7475 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z522,Z4772,Z522,Z522⟩,⟨Z1385,(R Z5369 u20 20),Z1385,Z1385⟩,⟨(R u100 Z2277 100),Z6554,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3382,(R (R Z7802 u64 64) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z742,Z4953,Z742,Z742⟩,⟨(R u93 Z1534 93),Z5604,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4060 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1040 u88 88),Z5093,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u100 Z1858 100),Z6010,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2809 u63 63),(R (R Z7412 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4547 u62 62) u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 (R Z1227 u20 20) 24),(R (R Z5245 u62 62) u126 126),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨(R Z2133 u106 106),(R (R Z6315 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3054 60),Z7519,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z551,Z4799,Z551,Z551⟩,⟨Z1408,Z5420,Z1408,Z1408⟩,⟨(R u109 Z2326 109),(R Z6622 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,(R Z7836 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4989 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5661 u62 62) u126 126),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2591 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z282,Z4168,Z282,Z282⟩,⟨(R u24 Z1108 24),(R (R Z5125 u62 62) u126 126),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6082,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2832 103),(R (R Z7441 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4702 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,Z5298,Z1327,Z1327⟩,⟨Z2209,Z6358,Z2209,Z2209⟩,⟨(R u127 Z3244 127),(R Z7608 u104 104),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z573,(R (R Z4824 u62 62) u126 126),Z573,Z573⟩,⟨(R Z1434 u20 20),Z5445,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2435,(R Z6756 u104 104),Z2435,Z2435⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z612 u80 80),(R Z4869 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1473 29),(R Z5514 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2508 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3854,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z934,Z5043,Z934,Z934⟩,⟨Z1712,(R (R Z5741 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u100 Z2673 100),(R (R Z7302 u16 16) u80 80),(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z314,Z4325,Z314,Z314⟩,⟨(R u24 Z1155 24),(R Z5193 u20 20),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1970,(R (R Z6174 u16 16) u80 80),Z1970,Z1970⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z502,Z4754,Z502,Z502⟩,⟨Z1359,(R (R Z5345 u20 20) u106 106),Z1359,Z1359⟩,⟨Z2243,Z6494,Z2243,Z2243⟩,⟨Z3333,Z7724,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z693 u16 16),(R Z4930 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2525 49),Z6987,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3994,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1018,(R Z5074 u20 20),Z1018,Z1018⟩,⟨(R u103 (R u100 Z1796 100) 103),(R (R Z5864 u62 62) u126 126),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨Z2772,(R (R Z7398 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z343,(R (R Z4414 u62 62) u126 126),Z343,Z343⟩,⟨(R u24 Z1204 24),Z5218,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2044,Z6242,Z2044,Z2044⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7479 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z531,Z4779,Z531,Z531⟩,⟨Z1391,(R Z5386 u20 20),Z1391,Z1391⟩,⟨(R u45 Z2298 45),(R Z6570 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3408,(R Z7806 u104 104),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z748 u16 16),Z4960,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5633 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2557 113),(R Z7148 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z256,Z4108,Z256,Z256⟩,⟨(R u93 Z1070 93),(R (R Z5100 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u100 Z1865 100) u104 104),Z6034,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u127 Z2815 127),(R (R Z7417 u16 16) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z380,Z4600,Z380,Z380⟩,⟨(R u93 Z1286 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,(R (R Z6322 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u60 Z3061 60),Z7533,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z557,Z4804,Z557,Z557⟩,⟨Z1412,Z5426,Z1412,Z1412⟩,⟨(R u45 Z2331 45),Z6654,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z906 u20 20),Z4998,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1639,(R (R Z5678 u62 62) u126 126),Z1639,Z1639⟩,⟨(R u113 Z2605 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z286,(R (R Z4184 u62 62) u126 126),Z286,Z286⟩,⟨Z1128,(R Z5141 u106 106),Z1128,Z1128⟩,⟨Z1927,(R Z6098 u64 64),Z1927,Z1927⟩,⟨Z2843,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z459,(R (R Z4715 u62 62) u126 126),Z459,Z459⟩,⟨Z1335,(R (R Z5308 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2213,Z6375,Z2213,Z2213⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7690,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z580,(R Z4831 u106 106),Z580,Z580⟩,⟨Z1444,Z5458,Z1444,Z1444⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z616 u80 80),(R Z4884 u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1484 93),Z5528,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2512 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3860,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z960 u20 20),(R Z5057 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1737,(R Z5798 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2713 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,(R Z4341 u106 106),Z328,Z328⟩,⟨Z1186,(R Z5197 u20 20),Z1186,Z1186⟩,⟨(R Z1974 u104 104),Z6190,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2921 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4759,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1368,(R Z5352 u20 20),Z1368,Z1368⟩,⟨Z2249,Z6518,Z2249,Z2249⟩,⟨Z3351,(R Z7745 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z714,(R Z4940 u20 20),Z714,Z714⟩,⟨(R u29 Z1506 29),(R (R Z5582 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),Z7028,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u100 Z187 100),Z4016,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1025,(R (R Z5081 u20 20) u106 106),Z1025,Z1025⟩,⟨(R u103 Z1808 103),(R (R Z5970 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2781 u126 126),(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z347,(R (R Z4461 u62 62) u126 126),Z347,Z347⟩,⟨(R u24 Z1211 24),Z5229,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R (R Z2053 u36 36) u39 39),Z6278,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R u60 Z3009 60),(R (R Z7483 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z542,(R Z4785 u20 20),Z542,Z542⟩,⟨Z1396,(R (R (R (R Z5401 u20 20) u62 62) u106 106) u126 126),Z1396,Z1396⟩,⟨(R u45 Z2304 45),Z6590,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3433,(R (R Z7811 u64 64) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4968,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1580 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z265,Z4124,Z265,Z265⟩,⟨(R u93 Z1083 93),(R (R Z5113 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u100 Z1869 100) u104 104),Z6046,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2820,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4616 u62 62) u126 126),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1299 93),Z5263,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2162,(R (R Z6331 u16 16) u80 80),Z2162,Z2162⟩,⟨(R u60 Z3068 60),(R Z7538 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z561,(R (R Z4811 u62 62) u126 126),Z561,Z561⟩,⟨(R u60 Z1417 60),Z5432,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2338 45),Z6694,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z921,Z5006,Z921,Z921⟩,⟨(R Z1655 u80 80),(R (R Z5700 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2615 113),Z7262,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,(R (R Z4247 u62 62) u126 126),Z290,Z290⟩,⟨Z1140,(R (R Z5146 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1937,Z6118,Z1937,Z1937⟩,⟨(R u24 Z2850 24),(R (R Z7449 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z471,(R Z4735 u20 20),Z471,Z471⟩,⟨Z1344,(R Z5318 u20 20),Z1344,Z1344⟩,⟨Z2219,Z6390,Z2219,Z2219⟩,⟨(R u127 Z3298 127),(R Z7705 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z588 u16 16),Z4838,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1451,(R Z5474 u106 106),Z1451,Z1451⟩,⟨Z2473,(R (R Z6790 u16 16) u80 80),Z2473,Z2473⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4892 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),Z5537,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z175,Z3868,Z175,Z175⟩,⟨Z979,Z5061,Z979,Z979⟩,⟨Z1757,(R (R Z5812 u62 62) u126 126),Z1757,Z1757⟩,⟨(R Z2731 u125 125),Z7359,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z332,(R (R Z4364 u62 62) u126 126),Z332,Z332⟩,⟨Z1193,(R (R (R Z5206 u20 20) u62 62) u126 126),Z1193,Z1193⟩,⟨(R u103 Z2016 103),Z6206,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2934 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z515,(R Z4768 u20 20),Z515,Z515⟩,⟨Z1381,(R Z5364 u20 20),Z1381,Z1381⟩,⟨(R u60 Z2258 60),(R Z6538 u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3359,Z7788,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z721 u80 80),(R Z4947 u20 20),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1528 93),Z5599,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4042 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1035,Z5088,Z1035,Z1035⟩,⟨(R u100 Z1848 100),Z5994,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2785 u126 126),(R (R Z7407 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z357,Z4470,Z357,Z357⟩,⟨(R u24 Z1221 24),Z5236,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u45 Z2084 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3042 127),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z546,(R (R Z4792 u20 20) u106 106),Z546,Z546⟩,⟨Z1403,(R Z5408 u20 20),Z1403,Z1403⟩,⟨(R u109 Z2315 109),(R Z6606 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3451,Z7824,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u49 (R u1 Z846 1) 49),Z4979,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5654,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2587 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z275,Z4136,Z275,Z275⟩,⟨(R u24 Z1096 24),(R Z5120 u106 106),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6066,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7437 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4667 u62 62) u106 106) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1310,(R (R Z5283 u62 62) u126 126),Z1310,Z1310⟩,⟨Z2198,(R (R Z6343 u16 16) u80 80),Z2198,Z2198⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7565 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z565,Z4817,Z565,Z565⟩,⟨Z1425,Z5438,Z1425,Z1425⟩,⟨(R (R Z2381 u106 106) u126 126),Z6726,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z925,Z5023,Z925,Z925⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5721,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z2633 60),Z7284,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z294,(R Z4258 u20 20),Z294,Z294⟩,⟨(R Z1144 u88 88),(R Z5173 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1948,(R Z6138 u104 104),Z1948,Z1948⟩,⟨Z2867,(R (R Z7454 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z477,Z4739,Z477,Z477⟩,⟨Z1348,(R (R (R Z5325 u20 20) u62 62) u126 126),Z1348,Z1348⟩,⟨Z2229,Z6414,Z2229,Z2229⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7711 u64 64) u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z594,Z4845,Z594,Z594⟩,⟨(R Z1462 u124 124),(R Z5490 u106 106),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2490 49),(R Z6831 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z605,Z4854,Z605,Z605⟩,⟨(R u29 Z1469 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2505 49),(R Z6868 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z141,Z3824,Z141,Z141⟩,⟨Z931,(R Z5038 u106 106),Z931,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5736 u62 62) u106 106) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2666 100),(R (R Z7298 u16 16) u80 80),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z299,Z4316,Z299,Z299⟩,⟨(R u24 Z1149 24),Z5183,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1967,Z6158,Z1967,Z1967⟩,⟨(R Z2888 u88 88),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z496,Z4751,Z496,Z496⟩,⟨Z1356,(R (R (R Z5338 u20 20) u62 62) u126 126),Z1356,Z1356⟩,⟨(R Z2240 u111 111),Z6434,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3321,Z7720,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4916,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,(R (R Z6944 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u100 Z180 100),Z3990,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z986,Z5069,Z986,Z986⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R (R Z5848 u62 62) u106 106) u126 126),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2763,(R Z7374 u104 104),Z2763,Z2763⟩⟩,⟨⟨Z340,Z4388,Z340,Z340⟩,⟨(R Z1199 u88 88),Z5213,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R Z6234 u16 16) u80 80),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7476 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z524,Z4773,Z524,Z524⟩,⟨Z1388,(R (R (R Z5371 u20 20) u62 62) u126 126),Z1388,Z1388⟩,⟨(R u100 Z2286 100),Z6558,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3384,(R Z7803 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z745 u16 16),Z4954,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1553,(R (R Z5606 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u113 Z2554 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z4088,Z244,Z244⟩,⟨(R Z1041 u88 88),(R Z5095 u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u100 Z1859 100),Z6014,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2810 u39 39),(R (R Z7414 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z366,(R (R Z4548 u62 62) u126 126),Z366,Z366⟩,⟨Z1254,Z5247,Z1254,Z1254⟩,⟨Z2138,(R (R (R Z6317 u16 16) u80 80) u104 104),Z2138,Z2138⟩,⟨(R u60 Z3055 60),Z7522,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z554,Z4800,Z554,Z554⟩,⟨Z1409,Z5422,Z1409,Z1409⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z6626 u64 64) u104 104),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3458,Z7840,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z883,Z4991,Z883,Z883⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5673 u106 106),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2602 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z4176,Z283,Z283⟩,⟨(R u24 Z1111 24),Z5127,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1917 109),Z6086,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7442 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4703 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1328,Z5299,Z1328,Z1328⟩,⟨Z2210,Z6362,Z2210,Z2210⟩,⟨(R u127 Z3246 127),(R Z7610 u104 104),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z574,Z4826,Z574,Z574⟩,⟨Z1440,(R (R Z5452 u62 62) u126 126),Z1440,Z1440⟩,⟨Z2446,(R (R Z6764 u16 16) u80 80),Z2446,Z2446⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z613 u80 80),Z4872,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1475 29),Z5516,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2509 113),(R Z6909 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3855,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z936,(R (R Z5045 u62 62) u126 126),Z936,Z936⟩,⟨(R Z1734 u36 36),Z5743,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2676 u124 124),(R (R Z7303 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z317,Z4328,Z317,Z317⟩,⟨(R u24 Z1158 24),(R Z5194 u20 20),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1971 u104 104),(R (R Z6175 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7464 u16 16) u80 80) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z506,Z4755,Z506,Z506⟩,⟨Z1360,(R Z5347 u20 20),Z1360,Z1360⟩,⟨(R u60 Z2245 60),Z6498,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3337,Z7727,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z694 u16 16),(R (R Z4935 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5575 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2526 49),(R Z7009 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z184,Z3996,Z184,Z184⟩,⟨Z1019,(R Z5075 u20 20),Z1019,Z1019⟩,⟨(R u103 (R u100 Z1797 100) 103),Z5879,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨Z2773,(R (R Z7400 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4415 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1205 24),(R (R Z5220 u62 62) u126 126),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2045,Z6254,Z2045,Z2045⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7480 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z536,Z4780,Z536,Z536⟩,⟨Z1392,(R (R (R Z5388 u20 20) u62 62) u126 126),Z1392,Z1392⟩,⟨(R u45 Z2299 45),Z6578,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3422,(R (R Z7807 u64 64) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z750,Z4962,Z750,Z750⟩,⟨(R u29 Z1564 29),(R Z5634 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),Z7164,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z261,(R (R Z4114 u62 62) u126 126),Z261,Z261⟩,⟨(R u93 Z1076 93),Z5104,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6038,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u103 Z2816 103),(R (R Z7418 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4608,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1287 93),Z5259,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,(R (R Z6323 u16 16) u80 80),Z2157,Z2157⟩,⟨(R u60 Z3062 60),Z7535,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z558,(R Z4806 u106 106),Z558,Z558⟩,⟨Z1413,Z5427,Z1413,Z1413⟩,⟨(R u45 Z2333 45),Z6658,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z907 u20 20),(R (R Z5000 u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1645,(R (R (R Z5691 u62 62) u106 106) u126 126),Z1645,Z1645⟩,⟨(R u113 Z2612 113),Z7245,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z287,Z4220,Z287,Z287⟩,⟨Z1131,Z5142,Z1131,Z1131⟩,⟨Z1928,Z6106,Z1928,Z1928⟩,⟨(R u24 Z2844 24),(R (R Z7446 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z460,(R (R Z4716 u62 62) u126 126),Z460,Z460⟩,⟨Z1336,(R Z5313 u20 20),Z1336,Z1336⟩,⟨Z2214,Z6378,Z2214,Z2214⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7694,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z581,Z4833,Z581,Z581⟩,⟨Z1445,Z5459,Z1445,Z1445⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6786 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z617 u80 80),(R Z4885 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2513 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z172,Z3861,Z172,Z172⟩,⟨Z967,Z5058,Z967,Z967⟩,⟨(R u100 Z1750 100),(R (R (R Z5800 u62 62) u106 106) u126 126),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2714 113),(R Z7324 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z329,Z4354,Z329,Z329⟩,⟨Z1187,(R Z5202 u20 20),Z1187,Z1187⟩,⟨Z1975,Z6194,Z1975,Z1975⟩,⟨(R u113 Z2927 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4761 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1369,(R Z5354 u20 20),Z1369,Z1369⟩,⟨(R u60 Z2252 60),Z6522,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3352,(R Z7753 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z718 u80 80),(R Z4941 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),Z5587,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2530 49),(R Z7030 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z188,Z4034,Z188,Z188⟩,⟨Z1029,(R Z5083 u20 20),Z1029,Z1029⟩,⟨(R u103 Z1809 103),Z5974,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2782 u126 126),(R (R Z7404 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z353,(R (R Z4462 u62 62) u126 126),Z353,Z353⟩,⟨(R u24 Z1215 24),Z5231,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R Z2055 u36 36) u39 39),Z6283,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R Z3025 u63 63),(R (R Z7484 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z543,(R Z4786 u20 20),Z543,Z543⟩,⟨Z1400,(R Z5403 u20 20),Z1400,Z1400⟩,⟨(R u45 Z2306 45),Z6594,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3434,(R Z7815 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4972 u106 106),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1581 93),Z5643,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z267,(R Z4128 u20 20),Z267,Z267⟩,⟨(R u93 Z1088 93),Z5115,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R u100 Z1870 100) u104 104),Z6050,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u127 (R u103 Z2821 103) 127),(R (R Z7434 u16 16) u80 80),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4651 u106 106),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1304,Z5264,Z1304,Z1304⟩,⟨Z2189,(R (R Z6334 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u60 Z3072 60),Z7546,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z562,Z4813,Z562,Z562⟩,⟨Z1419,Z5434,Z1419,Z1419⟩,⟨(R u109 Z2357 109),(R Z6698 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z922,Z5007,Z922,Z922⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5703 u62 62) u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R Z7269 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,(R (R Z4248 u62 62) u126 126),Z291,Z291⟩,⟨Z1141,Z5161,Z1141,Z1141⟩,⟨Z1940,Z6126,Z1940,Z1940⟩,⟨(R u24 Z2853 24),(R (R Z7451 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z472,Z4736,Z472,Z472⟩,⟨Z1345,(R Z5321 u20 20),Z1345,Z1345⟩,⟨Z2223,Z6394,Z2223,Z2223⟩,⟨(R u127 Z3299 127),(R Z7706 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z590 u16 16),Z4840,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1453,Z5477,Z1453,Z1453⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R Z6791 u16 16) u80 80),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4894,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1490 93),Z5538,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3875,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z980,Z5062,Z980,Z980⟩,⟨(R Z1763 u106 106),(R Z5838 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2734,(R Z7362 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z333 103),Z4370,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1195 u88 88),Z5208,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2019 103),Z6210,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2939 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z518,Z4769,Z518,Z518⟩,⟨Z1382,(R (R Z5366 u20 20) u106 106),Z1382,Z1382⟩,⟨(R u60 Z2261 60),Z6542,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3372,(R Z7795 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z722,(R Z4948 u20 20),Z722,Z722⟩,⟨(R u93 Z1529 93),(R Z5601 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4043 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1036 u88 88),Z5089,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u100 Z1852 100),(R Z5998 u104 104),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2786 u126 126),(R (R Z7408 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u24 Z359 24),Z4472,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 (R Z1222 u20 20) 24),(R Z5240 u106 106),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u109 Z2121 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3043 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z547,(R Z4793 u20 20),Z547,Z547⟩,⟨Z1404,(R (R (R Z5410 u20 20) u62 62) u126 126),Z1404,Z1404⟩,⟨(R u109 Z2317 109),(R Z6610 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3452,Z7830,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4980,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5657,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2588 49),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z4138,Z276,Z276⟩,⟨(R u24 Z1098 24),Z5121,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 Z1905 109),(R Z6070 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2829 103),(R (R Z7438 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z429,(R (R (R Z4668 u62 62) u106 106) u126 126),Z429,Z429⟩,⟨Z1321,(R Z5292 u106 106),Z1321,Z1321⟩,⟨Z2199,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2199,Z2199⟩,⟨(R (R u60 Z3077 60) u64 64),Z7581,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z567,(R Z4819 u106 106),Z567,Z567⟩,⟨(R u60 Z1426 60),Z5439,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2383 45),Z6729,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3818,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z926,Z5025,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5723 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z7291 u64 64),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z295,(R Z4280 u20 20),Z295,Z295⟩,⟨(R Z1145 u88 88),(R Z5174 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1949,Z6142,Z1949,Z1949⟩,⟨Z2868,(R (R Z7455 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z478,Z4742,Z478,Z478⟩,⟨Z1349,(R Z5329 u20 20),Z1349,Z1349⟩,⟨Z2235,(R Z6418 u104 104),Z2235,Z2235⟩,⟨Z3317,Z7712,Z3317,Z3317⟩⟩,⟨⟨Z595,(R (R Z4847 u62 62) u126 126),Z595,Z595⟩,⟨(R Z1463 u124 124),(R (R (R Z5492 u62 62) u106 106) u126 126),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2491 49),Z6832,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z607,Z4855,Z607,Z607⟩,⟨(R u29 Z1471 29),(R (R Z5504 u62 62) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2506 113),(R Z6882 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z152,Z3825,Z152,Z152⟩,⟨Z932,(R (R (R Z5040 u62 62) u106 106) u126 126),Z932,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5738,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2667,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2667,Z2667⟩⟩,⟨⟨Z300,Z4318,Z300,Z300⟩,⟨(R u24 Z1153 24),(R (R Z5185 u62 62) u126 126),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1968,Z6162,Z1968,Z1968⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z497,(R Z4752 u20 20),Z497,Z497⟩,⟨Z1357,(R Z5341 u20 20),Z1357,Z1357⟩,⟨(R Z2241 u111 111),Z6438,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3326,Z7721,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z671,Z4917,Z671,Z671⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5566 u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2523 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z181,Z3991,Z181,Z181⟩,⟨Z988,(R (R Z5071 u62 62) u126 126),Z988,Z988⟩,⟨(R Z1789 u36 36),(R (R Z5855 u62 62) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2764,Z7380,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z341 103),Z4406,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1200,(R Z5215 u106 106),Z1200,Z1200⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R Z6235 u16 16) u80 80),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7477 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z525,Z4775,Z525,Z525⟩,⟨Z1389,(R (R Z5383 u20 20) u106 106),Z1389,Z1389⟩,⟨(R (R Z2291 u106 106) u124 124),Z6562,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3385,(R Z7804 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z746 u16 16),Z4955,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5623 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,(R Z4095 u106 106),Z247,Z247⟩,⟨Z1042,Z5096,Z1042,Z1042⟩,⟨(R u100 Z1860 100),(R Z6026 u64 64),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2811 u39 39) u63 63),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4595 u106 106),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u29 Z1255 29),Z5249,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2150,Z2150⟩,⟨(R u60 Z3056 60),Z7524,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z555,Z4801,Z555,Z555⟩,⟨Z1410,(R Z5424 u106 106),Z1410,Z1410⟩,⟨Z2329,Z6638,Z2329,Z2329⟩,⟨Z3460,(R Z7847 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z904 u20 20),Z4996,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1606,Z5674,Z1606,Z1606⟩,⟨(R u113 Z2603 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z284,(R (R Z4182 u62 62) u126 126),Z284,Z284⟩,⟨Z1114,(R (R Z5136 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1924,Z6090,Z1924,Z1924⟩,⟨Z2840,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4704 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1329,(R (R Z5301 u62 62) u126 126),Z1329,Z1329⟩,⟨Z2211,Z6366,Z2211,Z2211⟩,⟨(R u127 Z3255 127),(R (R Z7611 u64 64) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z575,Z4827,Z575,Z575⟩,⟨Z1441,Z5455,Z1441,Z1441⟩,⟨(R Z2456 u64 64),(R (R Z6779 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z614 u80 80),(R (R Z4874 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1476 29),(R (R Z5519 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2510 113),Z6927,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3858,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z957 u20 20),(R (R Z5049 u62 62) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1735 u36 36),(R (R Z5745 u62 62) u126 126),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2682 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z321,Z4334,Z321,Z321⟩,⟨Z1160,(R Z5195 u20 20),Z1160,Z1160⟩,⟨(R Z1972 u104 104),Z6178,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2893,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z507 u106 106),Z4756,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1362,(R Z5348 u20 20),Z1362,Z1362⟩,⟨Z2246,(R Z6502 u104 104),Z2246,Z2246⟩,⟨Z3339,Z7730,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z35,Z35⟩,⟨(R Z695 u16 16),(R Z4938 u20 20),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),Z5577,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2527 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u100 Z185 100),Z4008,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1023,(R Z5077 u20 20),Z1023,Z1023⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5954,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨Z2776,(R (R Z7401 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4416 u62 62) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1209 24),Z5224,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2046,Z6258,Z2046,Z2046⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7481 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z539,(R (R Z4782 u62 62) u126 126),Z539,Z539⟩,⟨Z1394,(R (R Z5398 u20 20) u106 106),Z1394,Z1394⟩,⟨(R u45 Z2300 45),Z6582,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3427,(R Z7808 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z767,(R (R Z4964 u62 62) u126 126),Z767,Z767⟩,⟨(R u29 Z1565 29),(R (R (R Z5636 u62 62) u106 106) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,(R Z7171 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z262,(R (R Z4115 u62 62) u126 126),Z262,Z262⟩,⟨(R u93 Z1077 93),Z5110,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z6042 u16 16) u80 80),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2817,(R (R Z7419 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4614 u62 62) u126 126),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1292 93),(R Z5261 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,(R (R Z6326 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u60 Z3066 60),Z7536,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z559,Z4808,Z559,Z559⟩,⟨Z1414,(R (R Z5429 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u45 Z2334 45),Z6674,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z908,Z5003,Z908,Z908⟩,⟨(R (R Z1653 u80 80) u88 88),Z5694,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),Z7254,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z288,(R (R Z4245 u62 62) u126 126),Z288,Z288⟩,⟨Z1138,Z5143,Z1138,Z1138⟩,⟨Z1931,(R (R Z6110 u16 16) u80 80),Z1931,Z1931⟩,⟨Z2846,(R (R Z7447 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z465,Z4733,Z465,Z465⟩,⟨Z1337,(R Z5314 u20 20),Z1337,Z1337⟩,⟨Z2217,Z6382,Z2217,Z2217⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7698,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z585,Z4834,Z585,Z585⟩,⟨Z1447,Z5460,Z1447,Z1447⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6788 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z618,(R (R (R Z4887 u62 62) u106 106) u126 126),Z618,Z618⟩,⟨(R u93 Z1486 93),Z5533,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2514 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z173,Z3864,Z173,Z173⟩,⟨Z969,Z5059,Z969,Z969⟩,⟨(R u100 Z1751 100),(R (R Z5805 u62 62) u126 126),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2720 113),(R Z7345 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4362 u62 62) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1190,(R Z5203 u20 20),Z1190,Z1190⟩,⟨(R Z1976 u104 104),Z6198,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2928 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z511 u106 106),Z4764,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1375,(R Z5358 u20 20),Z1375,Z1375⟩,⟨(R u60 Z2254 60),(R Z6530 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3353,Z7760,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z719 u80 80),(R (R Z4945 u20 20) u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1526 u62 62),Z5593,(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨(R u49 Z2531 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z194,Z4036,Z194,Z194⟩,⟨Z1030,(R Z5084 u20 20),Z1030,Z1030⟩,⟨(R u100 Z1846 100),Z5978,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2783,(R (R Z7405 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z354,(R (R Z4463 u62 62) u126 126),Z354,Z354⟩,⟨(R u24 Z1216 24),(R (R Z5233 u62 62) u126 126),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2056 u36 36),(R (R Z6294 u16 16) u80 80),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u127 Z3037 127),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z544,(R Z4788 u20 20),Z544,Z544⟩,⟨Z1401,(R Z5404 u20 20),Z1401,Z1401⟩,⟨(R u45 Z2312 45),(R Z6598 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3437,Z7820,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4973,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1582 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z269,Z4130,Z269,Z269⟩,⟨Z1091,Z5116,Z1091,Z1091⟩,⟨Z1871,Z6058,Z1871,Z1871⟩,⟨(R u127 Z2822 127),(R (R Z7435 u16 16) u80 80),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4660 u106 106),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1307,(R (R Z5266 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2191,(R (R Z6341 u16 16) u80 80),Z2191,Z2191⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7551 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z563,Z4814,Z563,Z563⟩,⟨(R u60 Z1420 60),(R Z5436 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2359 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z923,Z5008,Z923,Z923⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5718 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),Z7275,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,(R Z4254 u20 20),Z292,Z292⟩,⟨(R Z1142 u88 88),(R (R Z5163 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z6130,Z1943,Z1943⟩,⟨(R u24 Z2856 24),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z475,Z4737,Z475,Z475⟩,⟨Z1346,(R Z5322 u20 20),Z1346,Z1346⟩,⟨Z2224,(R Z6398 u64 64),Z2224,Z2224⟩,⟨(R u127 Z3300 127),(R Z7709 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4842 u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1456,(R (R Z5479 u62 62) u126 126),Z1456,Z1456⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4896 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2518 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3881,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z983,Z5064,Z983,Z983⟩,⟨Z1765,(R Z5839 u106 106),Z1765,Z1765⟩,⟨Z2750,(R Z7371 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z334,Z4378,Z334,Z334⟩,⟨(R Z1196 u88 88),Z5209,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2022 103),Z6218,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2942 u125 125),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z519,Z4770,Z519,Z519⟩,⟨Z1383,(R Z5367 u20 20),Z1383,Z1383⟩,⟨(R u100 Z2273 100),Z6546,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3373,(R Z7797 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z724,(R (R (R Z4950 u20 20) u62 62) u126 126),Z724,Z724⟩,⟨(R u93 Z1531 93),Z5602,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4044 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1037 u88 88),Z5090,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u100 Z1853 100),Z6002,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2787,(R (R Z7409 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z360,(R (R Z4507 u62 62) u126 126),Z360,Z360⟩,⟨(R u24 (R Z1224 u20 20) 24),Z5242,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨(R u109 Z2122 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3044 127),Z7513,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z548,(R Z4795 u20 20),Z548,Z548⟩,⟨Z1406,(R (R (R Z5413 u20 20) u62 62) u126 126),Z1406,Z1406⟩,⟨(R u109 Z2322 109),(R Z6614 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3454,Z7833,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4986,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5658,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2589 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z277,Z4156,Z277,Z277⟩,⟨(R u24 Z1106 24),Z5122,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u109 Z1906 109),Z6074,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z7439 u16 16) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4687 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,(R Z5294 u106 106),Z1322,Z1322⟩,⟨Z2204,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2204,Z2204⟩,⟨(R (R u60 Z3078 60) u64 64),Z7585,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z568,Z4821,Z568,Z568⟩,⟨(R u60 Z1429 60),(R (R Z5441 u62 62) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2386 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3820,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z927,(R (R Z5027 u62 62) u126 126),Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5732 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2660 100),(R (R Z7293 u16 16) u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z296,(R (R Z4288 u20 20) u106 106),Z296,Z296⟩,⟨Z1146,(R (R (R Z5176 u62 62) u106 106) u126 126),Z1146,Z1146⟩,⟨Z1956,Z6146,Z1956,Z1956⟩,⟨Z2871,(R (R Z7456 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z486,(R Z4744 u106 106),Z486,Z486⟩,⟨Z1353,(R Z5331 u20 20),Z1353,Z1353⟩,⟨(R Z2236 u111 111),Z6422,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3318,Z7715,Z3318,Z3318⟩⟩,⟨⟨Z599,Z4850,Z599,Z599⟩,⟨(R Z1464 u124 124),Z5495,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2494 49),(R Z6840 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39317 ok39317)
